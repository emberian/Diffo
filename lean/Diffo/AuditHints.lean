import Lean.Data.Json

/-!
Read the parts of lean-audit-kit's reports that describe declarations.
Keep this module independent of the producer's Lean version and environment.
-/

namespace Diffo.AutoClassify

open Lean

structure AuditMember where
  name : Name
  kind : String
  module : Name
  line : Nat
  deriving Repr, BEq, FromJson, ToJson

/-- A cluster can span several modules. A "near" cluster's best score is
not a pairwise score for each member. -/
structure AuditTwinHint where
  cls : String
  members : Array AuditMember
  evidence : String
  deriving Repr, BEq, FromJson, ToJson

structure AuditFinding where
  decl : Name
  severity : String
  rule : String
  detail : String
  deriving Repr, BEq, FromJson, ToJson

structure AuditProof where
  decl : Name
  axioms : Array Name
  deriving Repr, BEq, FromJson, ToJson

structure AuditSurvivor where
  defName : Name
  mutantKind : String
  siteIndex : Nat
  survivingTheorems : Array Name
  deriving Repr, BEq, FromJson, ToJson

/-- Evidence scoped to a definition and its known theorems. The proof records
do not say which definitions occur in a theorem's statement. -/
structure AuditEvidence where
  proofs : Array AuditProof := #[]
  findings : Array AuditFinding := #[]
  survivors : Array AuditSurvivor := #[]
  semanticSurvivors : Array AuditSurvivor := #[]
  deriving Repr, Inhabited, ToJson

structure LeanAuditHints extends AuditEvidence where
  twins : Array AuditTwinHint := #[]
  deriving Repr, Inhabited

private def readFindings (a : LeanAuditHints) (rows : Json) : Except String LeanAuditHints := do
  let mut out := a
  for row in ← rows.getArr? do
    if (row.getObjVal? "cls").isOk then
      let hint : AuditTwinHint ← fromJson? row
      if ["exact", "near", "skeleton"].contains hint.cls then
        out := { out with twins := out.twins.push hint }
    else if (row.getObjVal? "rule").isOk then
      let f : AuditFinding ← fromJson? row
      if f.rule.startsWith "spec." || f.rule.startsWith "trust." ||
          ["mutate.survivor", "mutate.semantic_survivor"].contains f.rule then
        out := { out with findings := out.findings.push f }
    else
      let p : AuditProof ← fromJson? row
      out := { out with proofs := out.proofs.push p }
  return out

private def readMutate (a : LeanAuditHints) (j : Json) : Except String LeanAuditHints := do
  if j == .null then return a
  let rows ← match j with
    | .arr _ => pure j
    | _ => j.getObjVal? "survivors"
  let survivors : Array AuditSurvivor ← fromJson? rows
  let semantic : Array AuditSurvivor ← match j.getObjVal? "semanticSurvivors" with
    | .ok value => fromJson? value
    | .error _ => pure #[]
  unless semantic.all survivors.contains do
    throw "semanticSurvivors must be a subset of survivors"
  return { a with survivors := a.survivors ++ survivors
                  semanticSurvivors := a.semanticSurvivors ++ semantic }

private def readReport (a : LeanAuditHints) (j : Json) : Except String LeanAuditHints := do
  if let .arr _ := j then return ← readFindings a j
  let obj ← j.getObj?
  if let some errors := obj.get? "errors" then
    unless (← errors.getArr?).isEmpty do throw s!"incomplete lean-audit report: {errors.compress}"
  let mut out := a
  if let some rows := obj.get? "findings" then out ← readFindings out rows
  if let some rows := obj.get? "proofs" then
    let proofs : Array AuditProof ← fromJson? rows
    out := { out with proofs := out.proofs ++ proofs }
  if let some m := obj.get? "mutate" then out ← readMutate out m
  if obj.contains "survivors" then out ← readMutate out j
  return out

/-- Accept the native `lean-audit twins --json` or `lean-audit --json` report,
or an object combining them under `twins` and `proofHealth`. Each may also
hold its array of rows. A separate `mutate` object holds `survivors`. -/
def importLeanAuditTwinsJson (j : Json) : Except String LeanAuditHints := do
  let obj ← j.getObj?
  unless ["twins", "proofHealth", "findings", "proofs", "mutate", "survivors"].any obj.contains do
    throw "expected a lean-audit report"
  let mut out ← readReport {} j
  for key in ["twins", "proofHealth"] do
    if let some report := obj.get? key then
      if let .obj fields := report then
        unless fields.contains "findings" || fields.contains "proofs" do
          throw s!"expected findings or proofs under {key}"
      out ← readReport out report
  return out

/-- Exclude theorem, type and module clusters even when a name resembles
the tested function. A skeleton includes its companion lemmas as members. -/
def LeanAuditHints.peers (a : LeanAuditHints) (target : Name) : Array (Name × Array AuditTwinHint) :=
  Id.run do
    let isCode := fun (m : AuditMember) => ["def", "abbrev", "opaque"].contains m.kind
    let mut peers : Std.HashMap Name (Array AuditTwinHint) := {}
    for group in a.twins do
      unless group.members.any (fun m => m.name == target && isCode m) do continue
      for m in group.members do
        if m.name == target || !isCode m then continue
        let hints := peers.getD m.name #[]
        unless hints.contains group do peers := peers.insert m.name (hints.push group)
    return peers.toArray.qsort (fun x y => Name.lt x.1 y.1)

def LeanAuditHints.evidenceFor (a : LeanAuditHints) (target : Name)
    (theorems : Array Name) : AuditEvidence :=
  let survivors := a.survivors.filter (·.defName == target)
  let relevant := fun n => n == target || theorems.contains n ||
    survivors.any (fun s => s.survivingTheorems.contains n)
  { survivors
    semanticSurvivors := a.semanticSurvivors.filter (·.defName == target)
    proofs := a.proofs.filter (fun p => relevant p.decl)
    findings := a.findings.filter (fun f => relevant f.decl &&
      (!f.rule.startsWith "mutate." || (f.decl == target && survivors.isEmpty))) }

/-- Domain and vacuity warnings are leads for inspecting a claim. A survivor
records a kernel replay result and need not change the observable answer. -/
def AuditEvidence.notes (e : AuditEvidence) : Array String := Id.run do
  let mut out := #[]
  for f in e.findings do
    let label := match f.rule with
      | "spec.domain_collapse" => "domain collapse"
      | "spec.vacuous_cone" | "spec.false" => "vacuous premises"
      | "spec.unwitnessed_premises" => "possible domain collapse"
      | "spec.trivial_witness" => "possible vacuity"
      | "spec.identity" | "spec.unused" | "spec.closed_seed" | "spec.wallpaper" => "possible vacuity"
      | _ => "lean-audit"
    out := out.push s!"{label} [{f.rule}] {f.decl} — {f.detail}"
  for s in e.survivors do
    let kind := if e.semanticSurvivors.contains s then "semantic checks" else "kernel replay"
    out := out.push s!"{s.defName} — {s.mutantKind} at site {s.siteIndex} survived {kind} of {s.survivingTheorems}"
  return out

end Diffo.AutoClassify
