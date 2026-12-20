import Diffo.AutoClassify

open Lean Meta Diffo.AutoClassify

namespace AutoClassifyTests

-- 1. Exercise each branch of the kernel-checked classifier.
private def posClaim : DecidableClaim Nat Nat where
  name := `posClaim
  preDec := fun x _ => x > 0
  postDec := fun x y => y ≥ x

-- Reason 1: noTheorem
#guard decideReason ([] : List (DecidableClaim Nat Nat)) 5 4 3 == .noTheorem
-- Reason 2: falseOfOriginal (`f 3 = 1 < 3`)
#guard decideReason [posClaim] 1 4 3 == .falseOfOriginal
-- Reason 3: otherCopy (`f 3 = 4 ≥ 3`, `m 3 = 1 < 3`)
#guard decideReason [posClaim] 4 1 3 == .otherCopy
-- Reason 4: leavesOut (`x = 0` fails `x > 0`)
#guard decideReason [posClaim] 5 4 0 == .leavesOut
-- Reason 5: tooWeak (`x = 3 > 0`, both `f 3 = 5 ≥ 3` and `m 3 = 4 ≥ 3` satisfy `posClaim`)
#guard decideReason [posClaim] 5 4 3 == .tooWeak

-- Instantiate the machine-checked soundness theorem directly
example (f m : Nat → Nat) (x : Nat) :
    (decideReason [posClaim] (f x) (m x) x).Holds ([posClaim].map DecidableClaim.toClaim) f m x :=
  decideReason_sound [posClaim] f m x

-- 2. `.olean` Environment discovery + alpha-normalized copy-twin (`otherCopy`) detection
inductive MiniOp where
  | inc (k : Nat)
  | reset
  deriving DecidableEq, Repr

namespace Core.Impl
def stepOp (s : Nat) (op : MiniOp) : Nat :=
  match op with
  | .inc k => s + k
  | .reset => 0

theorem stepOp_inc (s k : Nat) : stepOp s (.inc k) = s + k := rfl
theorem stepOp_reset (s : Nat) : stepOp s .reset = 0 := rfl
end Core.Impl

namespace Core.Dispatch
-- Alpha-equivalent copy-twin in a sibling namespace with renamed parameters and ZERO direct theorems!
def dispatchStep (state : Nat) (insn : MiniOp) : Nat :=
  match insn with
  | .inc delta => state + delta
  | .reset => 0
end Core.Dispatch

-- Unverified standalone function with no twin (`noTheorem`)
def lonelyFn (n : Nat) : Nat := n * 3 + 7

-- Guarded function (`leavesOut` / `tooWeak`)
def checkedStep (n : Nat) : Option Nat :=
  if n > 0 then some (n + 1) else none

theorem checkedStep_pos (n : Nat) (h : n > 0) : (checkedStep n).isSome = true := by
  simp [checkedStep, h]

def sameA (n : Nat) := n
def sameB (n : Nat) := n
theorem semantic_eq : sameA = sameB := rfl
@[csimp] theorem compiled_eq : sameA = sameB := rfl

run_meta do
  let eqs ← discoverTheoremsFor ``sameA
  unless eqs.any (fun t => t.decl == ``semantic_eq && !t.isCsimpEquiv) &&
      eqs.any (fun t => t.decl == ``compiled_eq && t.isCsimpEquiv) do
    throwError "misidentified a constant equality as a compiler rewrite: {toJson eqs}"

  -- (a) A twin is a candidate. Only a broken claim establishes otherCopy.
  let twinReport ← classifyInEnvironment
    { testedDef := ``Core.Dispatch.dispatchStep } (some `AutoClassifyTests)
  unless twinReport.reason == .noTheorem do
    throwError "expected no direct theorem for dispatchStep, got {toJson twinReport}"
  unless twinReport.shadowCopies.any (fun s =>
      s.shadowDef == ``Core.Impl.stepOp && s.exactAlphaTwin && s.exclusiveTheorems.size == 2) do
    throwError "failed to detect exact alpha twin Core.Impl.stepOp: {toJson twinReport}"

  -- (b) `lonelyFn` -> `noTheorem`
  let lonelyReport ← classifyInEnvironment
    { testedDef := ``lonelyFn } (some `AutoClassifyTests)
  unless lonelyReport.reason == .noTheorem && lonelyReport.directSemanticTheorems.isEmpty do
    throwError "expected noTheorem for lonelyFn, got {toJson lonelyReport}"

  -- (c) `checkedStep` on `accepted_excluded` (`precondition` vs `type`) -> `leavesOut` & `unrepresentedInput`
  let leavesReport ← classifyInEnvironment
    { testedDef := ``checkedStep, cell := "accepted_excluded", qRow := "excluded",
      leanRejectionKind? := some "precondition" }
    (some `AutoClassifyTests)
  unless leavesReport.reason == .leavesOut && leavesReport.refinedReason == .leavesOut &&
      leavesReport.directSemanticTheorems.size == 1 do
    throwError "expected leavesOut for checkedStep, got {toJson leavesReport}"

  let unrepReport ← classifyInEnvironment
    { testedDef := ``checkedStep, cell := "accepted_excluded", qRow := "excluded",
      leanRejectionKind? := some "type" }
    (some `AutoClassifyTests)
  unless unrepReport.reason == .leavesOut && unrepReport.refinedReason == .unrepresentedInput do
    throwError "expected unrepresentedInput -> leavesOut for type rejection, got {toJson unrepReport}"

  -- (d) `checkedStep` on `accepted_covered` with `qRow = holds` -> `tooWeak`
  let weakReport ← classifyInEnvironment
    { testedDef := ``checkedStep, cell := "accepted_covered", qRow := "holds" }
    (some `AutoClassifyTests)
  unless weakReport.reason == .tooWeak do
    throwError "expected tooWeak for checkedStep, got {toJson weakReport}"

  -- (e) `checkedStep` on `qRow = fails` -> `falseOfOriginal`
  let falseOrigReport ← classifyInEnvironment
    { testedDef := ``checkedStep, cell := "accepted_covered", qRow := "fails" }
    (some `AutoClassifyTests)
  unless falseOrigReport.reason == .falseOfOriginal do
    throwError "expected falseOfOriginal for checkedStep, got {toJson falseOrigReport}"


open Lean.Json

-- Representative JSON from both lean-audit commands. A cluster's best match
-- need not be the similarity of the tested definition to this peer.
private def twinsJson := json% {
  "entries": 3, "databases": ["demo.json"], "findings": [
    { "cls": "near", "evidence": "subterm Jaccard up to 91%, 2 module(s)",
      "members": [
        {"kind": "def", "name": "AutoClassifyTests.Core.Impl.stepOp", "module": "Demo", "line": 2},
        {"kind": "def", "name": "AutoClassifyTests.Core.Dispatch.dispatchStep", "module": "Demo", "line": 3}
      ] },
    { "cls": "skeleton", "evidence": "shared companions",
      "members": [
        {"kind": "def", "name": "AutoClassifyTests.Core.Dispatch.dispatchStep", "module": "Demo", "line": 3},
        {"kind": "theorem", "name": "Demo.companion", "module": "Demo", "line": 6},
        {"kind": "def", "name": "AutoClassifyTests.Core.Impl.stepOp", "module": "Demo", "line": 2}
      ] }
  ]
}

private def healthJson := json% {
  "proofs": [{"decl": "AutoClassifyTests.Core.Impl.stepOp_inc", "axioms": [], "metrics": {}}],
  "findings": [
    {"severity": "P2", "decl": "AutoClassifyTests.Core.Impl.stepOp_inc",
     "rule": "spec.unwitnessed_premises", "detail": "no witness found"},
    {"severity": "P0", "decl": "AutoClassifyTests.Core.Impl.stepOp_inc",
     "rule": "spec.vacuous_cone", "detail": "joint premises imply False"},
    {"severity": "P1", "decl": "AutoClassifyTests.Core.Impl.stepOp_inc",
     "rule": "spec.domain_collapse", "detail": "premises force an empty list"},
    {"severity": "P1", "decl": "AutoClassifyTests.Core.Dispatch.dispatchStep",
     "rule": "spec.identity", "detail": "premise repeats conclusion"},
    {"severity": "P1", "decl": "AutoClassifyTests.lonelyFn",
     "rule": "spec.false", "detail": "irrelevant finding"},
    {"severity": "P1", "decl": "AutoClassifyTests.Core.Impl.stepOp",
     "rule": "mutate.survivor", "detail": "also in structured survivors"}
  ],
  "mutate": {"survivors": [
    {"defName": "AutoClassifyTests.Core.Impl.stepOp", "mutantKind": "dropAddRight",
     "siteIndex": 4, "survivingTheorems": ["AutoClassifyTests.Core.Impl.stepOp_inc"]}
  ], "semanticSurvivors": [
    {"defName": "AutoClassifyTests.Core.Impl.stepOp", "mutantKind": "dropAddRight",
     "siteIndex": 4, "survivingTheorems": ["AutoClassifyTests.Core.Impl.stepOp_inc"]}
  ]},
  "errors": []
}

#guard (importLeanAuditTwinsJson twinsJson).isOk
#guard (importLeanAuditTwinsJson healthJson).isOk
#guard (importLeanAuditTwinsJson (json% {"proofHealth": [], "mutate": null})).isOk
#guard !(importLeanAuditTwinsJson (json% {"twins": [{"cls": "near"}]})).isOk
#guard !(importLeanAuditTwinsJson (json% {"findings": [], "errors": ["incomplete"]})).isOk
#guard !(importLeanAuditTwinsJson (json% {"mutate": {"survivors": [false]}})).isOk
#guard !(importLeanAuditTwinsJson (json% {})).isOk

run_meta do
  let .ok hints := importLeanAuditTwinsJson (json% {"twins": $(twinsJson), "proofHealth": $(healthJson)})
    | throwError "expected a valid lean-audit report"
  let inp : DiscrepancyInput := { testedDef := ``Core.Dispatch.dispatchStep }
  let report ← classifyInEnvironment inp (some `AutoClassifyTests) (some hints)
  let #[peer] := report.shadowCopies | throwError "expected one peer, got {toJson report}"
  unless peer.shadowDef == ``Core.Impl.stepOp && peer.exclusiveTheorems.size == 2 &&
      peer.auditHints.size == 2 && !peer.exactAlphaTwin && peer.similarityPct.isNone &&
      peer.audit.proofs.size == 1 && peer.audit.survivors.size == 1 &&
      peer.auditNotes.size == 4 && peer.auditNotes[0]!.contains "possible domain collapse" &&
      peer.auditNotes[1]!.contains "vacuous premises" && peer.auditNotes[2]!.contains "domain collapse" &&
      peer.auditNotes[3]!.contains "semantic checks" &&
      report.auditNotes.size == 1 && report.auditNotes[0]!.contains "vacuity" &&
      report.reason == .noTheorem do
    throwError "misattributed advisory evidence: {toJson report}"
  -- Reclassify with no environment access. A survivor supplies context but
  -- cannot establish that a theorem mentions this definition exclusively.
  let offline := classifyWithAudit inp hints {}
  unless offline.shadowCopies[0]!.exclusiveTheorems.isEmpty &&
      offline.shadowCopies[0]!.auditNotes == peer.auditNotes do
    throwError "unexpected offline evidence: {toJson offline}"
  let broken := classifyWithAudit { inp with shadowClaimBrokenOnModel := true } hints {}
  unless broken.reason == .otherCopy do throwError "expected a witnessed otherCopy"
  let failure := classifyWithAudit { inp with shadowClaimBrokenOnModel := true, qRow := "fails" } hints {}
  unless failure.reason == .falseOfOriginal do throwError "expected falseOfOriginal to take precedence"
  -- An empty imported report must skip the fingerprint search even when a
  -- local alpha twin is available.
  let empty ← classifyInEnvironment inp (some `AutoClassifyTests) (some {})
  unless empty.shadowCopies.isEmpty do throwError "unexpected environment fallback"

#print axioms Diffo.AutoClassify.decideReason_sound
#print axioms Diffo.AutoClassify.decideReason_otherCopy_differs

end AutoClassifyTests
