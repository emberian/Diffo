/-
Automated `.olean` 5-Reason Discrepancy & Copy-Twin Classifier (`Diffo.AutoClassify`):

1. Discovers all user theorems `T` in a compiled Lean `Environment` whose
   elaborated statement (or `Prop`-valued specification aliases) mentions a
   tested definition `m`.
2. Scans executable definitions in the project namespace via alpha-normalized
   de Bruijn `Expr` skeletons (unfolding auxiliary `.match_` matchers so
   syntactically identical pattern-matching twins across modules hash
   identically) and structural AST/callee Jaccard shingles to detect exact
   copy-twins and structural shadow copies `m'` together with theorems `T'`
   proved exclusively about `m'`.
3. Connects directly to `Metatheory.Reason`
   (`noTheorem | falseOfOriginal | otherCopy | leavesOut | tooWeak`) with a
   kernel-checked soundness theorem (`decideReason_sound`) and a shadow-copy
   divergence witness theorem (`decideReason_otherCopy_differs`).
4. Accepts lean-audit JSON and a cached theorem index for offline classification.
   A structural match alone cannot witness a broken claim.
-/
import Lean
import Metatheory
import Diffo.TheoremMap
import Diffo.AuditHints

namespace Diffo.AutoClassify

open Lean Meta Elab Command

/-! ## 1. Machine-checked executable bridge to `Metatheory.Reason` -/

/-- String tag of each of the five reasons in `Metatheory.Reason`. -/
def reasonTag : Metatheory.Reason → String
  | .noTheorem => "noTheorem"
  | .falseOfOriginal => "falseOfOriginal"
  | .otherCopy => "otherCopy"
  | .leavesOut => "leavesOut"
  | .tooWeak => "tooWeak"

def refinedReasonTag : Metatheory.RefinedReason → String
  | .noTheorem => "noTheorem"
  | .unrepresentedInput => "unrepresentedInput"
  | .falseOfOriginal => "falseOfOriginal"
  | .otherCopy => "otherCopy"
  | .leavesOut => "leavesOut"
  | .tooWeak => "tooWeak"

instance : ToString Metatheory.Reason := ⟨reasonTag⟩
instance : Repr Metatheory.Reason := ⟨fun r _ => reasonTag r⟩

instance : ToJson Metatheory.Reason where
  toJson r := .str (reasonTag r)

instance : ToJson Metatheory.RefinedReason where
  toJson r := .str (refinedReasonTag r)

instance : BEq Metatheory.Reason where
  beq a b := reasonTag a == reasonTag b

/-- An executable (`Bool`-valued) theorem claim `∀ x, preDec x (g x) → postDec x (g x)`. -/
structure DecidableClaim (X Y : Type) where
  name : Name
  preDec : X → Y → Bool
  postDec : X → Y → Bool

/-- Erase to `Metatheory.Claim X Y`. -/
def DecidableClaim.toClaim {X Y : Type} (c : DecidableClaim X Y) : Metatheory.Claim X Y where
  pre := fun x y => c.preDec x y = true
  post := fun x y => c.postDec x y = true

/-- Executable classifier computing the exact `Metatheory.Reason` for concrete
observations `fx = f x` and `mx = m x` against executable claims `cs`. -/
def decideReason {X Y : Type} (cs : List (DecidableClaim X Y)) (fx mx : Y) (x : X) :
    Metatheory.Reason :=
  if cs.isEmpty then .noTheorem
  else if cs.any (fun c => c.preDec x fx && !c.postDec x fx) then .falseOfOriginal
  else if cs.any (fun c => c.preDec x mx && !c.postDec x mx) then .otherCopy
  else if cs.any (fun c => c.preDec x mx) then .tooWeak
  else .leavesOut

private theorem broken_iff_bool {X Y : Type} (c : DecidableClaim X Y) (x : X) (y : Y) :
    (c.preDec x y && !c.postDec x y) = true ↔ c.toClaim.Broken x y := by
  simp [DecidableClaim.toClaim, Metatheory.Claim.Broken]

/-- **Soundness of `decideReason`**: the returned `Metatheory.Reason` always
satisfies `Metatheory.Reason.Holds` on the erased claims `cs.map toClaim`. -/
theorem decideReason_sound {X Y : Type} (cs : List (DecidableClaim X Y))
    (f m : X → Y) (x : X) :
    (decideReason cs (f x) (m x) x).Holds (cs.map DecidableClaim.toClaim) f m x := by
  unfold decideReason
  by_cases hEmpty : cs.isEmpty = true
  · simp only [hEmpty, ↓reduceIte, Metatheory.Reason.Holds]
    cases cs with
    | nil => rfl
    | cons _ _ => cases hEmpty
  · simp only [hEmpty, Bool.false_eq_true, ↓reduceIte]
    have hNeNil : cs.map DecidableClaim.toClaim ≠ [] := by
      intro hMap
      cases cs with
      | nil => exact hEmpty rfl
      | cons _ _ => cases hMap
    by_cases hOrig : cs.any (fun c => c.preDec x (f x) && !c.postDec x (f x)) = true
    · simp only [hOrig, ↓reduceIte, Metatheory.Reason.Holds]
      obtain ⟨c, hcMem, hcBrk⟩ := List.any_eq_true.mp hOrig
      exact ⟨c.toClaim, List.mem_map.mpr ⟨c, hcMem, rfl⟩, (broken_iff_bool c x (f x)).mp hcBrk⟩
    · simp only [hOrig, Bool.false_eq_true, ↓reduceIte]
      have hAllowsOrig : Metatheory.Allows (cs.map DecidableClaim.toClaim) x (f x) := by
        intro t ht hBrk
        obtain ⟨c, hcMem, rfl⟩ := List.mem_map.mp ht
        have hTrue : (c.preDec x (f x) && !c.postDec x (f x)) = true :=
          (broken_iff_bool c x (f x)).mpr hBrk
        exact hOrig (List.any_eq_true.mpr ⟨c, hcMem, hTrue⟩)
      by_cases hMod : cs.any (fun c => c.preDec x (m x) && !c.postDec x (m x)) = true
      · simp only [hMod, ↓reduceIte, Metatheory.Reason.Holds]
        obtain ⟨c, hcMem, hcBrk⟩ := List.any_eq_true.mp hMod
        exact ⟨c.toClaim, List.mem_map.mpr ⟨c, hcMem, rfl⟩, (broken_iff_bool c x (m x)).mp hcBrk⟩
      · simp only [hMod, Bool.false_eq_true, ↓reduceIte]
        have hAllowsMod : Metatheory.Allows (cs.map DecidableClaim.toClaim) x (m x) := by
          intro t ht hBrk
          obtain ⟨c, hcMem, rfl⟩ := List.mem_map.mp ht
          have hTrue : (c.preDec x (m x) && !c.postDec x (m x)) = true :=
            (broken_iff_bool c x (m x)).mpr hBrk
          exact hMod (List.any_eq_true.mpr ⟨c, hcMem, hTrue⟩)
        by_cases hPre : cs.any (fun c => c.preDec x (m x)) = true
        · simp only [hPre, ↓reduceIte, Metatheory.Reason.Holds]
          obtain ⟨c, hcMem, hcPre⟩ := List.any_eq_true.mp hPre
          exact ⟨⟨c.toClaim, List.mem_map.mpr ⟨c, hcMem, rfl⟩, hcPre⟩, hAllowsOrig, hAllowsMod⟩
        · simp only [hPre, Bool.false_eq_true, ↓reduceIte, Metatheory.Reason.Holds]
          refine ⟨hNeNil, fun t ht hTp => ?_⟩
          obtain ⟨c, hcMem, rfl⟩ := List.mem_map.mp ht
          exact hPre (List.any_eq_true.mpr ⟨c, hcMem, hTp⟩)

/-- **Shadow-copy witness**: when `cs` consists of claims proved about a sibling
definition `m'` and `decideReason` reports `.otherCopy` at `x` (without
`.falseOfOriginal`), the tested model `m` provably diverges from `m'` at `x`. -/
theorem decideReason_otherCopy_differs {X Y : Type} {cs : List (DecidableClaim X Y)}
    {f m m' : X → Y} {x : X}
    (hProved : ∀ c ∈ cs, c.toClaim.TrueOf m')
    (hReason : decideReason cs (f x) (m x) x = .otherCopy) :
    m x ≠ m' x := by
  have hHolds := decideReason_sound cs f m x
  rw [hReason] at hHolds
  obtain ⟨t, htMem, hBroken⟩ := hHolds
  obtain ⟨c, hcMem, rfl⟩ := List.mem_map.mp htMem
  exact Metatheory.other_copy_differs (hProved c hcMem) hBroken

/-! ## 2. Automated `.olean` Theorem Discovery -/

structure DiscoveredTheorem where
  decl : Name
  statement : String
  premiseCount : Nat
  isCsimpEquiv : Bool
  deriving Repr, ToJson

private def hasSubstr (s sub : String) : Bool :=
  (s.splitOn sub).length > 1

/-- Exclude compiler stages, equation lemmas, matchers, and auto-generated recursors. -/
def isUserDeclName (n : Name) : Bool :=
  if n.isAnonymous || n.isInternalDetail || n.hasMacroScopes then false
  else
    let s := n.toString
    !hasSubstr s "._"
    && !hasSubstr s ".match_"
    && !hasSubstr s ".eq_"
    && !hasSubstr s "_cstage"
    && !hasSubstr s "_sunfold"
    && !hasSubstr s "_proof_"
    && !(match n with
      | .str _ tail =>
        ["casesOn", "recOn", "rec", "noConfusion", "noConfusionType",
         "brecOn", "below", "ibelow", "inj", "injEq", "sizeOf_spec",
         "ctorIdx", "toCtorIdx"].contains tail
      | _ => false)

/-- Check whether `stmt` references `target`, either directly or through up to
`depth` layers of `Prop`-valued specification definitions (never unfolding theorem proofs). -/
partial def statementMentions (env : Environment) (stmt : Expr) (target : Name)
    (depth : Nat := 3) : Bool :=
  let direct := stmt.getUsedConstants
  if direct.contains target then true
  else match depth with
  | 0 => false
  | d + 1 =>
    direct.any fun c =>
      match env.find? c with
      | some (.defnInfo info) =>
        -- Expand small non-recursive specification wrappers (e.g. `RawMachineHalts`, `v3CoreStepSafe`)
        !info.value.getUsedConstants.contains c
        && info.value.approxDepth.toNat < 40
        && (info.type.getForallBody.isProp || info.type.isProp)
        && statementMentions env info.value target d
      | _ => false

/-- Collect all user constants in `env` matching root prefix `rootFilter?`. -/
private def foldEnvConstants (env : Environment) (rootFilter? : Option Name) :
    Array (Name × ConstantInfo) :=
  let okRoot (n : Name) : Bool :=
    match rootFilter? with
    | none => true
    | some r => n.getRoot == r
  env.constants.fold (init := #[]) fun acc n ci =>
    if okRoot n && isUserDeclName n then acc.push (n, ci) else acc

/-- Index theorem statements once for all requested definitions. -/
abbrev TheoremIndex := Std.HashMap Name (Array DiscoveredTheorem)

def discoverTheoremIndex (targets : Array Name) (rootFilter? : Option Name := none) :
    MetaM TheoremIndex := do
  let env ← getEnv
  let mut found : TheoremIndex := {}
  for (decl, ci) in foldEnvConstants env rootFilter? do
    let .thmInfo info := ci | continue
    let hits := targets.filter (statementMentions env info.type ·)
    if hits.isEmpty then continue
    let inspected ← TheoremMap.inspectTheorem decl
    let thm : DiscoveredTheorem := {
      decl
      statement := (← ppExpr info.type).pretty
      premiseCount := (inspected.binders.filter (·.premise)).size
      isCsimpEquiv := Compiler.hasCSimpAttribute env decl
    }
    for name in hits do
      found := found.insert name ((found.getD name #[]).push thm)
  return found.map fun _ ts => ts.qsort (fun a b => Name.lt a.decl b.decl)

/-- Discover all user theorems in `env` whose statement mentions `target`. -/
def discoverTheoremsFor (target : Name) (rootFilter? : Option Name := none) :
    MetaM (Array DiscoveredTheorem) := do
  let index ← discoverTheoremIndex #[target] (rootFilter?.orElse fun _ => some target.getRoot)
  return index.getD target #[]

/-! ## 3. Alpha-Normalized `Expr` Fingerprinting & Copy-Twin / Shadow Detector -/

structure ShadowCopyReport where
  shadowDef : Name
  exactAlphaTwin : Bool
  /-- Only the local comparison measures pairwise similarity. -/
  similarityPct : Option Nat
  auditHints : Array AuditTwinHint := #[]
  audit : AuditEvidence := {}
  auditNotes : Array String := #[]
  sharedSignatureConstants : Array Name
  allTheorems : Array Name
  exclusiveTheorems : Array DiscoveredTheorem
  deriving Repr, Inhabited, ToJson

/-- Unfold auxiliary `.match_` definitions one layer so pattern-matching twins
in distinct namespaces normalize to the same underlying `casesOn` skeleton. -/
private partial def unfoldAuxMatchers (env : Environment) (e : Expr) (fuel : Nat := 3) : Expr :=
  match fuel with
  | 0 => e
  | fuel' + 1 =>
    let e' := e.replace fun sub =>
      let fn := sub.getAppFn
      match fn with
      | .const nm lvls =>
        if hasSubstr nm.toString ".match_" then
          match env.find? nm with
          | some (.defnInfo d) =>
            if d.levelParams.length == lvls.length then
              some (mkAppN (d.value.instantiateLevelParams d.levelParams lvls) sub.getAppArgs)
            else none
          | _ => none
        else none
      | _ => none
    if e' == e then e else unfoldAuxMatchers env e' fuel'

/-- Alpha-normalized de Bruijn hash of `e`, invariant under binder renaming,
metadata spans, universe level names, self-recursive name, and module-local
`.match_` wrapper names. -/
partial def alphaNormalizedHash (selfName : Name) (e : Expr) : UInt64 :=
  match e with
  | .mdata _ inner => alphaNormalizedHash selfName inner
  | .bvar idx => mixHash 101 idx.toUInt64
  | .fvar f => mixHash 103 f.name.hash
  | .mvar m => mixHash 107 m.name.hash
  | .sort _ => 109
  | .const nm _ =>
    if nm == selfName then 113
    else mixHash 127 nm.hash
  | .app f a =>
    mixHash 131 (mixHash (alphaNormalizedHash selfName f) (alphaNormalizedHash selfName a))
  | .lam _ ty body _ =>
    mixHash 137 (mixHash (alphaNormalizedHash selfName ty) (alphaNormalizedHash selfName body))
  | .forallE _ ty body _ =>
    mixHash 139 (mixHash (alphaNormalizedHash selfName ty) (alphaNormalizedHash selfName body))
  | .letE _ ty val body _ =>
    mixHash 149 (mixHash (alphaNormalizedHash selfName ty)
      (mixHash (alphaNormalizedHash selfName val) (alphaNormalizedHash selfName body)))
  | .lit (.natVal n) => mixHash 151 (hash n)
  | .lit (.strVal s) => mixHash 157 (hash s)
  | .proj tyName idx s =>
    mixHash 163 (mixHash tyName.hash (mixHash idx.toUInt64 (alphaNormalizedHash selfName s)))

private def nodeTag (selfName : Name) (e : Expr) : UInt64 :=
  match e.consumeMData with
  | .bvar idx => mixHash 1 idx.toUInt64
  | .const nm _ =>
    if nm == selfName then 2
    else
      -- Group project-local helper calls by unqualified stem as well as full constant
      mixHash 3 nm.hash
  | .app .. => 4
  | .lam .. => 5
  | .forallE .. => 6
  | .letE .. => 7
  | .lit (.natVal n) => mixHash 8 (hash n)
  | .lit (.strVal s) => mixHash 9 (hash s)
  | .proj _ idx _ => mixHash 10 idx.toUInt64
  | _ => 11

/-- Collect structural depth-2 AST shingles + 1-hop domain callees for Jaccard
similarity between structural siblings (such as `V3Machine` vs `RawSbpfMachine`). -/
private partial def collectShingles (env : Environment) (selfName : Name)
    (e : Expr) (expandLocalHelpers : Nat := 1) : Array UInt64 := Id.run do
  let mut bag : Array UInt64 := #[]
  let mut stack : Array (UInt64 × Expr) := #[(0, e)]
  while !stack.isEmpty do
    let (parentTag, curRaw) := stack.back!
    stack := stack.pop
    let cur := curRaw.consumeMData
    let curTag := nodeTag selfName cur
    bag := bag.push (mixHash parentTag curTag)
    match cur with
    | .const nm _ =>
      if nm != selfName then
        bag := bag.push (mixHash 997 nm.hash)
        if expandLocalHelpers > 0 && nm.getRoot == selfName.getRoot && isUserDeclName nm then
          if let some (.defnInfo d) := env.find? nm then
            if d.value.approxDepth.toNat < 80 then
              for h in collectShingles env nm (unfoldAuxMatchers env d.value 2) (expandLocalHelpers - 1) do
                bag := bag.push h
    | .app f a =>
      stack := stack.push (curTag, f)
      stack := stack.push (curTag, a)
    | .lam _ ty body _ =>
      stack := stack.push (curTag, ty)
      stack := stack.push (curTag, body)
    | .forallE _ ty body _ =>
      stack := stack.push (curTag, ty)
      stack := stack.push (curTag, body)
    | .letE _ ty val body _ =>
      stack := stack.push (curTag, ty)
      stack := stack.push (curTag, val)
      stack := stack.push (curTag, body)
    | .proj _ _ s =>
      stack := stack.push (curTag, s)
    | _ => pure ()
  let sorted := bag.qsort (· < ·)
  let mut dedup : Array UInt64 := #[]
  for x in sorted do
    if dedup.isEmpty || dedup.back! != x then
      dedup := dedup.push x
  return dedup

/-- Jaccard similarity in `[0, 100]` over sorted deduplicated `UInt64` sets. -/
private def jaccardPct (a b : Array UInt64) : Nat := Id.run do
  if a.isEmpty && b.isEmpty then return 100
  let mut i := 0
  let mut j := 0
  let mut inter := 0
  while i < a.size && j < b.size do
    let va := a[i]!
    let vb := b[j]!
    if va == vb then
      inter := inter + 1
      i := i + 1
      j := j + 1
    else if va < vb then
      i := i + 1
    else
      j := j + 1
  let union := a.size + b.size - inter
  if union == 0 then return 0
  return (inter * 100) / union

private def countForallArity : Expr → Nat
  | .forallE _ _ b _ => 1 + countForallArity b
  | .mdata _ inner => countForallArity inner
  | _ => 0

private def resultHeadConst? (ty : Expr) : Option Name :=
  ty.getForallBody.consumeMData.getAppFn.constName?

/-- Discover exact alpha-normalized copy-twins and structural sibling definitions
`m'` in `env` along with theorems proved exclusively about `m'`. -/
def discoverShadowCopies (target : Name) (targetTheorems : Array DiscoveredTheorem)
    (rootFilter? : Option Name := none) (minSimilarityPct : Nat := 45) :
    MetaM (Array ShadowCopyReport) := do
  let env ← getEnv
  let .defnInfo targetInfo ← getConstInfo target
    | throwError "{target} is not a definition"
  let filter := rootFilter?.orElse fun _ =>
    let r := target.getRoot
    if r.isAnonymous then none else some r
  let normTarget := unfoldAuxMatchers env targetInfo.value
  let targetHash := alphaNormalizedHash target normTarget
  let targetShingles := collectShingles env target normTarget 1
  let targetTypeConsts := targetInfo.type.getUsedConstants
  let targetArity := countForallArity targetInfo.type
  let targetResHead := resultHeadConst? targetInfo.type
  let targetThmSet : Array Name := targetTheorems.map (·.decl)
  -- Ignore `@[csimp]` fast-runner twins directly equated to `target` (those ARE `target` at runtime!)
  let csimpEquivPeers : Array Name := Id.run do
    let mut peers : Array Name := #[]
    for t in targetTheorems do
      if t.isCsimpEquiv then
        if let some (.thmInfo ti) := env.find? t.decl then
          for c in ti.type.getUsedConstants do
            if c != target then peers := peers.push c
    return peers

  let allConsts := foldEnvConstants env filter
  let mut reports : Array ShadowCopyReport := #[]
  for (candName, ci) in allConsts do
    if candName == target || csimpEquivPeers.contains candName then continue
    if let .defnInfo candInfo := ci then
      if candInfo.type.getForallBody.isProp || candInfo.type.isProp then continue
      let candArity := countForallArity candInfo.type
      if candArity == 0 && targetArity > 0 then continue
      let normCand := unfoldAuxMatchers env candInfo.value
      let candHash := alphaNormalizedHash candName normCand
      let exactTwin := candHash == targetHash
      let sharedSig := candInfo.type.getUsedConstants.filter (fun c =>
        targetTypeConsts.contains c && c != ``Nat && c != ``Bool)
      let sameResHead := resultHeadConst? candInfo.type == targetResHead
      -- Non-exact structural siblings must share a domain type constant or match both arity and result head.
      if !exactTwin && sharedSig.isEmpty && !(candArity == targetArity && sameResHead) then
        continue
      let candShingles := collectShingles env candName normCand 1
      let simPct := if exactTwin then 100 else jaccardPct targetShingles candShingles
      if exactTwin || simPct ≥ minSimilarityPct then
        let candThms ← discoverTheoremsFor candName filter
        let semanticCandThms := candThms.filter (!·.isCsimpEquiv)
        let exclusive := semanticCandThms.filter (fun t => !targetThmSet.contains t.decl)
        if exactTwin || !exclusive.isEmpty then
          reports := reports.push {
            shadowDef := candName
            exactAlphaTwin := exactTwin
            similarityPct := some simPct
            sharedSignatureConstants := sharedSig
            allTheorems := candThms.map (·.decl)
            exclusiveTheorems := exclusive
          }
  return reports.qsort fun a b =>
    if a.similarityPct != b.similarityPct then a.similarityPct.getD 0 > b.similarityPct.getD 0
    else a.shadowDef.toString < b.shadowDef.toString

/-! ## 4. End-to-End 5-Reason Discrepancy Classification Summary -/

/-- Observed Diffo outcome for one discrepancy class to be classified against `.olean` theorems. -/
structure DiscrepancyInput where
  testedDef : Name
  cell : String := "accepted_covered"
  qRow : String := "holds"
  /-- `"type"` or `"precondition"` when the Lean model rejected an accepted original input. -/
  leanRejectionKind? : Option String := none
  /-- Optional override when concrete evaluation showed `T`'s preconditions failed on `m x`
  (for example `verifyProgram bytes = .ok ()` failing when `verifyProgram` returned `.error _`). -/
  preconditionsHoldOnModel? : Option Bool := none
  /-- Optional override when concrete evaluation showed a shadow copy's theorem broke on `m x`. -/
  shadowClaimBrokenOnModel : Bool := false
  deriving Repr

structure AutoClassification where
  testedDef : Name
  reason : Metatheory.Reason
  refinedReason : Metatheory.RefinedReason
  explanation : String
  directSemanticTheorems : Array DiscoveredTheorem
  csimpAliasTheorems : Array DiscoveredTheorem
  shadowCopies : Array ShadowCopyReport
  audit : AuditEvidence := {}
  auditNotes : Array String := #[]
  deriving Repr, ToJson

/-- Summarize observed evidence. Unlike `decideReason_sound`, this diagnostic
depends on the supplied observation and the scope of theorem discovery. -/
private def summarize (inp : DiscrepancyInput) (allThms : Array DiscoveredTheorem)
    (shadows : Array ShadowCopyReport) (audit : AuditEvidence := {}) : AutoClassification :=
  let semanticThms := allThms.filter (!·.isCsimpEquiv)
  let csimpThms := allThms.filter (·.isCsimpEquiv)
  let (refined, explanation) : Metatheory.RefinedReason × String :=
    if inp.qRow == "fails" then
      (.falseOfOriginal, "The original output failed the attached conclusion check.")
    else if inp.shadowClaimBrokenOnModel then
      (.otherCopy, s!"The tested output of `{inp.testedDef}` broke a claim proved about another definition.")
    else if semanticThms.isEmpty then
      (.noTheorem, s!"No direct semantic theorem for `{inp.testedDef}` in the supplied scope.")
    else if inp.leanRejectionKind? == some "type" && inp.cell == "accepted_excluded" then
      (.unrepresentedInput, s!"The model cannot represent this accepted input to `{inp.testedDef}`.")
    else if inp.cell == "accepted_excluded" || inp.qRow == "excluded" ||
            inp.preconditionsHoldOnModel? == some false then
      (.leavesOut, "The preconditions exclude this represented input.")
    else
      (.tooWeak, s!"The supplied checks for `{inp.testedDef}` did not distinguish the outputs.")
  { testedDef := inp.testedDef
    reason := refined.toReason
    refinedReason := refined
    explanation
    directSemanticTheorems := semanticThms
    csimpAliasTheorems := csimpThms
    shadowCopies := shadows
    audit
    auditNotes := audit.notes }

/-- Pure report path. Reuse the same imported hints and theorem index for
a whole campaign, including definitions from other Lean toolchains.
Only statement occurrences establish theorem ownership. -/
def classifyWithAudit (inp : DiscrepancyInput) (hints : LeanAuditHints)
    (index : TheoremIndex) : AutoClassification :=
  let direct := index.getD inp.testedDef #[]
  let names := direct.map (·.decl)
  let shadows := (hints.peers inp.testedDef).map fun (peer, groups) =>
    let thms := index.getD peer #[]
    let all := thms.map (·.decl)
    let audit := hints.evidenceFor peer all
    { shadowDef := peer
      exactAlphaTwin := false
      similarityPct := none
      sharedSignatureConstants := #[]
      allTheorems := all
      exclusiveTheorems := thms.filter (fun t => !t.isCsimpEquiv && !names.contains t.decl)
      auditHints := groups
      audit
      auditNotes := audit.notes : ShadowCopyReport }
  summarize inp direct shadows (hints.evidenceFor inp.testedDef names)

/-- With an audit, skip fingerprint discovery and index the requested theorem
statements in a single environment pass. For an existing index use
`classifyWithAudit` directly. -/
def classifyInEnvironment (inp : DiscrepancyInput) (rootFilter? : Option Name := none)
    (audit? : Option LeanAuditHints := none) : MetaM AutoClassification := do
  if let some hints := audit? then
    let names := #[inp.testedDef] ++ (hints.peers inp.testedDef).map Prod.fst
    let scope := rootFilter?.orElse fun _ => some inp.testedDef.getRoot
    let index ← discoverTheoremIndex names scope
    return classifyWithAudit inp hints index
  let direct ← discoverTheoremsFor inp.testedDef rootFilter?
  let shadows ← discoverShadowCopies inp.testedDef direct rootFilter?
  return summarize inp direct shadows

/-- `#diffo_autoclassify myDef using "report.json"` uses imported twin
candidates. Omit the file for local fingerprint discovery. -/
syntax "#diffo_autoclassify " ident (" using " str)? : command

elab_rules : command
  | `(#diffo_autoclassify $target:ident $[using $file:str]?) => do
    let targetName ← resolveGlobalConstNoOverload target
    let audit? ← file.mapM fun path => do
      let text ← IO.FS.readFile path.getString
      IO.ofExcept (Json.parse text >>= importLeanAuditTwinsJson)
    liftTermElabM do
      let report ← classifyInEnvironment { testedDef := targetName } (audit? := audit?)
      logInfo (toJson report).pretty

end Diffo.AutoClassify
