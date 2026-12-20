/-
Native Lean 4 single-site semantic mutant synthesizer (`Diffo.MutateGen`):

1. `diffo_synthesize_mutants stem for targetDef [unfolding [h₁, ...]] [limit N]`
   walks `targetDef`'s elaborated `Expr` (optionally inlining non-recursive
   project helpers), generates kernel-checked and compiler-verified single-site
   mutations across `&&`, `||`, `!`, `==`/`!=`, `<`/`≤` boundary flips, `+`/`-`
   off-by-one/drop/swap, and `if` branch swaps, and compiles an in-binary
   dispatch table driven by `DIFFO_MUTANT_ID=k` (zero-rebuild `< 50 ms` mutant
   qualification) alongside a `plantedDispatchJson` manifest generator.

2. `emitSourcePlantedMutantsJson` scans `.lean` executable definitions to emit
   unique-context `{"file", "find", "replace"}` `planted-errors.json` manifests
   directly consumable by `diffo check-adapter` Check 4 without hardcoded
   target-specific mutation tables.
-/
import Lean

namespace Diffo.MutateGen

open Lean Meta Elab Command

/-! ## Helpers for `DIFFO_MUTANT_ID` runtime lookup -/

/-- Read `DIFFO_MUTANT_ID` from the process environment (`none` when unset or `0`). -/
def activeMutantIdFromEnv : IO (Option Nat) := do
  match ← IO.getEnv "DIFFO_MUTANT_ID" with
  | none => return none
  | some raw =>
    let trimmed := String.ofList (raw.toList.filter (fun c => c != ' ' && c != '\n' && c != '\r'))
    match trimmed.toNat? with
    | some 0 | none => return none
    | some k => return some k

/-- Format a zero-rebuild `planted-errors.json` manifest for `names` (`1`-indexed
`mutant_id`s), consumable by `diffo check-adapter` Check 4. -/
def mkDispatchPlantedJson (names : Array String) (reqNum : Nat := 95) (reqDen : Nat := 100) :
    Json :=
  let reqJson : Json :=
    if reqNum == 95 && reqDen == 100 then Json.num ⟨95, 2⟩
    else Json.num (JsonNumber.fromFloat? (reqNum.toFloat / reqDen.toFloat) |>.elim (fun _ => ⟨95, 2⟩) id)
  let errs : Array Json := names.mapIdx fun idx label =>
    Json.mkObj [
      ("name", .str label),
      ("mutant_id", .num ⟨Int.ofNat (idx + 1), 0⟩)
    ]
  Json.mkObj [
    ("required", reqJson),
    ("errors", .arr errs)
  ]

/-! ## `Expr`-level single-site semantic mutation engine -/

structure MutantCandidate where
  label : String
  expr : Expr

private def renderShort (e : Expr) : MetaM String := do
  let s := (← ppExpr e).pretty
  let flat := String.intercalate " " ((s.splitOn "\n").map fun l =>
    String.ofList (l.toList.dropWhile (· == ' ')))
  let cs := flat.toList
  if cs.length ≤ 48 then return flat
  else return String.ofList (cs.take 45) ++ "..."

/-- Inline non-recursive helper definitions so single-site mutations inside small
helper predicates/steps can be synthesized directly into one entry-point table. -/
partial def inlineHelpers (helpers : Array Name) (e : Expr) (fuel : Nat := 4) : MetaM Expr := do
  match fuel with
  | 0 => return e
  | fuel' + 1 =>
    let env ← getEnv
    let step (sub : Expr) : Option Expr :=
      match sub with
      | .const nm lvls =>
        if helpers.contains nm then
          match env.find? nm with
          | some (.defnInfo info) =>
            if !info.value.getUsedConstants.contains nm &&
               info.levelParams.length == lvls.length then
              some (info.value.instantiateLevelParams info.levelParams lvls)
            else none
          | _ => none
        else none
      | _ => none
    let e' := e.replace step
    if e' == e then return e else inlineHelpers helpers e' fuel'

/-- Try flipping `<` ↔ `≤` on a proposition `p`, returning `(tag, p', decInst')`. -/
private def flipOrderProp? (p : Expr) : MetaM (Option (String × Expr × Expr)) :=
  withNewMCtxDepth do
    let fn := p.getAppFn
    let args := p.getAppArgs
    if fn.isConstOf ``LT.lt && args.size == 4 then
      let a := args[2]!
      let b := args[3]!
      try
        let pLe ← mkAppM ``LE.le #[a, b]
        let pLe ← instantiateMVars pLe
        if pLe.hasMVar then return none
        let some dec ← synthInstance? (mkApp (mkConst ``Decidable) pLe) | return none
        let dec ← instantiateMVars dec
        if dec.hasMVar then return none
        return some ("lt-to-le", pLe, dec)
      catch _ => return none
    else if fn.isConstOf ``LE.le && args.size == 4 then
      let a := args[2]!
      let b := args[3]!
      try
        let pLt ← mkAppM ``LT.lt #[a, b]
        let pLt ← instantiateMVars pLt
        if pLt.hasMVar then return none
        let some dec ← synthInstance? (mkApp (mkConst ``Decidable) pLt) | return none
        let dec ← instantiateMVars dec
        if dec.hasMVar then return none
        return some ("le-to-lt", pLt, dec)
      catch _ => return none
    else
      return none

/-- Single-site local rewrites applicable directly at `e` in the current `LocalContext`. -/
private def localSiteRewrites (e : Expr) : MetaM (Array (String × Expr)) := do
  let mut out : Array (String × Expr) := #[]
  let fn := e.getAppFn
  let args := e.getAppArgs
  -- 1. `&&` (`Bool.and a b`)
  if (fn.isConstOf ``Bool.and || fn.isConstOf ``and) && args.size == 2 then
    let a := args[0]!
    let b := args[1]!
    let snippet ← renderShort e
    out := out.push (s!"and-drop-left ({snippet})", b)
    out := out.push (s!"and-drop-right ({snippet})", a)
  -- 2. `||` (`Bool.or a b`)
  else if (fn.isConstOf ``Bool.or || fn.isConstOf ``or) && args.size == 2 then
    let a := args[0]!
    let b := args[1]!
    let snippet ← renderShort e
    out := out.push (s!"or-drop-left ({snippet})", b)
    out := out.push (s!"or-drop-right ({snippet})", a)
  -- 3. `!` (`Bool.not a`)
  else if (fn.isConstOf ``Bool.not || fn.isConstOf ``not) && args.size == 1 then
    let a := args[0]!
    let snippet ← renderShort e
    out := out.push (s!"not-drop ({snippet})", a)
  -- 4. `==` / `!=` (`BEq.beq` / `bne`)
  else if fn.isConstOf ``BEq.beq && args.size == 4 then
    let snippet ← renderShort e
    out := out.push (s!"eq-to-neq ({snippet})", mkApp (mkConst ``Bool.not) e)
  else if fn.isConstOf ``bne && args.size == 4 then
    let snippet ← renderShort e
    out := out.push (s!"neq-to-eq ({snippet})", mkApp (mkConst ``Bool.not) e)
  -- 5. `decide (a < b)` / `decide (a ≤ b)`
  else if fn.isConstOf ``Decidable.decide && args.size == 2 then
    let p := args[0]!
    let snippet ← renderShort e
    out := out.push (s!"decide-negate ({snippet})", mkApp (mkConst ``Bool.not) e)
    if let some (tag, p', dec') ← flipOrderProp? p then
      out := out.push (s!"{tag} ({snippet})", mkApp2 (mkConst ``Decidable.decide) p' dec')
  -- 6. `if c then thn else els` (`ite α c dec thn els`)
  else if fn.isConstOf ``ite && args.size == 5 then
    let ty := args[0]!
    let c := args[1]!
    let dec := args[2]!
    let thn := args[3]!
    let els := args[4]!
    let cSnippet ← renderShort c
    if thn != els then
      out := out.push (s!"ite-branch-swap (if {cSnippet})", mkApp5 fn ty c dec els thn)
    if let some (tag, c', dec') ← flipOrderProp? c then
      out := out.push (s!"{tag} (if {cSnippet})", mkApp5 fn ty c' dec' thn els)
  -- 7. Homogeneous `+` (`HAdd.hAdd α α α inst a b`)
  else if fn.isConstOf ``HAdd.hAdd && args.size == 6 then
    let ty := args[0]!
    let a := args[4]!
    let b := args[5]!
    if (← withReducible (isDefEq ty args[1]!)) && (← withReducible (isDefEq ty args[2]!)) then
      let snippet ← renderShort e
      out := out.push (s!"add-drop-rhs ({snippet})", a)
      let subCand? ← withNewMCtxDepth do
        try
          let sub ← instantiateMVars (← mkAppM ``HSub.hSub #[a, b])
          if !sub.hasMVar && (← withReducible (isDefEq (← inferType sub) ty)) then
            return some (s!"add-to-sub ({snippet})", sub)
          else return none
        catch _ => return none
      if let some p := subCand? then out := out.push p
      let offCand? ← withNewMCtxDepth do
        try
          let one ← mkNumeral ty 1
          let plusOne ← instantiateMVars (← mkAppM ``HAdd.hAdd #[e, one])
          if !plusOne.hasMVar && (← withReducible (isDefEq (← inferType plusOne) ty)) then
            return some (s!"add-off-by-one ({snippet})", plusOne)
          else return none
        catch _ => return none
      if let some p := offCand? then out := out.push p
  -- 8. Homogeneous `-` (`HSub.hSub α α α inst a b`)
  else if fn.isConstOf ``HSub.hSub && args.size == 6 then
    let ty := args[0]!
    let a := args[4]!
    let b := args[5]!
    if (← withReducible (isDefEq ty args[1]!)) && (← withReducible (isDefEq ty args[2]!)) then
      let snippet ← renderShort e
      out := out.push (s!"sub-drop-rhs ({snippet})", a)
      let addCand? ← withNewMCtxDepth do
        try
          let add ← instantiateMVars (← mkAppM ``HAdd.hAdd #[a, b])
          if !add.hasMVar && (← withReducible (isDefEq (← inferType add) ty)) then
            return some (s!"sub-to-add ({snippet})", add)
          else return none
        catch _ => return none
      if let some p := addCand? then out := out.push p
  return out

/-- Decide whether `e` is an executable data expression worth traversing
(skipping proofs, propositions, and universe/type expressions). -/
private def isExecutableDataExpr (e : Expr) : MetaM Bool := do
  if e.isSort || e.isType0 then return false
  try
    let ty ← inferType e
    if ← isProp ty then return false
    if ← isProp e then return false
    if ty.isSort then return false
    return true
  catch _ =>
    return false

/-- Recursively traverse executable data subexpressions of `e`, returning
single-site mutated copies `(label, e')`. -/
partial def collectMutatedExprs (e : Expr) (maxSites : Nat) :
    MetaM (Array (String × Expr)) := do
  if maxSites == 0 then return #[]
  unless ← isExecutableDataExpr e do return #[]
  let mut results ← localSiteRewrites e
  if results.size ≥ maxSites then
    return results.extract 0 maxSites
  match e with
  | .lam binderName binderType body binderInfo =>
    let child ← withLocalDecl binderName binderInfo binderType fun fvar => do
      let instBody := body.instantiate1 fvar
      let sub ← collectMutatedExprs instBody (maxSites - results.size)
      sub.mapM fun (lbl, b') => do
        return (lbl, ← mkLambdaFVars #[fvar] b')
    results := results ++ child
  | .letE declName ty val body nonDep =>
    let valMut ← collectMutatedExprs val (maxSites - results.size)
    for (lbl, v') in valMut do
      if results.size < maxSites then
        results := results.push (lbl, .letE declName ty v' body nonDep)
    if results.size < maxSites then
      let bodyMut ← withLetDecl declName ty val fun fvar => do
        let instBody := body.instantiate1 fvar
        let sub ← collectMutatedExprs instBody (maxSites - results.size)
        sub.mapM fun (lbl, b') => do
          return (lbl, ← mkLetFVars #[fvar] b')
      results := results ++ bodyMut
  | .mdata md inner =>
    let sub ← collectMutatedExprs inner (maxSites - results.size)
    for (lbl, inner') in sub do
      results := results.push (lbl, .mdata md inner')
  | .proj typeName idx structExpr =>
    let sub ← collectMutatedExprs structExpr (maxSites - results.size)
    for (lbl, s') in sub do
      results := results.push (lbl, .proj typeName idx s')
  | .app .. =>
    let fn := e.getAppFn
    let args := e.getAppArgs
    -- Special handling for `ite α c dec thn els`: mutate boolean guard terms `b = true` in `c`,
    -- then traverse executable branches `thn` and `els`.
    if fn.isConstOf ``ite && args.size == 5 then
      let ty := args[0]!
      let c := args[1]!
      let thn := args[3]!
      let els := args[4]!
      if let some (eqTy, lhs, rhs) := c.eq? then
        if eqTy.isConstOf ``Bool && results.size < maxSites then
          let condMuts ← collectMutatedExprs lhs (maxSites - results.size)
          for (lbl, lhs') in condMuts do
            if results.size < maxSites then
              let rebuilt? ← withNewMCtxDepth do
                try
                  let c' ← mkEq lhs' rhs
                  let some dec' ← synthInstance? (mkApp (mkConst ``Decidable) c') | return none
                  let dec' ← instantiateMVars dec'
                  if dec'.hasMVar then return none
                  return some (mkApp5 fn ty c' dec' thn els)
                catch _ => return none
              if let some e' := rebuilt? then
                results := results.push (lbl, e')
      for branchIdx in [3, 4] do
        if results.size < maxSites then
          let sub ← collectMutatedExprs args[branchIdx]! (maxSites - results.size)
          for (lbl, b') in sub do
            let args' := args.set! branchIdx b'
            results := results.push (lbl, mkAppN fn args')
    else
      -- Inspect parameter binder info so we never mutate implicit type or typeclass arguments.
      let info? ← try some <$> getFunInfoNArgs fn args.size catch _ => pure none
      for i in [0:args.size] do
        if results.size < maxSites then
          let explicit : Bool := match info? with
            | some info =>
              if h : i < info.paramInfo.size then
                decide (info.paramInfo[i].binderInfo == .default) && !info.paramInfo[i].isProp
              else true
            | none => true
          if explicit then
            let sub ← collectMutatedExprs args[i]! (maxSites - results.size)
            for (lbl, a') in sub do
              if results.size < maxSites then
                results := results.push (lbl, mkAppN fn (args.set! i a'))
  | _ => pure ()
  return if results.size > maxSites then results.extract 0 maxSites else results

/-- Attempt to type-check and compile a candidate mutated definition `declName : expectedType := body`.
Rolls back the environment cleanly if type-checking or code generation rejects the candidate. -/
private def tryCompileMutant (declName : Name) (levels : List Name)
    (expectedType body : Expr) : MetaM Bool := do
  let before ← getEnv
  let ok ← try
    Meta.check body
    let inferred ← inferType body
    unless ← isDefEq inferred expectedType do
      return false
    let hints := ReducibilityHints.regular (getMaxHeight before body + 1)
    let decl : Declaration := .defnDecl {
      name := declName
      levelParams := levels
      type := expectedType
      value := body
      hints := hints
      safety := .safe
    }
    addDecl decl
    compileDecl decl
    pure true
  catch ex =>
    if ex.isRuntime then throw ex
    setEnv before
    pure false
  unless ok do setEnv before
  return ok

private def mkArrayExpr (elemType : Expr) (elems : Array Expr) : MetaM Expr := do
  let nilList ← mkAppOptM ``List.nil #[some elemType]
  let listExpr ← elems.foldrM (init := nilList) fun item acc =>
    mkAppOptM ``List.cons #[some elemType, some item, some acc]
  mkAppOptM ``List.toArray #[some elemType, some listExpr]

/-- Runtime selector helper emitted declarations delegate to. -/
def selectMutant {α : Type u} (fallback : α) (table : Array α) (mutantId? : Option Nat) : α :=
  match mutantId? with
  | none | some 0 => fallback
  | some (k + 1) => if h : k < table.size then table[k] else fallback

/-- Synthesize verified executable mutants of `targetName` into namespace `base`:
- `<base>.names : Array String`
- `<base>.mutants : Array <TargetType>`
- `<base>.count : Nat`
- `<base>.dispatch : Option Nat → <TargetType>`
- `<base>.plantedJson : Json`
Returns the list of compiled mutant names. -/
def synthesizeMutantBundle (base : Name) (targetName : Name)
    (helpers : Array Name := #[]) (maxMutants : Nat := 32) : MetaM (Array String) := do
  let .defnInfo info ← getConstInfo targetName
    | throwError "{targetName} is not an executable definition"
  unless info.levelParams.isEmpty do
    throwError "{targetName} has universe parameters; instantiate a monomorphic wrapper first"
  let rootBody ← inlineHelpers helpers info.value
  let rawCandidates ← collectMutatedExprs rootBody (maxMutants * 3)
  let mut seen : Array Expr := #[info.value, rootBody]
  let mut acceptedNames : Array String := #[]
  let mut acceptedConsts : Array Expr := #[]
  for (lbl, cand) in rawCandidates do
    if acceptedNames.size ≥ maxMutants then break
    if seen.any (· == cand) then continue
    seen := seen.push cand
    let idx := acceptedNames.size + 1
    let mutDeclName := base ++ Name.mkSimple s!"mutant_{idx}"
    if ← tryCompileMutant mutDeclName [] info.type cand then
      acceptedNames := acceptedNames.push s!"{targetName}#{idx}: {lbl}"
      acceptedConsts := acceptedConsts.push (mkConst mutDeclName)
  -- Emit `<base>.names : Array String`
  let strType := mkConst ``String
  let namesExpr ← mkArrayExpr strType (acceptedNames.map mkStrLit)
  let arrStrType ← inferType namesExpr
  addAndCompile (.defnDecl {
    name := base ++ `names
    levelParams := []
    type := arrStrType
    value := namesExpr
    hints := .abbrev
    safety := .safe
  })
  -- Emit `<base>.mutants : Array info.type`
  let mutantsExpr ← mkArrayExpr info.type acceptedConsts
  let arrMutType ← inferType mutantsExpr
  addAndCompile (.defnDecl {
    name := base ++ `mutants
    levelParams := []
    type := arrMutType
    value := mutantsExpr
    hints := .regular (getMaxHeight (← getEnv) mutantsExpr + 1)
    safety := .safe
  })
  -- Emit `<base>.count : Nat`
  let countVal := mkNatLit acceptedNames.size
  addAndCompile (.defnDecl {
    name := base ++ `count
    levelParams := []
    type := mkConst ``Nat
    value := countVal
    hints := .abbrev
    safety := .safe
  })
  -- Emit `<base>.dispatch : Option Nat → info.type`
  let optNatType ← mkAppM ``Option #[mkConst ``Nat]
  let dispatchVal ← withLocalDeclD `mutantId optNatType fun mId => do
    let call ← mkAppM ``selectMutant #[mkConst targetName, mkConst (base ++ `mutants), mId]
    mkLambdaFVars #[mId] call
  let dispatchType ← inferType dispatchVal
  addAndCompile (.defnDecl {
    name := base ++ `dispatch
    levelParams := []
    type := dispatchType
    value := dispatchVal
    hints := .regular (getMaxHeight (← getEnv) dispatchVal + 1)
    safety := .safe
  })
  -- Emit `<base>.plantedJson : Json`
  let plantedVal ← mkAppM ``mkDispatchPlantedJson
    #[mkConst (base ++ `names), mkNatLit 95, mkNatLit 100]
  addAndCompile (.defnDecl {
    name := base ++ `plantedJson
    levelParams := []
    type := mkConst ``Json
    value := plantedVal
    hints := .regular (getMaxHeight (← getEnv) plantedVal + 1)
    safety := .safe
  })
  return acceptedNames

/-- Synthesize a single-binary multi-mutant bundle `<stem>` for `<target>`:
`diffo_synthesize_mutants myMutants for myFn`
or with inlined helpers and cap:
`diffo_synthesize_mutants myMutants for myFn unfolding [h1, h2] limit 24` -/
syntax "diffo_synthesize_mutants " ident " for " ident
  (" unfolding " "[" ident,* "]")? (" limit " num)? : command

elab_rules : command
  | `(diffo_synthesize_mutants $stem:ident for $target:ident $[unfolding [$[$hs:ident],*]]? $[limit $lim:num]?) => do
    let targetName ← resolveGlobalConstNoOverload target
    let helperIds : Array Ident := hs.getD #[]
    let mut helperNames : Array Name := #[]
    for h in helperIds do
      helperNames := helperNames.push (← resolveGlobalConstNoOverload h)
    let cap := lim.map (·.getNat) |>.getD 32
    let base := (← getCurrNamespace) ++ stem.getId
    liftTermElabM do
      withOptions (fun opts =>
          Compiler.compiler.postponeCompile.set (Elab.async.set opts false) false) do
        let _ ← synthesizeMutantBundle base targetName helperNames cap

/-- Inspect and print the JSON `planted-errors.json` manifest of synthesized
semantic mutants for `<target>` without leaving declarations in the public API. -/
elab "#diffo_emit_mutants " target:ident : command => do
  let targetName ← resolveGlobalConstNoOverload target
  liftTermElabM do
    let before ← getEnv
    let scratch := `_diffo_emit_scratch ++ targetName
    let names ← withOptions (fun opts =>
        Compiler.compiler.postponeCompile.set (Elab.async.set opts false) false) do
      synthesizeMutantBundle scratch targetName #[] 32
    setEnv before
    logInfo (mkDispatchPlantedJson names).pretty

/-! ## Source-level `planted-errors.json` generator (`{"file", "find", "replace"}`) -/

structure SourceRewriteEntry where
  name : String
  file : String
  find : String
  replace : String
  deriving Repr, BEq

instance : ToJson SourceRewriteEntry where
  toJson e := Json.mkObj [
    ("name", .str e.name),
    ("file", .str e.file),
    ("find", .str e.find),
    ("replace", .str e.replace)
  ]

/-- True iff `needle` occurs at least once in `haystack` and has no second
(even overlapping) occurrence, matching `diffo-core`'s `planted_outcome` rule. -/
def occursUnique (haystack needle : String) : Bool :=
  if needle.isEmpty then false
  else
    let parts := haystack.splitOn needle
    parts.length == 2

private def sourceOperatorSwaps : List (String × String × String) := [
  ("==", "!=", "flip == to !="),
  ("!=", "==", "flip != to =="),
  ("&&", "||", "flip && to ||"),
  ("||", "&&", "flip || to &&"),
  (" ≤ ", " < ", "boundary flip ≤ to <"),
  (" <= ", " < ", "boundary flip <= to <"),
  (" < ", " ≤ ", "boundary flip < to ≤"),
  (" ≥ ", " > ", "boundary flip ≥ to >"),
  (" >= ", " > ", "boundary flip >= to >"),
  (" > ", " ≥ ", "boundary flip > to ≥"),
  (" + 1", " + 2", "off-by-one + 1 to + 2"),
  (" - 1", " - 0", "off-by-one - 1 to - 0")
]

private def isSkippableSourceLine (trimmed : String) : Bool :=
  trimmed.isEmpty
  || trimmed.startsWith "--"
  || trimmed.startsWith "/-"
  || trimmed.startsWith "-/"
  || trimmed.startsWith "import "
  || trimmed.startsWith "theorem "
  || trimmed.startsWith "private theorem "
  || trimmed.startsWith "lemma "
  || trimmed.startsWith "#eval"
  || trimmed.startsWith "#guard"
  || trimmed.startsWith "#check"

/-- Scan a Lean module's source text and synthesize unique-line single-site
operator rewrites suitable for `planted-errors.json`. -/
def synthesizeSourceRewrites (relFile : String) (source : String) (maxMutants : Nat := 32) :
    Array SourceRewriteEntry := Id.run do
  let lines := source.splitOn "\n"
  let mut inBlockComment := false
  let mut inProofBlock := false
  let mut out : Array SourceRewriteEntry := #[]
  for idx in [0:lines.length] do
    if out.size ≥ maxMutants then break
    let line := lines[idx]!
    let trimmed := String.ofList (line.toList.dropWhile (· == ' '))
    if trimmed.startsWith "/-" && !(trimmed.splitOn "-/").tail!.isEmpty == false then
      if (trimmed.splitOn "-/").length < 2 then
        inBlockComment := true
        continue
    if inBlockComment then
      if (trimmed.splitOn "-/").length ≥ 2 then
        inBlockComment := false
      continue
    if trimmed.startsWith "theorem " || trimmed.startsWith "private theorem " ||
       trimmed.startsWith "lemma " then
      inProofBlock := true
      continue
    if inProofBlock then
      if trimmed.startsWith "def " || trimmed.startsWith "private def " ||
         trimmed.startsWith "partial def " || trimmed.startsWith "abbrev " ||
         trimmed.startsWith "structure " || trimmed.startsWith "inductive " ||
         trimmed.startsWith "end " then
        inProofBlock := false
      else
        continue
    if isSkippableSourceLine trimmed then continue
    if !occursUnique source line then continue
    for (opFrom, opTo, desc) in sourceOperatorSwaps do
      if out.size ≥ maxMutants then break
      let pieces := line.splitOn opFrom
      if let head :: tailHead :: tailRest := pieces then
        let mutatedLine := head ++ opTo ++ String.intercalate opFrom (tailHead :: tailRest)
        if mutatedLine != line then
          out := out.push {
            name := s!"{relFile}:{idx + 1} {desc}"
            file := relFile
            find := line
            replace := mutatedLine
          }
  return out

/-- Build a `planted-errors.json` object from source files `(relPath, content)`. -/
def emitPlantedMutantsJson (files : List (String × String))
    (maxPerFile : Nat := 24) : Json :=
  let entries := files.foldl (init := #[]) fun acc (rel, src) =>
    acc ++ synthesizeSourceRewrites rel src maxPerFile
  Json.mkObj [
    ("required", .num ⟨95, 2⟩),
    ("errors", .arr (entries.map toJson))
  ]

end Diffo.MutateGen
