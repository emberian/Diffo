import Diffo.Relators

/-!
Tests for `Diffo.Relators` and the `RefinedReason` / `KripkeTraceSim` extensions
in `Metatheory`:
1. Compositional `ValRel` synthesis (PER `ByteCodec`, `Prod`, `Except`, `Option`,
   `List`, `Array`, `Subtype`, `ValRel.arr`, currying, pipelines).
2. Sharp separation of `RefinedReason.unrepresentedInput` vs. `RefinedReason.leavesOut`,
   monotonicity of `unrepresentedInput`, and automatic `LeftTotalValRel` projection.
3. Kripke world-indexed stateful trace transfer and contrapositive first-divergence
   localization to exact step index `k`, future world `w_k`, and `RefinedReason`.
-/

open Metatheory Diffo

namespace RelatorsTests

/-! ## 1. Leaf PER `ByteCodec` (`RawSlotBytes ↔ BoundedAcct`) & automatic synthesis -/

structure RawSlotBytes where
  bytes : ByteArray

/-- Decoded account with bounded balance (`UInt8`) and frozen flag. -/
structure BoundedAcct where
  balance : UInt8
  frozen : Bool
  deriving DecidableEq, Repr

/-- Partial Galois codec: valid accounts have header byte `1`, balance in byte 1,
frozen flag in byte 2 (`0` or `1`), and arbitrary trailing padding bytes (giving
a nontrivial PER where distinct byte arrays decode to the same `BoundedAcct`).
Any other header/length/flag byte is representation junk (`decode = none`). -/
def boundedDecode (bs : ByteArray) : Option BoundedAcct :=
  match bs.data.toList with
  | 1 :: bal :: 0 :: _ => some ⟨bal, false⟩
  | 1 :: bal :: 1 :: _ => some ⟨bal, true⟩
  | _ => none

def boundedEncode (a : BoundedAcct) : ByteArray :=
  ByteArray.mk #[1, a.balance, if a.frozen then 1 else 0]

def acctCodec : ByteCodec BoundedAcct where
  decode := boundedDecode
  encode := boundedEncode
  decode_encode a := by
    cases a with
    | mk bal frz =>
      cases frz <;> rfl

/-- Distinct byte slices with different trailing padding belong to the same PER class. -/
def acctBytesCanonical : ByteArray := ByteArray.mk #[1, 50, 0]
def acctBytesPadded : ByteArray := ByteArray.mk #[1, 50, 0, 99, 77]
def acctBytesMalformed : ByteArray := ByteArray.mk #[2, 50, 0] -- wrong version tag (junk!)
def acctBytesFrozen : ByteArray := ByteArray.mk #[1, 50, 1]

example : acctCodec.per.rel acctBytesCanonical acctBytesPadded :=
  ⟨⟨50, false⟩, rfl, rfl⟩

example : ¬ acctCodec.per.dom acctBytesMalformed := by
  intro hdom
  obtain ⟨a, ha⟩ := (acctCodec.dom_iff_some acctBytesMalformed).mp hdom
  have hnone : acctCodec.decode acctBytesMalformed = none := rfl
  cases hnone.symm.trans ha

/-- Single leaf `ValRel` declaration for `RawSlotBytes ↔ BoundedAcct`. -/
instance : ValRel RawSlotBytes BoundedAcct where
  rel raw acct := acctCodec.rel raw.bytes acct

/-- Typeclass synthesis automatically builds `ValRel` over multi-argument
products, containers, `Except`, `Option`, `List`, `Array`, and higher-order functions. -/
example : Correspondence (RawSlotBytes × Nat) (Except String RawSlotBytes)
    (BoundedAcct × Nat) (Except String BoundedAcct) :=
  correspondenceOf _ _ _ _

example : ValRel (Array (Option RawSlotBytes)) (Array (Option BoundedAcct)) :=
  inferInstance

example : ValRel (RawSlotBytes → Nat → Except String RawSlotBytes)
    (BoundedAcct → Nat → Except String BoundedAcct) :=
  inferInstance

/-- Concrete 2-argument debit handler on raw bytes vs. decoded accounts. -/
def debitRaw (raw : RawSlotBytes) (amt : Nat) : Except String RawSlotBytes :=
  match acctCodec.decode raw.bytes with
  | none => .error "invalid account bytes"
  | some a =>
    if a.frozen then .error "frozen"
    else if amt ≤ a.balance.toNat then
      .ok ⟨acctCodec.encode ⟨UInt8.ofNat (a.balance.toNat - amt), false⟩⟩
    else .error "insufficient"

def debitModel (a : BoundedAcct) (amt : Nat) : Except String BoundedAcct :=
  if a.frozen then .error "frozen"
  else if amt ≤ a.balance.toNat then
    .ok ⟨UInt8.ofNat (a.balance.toNat - amt), false⟩
  else .error "insufficient"

/-- Curried 2-argument preservation via `ValRel.arr`, transferred to the
synthesized uncurried `Correspondence` by `valRel_curry_correspondence`. -/
theorem debit_curried_preserves : ValRel.rel debitRaw debitModel := by
  intro raw a hraw amt amt' hamt
  subst hamt
  have hdec : acctCodec.decode raw.bytes = some a := hraw
  simp only [debitRaw, debitModel, hdec]
  by_cases hfrz : a.frozen = true
  · simp only [hfrz, ↓reduceIte]
    exact .error rfl
  · simp only [hfrz, Bool.false_eq_true, ↓reduceIte]
    by_cases hle : amt ≤ a.balance.toNat
    · simp only [hle, ↓reduceIte]
      exact .ok (acctCodec.rel_encode _)
    · simp only [hle, ↓reduceIte]
      exact .error rfl

theorem debit_uncurried_preserves :
    (correspondenceOf (RawSlotBytes × Nat) (Except String RawSlotBytes)
      (BoundedAcct × Nat) (Except String BoundedAcct)).Preserves
      (Function.uncurry debitRaw) (Function.uncurry debitModel) :=
  valRel_curry_correspondence.mp debit_curried_preserves

/-- Pipeline composition (`compose_correspondence`) + container functor lifting
(`except_bind_correspondence`, `array_map_correspondence`). -/
theorem debit_twice_preserves (amt₁ amt₂ : Nat) :
    (correspondenceOf RawSlotBytes (Except String RawSlotBytes)
      BoundedAcct (Except String BoundedAcct)).Preserves
      (fun r => (debitRaw r amt₁).bind (fun r' => debitRaw r' amt₂))
      (fun a => (debitModel a amt₁).bind (fun a' => debitModel a' amt₂)) := by
  have h1 : (correspondenceOf RawSlotBytes (Except String RawSlotBytes)
      BoundedAcct (Except String BoundedAcct)).Preserves
      (fun r => debitRaw r amt₁) (fun a => debitModel a amt₁) :=
    fun r a hr => debit_curried_preserves r a hr amt₁ amt₁ rfl
  have h2 : (correspondenceOf (Except String RawSlotBytes) (Except String RawSlotBytes)
      (Except String BoundedAcct) (Except String BoundedAcct)).Preserves
      (fun e => e.bind (fun r' => debitRaw r' amt₂))
      (fun e => e.bind (fun a' => debitModel a' amt₂)) :=
    except_bind_correspondence (fun r a hr => debit_curried_preserves r a hr amt₂ amt₂ rfl)
  exact valRel_compose_correspondence h1 h2

theorem debit_batch_array_preserves (amt : Nat) :
    ValRel.arr (Rel.array (ValRel.rel (X₀ := RawSlotBytes) (X := BoundedAcct)))
      (Rel.array (Rel.except Eq (ValRel.rel (X₀ := RawSlotBytes) (X := BoundedAcct))))
      (Array.map (fun r => debitRaw r amt))
      (Array.map (fun a => debitModel a amt)) :=
  array_map_correspondence (fun r a hr => debit_curried_preserves r a hr amt amt rfl)

/-! ## 2. Separating `RefinedReason.unrepresentedInput` from `RefinedReason.leavesOut` -/

/-- A model theorem covering only unfrozen accounts (`!a.frozen`). -/
def nonFrozenClaim : Claim (BoundedAcct × Nat) (Except String BoundedAcct) where
  pre p _ := p.1.frozen = false
  post p res :=
    if p.2 ≤ p.1.balance.toNat then
      res = .ok ⟨UInt8.ofNat (p.1.balance.toNat - p.2), false⟩
    else res = .error "insufficient"

private abbrev debitCorr :
    Correspondence (RawSlotBytes × Nat) (Except String RawSlotBytes)
      (BoundedAcct × Nat) (Except String BoundedAcct) :=
  correspondenceOf _ _ _ _

/-- Case A (representation junk, e.g. malformed raw bytes):
Coarse `Reason.leavesOut` fires vacuously, whereas `RefinedReason` classifies it
uniquely as `unrepresentedInput`, NOT `leavesOut`. -/
theorem malformed_is_unrepresentedInput :
    Reason.leavesOut.HoldsVia debitCorr [nonFrozenClaim]
      (Function.uncurry debitRaw) (Function.uncurry debitModel) (⟨acctBytesMalformed⟩, 10) ∧
    RefinedReason.unrepresentedInput.HoldsVia debitCorr [nonFrozenClaim]
      (Function.uncurry debitRaw) (Function.uncurry debitModel) (⟨acctBytesMalformed⟩, 10) ∧
    ¬ RefinedReason.leavesOut.HoldsVia debitCorr [nonFrozenClaim]
      (Function.uncurry debitRaw) (Function.uncurry debitModel) (⟨acctBytesMalformed⟩, 10) := by
  have hjunk : ¬ ∃ p : BoundedAcct × Nat, debitCorr.input (⟨acctBytesMalformed⟩, 10) p := by
    rintro ⟨⟨a, _⟩, ha, _⟩
    have hnone : acctCodec.decode acctBytesMalformed = none := rfl
    cases hnone.symm.trans ha
  have hu : RefinedReason.unrepresentedInput.HoldsVia debitCorr [nonFrozenClaim]
      (Function.uncurry debitRaw) (Function.uncurry debitModel) (⟨acctBytesMalformed⟩, 10) :=
    ⟨by simp, hjunk⟩
  refine ⟨leavesOut_via_iff_refined.mpr (Or.inl hu), hu, fun hl => ?_⟩
  have heq := unrepresentedInput_exclusive hu hl
  cases heq

/-- Multi-argument junk localization pinpoints argument 1 (`RawSlotBytes`), not argument 2 (`Nat`). -/
theorem malformed_pinpoints_first_arg :
    Rel.Junk (ValRel.rel (X₀ := RawSlotBytes) (X := BoundedAcct)) ⟨acctBytesMalformed⟩ := by
  have h := valRel_uncurry_junk_arg malformed_is_unrepresentedInput.2.1
  rcases h with h1 | h2
  · exact h1
  · exact absurd ⟨10, rfl⟩ h2

/-- Adding an arbitrary extra claim cannot cure `unrepresentedInput`. -/
theorem malformed_stays_unrepresented_after_adding_claims
    (extra : Claim (BoundedAcct × Nat) (Except String BoundedAcct)) :
    RefinedReason.unrepresentedInput.HoldsVia debitCorr [nonFrozenClaim, extra]
      (Function.uncurry debitRaw) (Function.uncurry debitModel) (⟨acctBytesMalformed⟩, 10) :=
  unrepresentedInput_mono (fun t ht => by simp at ht; simp [ht]) malformed_is_unrepresentedInput.2.1

/-- Case B (well-formed decoded account excluded by theorem precondition):
`RefinedReason.leavesOut` holds, and `unrepresentedInput` does NOT hold! -/
theorem frozen_is_leavesOut_not_unrepresented :
    RefinedReason.leavesOut.HoldsVia debitCorr [nonFrozenClaim]
      (Function.uncurry debitRaw) (Function.uncurry debitModel) (⟨acctBytesFrozen⟩, 10) ∧
    ¬ RefinedReason.unrepresentedInput.HoldsVia debitCorr [nonFrozenClaim]
      (Function.uncurry debitRaw) (Function.uncurry debitModel) (⟨acctBytesFrozen⟩, 10) := by
  have hrep : debitCorr.input (⟨acctBytesFrozen⟩, 10) (⟨50, true⟩, 10) := ⟨rfl, rfl⟩
  refine ⟨⟨by simp, ⟨_, hrep⟩, ?_⟩, not_unrepresentedInput_of_inputDom ⟨_, hrep⟩⟩
  intro t ht ⟨a, n⟩ ⟨ha, _⟩ hpre
  simp only [List.mem_singleton] at ht; subst ht
  have heq : a = ⟨50, true⟩ := acctCodec.functional ha rfl
  subst heq
  cases hpre

/-- Case C (automatic left-total projection via `LeftTotalValRel` typeclass synthesis):
on total composite types like `List (Nat × Bool)`, `unrepresentedInput` is ruled out
automatically and 6-way `RefinedReason` projects identically onto 5-way `Reason`. -/
theorem total_composite_exact_projection (T : List (Claim (List (Nat × Bool)) Nat))
    (f m : List (Nat × Bool) → Nat) (xs : List (Nat × Bool)) :
    (¬ RefinedReason.unrepresentedInput.HoldsVia
      (correspondenceOf (List (Nat × Bool)) Nat (List (Nat × Bool)) Nat) T f m xs) ∧
    (∀ r : Reason,
      r.toRefined.HoldsVia
        (correspondenceOf (List (Nat × Bool)) Nat (List (Nat × Bool)) Nat) T f m xs ↔
      r.HoldsVia
        (correspondenceOf (List (Nat × Bool)) Nat (List (Nat × Bool)) Nat) T f m xs) :=
  valRel_refined_iff_reason

/-- Case D (all 6 `RefinedReason` constructors realized as sole reason on `debitCorr`). -/
theorem all_six_reasons_realizable_on_debitCorr (r : RefinedReason) :
    ∃ (x₀ : RawSlotBytes × Nat)
      (T : List (Claim (BoundedAcct × Nat) (Except String BoundedAcct))),
      r.HoldsVia debitCorr T
        (fun p => if p.2 = 1 then .error "bug" else Function.uncurry debitRaw p)
        (Function.uncurry debitModel) x₀ ∧
      ∀ s : RefinedReason, s.HoldsVia debitCorr T
        (fun p => if p.2 = 1 then .error "bug" else Function.uncurry debitRaw p)
        (Function.uncurry debitModel) x₀ → s = r := by
  have hjunk : debitCorr.InputJunk (⟨acctBytesMalformed⟩, 1) := by
    rintro ⟨⟨a, _⟩, ha, _⟩
    have hnone : acctCodec.decode acctBytesMalformed = none := rfl
    cases hnone.symm.trans ha
  have hx : debitCorr.input (⟨acctBytesCanonical⟩, 1) (⟨50, false⟩, 1) := ⟨rfl, rfl⟩
  have hy : debitCorr.answer (.error "bug") (.error "bug") := .error rfl
  have hne : (Except.error "bug" : Except String BoundedAcct) ≠
      Function.uncurry debitModel (⟨50, false⟩, 1) := by
    simp [Function.uncurry, debitModel]
  have hmiss : ¬ debitCorr.answer (.error "bug")
      (Function.uncurry debitModel (⟨50, false⟩, 1)) := by
    intro h; simp [debitCorr, correspondenceOf, ValRel.rel, Function.uncurry, debitModel] at h
    cases h
  exact refined_none_redundant hjunk hx hy hne hmiss r

/-! ## 3. Kripke world-indexed stateful simulation & first-divergence localization -/

/-- Heterogeneous stateful ledger:
- World `w : Nat` is the monotonically advancing chain slot.
- Concrete state `S₀ = Nat × ByteArray` (current slot + raw account bytes).
- Model state `S = Nat × BoundedAcct` (current slot + decoded account).
- Concrete op `O₀ = ByteArray` (1-byte delta with tag `1`, or malformed tag).
- Model op `O = Nat` (abstract deposit amount, bounded so `balance + amt < 256`).
- Observation `V₀ = V = Except String Nat` (new balance or error). -/
def opDecode (bs : ByteArray) : Option Nat :=
  match bs.data.toList with
  | 1 :: delta :: _ => some delta.toNat
  | _ => none

def opEncode (n : Nat) : ByteArray :=
  ByteArray.mk #[1, UInt8.ofNat n]

def ledgerKripke : KripkeRel Nat (Nat × ByteArray) ByteArray (Except String Nat)
    (Nat × BoundedAcct) Nat (Except String Nat) where
  sim w s₀ s := s₀.1 = s.1 ∧ s.1 ≤ w ∧ acctCodec.rel s₀.2 s.2
  opRel w o₀ o := opDecode o₀ = some o ∧ o ≤ w + 5
  obsRel _ v₀ v := v₀ = v
  sim_mono hw h := ⟨h.1, Nat.le_trans h.2.1 hw, h.2.2⟩
  obsRel_mono _ h := h

def slotSchedule : KripkeSchedule Nat (Nat × ByteArray) ByteArray where
  advance w _ := w + 1
  advance_mono w _ := Nat.le_succ w

def ledgerStepOrig (p : (Nat × ByteArray) × ByteArray) : (Nat × ByteArray) × Except String Nat :=
  let ((slot, bs), op) := p
  match acctCodec.decode bs, opDecode op with
  | some a, some delta =>
    if a.balance.toNat + delta < 256 then
      let newBal := a.balance.toNat + delta
      let next := acctCodec.encode ⟨UInt8.ofNat newBal, a.frozen⟩
      ((slot + 1, next), .ok newBal)
    else
      ((slot + 1, bs), .error "overflow")
  | _, _ => ((slot + 1, bs), .error "decode")

def ledgerStepModel (p : (Nat × BoundedAcct) × Nat) : (Nat × BoundedAcct) × Except String Nat :=
  let ((slot, a), delta) := p
  if a.balance.toNat + delta < 256 then
    let newBal := a.balance.toNat + delta
    ((slot + 1, ⟨UInt8.ofNat newBal, a.frozen⟩), .ok newBal)
  else
    ((slot + 1, a), .error "overflow")

/-- Soundness of single-step Kripke simulation (`KripkeTraceSim`). -/
theorem ledger_kripke_sim : KripkeTraceSim ledgerKripke slotSchedule ledgerStepOrig ledgerStepModel := by
  intro w ⟨slot₀, bs⟩ ⟨slot, a⟩ op₀ op ⟨⟨hslot, hle, hacc⟩, hop, _⟩
  dsimp [ledgerKripke] at hslot hle hacc hop
  have hdec : acctCodec.decode bs = some a := hacc
  simp only [KripkeRel.stepCorrespondence, ledgerKripke, slotSchedule,
    ledgerStepOrig, ledgerStepModel, hdec, hop]
  by_cases hlt : a.balance.toNat + op < 256
  · simp only [hlt, ↓reduceIte]
    exact ⟨⟨by omega, by omega, acctCodec.rel_encode _⟩, trivial⟩
  · simp only [hlt, ↓reduceIte]
    exact ⟨⟨by omega, by omega, hacc⟩, trivial⟩

/-- Positive test: multi-step trace agreement transferred across 3 advancing slots!
Notice `opEncode 7` has `7 ≤ w₂ + 5 = 7`, which is ONLY valid at future slot `w₂ = 2`,
not at initial slot `w₀ = 0`! -/
theorem ledger_three_step_trace_agrees :
    let w₀ : Nat := 0
    let s₀ := (0, acctBytesPadded)
    let m₀ := (0, (⟨50, false⟩ : BoundedAcct))
    let os₀ := [opEncode 3, opEncode 6, opEncode 7]
    let os := [3, 6, 7]
    let wEnd := worldAt slotSchedule ledgerStepOrig w₀ s₀ os₀ os₀.length
    ledgerKripke.sim wEnd (runObs ledgerStepOrig s₀ os₀).1 (runObs ledgerStepModel m₀ os).1 ∧
    ListRel (ledgerKripke.obsRel wEnd)
      (runObs ledgerStepOrig s₀ os₀).2 (runObs ledgerStepModel m₀ os).2 := by
  have hinit : ledgerKripke.sim 0 (0, acctBytesPadded) (0, ⟨50, false⟩) := ⟨rfl, Nat.le_refl _, rfl⟩
  have hops : TraceOpsRelated ledgerKripke slotSchedule ledgerStepOrig
      0 (0, acctBytesPadded) [opEncode 3, opEncode 6, opEncode 7] [3, 6, 7] := by
    refine ⟨rfl, fun k hk => ?_⟩
    match k with
    | 0 => exact ⟨rfl, by simp [worldAt]⟩
    | 1 => exact ⟨rfl, by simp [worldAt, slotSchedule]⟩
    | 2 => exact ⟨rfl, by simp [worldAt, slotSchedule]⟩
    | k + 3 => simp at hk; omega
  have h := kripke_trace_transfer ledger_kripke_sim hinit hops
  exact ⟨h.2.1, h.2.2.2⟩

/-- Buggy original implementation that matches at slots 0 and 1, then charges a
spurious 1-unit fee starting at slot 2! -/
def ledgerStepBuggy (p : (Nat × ByteArray) × ByteArray) : (Nat × ByteArray) × Except String Nat :=
  let ((slot, bs), op) := p
  if slot == 2 then
    match acctCodec.decode bs, opDecode op with
    | some a, some delta =>
      if a.balance.toNat + delta < 256 then
        let newBal := a.balance.toNat + delta - 1 -- bug at slot 2!
        let next := acctCodec.encode ⟨UInt8.ofNat newBal, a.frozen⟩
        ((slot + 1, next), .ok newBal)
      else ((slot + 1, bs), .error "overflow")
    | _, _ => ((slot + 1, bs), .error "decode")
  else ledgerStepOrig p

/-- Model claim asserting exact deposit arithmetic. -/
def depositClaim : Claim ((Nat × BoundedAcct) × Nat) ((Nat × BoundedAcct) × Except String Nat) where
  pre p _ := p.1.2.balance.toNat + p.2 < 256
  post p res := res.2 = .ok (p.1.2.balance.toNat + p.2)

/-- Negative test 1: a 3-step trace with `ledgerStepBuggy` has a trace-level
observation discrepancy, and `kripke_first_divergence` localizes it to:
- exact step index `d.step = 2`
- exact future world `w₂ = 2 ≥ 0`
- exact represented reason `d.reason = .falseOfOriginal` (ruling out `unrepresentedInput`)! -/
theorem ledger_buggy_localizes_to_step2_falseOfOriginal :
    let os₀ := [opEncode 3, opEncode 6, opEncode 7]
    let os := [3, 6, 7]
    let T : Nat → List (Claim ((Nat × BoundedAcct) × Nat) ((Nat × BoundedAcct) × Except String Nat)) :=
      fun _ => [depositClaim]
    ∃ d : FirstDivergence ledgerKripke slotSchedule T ledgerStepBuggy ledgerStepModel
        0 (0, acctBytesPadded) (0, ⟨50, false⟩) os₀ os rfl,
      d.step = 2 ∧
      worldAt slotSchedule ledgerStepBuggy 0 (0, acctBytesPadded) os₀ d.step = 2 ∧
      d.reason = .falseOfOriginal := by
  have hinit : ledgerKripke.sim 0 (0, acctBytesPadded) (0, ⟨50, false⟩) := ⟨rfl, Nat.le_refl _, rfl⟩
  have hdiv :
      ¬ ledgerKripke.sim
          (worldAt slotSchedule ledgerStepBuggy 0 (0, acctBytesPadded) [opEncode 3, opEncode 6, opEncode 7] 3)
          (runObs ledgerStepBuggy (0, acctBytesPadded) [opEncode 3, opEncode 6, opEncode 7]).1
          (runObs ledgerStepModel (0, ⟨50, false⟩) [3, 6, 7]).1 ∨
      ¬ ListRel (ledgerKripke.obsRel
          (worldAt slotSchedule ledgerStepBuggy 0 (0, acctBytesPadded) [opEncode 3, opEncode 6, opEncode 7] 3))
          (runObs ledgerStepBuggy (0, acctBytesPadded) [opEncode 3, opEncode 6, opEncode 7]).2
          (runObs ledgerStepModel (0, ⟨50, false⟩) [3, 6, 7]).2 := by
    right
    intro hrel
    have h2 := hrel.getElem 2 (by decide)
    -- Concrete observation at step 2 is `ok 65`, model observation is `ok 66`.
    have hneq : (Except.ok 65 : Except String Nat) ≠ .ok 66 := by intro h; cases h
    exact hneq h2
  obtain ⟨d⟩ := kripke_first_divergence
    (K := ledgerKripke) (sched := slotSchedule) (fun _ => [depositClaim])
    (f_step := ledgerStepBuggy) (m_step := ledgerStepModel)
    (w₀ := 0) (s₀ := (0, acctBytesPadded)) (m₀ := (0, ⟨50, false⟩))
    (os₀ := [opEncode 3, opEncode 6, opEncode 7]) (os := [3, 6, 7]) rfl hinit hdiv
  have hstep2 : d.step = 2 := by
    have hlt := d.step_lt
    match hk : d.step with
    | 0 =>
      exfalso
      apply d.step_diverges
      simp only [hk]
      exact ⟨⟨rfl, by simp [worldAt, slotSchedule, ledgerStepModel, stateAt], rfl⟩, rfl⟩
    | 1 =>
      exfalso
      apply d.step_diverges
      simp only [hk]
      exact ⟨⟨rfl, by simp [worldAt, slotSchedule, ledgerStepModel, stateAt], rfl⟩, rfl⟩
    | 2 => rfl
    | k + 3 => rw [hk] at hlt; simp at hlt; omega
  have hworld2 : worldAt slotSchedule ledgerStepBuggy 0 (0, acctBytesPadded)
      [opEncode 3, opEncode 6, opEncode 7] d.step = 2 := by
    simp only [hstep2]; rfl
  have hop2 : ledgerKripke.opRel
      (worldAt slotSchedule ledgerStepBuggy 0 (0, acctBytesPadded)
        [opEncode 3, opEncode 6, opEncode 7] d.step)
      ([opEncode 3, opEncode 6, opEncode 7][d.step]'d.step_lt)
      ([3, 6, 7][d.step]'(by have := d.step_lt; omega)) := by
    simp only [hstep2]
    exact ⟨rfl, by simp [worldAt, slotSchedule]⟩
  have hnot_unrep : d.reason ≠ .unrepresentedInput :=
    kripke_first_divergence_represented d hop2
  have hreason : d.reason = .falseOfOriginal := by
    have htrue : depositClaim.TrueOf ledgerStepModel := by
      intro ⟨⟨slot, a⟩, delta⟩ hpre
      simp only [depositClaim, ledgerStepModel] at hpre ⊢
      simp [hpre]
    have hnot_other : d.reason ≠ .otherCopy := by
      intro heq
      rcases (heq ▸ d.reason_holds) with ⟨t, ht, x, _, hb⟩
      simp only [List.mem_singleton] at ht; subst ht
      exact refutes hb htrue
    have hfalse : RefinedReason.falseOfOriginal.HoldsVia
        (ledgerKripke.stepCorrespondence
          (worldAt slotSchedule ledgerStepBuggy 0 (0, acctBytesPadded)
            [opEncode 3, opEncode 6, opEncode 7] d.step)
          (worldAt slotSchedule ledgerStepBuggy 0 (0, acctBytesPadded)
            [opEncode 3, opEncode 6, opEncode 7] (d.step + 1)))
        [depositClaim] ledgerStepBuggy ledgerStepModel
        (stateAt ledgerStepBuggy (0, acctBytesPadded) [opEncode 3, opEncode 6, opEncode 7] d.step,
          [opEncode 3, opEncode 6, opEncode 7][d.step]'d.step_lt) := by
      refine ⟨depositClaim, List.mem_cons_self ..,
        ((2, ⟨59, false⟩), 7), ((3, ⟨65, false⟩), .ok 65), ?_, ?_, ?_, ?_⟩
      · simp only [hstep2]; exact ⟨⟨rfl, by simp [worldAt, slotSchedule], rfl⟩,
          ⟨rfl, by simp [worldAt, slotSchedule]⟩⟩
      · simp only [hstep2]; exact ⟨⟨rfl, by simp [worldAt, slotSchedule], rfl⟩, rfl⟩
      · simp [depositClaim]
      · intro h; cases h
    cases hr : d.reason with
    | falseOfOriginal => rfl
    | noTheorem =>
      have := hr ▸ d.reason_holds; cases this
    | unrepresentedInput => exact absurd hr hnot_unrep
    | otherCopy => exact absurd hr hnot_other
    | leavesOut =>
      have hleaves := hr ▸ d.reason_holds
      have hpre : depositClaim.pre ((2, ⟨59, false⟩), 7) (ledgerStepModel ((2, ⟨59, false⟩), 7)) := by
        simp [depositClaim]
      have hin : (ledgerKripke.stepCorrespondence
          (worldAt slotSchedule ledgerStepBuggy 0 (0, acctBytesPadded)
            [opEncode 3, opEncode 6, opEncode 7] d.step)
          (worldAt slotSchedule ledgerStepBuggy 0 (0, acctBytesPadded)
            [opEncode 3, opEncode 6, opEncode 7] (d.step + 1))).input
          (stateAt ledgerStepBuggy (0, acctBytesPadded) [opEncode 3, opEncode 6, opEncode 7] d.step,
            [opEncode 3, opEncode 6, opEncode 7][d.step]'d.step_lt)
          ((2, ⟨59, false⟩), 7) := by
        simp only [hstep2]; exact ⟨⟨rfl, by simp [worldAt, slotSchedule], rfl⟩,
          ⟨rfl, by simp [worldAt, slotSchedule]⟩⟩
      exact absurd hpre (hleaves.2.2 depositClaim (List.mem_cons_self ..) _ hin)
    | tooWeak =>
      have hweak := hr ▸ d.reason_holds
      rcases hfalse with ⟨t, ht, x, y, hx, hy, hb⟩
      exact False.elim (hweak.2.1 x y hx hy t ht hb)
  exact ⟨d, hstep2, hworld2, hreason⟩

/-- Negative test 2: when step 1 receives malformed concrete op bytes (no model
counterpart at world 1), `kripke_first_divergence_unrepresented` uniquely
classifies step 1 as `RefinedReason.unrepresentedInput`. -/
theorem ledger_malformed_op_localizes_to_step1_unrepresented :
    let badOp := ByteArray.mk #[9, 9] -- invalid op tag!
    let os₀ := [opEncode 3, badOp]
    let os := [3, 0]
    let T : Nat → List (Claim ((Nat × BoundedAcct) × Nat) ((Nat × BoundedAcct) × Except String Nat)) :=
      fun _ => [depositClaim]
    ∃ d : FirstDivergence ledgerKripke slotSchedule T ledgerStepOrig ledgerStepModel
        0 (0, acctBytesPadded) (0, ⟨50, false⟩) os₀ os rfl,
      d.step = 1 ∧
      worldAt slotSchedule ledgerStepOrig 0 (0, acctBytesPadded) os₀ d.step = 1 ∧
      d.reason = .unrepresentedInput := by
  let badOp := ByteArray.mk #[9, 9]
  have hinit : ledgerKripke.sim 0 (0, acctBytesPadded) (0, ⟨50, false⟩) := ⟨rfl, Nat.le_refl _, rfl⟩
  have hdiv :
      ¬ ledgerKripke.sim
          (worldAt slotSchedule ledgerStepOrig 0 (0, acctBytesPadded) [opEncode 3, badOp] 2)
          (runObs ledgerStepOrig (0, acctBytesPadded) [opEncode 3, badOp]).1
          (runObs ledgerStepModel (0, ⟨50, false⟩) [3, 0]).1 ∨
      ¬ ListRel (ledgerKripke.obsRel
          (worldAt slotSchedule ledgerStepOrig 0 (0, acctBytesPadded) [opEncode 3, badOp] 2))
          (runObs ledgerStepOrig (0, acctBytesPadded) [opEncode 3, badOp]).2
          (runObs ledgerStepModel (0, ⟨50, false⟩) [3, 0]).2 := by
    right
    intro hrel
    have h1 := hrel.getElem 1 (by decide)
    have hneq : (Except.error "decode" : Except String Nat) ≠ .ok 53 := by intro h; cases h
    exact hneq h1
  obtain ⟨d⟩ := kripke_first_divergence
    (K := ledgerKripke) (sched := slotSchedule) (fun _ => [depositClaim])
    (f_step := ledgerStepOrig) (m_step := ledgerStepModel)
    (w₀ := 0) (s₀ := (0, acctBytesPadded)) (m₀ := (0, ⟨50, false⟩))
    (os₀ := [opEncode 3, badOp]) (os := [3, 0]) rfl hinit hdiv
  have hstep1 : d.step = 1 := by
    have hlt := d.step_lt
    match hk : d.step with
    | 0 =>
      exfalso
      apply d.step_diverges
      simp only [hk]
      exact ⟨⟨rfl, by simp [worldAt, slotSchedule, ledgerStepModel, stateAt], rfl⟩, rfl⟩
    | 1 => rfl
    | k + 2 => rw [hk] at hlt; simp at hlt; omega
  have hworld1 : worldAt slotSchedule ledgerStepOrig 0 (0, acctBytesPadded)
      [opEncode 3, badOp] d.step = 1 := by
    simp only [hstep1]; rfl
  have hjunk : ¬ ∃ o, ledgerKripke.opRel
      (worldAt slotSchedule ledgerStepOrig 0 (0, acctBytesPadded) [opEncode 3, badOp] d.step)
      ([opEncode 3, badOp][d.step]'d.step_lt) o := by
    rintro ⟨o, hop, _⟩
    have hsome : opDecode badOp = some o := by simpa [hstep1] using hop
    have hnone : opDecode badOp = none := rfl
    cases hnone.symm.trans hsome
  have hreason : d.reason = .unrepresentedInput :=
    kripke_first_divergence_unrepresented d (by simp) hjunk
  exact ⟨d, hstep1, hworld1, hreason⟩

end RelatorsTests

#print axioms RelatorsTests.debit_curried_preserves
#print axioms RelatorsTests.debit_uncurried_preserves
#print axioms RelatorsTests.debit_twice_preserves
#print axioms RelatorsTests.debit_batch_array_preserves
#print axioms RelatorsTests.malformed_is_unrepresentedInput
#print axioms RelatorsTests.malformed_pinpoints_first_arg
#print axioms RelatorsTests.malformed_stays_unrepresented_after_adding_claims
#print axioms RelatorsTests.frozen_is_leavesOut_not_unrepresented
#print axioms RelatorsTests.total_composite_exact_projection
#print axioms RelatorsTests.all_six_reasons_realizable_on_debitCorr
#print axioms RelatorsTests.ledger_kripke_sim
#print axioms RelatorsTests.ledger_three_step_trace_agrees
#print axioms RelatorsTests.ledger_buggy_localizes_to_step2_falseOfOriginal
#print axioms RelatorsTests.ledger_malformed_op_localizes_to_step1_unrepresented
