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

/-! ## 4. Two noncanonical list representations of bounded sets -/

/-- Insert `x` into a sorted, duplicate-free list. -/
def insertSorted (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys =>
    if x < y then x :: y :: ys
    else if x == y then y :: ys
    else y :: insertSorted x ys

/-- Canonicalize a list into a sorted, duplicate-free list (`to_fset`). -/
def sortDedup : List Nat → List Nat
  | [] => []
  | x :: xs => insertSorted x (sortDedup xs)

theorem mem_insertSorted (z x : Nat) (ys : List Nat) :
    z ∈ insertSorted x ys ↔ z = x ∨ z ∈ ys := by
  induction ys with
  | nil => simp [insertSorted]
  | cons y ys ih =>
    simp only [insertSorted]
    split
    · simp
    · split
      · rename_i hlt heq
        have hxy : x = y := beq_iff_eq.mp heq
        subst hxy
        simp only [List.mem_cons]
        constructor
        · intro h; exact Or.inr h
        · rintro (rfl | h); exact Or.inl rfl; exact h
      · simp only [List.mem_cons, ih]
        constructor
        · rintro (rfl | rfl | h)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr h)
        · rintro (rfl | rfl | h)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr h)

theorem mem_sortDedup (z : Nat) (xs : List Nat) :
    z ∈ sortDedup xs ↔ z ∈ xs := by
  induction xs with
  | nil => simp [sortDedup]
  | cons x xs ih =>
    simp only [sortDedup, mem_insertSorted, ih, List.mem_cons]

/-- Bounded finite-set PER on `List Nat`: two lists are related iff every element
is `< 10` and they contain the same set of elements. Lists containing elements
`≥ 10` are outside `inDom` (representation junk!). -/
def boundedSetPER (xs ys : List Nat) : Prop :=
  (∀ n, n ∈ xs → n < 10) ∧ (∀ n, n ∈ xs ↔ n ∈ ys)

/-- Both sides identify lists up to permutation and duplication. -/
def listSetGalois : PartialGaloisEquiv (List Nat) (List Nat) where
  L_le := boundedSetPER
  R_le := boundedSetPER
  L := sortDedup
  R := List.reverse
  L_mono xs₁ xs₂ h :=
    ⟨fun n hn => h.1 n ((mem_sortDedup n xs₁).mp hn),
     fun n => (mem_sortDedup n xs₁).trans ((h.2 n).trans (mem_sortDedup n xs₂).symm)⟩
  R_mono ys₁ ys₂ h :=
    ⟨fun n hn => h.1 n (List.mem_reverse.mp hn),
     fun n => List.mem_reverse.trans ((h.2 n).trans List.mem_reverse.symm)⟩
  galois_prop xs ys hdom _ := by
    obtain ⟨_, hlt, _⟩ := hdom
    constructor
    · intro ⟨_, heq⟩
      exact ⟨hlt, fun n => (mem_sortDedup n xs).symm.trans ((heq n).trans List.mem_reverse.symm)⟩
    · intro ⟨_, heq⟩
      exact ⟨fun n hn => hlt n ((mem_sortDedup n xs).mp hn),
             fun n => (mem_sortDedup n xs).trans ((heq n).trans List.mem_reverse)⟩
  galois_prop_inv ys xs hdom _ := by
    obtain ⟨_, hlt, _⟩ := hdom
    constructor
    · intro ⟨_, heq⟩
      exact ⟨hlt, fun n => List.mem_reverse.symm.trans ((heq n).trans (mem_sortDedup n xs).symm)⟩
    · intro ⟨_, heq⟩
      exact ⟨fun n hn => hlt n (List.mem_reverse.mp hn),
             fun n => List.mem_reverse.trans ((heq n).trans (mem_sortDedup n xs))⟩

/-- Both round trips change a list in the represented domain. Only the
second equality would be required by a strict retraction. -/
theorem sortDedup_not_retraction_on_unsorted :
    let xs := [3, 1, 2, 1]
    listSetGalois.R (listSetGalois.L xs) ≠ xs ∧
    listSetGalois.L (listSetGalois.R xs) ≠ xs := by
  constructor <;> decide

/-- Even changing the encoder and decoder cannot recover this correspondence.
One input relates to two distinct model lists. -/
theorem listSet_not_partialRetraction (g : PartialRetraction (List Nat) (List Nat)) :
    ¬ (∀ xs ys, listSetGalois.galoisRel xs ys ↔ g.rel xs ys) := by
  intro h
  have h₁ : listSetGalois.galoisRel [1] [1] :=
    listSetGalois.unit_galoisRel (x₀' := [1]) ⟨by simp, fun _ => Iff.rfl⟩
  have h₂ : listSetGalois.galoisRel [1] [1, 1] := by
    have hset : boundedSetPER [1] [1, 1] := by simp [boundedSetPER]
    exact ⟨⟨[1], hset⟩, hset⟩
  have heq := g.functional ((h _ _).mp h₁) ((h _ _).mp h₂)
  cases heq

def maxList : List Nat → Nat
  | [] => 0
  | x :: xs => max x (maxList xs)

private theorem le_maxList_of_mem {n : Nat} {xs : List Nat} (h : n ∈ xs) : n ≤ maxList xs := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    simp only [List.mem_cons] at h
    rcases h with rfl | hmem
    · exact Nat.le_max_left n (maxList xs)
    · exact Nat.le_trans (ih hmem) (Nat.le_max_right x (maxList xs))

private theorem maxList_le_of_subset {xs ys : List Nat} (h : ∀ n, n ∈ xs → n ∈ ys) :
    maxList xs ≤ maxList ys := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    exact Nat.max_le.mpr
      ⟨le_maxList_of_mem (h x (List.mem_cons_self ..)),
       ih (fun n hn => h n (List.mem_cons_of_mem _ hn))⟩

theorem maxList_respects_setEq {xs ys : List Nat} (h : ∀ n, n ∈ xs ↔ n ∈ ys) :
    maxList xs = maxList ys :=
  Nat.le_antisymm
    (maxList_le_of_subset (fun n hn => (h n).mp hn))
    (maxList_le_of_subset (fun n hn => (h n).mpr hn))

/-- Identity `PartialGaloisEquiv` on `Nat` with `Eq`. -/
def natEqGalois : PartialGaloisEquiv Nat Nat where
  L_le := Eq
  R_le := Eq
  L := id
  R := id
  L_mono _ _ h := h
  R_mono _ _ h := h
  galois_prop _ _ _ _ := Iff.rfl
  galois_prop_inv _ _ _ _ := Iff.rfl

/-- Transport `maxList` along `listSetGalois.arr natEqGalois` and apply Kappelmann
Theorem 2 (`galoisRel_arr_iff`). -/
theorem maxList_galois_transport :
    Rel.arr listSetGalois.galoisRel natEqGalois.galoisRel
      maxList (fun s => maxList (listSetGalois.R s)) := by
  have hL_refl : ∀ x, inDom listSetGalois.L_le x → listSetGalois.L_le x x :=
    fun _ ⟨_, hlt, _⟩ => ⟨hlt, fun _ => Iff.rfl⟩
  have hR_refl : ∀ y, inCodom listSetGalois.R_le y → listSetGalois.R_le y y :=
    fun y ⟨x, hlt, heq⟩ => ⟨fun n hn => hlt n ((heq n).mpr hn), fun _ => Iff.rfl⟩
  have hf_mono : MonotoneRel listSetGalois.L_le natEqGalois.L_le maxList :=
    fun _ _ h => maxList_respects_setEq h.2
  have hg_mono : MonotoneRel listSetGalois.R_le natEqGalois.R_le (fun s => maxList s.reverse) :=
    fun _ _ h => maxList_respects_setEq (fun n => List.mem_reverse.trans ((h.2 n).trans List.mem_reverse.symm))
  have hf_dom : inDom (Rel.monotoneFunRel listSetGalois.L_le natEqGalois.L_le) maxList :=
    ⟨maxList, hf_mono, hf_mono, hf_mono⟩
  have hg_cod : inCodom (Rel.monotoneFunRel listSetGalois.R_le natEqGalois.R_le)
      (fun s => maxList (listSetGalois.R s)) :=
    ⟨fun s => maxList (listSetGalois.R s), hg_mono, hg_mono, hg_mono⟩
  have hgal : (listSetGalois.toPartialGaloisConnection.arr natEqGalois.toPartialGaloisConnection
      hL_refl Eq.trans Eq.trans).galoisRel maxList (fun s => maxList (listSetGalois.R s)) := by
    refine ⟨hg_cod, ?_, hf_mono, ?_⟩
    · intro x₁ x₂ h
      exact maxList_respects_setEq fun n =>
        (h.2 n).trans ((mem_sortDedup n x₂).symm.trans List.mem_reverse.symm)
    · intro x₁ x₂ h
      exact maxList_respects_setEq fun n =>
        List.mem_reverse.trans ((mem_sortDedup n x₁).trans
          ((h.2 n).trans ((mem_sortDedup n x₂).symm.trans List.mem_reverse.symm)))
  exact (PartialGaloisConnection.galoisRel_arr_iff
    listSetGalois.toPartialGaloisConnection natEqGalois.toPartialGaloisConnection
    hL_refl hR_refl Eq.trans Eq.trans hf_dom hg_cod).mp hgal

/-- `RefinedReason` over `listSetGalois.toCorrespondence natEqGalois`:
- `[3, 12, 1]` is outside `inDom boundedSetPER` → `unrepresentedInput`!
- `[]` is inside `inDom boundedSetPER` → `leavesOut` (for claim requiring `s ≠ []`)! -/
def nonEmptyMaxClaim : Claim (List Nat) Nat where
  pre s _ := s ≠ []
  post s y := y = maxList s.reverse

theorem listSet_junk_vs_leavesOut :
    let ρ := listSetGalois.toPartialGaloisConnection.toCorrespondence natEqGalois.toPartialGaloisConnection
    let m := fun s => maxList (listSetGalois.R s)
    RefinedReason.unrepresentedInput.HoldsVia ρ [nonEmptyMaxClaim] maxList m [3, 12, 1] ∧
    RefinedReason.leavesOut.HoldsVia ρ [nonEmptyMaxClaim] maxList m [] ∧
    ¬ RefinedReason.unrepresentedInput.HoldsVia ρ [nonEmptyMaxClaim] maxList m [] := by
  constructor
  · dsimp only [PartialGaloisConnection.toCorrespondence]
    rw [refined_unrepresentedInput_iff_not_inDom_galois]
    refine ⟨by simp, ?_⟩
    rintro ⟨_, hlt, _⟩
    have h12 : 12 < 10 := hlt 12 (by simp)
    omega
  · have hdom_nil : inDom listSetGalois.L_le [] :=
      ⟨[], (fun _ h => by cases h), fun _ => Iff.rfl⟩
    constructor
    · dsimp only [PartialGaloisConnection.toCorrespondence]
      rw [refined_leavesOut_iff_inDom_galois]
      refine ⟨by simp, hdom_nil, fun t ht s hs hpre => ?_⟩
      simp only [List.mem_singleton] at ht; subst ht
      cases s with
      | nil => exact hpre rfl
      | cons y ys =>
        have hin : y ∈ [] := (hs.2.2 y).mpr (List.mem_reverse.mpr (List.mem_cons_self ..))
        cases hin
    · dsimp only [PartialGaloisConnection.toCorrespondence]
      rw [refined_unrepresentedInput_iff_not_inDom_galois]
      exact fun h => h.2 hdom_nil

/-- Genuine asymmetric (non-PER!) `PartialGaloisConnection`:
`(List Nat, maxList xs ≤ maxList ys) ⊣ (Nat, · ≤ ·)` with `L := maxList`, `R n := [n]`. -/
def maxUpperBoundGalois : PartialGaloisConnection (List Nat) Nat where
  L_le xs ys := maxList xs ≤ maxList ys
  R_le := Nat.le
  L := maxList
  R n := [n]
  L_mono _ _ h := h
  R_mono _ _ h := by simpa [maxList] using h
  galois_prop _ _ _ _ := by simp [maxList]

/-! ## 5. Trocq choice-free `(2a, 2b)` asymmetric arrow & dependent Π-type transport -/

/-- Neither `evenInRel` nor `succOutRel` is a type equivalence:
- `evenInRel x₀ x := x₀ = 2 * x` is partial on the left (odd `x₀` are unrepresented),
  yet has `HasG2b (Rel.conv evenInRel)` via `x ↦ 2 * x`.
- `succOutRel y₀ y := y = y₀ + 1` is partial on the right (`y = 0` has no preimage),
  yet has `HasG2a succOutRel` via `y₀ ↦ y₀ + 1`.
Trocq's asymmetric `D→(2a,0) = ((0,2b),(2a,0))` lifts any `f : Nat → Nat`
constructively with ZERO axioms! -/
def evenInRel (x₀ x : Nat) : Prop := x₀ = 2 * x
def succOutRel (y₀ y : Nat) : Prop := y = y₀ + 1

def evenInConvG2b : HasG2b (Rel.conv evenInRel) where
  map x := 2 * x
  rel_map _ _ h := h.symm

def succOutG2a : HasG2a succOutRel where
  map y₀ := y₀ + 1
  map_rel _ _ h := h.symm

theorem trocq_arrow_g2a_preserves (f : Nat → Nat) :
    (⟨evenInRel, succOutRel⟩ : Correspondence Nat Nat Nat Nat).Preserves
      f ((HasG2a.arr evenInConvG2b succOutG2a).map f) :=
  HasG2a.toCorrespondencePreserves evenInConvG2b succOutG2a f

/-- Trocq `D→(2b,0) = ((0,2a),(2b,0))` on `ByteCodec`: `acctCodec.encode` supplies
`HasG2a (Rel.conv acctCodec.rel)` and `acctCodec.decode` supplies `HasG2b acctCodec.rel`
(note `BoundedAcct` is `Inhabited`). Lifting any byte-level function to accounts
uses ZERO `Classical.choice`! -/
instance : Inhabited BoundedAcct := ⟨⟨0, false⟩⟩

def acctArrowG2b : HasG2b (Rel.arr acctCodec.rel acctCodec.rel) :=
  HasG2b.arr (HasG2a.ofPartialRetractionConv acctCodec) (HasG2b.ofPartialRetraction acctCodec)

theorem trocq_acct_arrow_g2b_unique {f : ByteArray → ByteArray} {g : BoundedAcct → BoundedAcct}
    (hfg : Rel.arr acctCodec.rel acctCodec.rel f g) :
    acctArrowG2b.map f = g :=
  acctArrowG2b.rel_map f g hfg

/-- Dependent Π-type Trocq `DΠ(2b,0) = ((0,2a),(2b,0))` over `Rel.darr`:
relates dependent indexers `((xs : List Nat) → Fin xs.length → Nat)` and
`((ys : Array Nat) → Fin ys.size → Nat)` with ZERO `Classical.choice`! -/
def listArrayRel (xs : List Nat) (ys : Array Nat) : Prop :=
  ys.toList = xs

def listArrayConvG2a : HasG2a (Rel.conv listArrayRel) where
  map ys := ys.toList
  map_rel _ _ h := h

def finRel (xs : List Nat) (ys : Array Nat) (_h : listArrayRel xs ys)
    (i : Fin xs.length) (j : Fin ys.size) : Prop :=
  i.val = j.val

def finConvG2a (xs : List Nat) (ys : Array Nat) (h : listArrayRel xs ys) :
    HasG2a (Rel.conv (finRel xs ys h)) where
  map j := ⟨j.val, by rw [← h, Array.length_toList]; exact j.isLt⟩
  map_rel _ _ heq := by subst heq; rfl

def depIndexG2b :
    HasG2b (Rel.darr listArrayRel
      (fun xs ys h => Rel.arr (finRel xs ys h) (Eq (α := Nat)))) :=
  HasG2b.darr listArrayConvG2a fun ys =>
    HasG2b.arr (finConvG2a ys.toList ys rfl) HasG2b.eq

theorem trocq_dep_index_unique
    {f : (xs : List Nat) → Fin xs.length → Nat}
    {g : (ys : Array Nat) → Fin ys.size → Nat}
    (h : Rel.darr listArrayRel (fun xs ys h => Rel.arr (finRel xs ys h) Eq) f g) :
    depIndexG2b.map f = g :=
  depIndexG2b.rel_map f g h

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
#print axioms RelatorsTests.sortDedup_not_retraction_on_unsorted
#print axioms RelatorsTests.listSet_not_partialRetraction
#print axioms RelatorsTests.listSetGalois
#print axioms RelatorsTests.maxList_galois_transport
#print axioms RelatorsTests.listSet_junk_vs_leavesOut
#print axioms RelatorsTests.maxUpperBoundGalois
#print axioms RelatorsTests.trocq_arrow_g2a_preserves
#print axioms RelatorsTests.trocq_acct_arrow_g2b_unique
#print axioms RelatorsTests.trocq_dep_index_unique
