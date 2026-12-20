/-!
# When do proofs rule out a difference?

The definitions and proofs behind `docs/method/problem-definition.md`.
The default build includes this module. To check it separately, run

    lake build Metatheory

`f` is the original, `m` the definition we tested, `m'` the definition a
theorem is about, and `eqv` the comparison policy. The answers `Y` include
errors and refusals. The final section relates inputs and answers when the
two sides use different types. We assume the proofs about the model are valid.
-/

namespace Metatheory

variable {X Y : Type}

/-- The content of a theorem `∀ x, pre x (g x) → post x (g x)` about a
function `g`. The precondition may mention the answer, because some theorems
assume something about what the function returned. -/
structure Claim (X Y : Type) where
  pre : X → Y → Prop
  post : X → Y → Prop

/-- The claim is true of the function `g`. -/
def Claim.TrueOf (t : Claim X Y) (g : X → Y) : Prop :=
  ∀ x, t.pre x (g x) → t.post x (g x)

/-- The answer `y` at `x` breaks the claim. -/
def Claim.Broken (t : Claim X Y) (x : X) (y : Y) : Prop :=
  t.pre x y ∧ ¬ t.post x y

/-- No claim in `T` is broken by the answer `y` at `x`. -/
def Allows (T : List (Claim X Y)) (x : X) (y : Y) : Prop :=
  ∀ t ∈ T, ¬ t.Broken x y

/-- The claims leave only one answer at `x`, up to the comparison policy. -/
def Determines (T : List (Claim X Y)) (eqv : Y → Y → Prop) (x : X) : Prop :=
  ∀ y y', Allows T x y → Allows T x y' → eqv y y'

/-! ## Three conditions that rule out a difference -/

theorem agree_of_conditions {T : List (Claim X Y)} {eqv : Y → Y → Prop}
    {f m : X → Y} {x : X} (original : Allows T x (f x)) (tested : Allows T x (m x))
    (determined : Determines T eqv x) : eqv (f x) (m x) :=
  determined _ _ original tested

/-! ## Five reasons why a difference was not ruled out -/

/-- Why the claims `T` did not rule out a difference between `f` and `m` at `x`. -/
inductive Reason
  | noTheorem | falseOfOriginal | otherCopy | leavesOut | tooWeak

def Reason.Holds (T : List (Claim X Y)) (f m : X → Y) (x : X) : Reason → Prop
  | noTheorem => T = []
  | falseOfOriginal => ∃ t ∈ T, t.Broken x (f x)
  | otherCopy => ∃ t ∈ T, t.Broken x (m x)
  | leavesOut => T ≠ [] ∧ ∀ t ∈ T, ¬ t.pre x (m x)
  | tooWeak => (∃ t ∈ T, t.pre x (m x)) ∧ Allows T x (f x) ∧ Allows T x (m x)

/-- At least one reason always holds. -/
theorem exhaustive (T : List (Claim X Y)) (f m : X → Y) (x : X) :
    ∃ r : Reason, r.Holds T f m x := by
  by_cases h0 : T = []
  · exact ⟨.noTheorem, h0⟩
  by_cases hf : ∃ t ∈ T, t.Broken x (f x)
  · exact ⟨.falseOfOriginal, hf⟩
  by_cases hm : ∃ t ∈ T, t.Broken x (m x)
  · exact ⟨.otherCopy, hm⟩
  by_cases hp : ∃ t ∈ T, t.pre x (m x)
  · exact ⟨.tooWeak, hp, fun t ht hb => hf ⟨t, ht, hb⟩, fun t ht hb => hm ⟨t, ht, hb⟩⟩
  · exact ⟨.leavesOut, h0, fun t ht h => hp ⟨t, ht, h⟩⟩

/-- Two reasons hold together only if one of them is `falseOfOriginal`. -/
theorem overlap {T : List (Claim X Y)} {f m : X → Y} {x : X} {r s : Reason}
    (hr : r.Holds T f m x) (hs : s.Holds T f m x) :
    r = s ∨ r = .falseOfOriginal ∨ s = .falseOfOriginal := by
  cases r <;> cases s <;> simp only [Reason.Holds, Allows, Claim.Broken] at hr hs <;> grind

/-- If `f` and `m` differ and no claim is broken, the claims do not determine
the answer. This covers `noTheorem`, `tooWeak` and, with a true claim about
the original, `leavesOut`. -/
theorem not_determined {T : List (Claim X Y)} {eqv : Y → Y → Prop} {f m : X → Y} {x : X}
    (differ : ¬ eqv (f x) (m x)) (original : Allows T x (f x)) (tested : Allows T x (m x)) :
    ¬ Determines T eqv x :=
  fun h => differ (agree_of_conditions original tested h)

/-- None of the five can be dropped: whenever `f` and `m` disagree under a
reflexive policy (so `f x ≠ m x`), for each reason there are claims under which
it is the only reason holding for that same discrepancy. -/
theorem none_redundant {f m : X → Y} {x : X} (hne : f x ≠ m x) (r : Reason) :
    ∃ T : List (Claim X Y),
      r.Holds T f m x ∧ ∀ s : Reason, s.Holds T f m x → s = r := by
  cases r
  case noTheorem => exact ⟨[], by simp [Reason.Holds], fun s => by
    cases s <;> simp [Reason.Holds]⟩
  case falseOfOriginal => exact ⟨[⟨fun _ _ => True, fun _ y => y = m x⟩],
    by simp [Reason.Holds, Claim.Broken, hne], fun s => by
      cases s <;> simp [Reason.Holds, Allows, Claim.Broken, hne]⟩
  case otherCopy => exact ⟨[⟨fun _ _ => True, fun _ y => y = f x⟩],
    by simp [Reason.Holds, Claim.Broken, Ne.symm hne], fun s => by
      cases s <;> simp [Reason.Holds, Allows, Claim.Broken, Ne.symm hne]⟩
  case leavesOut => exact ⟨[⟨fun _ _ => False, fun _ _ => True⟩],
    by simp [Reason.Holds], fun s => by
      cases s <;> simp [Reason.Holds, Allows, Claim.Broken]⟩
  case tooWeak => exact ⟨[⟨fun _ _ => True, fun _ _ => True⟩],
    by simp [Reason.Holds, Allows, Claim.Broken], fun s => by
      cases s <;> simp [Reason.Holds, Allows, Claim.Broken]⟩

theorem none_redundant_of_differ {eqv : Y → Y → Prop} (refl : ∀ y, eqv y y)
    {f m : X → Y} {x : X} (differ : ¬ eqv (f x) (m x)) (r : Reason) :
    ∃ T : List (Claim X Y),
      r.Holds T f m x ∧ ∀ s : Reason, s.Holds T f m x → s = r :=
  none_redundant (fun e => differ (by rw [← e]; exact refl (f x))) r

/-! ## One theorem or all of them -/

/-- A broken claim stays broken when more claims are added. `falseOfOriginal`
and `otherCopy` can therefore be shown with one theorem. The other three
reasons can change when a theorem is added, so they need the whole list. -/
theorem broken_mono {T T' : List (Claim X Y)} {f m : X → Y} {x : X} (sub : ∀ t ∈ T, t ∈ T')
    {r : Reason} (hr : r = .falseOfOriginal ∨ r = .otherCopy) (h : r.Holds T f m x) :
    r.Holds T' f m x := by
  rcases hr with rfl | rfl <;> exact let ⟨t, ht, hb⟩ := h; ⟨t, sub t ht, hb⟩

/-- A list of claims leaves `x` out if each one of them does. -/
theorem leavesOut_iff {T : List (Claim X Y)} {f m : X → Y} {x : X} :
    Reason.leavesOut.Holds T f m x ↔ T ≠ [] ∧ ∀ t ∈ T, Reason.leavesOut.Holds [t] f m x := by
  simp [Reason.Holds]

/-! ## What each reason establishes -/

/-- `falseOfOriginal` refutes the claim about the original. One input is enough. -/
theorem refutes {t : Claim X Y} {f : X → Y} {x : X} (h : t.Broken x (f x)) : ¬ t.TrueOf f :=
  fun ht => h.2 (ht x h.1)

/-- `otherCopy` earns its name: the proof is about a function that returns
something else at `x`. -/
theorem other_copy_differs {t : Claim X Y} {m m' : X → Y} {x : X}
    (proved : t.TrueOf m') (h : t.Broken x (m x)) : m x ≠ m' x :=
  fun e => h.2 (by rw [e]; exact proved x (e ▸ h.1))

/-- If every proof is about the tested definition, `otherCopy` is impossible. -/
theorem no_other_copy {T : List (Claim X Y)} {f m : X → Y} (proved : ∀ t ∈ T, t.TrueOf m)
    (x : X) : ¬ Reason.otherCopy.Holds T f m x :=
  fun ⟨t, ht, hb⟩ => refutes hb (proved t ht)

/-! ## Why we look for differences -/

/-- The policy never equates an answer that breaks the claim with one that does not. -/
def Claim.Respects (t : Claim X Y) (eqv : Y → Y → Prop) : Prop :=
  ∀ x y y', eqv y y' → t.Broken x y → t.Broken x y'

/-- Where the original breaks a claim proved about the tested definition, the
two sides differ. Comparing them can therefore miss no such input, if the
policy respects the claim. -/
theorem violation_is_difference {t : Claim X Y} {eqv : Y → Y → Prop} {f m : X → Y} {x : X}
    (proved : t.TrueOf m) (respects : t.Respects eqv) (h : t.Broken x (f x)) :
    ¬ eqv (f x) (m x) :=
  fun e => refutes (respects x _ _ e h) proved

/-! ## Agreement on a list of inputs -/

/-- Whatever the original is, a model can agree on every listed input and
differ at an unlisted input, if there are two distinct answers. -/
theorem agree_on_list_only {X : Type u} {Y : Type v} {xs : List X} {x₀ : X} (outside : x₀ ∉ xs)
    {y₁ y₂ : Y} (two : y₁ ≠ y₂) (f : X → Y) :
    ∃ m : X → Y, (∀ x ∈ xs, m x = f x) ∧ m x₀ ≠ f x₀ := by
  classical
  refine ⟨fun x => if x = x₀ then (if f x₀ = y₁ then y₂ else y₁) else f x, ?_, ?_⟩
  · intro x hx
    have h : x ≠ x₀ := fun e => outside (e ▸ hx)
    simp [h]
  · by_cases h : f x₀ = y₁
    · simpa [h] using Ne.symm two
    · simpa [h] using Ne.symm h

/-! ## Claims about several calls -/

section Group
variable {C : Type} {A : C → Type}

/-- A call `c` names a function and its arguments, and `A c` is its answer
type. The claim's instance `x` can use answers from the whole group. -/
abbrev GroupClaim (X C : Type) (A : C → Type) := Claim X ((c : C) → A c)

/-- At `x`, the answers to the listed calls fix both the precondition and
the conclusion. The list can depend on answers to earlier calls. -/
def GroupClaim.Observes (t : GroupClaim X C A) (calls : X → ((c : C) → A c) → List C) : Prop :=
  ∀ x g g', (∀ c ∈ calls x g, g c = g' c) →
    (t.pre x g ↔ t.pre x g') ∧ (t.post x g ↔ t.post x g')

/-- Recorded answers suffice to check whether this instance is broken. -/
theorem GroupClaim.broken_iff {t : GroupClaim X C A} {calls : X → ((c : C) → A c) → List C}
    (obs : t.Observes calls) {x : X} {g g' : (c : C) → A c} (same : ∀ c ∈ calls x g, g c = g' c) :
    t.Broken x g ↔ t.Broken x g' := by
  obtain ⟨hp, hq⟩ := obs x g g' same
  simp only [Claim.Broken, hp, hq]

/-- Check the same five reasons, using the group as the answer at `x`. -/
def Reason.GroupHolds (T : List (GroupClaim X C A)) (f m : (c : C) → A c) (x : X) (r : Reason) :
    Prop :=
  r.Holds T (fun _ => f) (fun _ => m) x

theorem group_exhaustive (T : List (GroupClaim X C A)) (f m : (c : C) → A c) (x : X) :
    ∃ r : Reason, r.GroupHolds T f m x :=
  exhaustive T (fun _ => f) (fun _ => m) x

theorem group_overlap {T : List (GroupClaim X C A)} {f m : (c : C) → A c} {x : X} {r s : Reason}
    (hr : r.GroupHolds T f m x) (hs : s.GroupHolds T f m x) :
    r = s ∨ r = .falseOfOriginal ∨ s = .falseOfOriginal :=
  overlap hr hs

end Group

/-- Embed a single-call claim by reading only the answer at its input. -/
def Claim.toGroup (t : Claim X Y) : GroupClaim X X (fun _ => Y) :=
  ⟨fun x g => t.pre x (g x), fun x g => t.post x (g x)⟩

theorem toGroup_trueOf {t : Claim X Y} {g : X → Y} : t.toGroup.TrueOf (fun _ => g) ↔ t.TrueOf g :=
  Iff.rfl

theorem toGroup_observes (t : Claim X Y) : t.toGroup.Observes (fun x _ => [x]) := by
  intro x g g' h
  simp [Claim.toGroup, h x (by simp)]

theorem toGroup_holds {T : List (Claim X Y)} {f m : X → Y} {x : X} {r : Reason} :
    r.GroupHolds (T.map Claim.toGroup) f m x ↔ r.Holds T f m x := by
  have exists_map (P : GroupClaim X X (fun _ => Y) → Prop) :
      (∃ t ∈ T.map Claim.toGroup, P t) ↔ ∃ t ∈ T, P t.toGroup := by
    constructor
    · rintro ⟨_, ht, hp⟩
      obtain ⟨t, hmem, rfl⟩ := List.mem_map.mp ht
      exact ⟨t, hmem, hp⟩
    · rintro ⟨t, ht, hp⟩
      exact ⟨t.toGroup, List.mem_map.mpr ⟨t, ht, rfl⟩, hp⟩
  cases r <;> simp only [Reason.GroupHolds, Reason.Holds, Allows, Claim.Broken, exists_map,
    Ne, List.map_eq_nil_iff, List.forall_mem_map, Claim.toGroup]

theorem group_none_redundant {C : Type} {A : C → Type} {f m : (c : C) → A c} {x : X}
    (hne : f ≠ m) (r : Reason) :
    ∃ T : List (GroupClaim X C A),
      r.GroupHolds T f m x ∧ ∀ s : Reason, s.GroupHolds T f m x → s = r :=
  none_redundant hne r

/-! ### Round trips and monotonicity -/

inductive CodecCall (V B : Type) | encode (v : V) | decode (b : B)

def CodecCall.Answer {V B : Type} : CodecCall V B → Type
  | .encode _ => B
  | .decode _ => V

/-- The second call uses the answer from the first. -/
def roundTrip {V B : Type} : GroupClaim V (CodecCall V B) CodecCall.Answer :=
  ⟨fun _ _ => True, fun v g => g (.decode (g (.encode v))) = v⟩

theorem roundTrip_observes {V B : Type} :
    (roundTrip (V := V) (B := B)).Observes (fun v g => [.encode v, .decode (g (.encode v))]) := by
  intro v g g' h
  have enc := h (.encode v) (by simp)
  have dec := h (.decode (g (.encode v))) (by simp)
  exact ⟨Iff.rfl, by dsimp [roundTrip]; rw [← enc, dec]⟩

def monotoneClaim {V W : Type} [LE V] [LE W] : GroupClaim (V × V) V (fun _ => W) :=
  ⟨fun (a, b) _ => a ≤ b, fun (a, b) g => g a ≤ g b⟩

theorem monotone_observes {V W : Type} [LE V] [LE W] :
    (monotoneClaim (V := V) (W := W)).Observes (fun (a, b) _ => [a, b]) := by
  intro ⟨a, b⟩ g g' h
  simp [monotoneClaim, h a (by simp), h b (by simp)]

/-! ### Reachable states -/

section Reachable
variable {S O : Type}

def run (g : S × O → S) (s : S) (os : List O) : S :=
  os.foldl (fun s o => g (s, o)) s

def trace (g : S × O → S) : S → List O → List (S × O)
  | _, [] => []
  | s, o :: os => (s, o) :: trace g (g (s, o)) os

inductive Reachable (g : S × O → S) (s₀ : S) : S → Prop
  | start : Reachable g s₀ s₀
  | step {s : S} (o : O) : Reachable g s₀ s → Reachable g s₀ (g (s, o))

theorem reachable_iff {g : S × O → S} {s₀ s : S} : Reachable g s₀ s ↔ ∃ os, run g s₀ os = s := by
  constructor
  · intro h
    induction h with
    | start => exact ⟨[], rfl⟩
    | step o _ ih => obtain ⟨os, rfl⟩ := ih; exact ⟨os ++ [o], by simp [run, List.foldl_append]⟩
  · rintro ⟨os, rfl⟩
    suffices ∀ s, Reachable g s₀ s → Reachable g s₀ (run g s os) from this s₀ .start
    induction os with
    | nil => exact fun _ h => h
    | cons o _ ih => exact fun s h => ih _ (.step o h)

/-- Each instance is a sequence of operations from the initial state. -/
def invariantClaim (s₀ : S) (inv : S → Prop) : GroupClaim (List O) (S × O) (fun _ => S) :=
  ⟨fun _ _ => True, fun os g => inv (run g s₀ os)⟩

theorem invariant_trueOf {g : S × O → S} {s₀ : S} {inv : S → Prop} :
    (invariantClaim s₀ inv).TrueOf (fun _ => g) ↔ ∀ s, Reachable g s₀ s → inv s :=
  ⟨fun h _ hs => by obtain ⟨os, rfl⟩ := reachable_iff.1 hs; exact h os trivial,
    fun h os _ => h _ (reachable_iff.2 ⟨os, rfl⟩)⟩

private theorem run_congr {g g' : S × O → S} {s : S} {os : List O}
    (same : ∀ c ∈ trace g s os, g c = g' c) : run g s os = run g' s os := by
  induction os generalizing s with
  | nil => rfl
  | cons o _ ih =>
    have head := same (s, o) (List.mem_cons_self ..)
    simp only [run, List.foldl_cons, ← head]
    exact ih fun c hc => same c (List.mem_cons_of_mem _ hc)

theorem invariant_observes (s₀ : S) (inv : S → Prop) :
    (invariantClaim (O := O) s₀ inv).Observes (fun os g => trace g s₀ os) :=
  fun _ _ _ same => ⟨Iff.rfl, by simp only [invariantClaim, run_congr same]⟩

end Reachable

/-! ## Different representations -/

section Correspondence
variable {X₀ Y₀ : Type}

/-- Which model inputs and answers stand for values of the original. -/
structure Correspondence (X₀ Y₀ X Y : Type) where
  input : X₀ → X → Prop
  answer : Y₀ → Y → Prop

def Correspondence.same : Correspondence X Y X Y := ⟨Eq, Eq⟩

/-- Check the claims at every model input that stands for `x₀`. A claim
breaks on the original if one corresponding answer breaks it. -/
def Reason.HoldsVia (ρ : Correspondence X₀ Y₀ X Y) (T : List (Claim X Y)) (f : X₀ → Y₀) (m : X → Y)
    (x₀ : X₀) : Reason → Prop
  | noTheorem => T = []
  | falseOfOriginal => ∃ t ∈ T, ∃ x y, ρ.input x₀ x ∧ ρ.answer (f x₀) y ∧ t.Broken x y
  | otherCopy => ∃ t ∈ T, ∃ x, ρ.input x₀ x ∧ t.Broken x (m x)
  | leavesOut => T ≠ [] ∧ ∀ t ∈ T, ∀ x, ρ.input x₀ x → ¬ t.pre x (m x)
  | tooWeak => (∃ t ∈ T, ∃ x, ρ.input x₀ x ∧ t.pre x (m x)) ∧
      (∀ x y, ρ.input x₀ x → ρ.answer (f x₀) y → Allows T x y) ∧ ∀ x, ρ.input x₀ x → Allows T x (m x)

theorem exhaustive_via (ρ : Correspondence X₀ Y₀ X Y) (T : List (Claim X Y)) (f : X₀ → Y₀) (m : X → Y)
    (x₀ : X₀) : ∃ r : Reason, r.HoldsVia ρ T f m x₀ := by
  by_cases h0 : T = []
  · exact ⟨.noTheorem, h0⟩
  by_cases hf : Reason.falseOfOriginal.HoldsVia ρ T f m x₀
  · exact ⟨.falseOfOriginal, hf⟩
  by_cases hm : Reason.otherCopy.HoldsVia ρ T f m x₀
  · exact ⟨.otherCopy, hm⟩
  by_cases hp : ∃ t ∈ T, ∃ x, ρ.input x₀ x ∧ t.pre x (m x)
  · exact ⟨.tooWeak, hp, fun x y hx hy t ht hb => hf ⟨t, ht, x, y, hx, hy, hb⟩,
      fun x hx t ht hb => hm ⟨t, ht, x, hx, hb⟩⟩
  · exact ⟨.leavesOut, h0, fun t ht x hx h => hp ⟨t, ht, x, hx, h⟩⟩

theorem overlap_via {ρ : Correspondence X₀ Y₀ X Y} {T : List (Claim X Y)} {f : X₀ → Y₀} {m : X → Y}
    {x₀ : X₀} {r s : Reason} (hr : r.HoldsVia ρ T f m x₀) (hs : s.HoldsVia ρ T f m x₀) :
    r = s ∨ r = .falseOfOriginal ∨ s = .falseOfOriginal := by
  cases r <;> cases s <;> simp only [Reason.HoldsVia, Allows, Claim.Broken] at hr hs <;> grind

theorem via_same {T : List (Claim X Y)} {f m : X → Y} {x : X} {r : Reason} :
    r.HoldsVia Correspondence.same T f m x ↔ r.Holds T f m x := by
  cases r <;> simp [Reason.HoldsVia, Reason.Holds, Correspondence.same, Allows]

/-- If the answer has a counterpart, determining it up to a policy that
preserves the answer relation also determines whether the two sides agree. -/
theorem agree_via {ρ : Correspondence X₀ Y₀ X Y} {T : List (Claim X Y)} {eqv : Y → Y → Prop}
    {y₀ : Y₀} {x : X} {y y' : Y} (related : ρ.answer y₀ y)
    (original : Allows T x y) (tested : Allows T x y') (determined : Determines T eqv x)
    (respects : ∀ a b c, ρ.answer a b → eqv b c → ρ.answer a c) : ρ.answer y₀ y' :=
  respects _ _ _ related (determined _ _ original tested)

end Correspondence

/-! ## Partial domains, PERs, and the six-way representation-aware taxonomy -/

section RefinedCorrespondence
variable {X₀ Y₀ : Type}

/-- Concrete input `x₀` has at least one model representative under `ρ.input`. -/
def Correspondence.InputDom (ρ : Correspondence X₀ Y₀ X Y) (x₀ : X₀) : Prop :=
  ∃ x, ρ.input x₀ x

/-- Concrete input `x₀` is representation junk: no model value stands for it. -/
def Correspondence.InputJunk (ρ : Correspondence X₀ Y₀ X Y) (x₀ : X₀) : Prop :=
  ¬ ∃ x, ρ.input x₀ x

/-- Every concrete input has at least one model representative. -/
def Correspondence.LeftTotalInput (ρ : Correspondence X₀ Y₀ X Y) : Prop :=
  ∀ x₀, ∃ x, ρ.input x₀ x

/-- A partial equivalence relation (symmetric and transitive, not necessarily
reflexive). Its well-formed domain is `{ a | rel a a }`. -/
structure PER (α : Type u) where
  rel : α → α → Prop
  symm : ∀ {a b}, rel a b → rel b a
  trans : ∀ {a b c}, rel a b → rel b c → rel a c

/-- An element belongs to the PER's well-formed domain iff it relates to itself. -/
def PER.dom (p : PER α) (a : α) : Prop :=
  p.rel a a

theorem PER.dom_of_rel (p : PER α) {a b : α} (h : p.rel a b) : p.dom a ∧ p.dom b :=
  ⟨p.trans h (p.symm h), p.trans (p.symm h) h⟩

/-- A partial decoder from concrete values `X₀` (e.g. raw byte slices) to model
values `X`. Concrete inputs where `decode x₀ = none` are representation junk;
inputs decoding to the same `x` are equivalent in the induced PER. -/
structure PartialDecoder (X₀ : Type u) (X : Type v) where
  decode : X₀ → Option X

def PartialDecoder.rel {X₀ : Type u} {X : Type v}
    (d : PartialDecoder X₀ X) (x₀ : X₀) (x : X) : Prop :=
  d.decode x₀ = some x

def PartialDecoder.per {X₀ : Type u} {X : Type v}
    (d : PartialDecoder X₀ X) : PER X₀ where
  rel a b := ∃ x, d.decode a = some x ∧ d.decode b = some x
  symm := fun ⟨x, ha, hb⟩ => ⟨x, hb, ha⟩
  trans := fun ⟨x, ha, hb⟩ ⟨x', hb', hc⟩ => by
    have hx : x = x' := Option.some.inj (hb.symm.trans hb')
    exact ⟨x, ha, hx ▸ hc⟩

theorem PartialDecoder.dom_iff_some {X₀ : Type u} {X : Type v}
    (d : PartialDecoder X₀ X) (x₀ : X₀) :
    d.per.dom x₀ ↔ ∃ x, d.rel x₀ x :=
  ⟨fun ⟨x, hx, _⟩ => ⟨x, hx⟩, fun ⟨x, hx⟩ => ⟨x, hx, hx⟩⟩

theorem PartialDecoder.junk_iff_none {X₀ : Type u} {X : Type v}
    (d : PartialDecoder X₀ X) (x₀ : X₀) :
    (¬ ∃ x, d.rel x₀ x) ↔ d.decode x₀ = none := by
  cases h : d.decode x₀ with
  | none => simp [PartialDecoder.rel, h]
  | some x => simp [PartialDecoder.rel, h]

theorem PartialDecoder.functional {X₀ : Type u} {X : Type v}
    (d : PartialDecoder X₀ X) {x₀ : X₀} {x₁ x₂ : X}
    (h₁ : d.rel x₀ x₁) (h₂ : d.rel x₀ x₂) : x₁ = x₂ :=
  Option.some.inj (h₁.symm.trans h₂)

/-- A strict partial section-retraction between concrete values `X₀` and model
values `X`: every model value encodes to a concrete value that decodes back to
it on the nose (`decode (encode x) = some x`), while malformed concrete values
may decode to `none` and distinct encodings of the same model value are equated
by the induced PER.

This is the special case of Kappelmann's `PartialGaloisEquiv` where the right
relation is strict equality `Eq` (Lemma 1–2 of Kappelmann 2023/2025). -/
structure PartialRetraction (X₀ : Type u) (X : Type v) extends PartialDecoder X₀ X where
  encode : X → X₀
  decode_encode : ∀ x, decode (encode x) = some x

theorem PartialRetraction.rel_encode {X₀ : Type u} {X : Type v}
    (g : PartialRetraction X₀ X) (x : X) :
    g.rel (g.encode x) x :=
  g.decode_encode x

theorem PartialRetraction.per_roundtrip {X₀ : Type u} {X : Type v}
    (g : PartialRetraction X₀ X) {x₀ : X₀} {x : X}
    (h : g.decode x₀ = some x) : g.per.rel x₀ (g.encode x) :=
  ⟨x, h, g.decode_encode x⟩

theorem PartialRetraction.rightTotal {X₀ : Type u} {X : Type v}
    (g : PartialRetraction X₀ X) (x : X) :
    ∃ x₀, g.rel x₀ x :=
  ⟨g.encode x, g.decode_encode x⟩

/-! ### Kappelmann (2023/2025) Partial Galois Connections and Equivalences -/

/-- Left domain of a binary relation (`in_dom R x`). -/
def inDom {α : Type u} {β : Type v} (R : α → β → Prop) (x : α) : Prop :=
  ∃ y, R x y

/-- Right codomain of a binary relation (`in_codom R y`). -/
def inCodom {α : Type u} {β : Type v} (R : α → β → Prop) (y : β) : Prop :=
  ∃ x, R x y

/-- Field of a homogeneous relation (`in_field R x`). -/
def inField {α : Type u} (R : α → α → Prop) (x : α) : Prop :=
  inDom R x ∨ inCodom R x

/-- Monotonicity of a function `f : α → β` from relation `L` to relation `R`
(Kappelmann §3.2 Eq. 11: `(≤L) ⇛m (≤R) f`). -/
def MonotoneRel {α : Type u} {β : Type v} (L : α → α → Prop) (R : β → β → Prop)
    (f : α → β) : Prop :=
  ∀ x₁ x₂, L x₁ x₂ → R (f x₁) (f x₂)

/-- Asymmetric Galois relator induced by `(≤L, ≤R, R)` (Kappelmann §3.3 Eq. 14):
`Galois (≤L) (≤R) r x y := in_codom (≤R) y ∧ x ≤L r y`. -/
def GaloisRel {X₀ : Type u} {X : Type v}
    (L_le : X₀ → X₀ → Prop) (R_le : X → X → Prop) (R : X → X₀)
    (x₀ : X₀) (x : X) : Prop :=
  inCodom R_le x ∧ L_le x₀ (R x)

/-- Kappelmann's Partial Galois Connection `(≤L) ⊣ (≤R) L R` (Kappelmann §3.4
Eqs. 15–16): does NOT require `L_le` or `R_le` to be equality, nor total
orders, nor `R (L x₀) = x₀` or `L (R x) = x`. -/
structure PartialGaloisConnection (X₀ : Type u) (X : Type v) where
  L_le : X₀ → X₀ → Prop
  R_le : X → X → Prop
  L : X₀ → X
  R : X → X₀
  /-- Partial Galois property `(≤L) E (≤R) L R` (Eq. 15). -/
  galois_prop : ∀ x₀ x, inDom L_le x₀ → inCodom R_le x → (R_le (L x₀) x ↔ L_le x₀ (R x))
  /-- Monotonicity of `L` (`(≤L) ⇛m (≤R) L`). -/
  L_mono : MonotoneRel L_le R_le L
  /-- Monotonicity of `R` (`(≤R) ⇛m (≤L) R`). -/
  R_mono : MonotoneRel R_le L_le R

/-- The Galois relator `G.galoisRel : X₀ → X → Prop` associated with `G`. -/
def PartialGaloisConnection.galoisRel {X₀ : Type u} {X : Type v}
    (G : PartialGaloisConnection X₀ X) : X₀ → X → Prop :=
  GaloisRel G.L_le G.R_le G.R

theorem PartialGaloisConnection.galoisRel_iff_right {X₀ : Type u} {X : Type v}
    (G : PartialGaloisConnection X₀ X) {x₀ : X₀} {x : X} (hx₀ : inDom G.L_le x₀) :
    G.galoisRel x₀ x ↔ inCodom G.R_le x ∧ G.R_le (G.L x₀) x :=
  ⟨fun ⟨hc, hl⟩ => ⟨hc, (G.galois_prop x₀ x hx₀ hc).mpr hl⟩,
   fun ⟨hc, hr⟩ => ⟨hc, (G.galois_prop x₀ x hx₀ hc).mp hr⟩⟩

/-- Unit law on `L_le`: whenever `x₀ ≤L x₀'`, `x₀ ≤L R (L x₀')` (no reflexivity needed). -/
theorem PartialGaloisConnection.unit {X₀ : Type u} {X : Type v}
    (G : PartialGaloisConnection X₀ X) {x₀ x₀' : X₀} (h : G.L_le x₀ x₀') :
    G.L_le x₀ (G.R (G.L x₀')) := by
  have hr : G.R_le (G.L x₀) (G.L x₀') := G.L_mono x₀ x₀' h
  exact (G.galois_prop x₀ (G.L x₀') ⟨x₀', h⟩ ⟨G.L x₀, hr⟩).mp hr

/-- Unit law in terms of the Galois relator: `x₀ ≤L x₀' → G.galoisRel x₀ (L x₀')`. -/
theorem PartialGaloisConnection.unit_galoisRel {X₀ : Type u} {X : Type v}
    (G : PartialGaloisConnection X₀ X) {x₀ x₀' : X₀} (h : G.L_le x₀ x₀') :
    G.galoisRel x₀ (G.L x₀') :=
  ⟨⟨G.L x₀, G.L_mono x₀ x₀' h⟩, G.unit h⟩

/-- Counit law on `R_le`: whenever `y' ≤R y`, `L (R y') ≤R y` (no reflexivity needed). -/
theorem PartialGaloisConnection.counit {X₀ : Type u} {X : Type v}
    (G : PartialGaloisConnection X₀ X) {y' y : X} (h : G.R_le y' y) :
    G.R_le (G.L (G.R y')) y := by
  have hl : G.L_le (G.R y') (G.R y) := G.R_mono y' y h
  exact (G.galois_prop (G.R y') y ⟨G.R y, hl⟩ ⟨y', h⟩).mpr hl

/-- Unconditional characterization of the represented input domain of `G.galoisRel`:
concrete input `x₀` has a model counterpart under `G.galoisRel` iff `inDom G.L_le x₀`. -/
theorem PartialGaloisConnection.dom_galoisRel_iff {X₀ : Type u} {X : Type v}
    (G : PartialGaloisConnection X₀ X) (x₀ : X₀) :
    (∃ x, G.galoisRel x₀ x) ↔ inDom G.L_le x₀ :=
  ⟨fun ⟨x, _, hl⟩ => ⟨G.R x, hl⟩,
   fun ⟨x₀', h⟩ => ⟨G.L x₀', G.unit_galoisRel h⟩⟩

/-- Correspondence induced by a pair of `PartialGaloisConnection`s via their
asymmetric Galois relators. -/
def PartialGaloisConnection.toCorrespondence {X₀ Y₀ X Y : Type}
    (G_in : PartialGaloisConnection X₀ X) (G_out : PartialGaloisConnection Y₀ Y) :
    Correspondence X₀ Y₀ X Y where
  input := G_in.galoisRel
  answer := G_out.galoisRel

/-- Kappelmann's Partial Galois Equivalence `(≤L) ≡G (≤R) L R` (Kappelmann §3.4
Eq. 17): a two-sided partial Galois connection `(≤L) ⊣ (≤R) L R ∧ (≤R) ⊣ (≤L) R L`. -/
structure PartialGaloisEquiv (X₀ : Type u) (X : Type v)
    extends PartialGaloisConnection X₀ X where
  /-- Converse partial Galois property `(≤R) E (≤L) R L`. -/
  galois_prop_inv : ∀ y x₀, inDom R_le y → inCodom L_le x₀ → (L_le (R y) x₀ ↔ R_le y (L x₀))

/-- Flip a `PartialGaloisEquiv` from `X₀ ↔ X` to `X ↔ X₀`. -/
def PartialGaloisEquiv.symm {X₀ : Type u} {X : Type v}
    (E : PartialGaloisEquiv X₀ X) : PartialGaloisEquiv X X₀ where
  L_le := E.R_le
  R_le := E.L_le
  L := E.R
  R := E.L
  galois_prop := E.galois_prop_inv
  L_mono := E.R_mono
  R_mono := E.L_mono
  galois_prop_inv := E.galois_prop

/-- Kappelmann Lemma 2 embeds a partial retraction into a Galois equivalence
with left PER `g.per.rel` and right relation `Eq`. The total map `L` needs a
fallback on undecodable inputs. The relator below is independent of it. -/
def PartialRetraction.toPartialGaloisEquiv {X₀ : Type u} {X : Type v} [Inhabited X]
    (g : PartialRetraction X₀ X) : PartialGaloisEquiv X₀ X where
  L_le := g.per.rel
  R_le := Eq
  L x₀ := (g.decode x₀).getD default
  R := g.encode
  galois_prop := fun x₀ x ⟨_, _, hx₀, _⟩ _ => by
    constructor
    · intro hEq
      have hdec : g.decode x₀ = some x := by
        rw [hx₀] at hEq ⊢
        simpa [Option.getD] using congrArg Option.some hEq
      exact ⟨x, hdec, g.decode_encode x⟩
    · rintro ⟨z, hz, hze⟩
      have hzx : z = x := Option.some.inj (hze.symm.trans (g.decode_encode x))
      rw [hz, hzx]; rfl
  L_mono := fun _ _ ⟨_, ha, hb⟩ => by dsimp only; rw [ha, hb]
  R_mono := fun y₁ y₂ h => by subst h; exact ⟨y₁, g.decode_encode y₁, g.decode_encode y₁⟩
  galois_prop_inv := fun y x₀ _ ⟨_, _, _, hx₀⟩ => by
    constructor
    · rintro ⟨z, hzy, hzx₀⟩
      have hyz : y = z := Option.some.inj ((g.decode_encode y).symm.trans hzy)
      rw [hzx₀, hyz]; rfl
    · intro hEq
      have hdec : g.decode x₀ = some y := by
        rw [hx₀] at hEq ⊢
        simpa [Option.getD] using congrArg Option.some hEq.symm
      exact ⟨y, g.decode_encode y, hdec⟩

/-- Kappelmann Lemma 1: the Galois relator of `g.toPartialGaloisEquiv` agrees
pointwise with `PartialDecoder.rel`. -/
theorem PartialRetraction.toPartialGaloisEquiv_galoisRel_iff
    {X₀ : Type u} {X : Type v} [Inhabited X]
    (g : PartialRetraction X₀ X) (x₀ : X₀) (x : X) :
    g.toPartialGaloisEquiv.galoisRel x₀ x ↔ g.rel x₀ x := by
  constructor
  · rintro ⟨_, z, hx₀, hze⟩
    have hzx : z = x := Option.some.inj (hze.symm.trans (g.decode_encode x))
    exact hzx ▸ hx₀
  · intro h
    exact ⟨⟨x, rfl⟩, x, h, g.decode_encode x⟩

/-- Predicate Galois adjunction induced by `ρ.input` (matching `GaloisRefinement.ofRel`):
`inputAlpha` is the existential image and `inputGamma` is the universal pullback. -/
def Correspondence.inputAlpha (ρ : Correspondence X₀ Y₀ X Y) (P : X₀ → Prop) (x : X) : Prop :=
  ∃ x₀, ρ.input x₀ x ∧ P x₀

def Correspondence.inputGamma (ρ : Correspondence X₀ Y₀ X Y) (Q : X → Prop) (x₀ : X₀) : Prop :=
  ∀ x, ρ.input x₀ x → Q x

theorem Correspondence.input_galois_adj (ρ : Correspondence X₀ Y₀ X Y)
    (P : X₀ → Prop) (Q : X → Prop) :
    (∀ x, ρ.inputAlpha P x → Q x) ↔ (∀ x₀, P x₀ → ρ.inputGamma Q x₀) :=
  ⟨fun h x₀ hp x hx => h x ⟨x₀, hx, hp⟩,
   fun h x ⟨x₀, hx, hp⟩ => h x₀ hp x hx⟩

/-- Six-way representation-aware taxonomy separating unrepresented concrete
inputs (a gap in the model type `X` / input relation `ρ.input`) from
theorem-precondition exclusion (`leavesOut`: a gap in the claim list `T`). -/
inductive RefinedReason
  | noTheorem
  | unrepresentedInput
  | falseOfOriginal
  | otherCopy
  | leavesOut
  | tooWeak
  deriving DecidableEq, Repr

/-- Collapse the six-way taxonomy back to the five-way taxonomy (`unrepresentedInput`
projects into `leavesOut`, matching the vacuous quantifier in `Reason.HoldsVia`). -/
def RefinedReason.toReason : RefinedReason → Reason
  | .noTheorem => .noTheorem
  | .unrepresentedInput => .leavesOut
  | .falseOfOriginal => .falseOfOriginal
  | .otherCopy => .otherCopy
  | .leavesOut => .leavesOut
  | .tooWeak => .tooWeak

/-- Embed the five-way reasons into the six-way taxonomy. -/
def Reason.toRefined : Reason → RefinedReason
  | .noTheorem => .noTheorem
  | .falseOfOriginal => .falseOfOriginal
  | .otherCopy => .otherCopy
  | .leavesOut => .leavesOut
  | .tooWeak => .tooWeak

theorem Reason.toReason_toRefined (r : Reason) : r.toRefined.toReason = r := by
  cases r <;> rfl

/-- Six-way classification at a concrete input `x₀` under correspondence `ρ`.
Unlike `Reason.HoldsVia`, `leavesOut` requires an actual model witness `x`
standing for `x₀`; when no such `x` exists (and `T ≠ []`), `unrepresentedInput`
holds instead. -/
def RefinedReason.HoldsVia (ρ : Correspondence X₀ Y₀ X Y) (T : List (Claim X Y))
    (f : X₀ → Y₀) (m : X → Y) (x₀ : X₀) : RefinedReason → Prop
  | noTheorem => T = []
  | unrepresentedInput => T ≠ [] ∧ ¬ ∃ x, ρ.input x₀ x
  | falseOfOriginal => ∃ t ∈ T, ∃ x y, ρ.input x₀ x ∧ ρ.answer (f x₀) y ∧ t.Broken x y
  | otherCopy => ∃ t ∈ T, ∃ x, ρ.input x₀ x ∧ t.Broken x (m x)
  | leavesOut => T ≠ [] ∧ (∃ x, ρ.input x₀ x) ∧ ∀ t ∈ T, ∀ x, ρ.input x₀ x → ¬ t.pre x (m x)
  | tooWeak => (∃ t ∈ T, ∃ x, ρ.input x₀ x ∧ t.pre x (m x)) ∧
      (∀ x y, ρ.input x₀ x → ρ.answer (f x₀) y → Allows T x y) ∧
      ∀ x, ρ.input x₀ x → Allows T x (m x)

/-- At least one of the six representation-aware reasons always holds. -/
theorem refined_exhaustive_via (ρ : Correspondence X₀ Y₀ X Y) (T : List (Claim X Y))
    (f : X₀ → Y₀) (m : X → Y) (x₀ : X₀) :
    ∃ r : RefinedReason, r.HoldsVia ρ T f m x₀ := by
  by_cases h0 : T = []
  · exact ⟨.noTheorem, h0⟩
  by_cases hrep : ∃ x, ρ.input x₀ x
  · by_cases hf : RefinedReason.falseOfOriginal.HoldsVia ρ T f m x₀
    · exact ⟨.falseOfOriginal, hf⟩
    by_cases hm : RefinedReason.otherCopy.HoldsVia ρ T f m x₀
    · exact ⟨.otherCopy, hm⟩
    by_cases hp : ∃ t ∈ T, ∃ x, ρ.input x₀ x ∧ t.pre x (m x)
    · exact ⟨.tooWeak, hp, fun x y hx hy t ht hb => hf ⟨t, ht, x, y, hx, hy, hb⟩,
        fun x hx t ht hb => hm ⟨t, ht, x, hx, hb⟩⟩
    · exact ⟨.leavesOut, h0, hrep, fun t ht x hx h => hp ⟨t, ht, x, hx, h⟩⟩
  · exact ⟨.unrepresentedInput, h0, hrep⟩

/-- Minimal overlap: two refined reasons hold together only if one is `falseOfOriginal`. -/
theorem refined_overlap_via {ρ : Correspondence X₀ Y₀ X Y} {T : List (Claim X Y)}
    {f : X₀ → Y₀} {m : X → Y} {x₀ : X₀} {r s : RefinedReason}
    (hr : r.HoldsVia ρ T f m x₀) (hs : s.HoldsVia ρ T f m x₀) :
    r = s ∨ r = .falseOfOriginal ∨ s = .falseOfOriginal := by
  cases r <;> cases s <;> simp only [RefinedReason.HoldsVia, Allows, Claim.Broken] at hr hs <;> grind

/-- `unrepresentedInput` is strictly disjoint from every other reason, including
`falseOfOriginal`. -/
theorem unrepresentedInput_exclusive {ρ : Correspondence X₀ Y₀ X Y} {T : List (Claim X Y)}
    {f : X₀ → Y₀} {m : X → Y} {x₀ : X₀} {s : RefinedReason}
    (hu : RefinedReason.unrepresentedInput.HoldsVia ρ T f m x₀)
    (hs : s.HoldsVia ρ T f m x₀) : s = .unrepresentedInput := by
  cases s <;> simp only [RefinedReason.HoldsVia] at hu hs <;> grind

/-- Broken-claim reasons (`falseOfOriginal`, `otherCopy`) stay true when more
claims are added. -/
theorem refined_broken_mono {ρ : Correspondence X₀ Y₀ X Y} {T T' : List (Claim X Y)}
    {f : X₀ → Y₀} {m : X → Y} {x₀ : X₀} (sub : ∀ t ∈ T, t ∈ T')
    {r : RefinedReason} (hr : r = .falseOfOriginal ∨ r = .otherCopy)
    (h : r.HoldsVia ρ T f m x₀) : r.HoldsVia ρ T' f m x₀ := by
  rcases hr with rfl | rfl
  · obtain ⟨t, ht, rest⟩ := h; exact ⟨t, sub t ht, rest⟩
  · obtain ⟨t, ht, rest⟩ := h; exact ⟨t, sub t ht, rest⟩

/-- Unlike `leavesOut`, `unrepresentedInput` is invariant under adding more
claims: no amount of extra theorems over `X` can cover an unrepresented input `x₀`. -/
theorem unrepresentedInput_mono {ρ : Correspondence X₀ Y₀ X Y} {T T' : List (Claim X Y)}
    {f : X₀ → Y₀} {m : X → Y} {x₀ : X₀} (sub : ∀ t ∈ T, t ∈ T')
    (h : RefinedReason.unrepresentedInput.HoldsVia ρ T f m x₀) :
    RefinedReason.unrepresentedInput.HoldsVia ρ T' f m x₀ := by
  refine ⟨?_, h.2⟩
  intro hnil
  cases T with
  | nil => exact h.1 rfl
  | cons t ts =>
    have hm : t ∈ T' := sub t (List.mem_cons_self ..)
    rw [hnil] at hm
    cases hm

/-- Exact split of the coarse `Reason.leavesOut` into representation junk vs.
theorem-precondition exclusion. -/
theorem leavesOut_via_iff_refined {ρ : Correspondence X₀ Y₀ X Y} {T : List (Claim X Y)}
    {f : X₀ → Y₀} {m : X → Y} {x₀ : X₀} :
    Reason.leavesOut.HoldsVia ρ T f m x₀ ↔
      RefinedReason.unrepresentedInput.HoldsVia ρ T f m x₀ ∨
      RefinedReason.leavesOut.HoldsVia ρ T f m x₀ := by
  constructor
  · intro ⟨h0, hall⟩
    by_cases hrep : ∃ x, ρ.input x₀ x
    · exact Or.inr ⟨h0, hrep, hall⟩
    · exact Or.inl ⟨h0, hrep⟩
  · rintro (⟨h0, hnone⟩ | ⟨h0, _, hall⟩)
    · exact ⟨h0, fun _ _ x hx _ => hnone ⟨x, hx⟩⟩
    · exact ⟨h0, hall⟩

/-- Every refined reason implies its coarse projection. -/
theorem refined_toReason_holdsVia {ρ : Correspondence X₀ Y₀ X Y} {T : List (Claim X Y)}
    {f : X₀ → Y₀} {m : X → Y} {x₀ : X₀} {r : RefinedReason}
    (h : r.HoldsVia ρ T f m x₀) : r.toReason.HoldsVia ρ T f m x₀ := by
  cases r with
  | noTheorem => exact h
  | unrepresentedInput => exact leavesOut_via_iff_refined.mpr (Or.inl h)
  | falseOfOriginal => exact h
  | otherCopy => exact h
  | leavesOut => exact leavesOut_via_iff_refined.mpr (Or.inr h)
  | tooWeak => exact h

/-- Exact fiber equivalence between the five-way and six-way taxonomies for any
correspondence (even partial). -/
theorem reason_holdsVia_iff_refined {ρ : Correspondence X₀ Y₀ X Y} {T : List (Claim X Y)}
    {f : X₀ → Y₀} {m : X → Y} {x₀ : X₀} {r : Reason} :
    r.HoldsVia ρ T f m x₀ ↔
      ∃ r' : RefinedReason, r'.toReason = r ∧ r'.HoldsVia ρ T f m x₀ := by
  constructor
  · intro hr
    cases r with
    | noTheorem => exact ⟨.noTheorem, rfl, hr⟩
    | falseOfOriginal => exact ⟨.falseOfOriginal, rfl, hr⟩
    | otherCopy => exact ⟨.otherCopy, rfl, hr⟩
    | tooWeak => exact ⟨.tooWeak, rfl, hr⟩
    | leavesOut =>
      rcases leavesOut_via_iff_refined.mp hr with hu | hl
      · exact ⟨.unrepresentedInput, rfl, hu⟩
      · exact ⟨.leavesOut, rfl, hl⟩
  · rintro ⟨r', rfl, hr'⟩
    exact refined_toReason_holdsVia hr'

/-- When `x₀` has a model representative, `unrepresentedInput` cannot hold. -/
theorem not_unrepresentedInput_of_inputDom {ρ : Correspondence X₀ Y₀ X Y} {T : List (Claim X Y)}
    {f : X₀ → Y₀} {m : X → Y} {x₀ : X₀} (hdom : ρ.InputDom x₀) :
    ¬ RefinedReason.unrepresentedInput.HoldsVia ρ T f m x₀ :=
  fun h => h.2 hdom

/-- Pointwise exact projection: at any represented input `x₀`, the five-way
taxonomy and the five represented cases of `RefinedReason` coincide. -/
theorem refined_iff_reason_of_inputDom {ρ : Correspondence X₀ Y₀ X Y} {T : List (Claim X Y)}
    {f : X₀ → Y₀} {m : X → Y} {x₀ : X₀} (hdom : ρ.InputDom x₀) (r : Reason) :
    r.toRefined.HoldsVia ρ T f m x₀ ↔ r.HoldsVia ρ T f m x₀ := by
  cases r with
  | noTheorem => exact Iff.rfl
  | falseOfOriginal => exact Iff.rfl
  | otherCopy => exact Iff.rfl
  | tooWeak => exact Iff.rfl
  | leavesOut =>
    simp only [Reason.toRefined, RefinedReason.HoldsVia, Reason.HoldsVia]
    exact ⟨fun ⟨h0, _, hall⟩ => ⟨h0, hall⟩, fun ⟨h0, hall⟩ => ⟨h0, hdom, hall⟩⟩

/-- Global exact projection: whenever `ρ.input` is left-total (`∀ x₀, ∃ x, ρ.input x₀ x`),
`unrepresentedInput` never holds and `Reason.HoldsVia` coincides identically with
`RefinedReason.HoldsVia`. -/
theorem refined_iff_reason_of_leftTotal {ρ : Correspondence X₀ Y₀ X Y} (htot : ρ.LeftTotalInput)
    {T : List (Claim X Y)} {f : X₀ → Y₀} {m : X → Y} {x₀ : X₀} :
    (¬ RefinedReason.unrepresentedInput.HoldsVia ρ T f m x₀) ∧
    (∀ r : Reason, r.toRefined.HoldsVia ρ T f m x₀ ↔ r.HoldsVia ρ T f m x₀) :=
  ⟨not_unrepresentedInput_of_inputDom (htot x₀),
    fun r => refined_iff_reason_of_inputDom (htot x₀) r⟩

/-- Under `Correspondence.same`, `unrepresentedInput` is impossible and all five
remaining reasons recover `Reason.Holds`. -/
theorem refined_via_same {T : List (Claim X Y)} {f m : X → Y} {x : X} :
    (¬ RefinedReason.unrepresentedInput.HoldsVia Correspondence.same T f m x) ∧
    (∀ r : Reason, r.toRefined.HoldsVia Correspondence.same T f m x ↔ r.Holds T f m x) := by
  have htot : (Correspondence.same (X := X) (Y := Y)).LeftTotalInput := fun x => ⟨x, rfl⟩
  have ⟨hnu, hiff⟩ := refined_iff_reason_of_leftTotal htot (T := T) (f := f) (m := m) (x₀ := x)
  exact ⟨hnu, fun r => (hiff r).trans via_same⟩

/-- For a partial-decoder correspondence (`ρ.input = d.rel`), `unrepresentedInput`
holds precisely when `T ≠ []` and `d.decode x₀ = none` (outside the PER domain). -/
theorem refined_unrepresentedInput_iff_decode_none {d : PartialDecoder X₀ X}
    {ans : Y₀ → Y → Prop} {T : List (Claim X Y)} {f : X₀ → Y₀} {m : X → Y} {x₀ : X₀} :
    RefinedReason.unrepresentedInput.HoldsVia ⟨d.rel, ans⟩ T f m x₀ ↔
      T ≠ [] ∧ d.decode x₀ = none := by
  simp only [RefinedReason.HoldsVia, d.junk_iff_none]

/-- For a partial-decoder correspondence, `leavesOut` requires `x₀` to decode
into the PER domain (`d.decode x₀ = some x`) AND every claim to reject `(x, m x)`. -/
theorem refined_leavesOut_iff_decode_some {d : PartialDecoder X₀ X}
    {ans : Y₀ → Y → Prop} {T : List (Claim X Y)} {f : X₀ → Y₀} {m : X → Y} {x₀ : X₀} :
    RefinedReason.leavesOut.HoldsVia ⟨d.rel, ans⟩ T f m x₀ ↔
      T ≠ [] ∧ ∃ x, d.decode x₀ = some x ∧ ∀ t ∈ T, ¬ t.pre x (m x) := by
  constructor
  · rintro ⟨h0, ⟨x, hx⟩, hall⟩
    exact ⟨h0, x, hx, fun t ht => hall t ht x hx⟩
  · rintro ⟨h0, x, hx, hall⟩
    refine ⟨h0, ⟨x, hx⟩, fun t ht x' hx' => ?_⟩
    have heq : x' = x := d.functional hx' hx
    exact heq ▸ hall t ht

/-- For any Kappelmann `PartialGaloisConnection` correspondence (`ρ.input = G.galoisRel`),
`unrepresentedInput` holds precisely when `T ≠ []` and `¬ inDom G.L_le x₀` —
completely unconditionally (no reflexivity, symmetry, or retraction required). -/
theorem refined_unrepresentedInput_iff_not_inDom_galois
    {G : PartialGaloisConnection X₀ X} {ans : Y₀ → Y → Prop}
    {T : List (Claim X Y)} {f : X₀ → Y₀} {m : X → Y} {x₀ : X₀} :
    RefinedReason.unrepresentedInput.HoldsVia ⟨G.galoisRel, ans⟩ T f m x₀ ↔
      T ≠ [] ∧ ¬ inDom G.L_le x₀ := by
  simp only [RefinedReason.HoldsVia, G.dom_galoisRel_iff]

/-- For a Kappelmann `PartialGaloisConnection` correspondence, `leavesOut` holds
precisely when `T ≠ []`, `inDom G.L_le x₀` holds, and every claim excludes all
Galois-related model values `(x, m x)`. -/
theorem refined_leavesOut_iff_inDom_galois
    {G : PartialGaloisConnection X₀ X} {ans : Y₀ → Y → Prop}
    {T : List (Claim X Y)} {f : X₀ → Y₀} {m : X → Y} {x₀ : X₀} :
    RefinedReason.leavesOut.HoldsVia ⟨G.galoisRel, ans⟩ T f m x₀ ↔
      T ≠ [] ∧ inDom G.L_le x₀ ∧ ∀ t ∈ T, ∀ x, G.galoisRel x₀ x → ¬ t.pre x (m x) := by
  simp only [RefinedReason.HoldsVia, G.dom_galoisRel_iff]

/-- Non-redundancy (represented cases): at any represented discrepancy
(`ρ.input x₀ x`, `ρ.answer (f x₀) y`, `y ≠ m x`, `¬ ρ.answer (f x₀) (m x)`),
each of the five non-junk reasons can be realized as the sole holding reason. -/
theorem refined_none_redundant_represented {ρ : Correspondence X₀ Y₀ X Y}
    {f : X₀ → Y₀} {m : X → Y} {x₀ : X₀} {x : X} {y : Y}
    (hx : ρ.input x₀ x) (hy : ρ.answer (f x₀) y)
    (hne : y ≠ m x) (hmiss : ¬ ρ.answer (f x₀) (m x))
    (r : RefinedReason) (hr : r ≠ .unrepresentedInput) :
    ∃ T : List (Claim X Y),
      r.HoldsVia ρ T f m x₀ ∧ ∀ s : RefinedReason, s.HoldsVia ρ T f m x₀ → s = r := by
  cases r with
  | unrepresentedInput => exact absurd rfl hr
  | noTheorem =>
    refine ⟨[], rfl, fun s hs => ?_⟩
    cases s <;> simp [RefinedReason.HoldsVia] at hs
    rfl
  | falseOfOriginal =>
    refine ⟨[⟨fun _ _ => True, fun x' z => z = m x'⟩], ?_, fun s hs => ?_⟩
    · exact ⟨_, List.mem_cons_self .., x, y, hx, hy, trivial, hne⟩
    · cases s with
      | noTheorem => simp [RefinedReason.HoldsVia] at hs
      | unrepresentedInput => exact absurd ⟨x, hx⟩ hs.2
      | falseOfOriginal => rfl
      | otherCopy =>
        rcases hs with ⟨t, ht, x', _, _, hnot⟩
        simp only [List.mem_singleton] at ht; subst ht; exact absurd rfl hnot
      | leavesOut =>
        exact absurd trivial (hs.2.2 _ (List.mem_cons_self ..) x hx)
      | tooWeak =>
        exact absurd ⟨trivial, hne⟩ (hs.2.1 x y hx hy _ (List.mem_cons_self ..))
  | otherCopy =>
    refine ⟨[⟨fun _ _ => True, fun _ z => ρ.answer (f x₀) z⟩], ?_, fun s hs => ?_⟩
    · exact ⟨_, List.mem_cons_self .., x, hx, trivial, hmiss⟩
    · cases s with
      | noTheorem => simp [RefinedReason.HoldsVia] at hs
      | unrepresentedInput => exact absurd ⟨x, hx⟩ hs.2
      | falseOfOriginal =>
        rcases hs with ⟨t, ht, _, y', _, hy', _, hnot⟩
        simp only [List.mem_singleton] at ht; subst ht; exact absurd hy' hnot
      | otherCopy => rfl
      | leavesOut =>
        exact absurd trivial (hs.2.2 _ (List.mem_cons_self ..) x hx)
      | tooWeak =>
        exact absurd ⟨trivial, hmiss⟩ (hs.2.2 x hx _ (List.mem_cons_self ..))
  | leavesOut =>
    refine ⟨[⟨fun _ _ => False, fun _ _ => True⟩], ?_, fun s hs => ?_⟩
    · exact ⟨by simp, ⟨x, hx⟩, fun t ht _ _ hp => by
        simp only [List.mem_singleton] at ht; subst ht; exact hp⟩
    · cases s with
      | noTheorem => simp [RefinedReason.HoldsVia] at hs
      | unrepresentedInput => exact absurd ⟨x, hx⟩ hs.2
      | falseOfOriginal =>
        rcases hs with ⟨t, ht, _, _, _, _, hp, _⟩
        simp only [List.mem_singleton] at ht; subst ht; exact hp.elim
      | otherCopy =>
        rcases hs with ⟨t, ht, _, _, hp, _⟩
        simp only [List.mem_singleton] at ht; subst ht; exact hp.elim
      | leavesOut => rfl
      | tooWeak =>
        rcases hs.1 with ⟨t, ht, _, _, hp⟩
        simp only [List.mem_singleton] at ht; subst ht; exact hp.elim
  | tooWeak =>
    refine ⟨[⟨fun _ _ => True, fun _ _ => True⟩], ?_, fun s hs => ?_⟩
    · refine ⟨⟨_, List.mem_cons_self .., x, hx, trivial⟩, ?_, ?_⟩
      · intro _ _ _ _ t ht ⟨_, hnot⟩
        simp only [List.mem_singleton] at ht; subst ht; exact hnot trivial
      · intro _ _ t ht ⟨_, hnot⟩
        simp only [List.mem_singleton] at ht; subst ht; exact hnot trivial
    · cases s with
      | noTheorem => simp [RefinedReason.HoldsVia] at hs
      | unrepresentedInput => exact absurd ⟨x, hx⟩ hs.2
      | falseOfOriginal =>
        rcases hs with ⟨t, ht, _, _, _, _, _, hnot⟩
        simp only [List.mem_singleton] at ht; subst ht; exact absurd trivial hnot
      | otherCopy =>
        rcases hs with ⟨t, ht, _, _, _, hnot⟩
        simp only [List.mem_singleton] at ht; subst ht; exact absurd trivial hnot
      | leavesOut =>
        exact absurd trivial (hs.2.2 _ (List.mem_cons_self ..) x hx)
      | tooWeak => rfl

/-- Non-redundancy (`unrepresentedInput`): at any unrepresented concrete input
`x₀`, `unrepresentedInput` is realized as the sole holding reason. -/
theorem refined_unrepresentedInput_sole {ρ : Correspondence X₀ Y₀ X Y}
    {f : X₀ → Y₀} {m : X → Y} {x₀ : X₀} (hjunk : ρ.InputJunk x₀) :
    ∃ T : List (Claim X Y),
      RefinedReason.unrepresentedInput.HoldsVia ρ T f m x₀ ∧
      ∀ s : RefinedReason, s.HoldsVia ρ T f m x₀ → s = .unrepresentedInput := by
  have hu : RefinedReason.unrepresentedInput.HoldsVia ρ
      [⟨fun _ _ => True, fun _ _ => True⟩] f m x₀ := ⟨by simp, hjunk⟩
  exact ⟨[⟨fun _ _ => True, fun _ _ => True⟩], hu, fun s hs => unrepresentedInput_exclusive hu hs⟩

/-- Full 6-way non-redundancy: over any partial correspondence exhibiting an
unrepresented concrete input `x_junk` and a represented discrepancy `x_rep`,
every one of the six `RefinedReason` constructors is realizable as the sole
holding reason. -/
theorem refined_none_redundant {ρ : Correspondence X₀ Y₀ X Y}
    {f : X₀ → Y₀} {m : X → Y}
    {x_junk : X₀} (hjunk : ρ.InputJunk x_junk)
    {x_rep : X₀} {x : X} {y : Y}
    (hx : ρ.input x_rep x) (hy : ρ.answer (f x_rep) y)
    (hne : y ≠ m x) (hmiss : ¬ ρ.answer (f x_rep) (m x))
    (r : RefinedReason) :
    ∃ (x₀ : X₀) (T : List (Claim X Y)),
      r.HoldsVia ρ T f m x₀ ∧ ∀ s : RefinedReason, s.HoldsVia ρ T f m x₀ → s = r := by
  by_cases hr : r = .unrepresentedInput
  · subst hr
    obtain ⟨T, hT, huniq⟩ := refined_unrepresentedInput_sole (ρ := ρ) (f := f) (m := m) hjunk
    exact ⟨x_junk, T, hT, huniq⟩
  · obtain ⟨T, hT, huniq⟩ := refined_none_redundant_represented hx hy hne hmiss r hr
    exact ⟨x_rep, T, hT, huniq⟩

end RefinedCorrespondence

/-! ## Kripke world-indexed stateful simulation for multi-call traces -/

section KripkeSimulation

/-- Reflexive, transitive world ordering for Kripke-indexed simulation relations
(e.g., monotonically advancing chain slot, growing allocated-address set, or
accumulated compute budget). -/
class Preorder (W : Type u) where
  le : W → W → Prop
  le_refl : ∀ w, le w w
  le_trans : ∀ {w₁ w₂ w₃}, le w₁ w₂ → le w₂ w₃ → le w₁ w₃

instance : Preorder Nat where
  le := Nat.le
  le_refl := Nat.le_refl
  le_trans := Nat.le_trans

instance : Preorder Unit where
  le _ _ := True
  le_refl _ := trivial
  le_trans _ _ := trivial

instance {W₁ W₂ : Type u} [Preorder W₁] [Preorder W₂] : Preorder (W₁ × W₂) where
  le a b := Preorder.le a.1 b.1 ∧ Preorder.le a.2 b.2
  le_refl a := ⟨Preorder.le_refl a.1, Preorder.le_refl a.2⟩
  le_trans h₁ h₂ := ⟨Preorder.le_trans h₁.1 h₂.1, Preorder.le_trans h₁.2 h₂.2⟩

/-- Pointwise subset ordering on predicates (e.g., growing allocated-address sets). -/
instance {α : Type u} : Preorder (α → Prop) where
  le p q := ∀ a, p a → q a
  le_refl _ _ h := h
  le_trans h₁ h₂ a ha := h₂ a (h₁ a ha)

variable {W : Type} [Preorder W]
variable {S₀ O₀ V₀ S O V : Type}

/-- Execute a stateful transition function `step : S × O → S × V` over a list
of operations, returning the final state and the list of external observations. -/
def runObs (step : S × O → S × V) : S → List O → S × List V
  | s, [] => (s, [])
  | s, o :: os =>
    let res := step (s, o)
    let tail := runObs step res.1 os
    (tail.1, res.2 :: tail.2)

/-- State reached immediately before step `k` (and the final state for `k ≥ os.length`). -/
def stateAt (step : S × O → S × V) (s : S) (os : List O) : Nat → S
  | 0 => s
  | k + 1 =>
    match os with
    | [] => s
    | o :: rest => stateAt step (step (s, o)).1 rest k

theorem runObs_snd_length (step : S × O → S × V) (s : S) (os : List O) :
    (runObs step s os).2.length = os.length := by
  induction os generalizing s with
  | nil => rfl
  | cons o os ih => simp [runObs, ih]

theorem stateAt_length (step : S × O → S × V) (s : S) (os : List O) :
    stateAt step s os os.length = (runObs step s os).1 := by
  induction os generalizing s with
  | nil => rfl
  | cons o os ih => simp [stateAt, runObs, ih]

/-- Elementwise binary relation lifting over two lists of equal length. -/
inductive ListRel {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : ListRel R [] []
  | cons {a b as bs} : R a b → ListRel R as bs → ListRel R (a :: as) (b :: bs)

theorem ListRel.imp {α β : Type} {R S : α → β → Prop} {xs : List α} {ys : List β}
    (himp : ∀ {a b}, R a b → S a b) (h : ListRel R xs ys) : ListRel S xs ys := by
  induction h with
  | nil => exact .nil
  | cons hab _ ih => exact .cons (himp hab) ih

theorem ListRel.length_eq {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : ListRel R xs ys) : xs.length = ys.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem ListRel.of_getElem {α β : Type} {R : α → β → Prop}
    {xs : List α} {ys : List β} (hlen : xs.length = ys.length)
    (h : ∀ (k : Nat) (hk : k < xs.length), R xs[k] (ys[k]'(by omega))) :
    ListRel R xs ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact .nil
    | cons _ _ => cases hlen
  | cons x xs ih =>
    cases ys with
    | nil => cases hlen
    | cons y ys =>
      refine .cons (h 0 (Nat.zero_lt_succ _)) (ih (Nat.succ.inj hlen) fun k hk => ?_)
      exact h (k + 1) (Nat.succ_lt_succ hk)

theorem ListRel.getElem {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : ListRel R xs ys) (k : Nat) (hk : k < xs.length) :
    R xs[k] (ys[k]'(by rw [← h.length_eq]; exact hk)) := by
  induction h generalizing k with
  | nil => cases hk
  | cons hab _ ih =>
    cases k with
    | zero => exact hab
    | succ k' => exact ih k' (Nat.lt_of_succ_lt_succ hk)

theorem stateAt_succ (step : S × O → S × V) (s : S) (os : List O) (k : Nat) (hk : k < os.length) :
    stateAt step s os (k + 1) = (step (stateAt step s os k, os[k])).1 := by
  induction os generalizing s k with
  | nil => cases hk
  | cons o os ih =>
    cases k with
    | zero => simp [stateAt]
    | succ k' => exact ih (step (s, o)).1 k' (Nat.lt_of_succ_lt_succ hk)

theorem runObs_snd_getElem (step : S × O → S × V) (s : S) (os : List O) (k : Nat)
    (hk : k < os.length) :
    (runObs step s os).2[k]'(by rw [runObs_snd_length]; exact hk) =
      (step (stateAt step s os k, os[k])).2 := by
  induction os generalizing s k with
  | nil => cases hk
  | cons o os ih =>
    cases k with
    | zero => simp [runObs, stateAt]
    | succ k' => exact ih (step (s, o)).1 k' (Nat.lt_of_succ_lt_succ hk)

/-- Heterogeneous Kripke world-indexed simulation relation between an original
transition system `(S₀, O₀, V₀)` and a model transition system `(S, O, V)`. -/
structure KripkeRel (W : Type) [Preorder W] (S₀ O₀ V₀ S O V : Type) where
  sim : W → S₀ → S → Prop
  opRel : W → O₀ → O → Prop
  obsRel : W → V₀ → V → Prop
  sim_mono : ∀ {w w' s₀ s}, Preorder.le w w' → sim w s₀ s → sim w' s₀ s
  obsRel_mono : ∀ {w w' v₀ v}, Preorder.le w w' → obsRel w v₀ v → obsRel w' v₀ v

/-- Single-step `Correspondence` induced by `K` for a transition from world `w`
to future world `w'`: inputs are related `(state, op)` pairs at `w`, and answers
are related `(nextState, observation)` pairs at `w'`. -/
def KripkeRel.stepCorrespondence (K : KripkeRel W S₀ O₀ V₀ S O V) (w w' : W) :
    Correspondence (S₀ × O₀) (S₀ × V₀) (S × O) (S × V) where
  input := fun p q => K.sim w p.1 q.1 ∧ K.opRel w p.2 q.2
  answer := fun p q => K.sim w' p.1 q.1 ∧ K.obsRel w' p.2 q.2

/-- Relational (existential-world) single-step Kripke simulation. -/
def KripkeSim (K : KripkeRel W S₀ O₀ V₀ S O V)
    (f_step : S₀ × O₀ → S₀ × V₀) (m_step : S × O → S × V) : Prop :=
  ∀ w s₀ s o₀ o, K.sim w s₀ s → K.opRel w o₀ o →
    ∃ w', Preorder.le w w' ∧
      K.sim w' (f_step (s₀, o₀)).1 (m_step (s, o)).1 ∧
      K.obsRel w' (f_step (s₀, o₀)).2 (m_step (s, o)).2

/-- Relational Kripke Trace Transfer: if `(f_step, m_step)` satisfies `KripkeSim`
and `K.opRel` is monotone in `W`, then any pair of related operation traces
starting from `K.sim w₀ s₀ m₀` reaches a future world `w' ≥ w₀` where final
states simulate and all external observations agree at `w'`. -/
theorem kripke_sim_trace_transfer {K : KripkeRel W S₀ O₀ V₀ S O V}
    {f_step : S₀ × O₀ → S₀ × V₀} {m_step : S × O → S × V}
    (hsim : KripkeSim K f_step m_step)
    (hop_mono : ∀ {w w' o₀ o}, Preorder.le w w' → K.opRel w o₀ o → K.opRel w' o₀ o)
    {w₀ : W} {s₀ : S₀} {m₀ : S} (hinit : K.sim w₀ s₀ m₀)
    {os₀ : List O₀} {os : List O} (hops : ListRel (K.opRel w₀) os₀ os) :
    ∃ w', Preorder.le w₀ w' ∧
      K.sim w' (runObs f_step s₀ os₀).1 (runObs m_step m₀ os).1 ∧
      ListRel (K.obsRel w') (runObs f_step s₀ os₀).2 (runObs m_step m₀ os).2 := by
  induction os₀ generalizing w₀ s₀ m₀ os with
  | nil =>
    cases hops
    exact ⟨w₀, Preorder.le_refl w₀, hinit, .nil⟩
  | cons o₀ rest₀ ih =>
    cases hops with
    | cons hop hrest =>
      obtain ⟨w₁, hw₁, hs₁, hobs₁⟩ := hsim w₀ s₀ m₀ o₀ _ hinit hop
      have hrest₁ : ListRel (K.opRel w₁) rest₀ _ :=
        hrest.imp (fun h => hop_mono hw₁ h)
      obtain ⟨w₂, hw₂, hs₂, hobs₂⟩ := ih hs₁ hrest₁
      exact ⟨w₂, Preorder.le_trans hw₁ hw₂, hs₂, .cons (K.obsRel_mono hw₂ hobs₁) hobs₂⟩

/-- Explicit monotone world-advancement schedule for a transition system (e.g.
incrementing chain slot, unioning newly allocated addresses, or charging CU). -/
structure KripkeSchedule (W : Type) [Preorder W] (S₀ O₀ : Type) where
  advance : W → S₀ × O₀ → W
  advance_mono : ∀ w x, Preorder.le w (advance w x)

/-- World reached immediately before step `k` (and the final world for `k ≥ os₀.length`). -/
def worldAt (sched : KripkeSchedule W S₀ O₀) (f_step : S₀ × O₀ → S₀ × V₀)
    (w : W) (s₀ : S₀) (os₀ : List O₀) : Nat → W
  | 0 => w
  | k + 1 =>
    match os₀ with
    | [] => w
    | o₀ :: rest =>
      worldAt sched f_step (sched.advance w (s₀, o₀)) (f_step (s₀, o₀)).1 rest k

theorem worldAt_succ (sched : KripkeSchedule W S₀ O₀) (f_step : S₀ × O₀ → S₀ × V₀)
    (w : W) (s₀ : S₀) (os₀ : List O₀) (k : Nat) (hk : k < os₀.length) :
    worldAt sched f_step w s₀ os₀ (k + 1) =
      sched.advance (worldAt sched f_step w s₀ os₀ k) (stateAt f_step s₀ os₀ k, os₀[k]) := by
  induction os₀ generalizing w s₀ k with
  | nil => cases hk
  | cons o₀ rest ih =>
    cases k with
    | zero => simp [worldAt, stateAt]
    | succ k' => exact ih (sched.advance w (s₀, o₀)) (f_step (s₀, o₀)).1 k' (Nat.lt_of_succ_lt_succ hk)

theorem worldAt_step_le (sched : KripkeSchedule W S₀ O₀) (f_step : S₀ × O₀ → S₀ × V₀)
    (w : W) (s₀ : S₀) (os₀ : List O₀) (k : Nat) :
    Preorder.le (worldAt sched f_step w s₀ os₀ k) (worldAt sched f_step w s₀ os₀ (k + 1)) := by
  induction os₀ generalizing w s₀ k with
  | nil =>
    cases k <;> exact Preorder.le_refl w
  | cons o₀ rest ih =>
    cases k with
    | zero => simpa [worldAt] using sched.advance_mono w (s₀, o₀)
    | succ k' => exact ih (sched.advance w (s₀, o₀)) (f_step (s₀, o₀)).1 k'

theorem worldAt_mono (sched : KripkeSchedule W S₀ O₀) (f_step : S₀ × O₀ → S₀ × V₀)
    (w : W) (s₀ : S₀) (os₀ : List O₀) {i j : Nat} (hij : i ≤ j) :
    Preorder.le (worldAt sched f_step w s₀ os₀ i) (worldAt sched f_step w s₀ os₀ j) := by
  induction hij with
  | refl => exact Preorder.le_refl _
  | step _ ih => exact Preorder.le_trans ih (worldAt_step_le sched f_step w s₀ os₀ _)

theorem worldAt_ge_start (sched : KripkeSchedule W S₀ O₀) (f_step : S₀ × O₀ → S₀ × V₀)
    (w : W) (s₀ : S₀) (os₀ : List O₀) (k : Nat) :
    Preorder.le w (worldAt sched f_step w s₀ os₀ k) := by
  simpa [worldAt] using worldAt_mono sched f_step w s₀ os₀ (Nat.zero_le k)

/-- Step-by-step operation relation along a trace: each step `k` relates `os₀[k]`
and `os[k]` at that step's dynamic world `w_k` (allowing operations to refer to
resources allocated in earlier steps). -/
structure TraceOpsRelated (K : KripkeRel W S₀ O₀ V₀ S O V) (sched : KripkeSchedule W S₀ O₀)
    (f_step : S₀ × O₀ → S₀ × V₀) (w₀ : W) (s₀ : S₀) (os₀ : List O₀) (os : List O) : Prop where
  length_eq : os₀.length = os.length
  op_rel : ∀ (k : Nat) (hk : k < os₀.length),
    K.opRel (worldAt sched f_step w₀ s₀ os₀ k) os₀[k] (os[k]'(by omega))

/-- Schedule-indexed Kripke single-step simulation: every related `(state, op)`
at world `w` transitions to a related `(nextState, obs)` at `sched.advance w (s₀, o₀)`. -/
def KripkeTraceSim (K : KripkeRel W S₀ O₀ V₀ S O V) (sched : KripkeSchedule W S₀ O₀)
    (f_step : S₀ × O₀ → S₀ × V₀) (m_step : S × O → S × V) : Prop :=
  ∀ w s₀ s o₀ o,
    (K.stepCorrespondence w (sched.advance w (s₀, o₀))).input (s₀, o₀) (s, o) →
    (K.stepCorrespondence w (sched.advance w (s₀, o₀))).answer (f_step (s₀, o₀)) (m_step (s, o))

theorem KripkeTraceSim.toKripkeSim {K : KripkeRel W S₀ O₀ V₀ S O V}
    {sched : KripkeSchedule W S₀ O₀}
    {f_step : S₀ × O₀ → S₀ × V₀} {m_step : S × O → S × V}
    (h : KripkeTraceSim K sched f_step m_step) :
    KripkeSim K f_step m_step :=
  fun w s₀ s o₀ o hs ho =>
    let ⟨hs', hobs'⟩ := h w s₀ s o₀ o ⟨hs, ho⟩
    ⟨sched.advance w (s₀, o₀), sched.advance_mono w (s₀, o₀), hs', hobs'⟩

/-- Kripke Trace Transfer Theorem: if `(f_step, m_step)` satisfies `KripkeTraceSim`,
then every multi-step trace from `(w₀, s₀, m₀)` with `K.sim w₀ s₀ m₀` and
dynamically world-related operations preserves state simulation at every step
and agrees on all external observations (both at each step's world `w_{k+1}`
and uniformly at the final world `w_end ≥ w₀`). -/
theorem kripke_trace_transfer {K : KripkeRel W S₀ O₀ V₀ S O V}
    {sched : KripkeSchedule W S₀ O₀}
    {f_step : S₀ × O₀ → S₀ × V₀} {m_step : S × O → S × V}
    (hsim : KripkeTraceSim K sched f_step m_step)
    {w₀ : W} {s₀ : S₀} {m₀ : S} (hinit : K.sim w₀ s₀ m₀)
    {os₀ : List O₀} {os : List O}
    (hops : TraceOpsRelated K sched f_step w₀ s₀ os₀ os) :
    let wEnd := worldAt sched f_step w₀ s₀ os₀ os₀.length
    Preorder.le w₀ wEnd ∧
    K.sim wEnd (runObs f_step s₀ os₀).1 (runObs m_step m₀ os).1 ∧
    (∀ (k : Nat) (hk : k < os₀.length),
      K.obsRel (worldAt sched f_step w₀ s₀ os₀ (k + 1))
        ((runObs f_step s₀ os₀).2[k]'(by rw [runObs_snd_length]; exact hk))
        ((runObs m_step m₀ os).2[k]'(by rw [runObs_snd_length, ← hops.length_eq]; exact hk))) ∧
    ListRel (K.obsRel wEnd) (runObs f_step s₀ os₀).2 (runObs m_step m₀ os).2 := by
  have hstates : ∀ (k : Nat), k ≤ os₀.length →
      K.sim (worldAt sched f_step w₀ s₀ os₀ k)
        (stateAt f_step s₀ os₀ k) (stateAt m_step m₀ os k) := by
    intro k hk
    induction k with
    | zero => simpa [worldAt, stateAt] using hinit
    | succ k' ih =>
      have hk' : k' < os₀.length := Nat.lt_of_succ_le hk
      have hprev := ih (Nat.le_of_lt hk')
      have hop := hops.op_rel k' hk'
      rw [worldAt_succ sched f_step w₀ s₀ os₀ k' hk',
          stateAt_succ f_step s₀ os₀ k' hk',
          stateAt_succ m_step m₀ os k' (by have := hops.length_eq; omega)]
      exact (hsim _ _ _ _ _ ⟨hprev, hop⟩).1
  have hobs : ∀ (k : Nat) (hk : k < os₀.length),
      K.obsRel (worldAt sched f_step w₀ s₀ os₀ (k + 1))
        ((runObs f_step s₀ os₀).2[k]'(by rw [runObs_snd_length]; exact hk))
        ((runObs m_step m₀ os).2[k]'(by rw [runObs_snd_length, ← hops.length_eq]; exact hk)) := by
    intro k hk
    rw [runObs_snd_getElem f_step s₀ os₀ k hk,
        runObs_snd_getElem m_step m₀ os k (by have := hops.length_eq; omega),
        worldAt_succ sched f_step w₀ s₀ os₀ k hk]
    exact (hsim _ _ _ _ _ ⟨hstates k (Nat.le_of_lt hk), hops.op_rel k hk⟩).2
  refine ⟨worldAt_ge_start sched f_step w₀ s₀ os₀ os₀.length, ?_, hobs, ?_⟩
  · rw [← stateAt_length f_step s₀ os₀, ← stateAt_length m_step m₀ os, ← hops.length_eq]
    exact hstates os₀.length (Nat.le_refl _)
  · refine ListRel.of_getElem (by rw [runObs_snd_length, runObs_snd_length, hops.length_eq]) ?_
    intro k hk
    have hk' : k < os₀.length := by rw [runObs_snd_length] at hk; exact hk
    exact K.obsRel_mono (worldAt_mono sched f_step w₀ s₀ os₀ hk') (hobs k hk')

/-- Lifting per-step claim satisfaction + determination to full multi-step
Kripke trace agreement. -/
theorem kripke_trace_agree_of_claims {K : KripkeRel W S₀ O₀ V₀ S O V}
    {sched : KripkeSchedule W S₀ O₀}
    {f_step : S₀ × O₀ → S₀ × V₀} {m_step : S × O → S × V}
    {T : W → List (Claim (S × O) (S × V))} {eqv : (S × V) → (S × V) → Prop}
    (hstep : ∀ w s₀ s o₀ o,
      (K.stepCorrespondence w (sched.advance w (s₀, o₀))).input (s₀, o₀) (s, o) →
      ∃ y, (K.stepCorrespondence w (sched.advance w (s₀, o₀))).answer (f_step (s₀, o₀)) y ∧
        Allows (T w) (s, o) y ∧ Allows (T w) (s, o) (m_step (s, o)) ∧
        Determines (T w) eqv (s, o) ∧
        ∀ a b c, (K.stepCorrespondence w (sched.advance w (s₀, o₀))).answer a b →
          eqv b c → (K.stepCorrespondence w (sched.advance w (s₀, o₀))).answer a c)
    {w₀ : W} {s₀ : S₀} {m₀ : S} (hinit : K.sim w₀ s₀ m₀)
    {os₀ : List O₀} {os : List O}
    (hops : TraceOpsRelated K sched f_step w₀ s₀ os₀ os) :
    let wEnd := worldAt sched f_step w₀ s₀ os₀ os₀.length
    K.sim wEnd (runObs f_step s₀ os₀).1 (runObs m_step m₀ os).1 ∧
    ListRel (K.obsRel wEnd) (runObs f_step s₀ os₀).2 (runObs m_step m₀ os).2 := by
  have hsim : KripkeTraceSim K sched f_step m_step := by
    intro w s₀ s o₀ o hin
    obtain ⟨y, hrel, horig, hmod, hdet, hresp⟩ := hstep w s₀ s o₀ o hin
    exact agree_via hrel horig hmod hdet hresp
  have h := kripke_trace_transfer hsim hinit hops
  exact ⟨h.2.1, h.2.2.2⟩

/-- Witness returned by `kripke_first_divergence`: pinpoints the first step `k`
and future world `w_k ≥ w₀` where a multi-step trace diverges, together with
the exact `RefinedReason` classifying the single-step handler/claim failure. -/
structure FirstDivergence (K : KripkeRel W S₀ O₀ V₀ S O V) (sched : KripkeSchedule W S₀ O₀)
    (T : W → List (Claim (S × O) (S × V)))
    (f_step : S₀ × O₀ → S₀ × V₀) (m_step : S × O → S × V)
    (w₀ : W) (s₀ : S₀) (m₀ : S) (os₀ : List O₀) (os : List O) (hlen : os₀.length = os.length) where
  step : Nat
  step_lt : step < os₀.length
  world_ge : Preorder.le w₀ (worldAt sched f_step w₀ s₀ os₀ step)
  world_step_le : Preorder.le (worldAt sched f_step w₀ s₀ os₀ step)
    (worldAt sched f_step w₀ s₀ os₀ (step + 1))
  prefix_sim : ∀ (i : Nat), i < step →
    K.sim (worldAt sched f_step w₀ s₀ os₀ (i + 1))
      (stateAt f_step s₀ os₀ (i + 1)) (stateAt m_step m₀ os (i + 1))
  prefix_obs : ∀ (i : Nat) (hi : i < step),
    K.obsRel (worldAt sched f_step w₀ s₀ os₀ (i + 1))
      ((runObs f_step s₀ os₀).2[i]'(by rw [runObs_snd_length]; exact Nat.lt_trans hi step_lt))
      ((runObs m_step m₀ os).2[i]'(by rw [runObs_snd_length, ← hlen]; exact Nat.lt_trans hi step_lt))
  enter_sim : K.sim (worldAt sched f_step w₀ s₀ os₀ step)
    (stateAt f_step s₀ os₀ step) (stateAt m_step m₀ os step)
  step_diverges :
    ¬ (K.stepCorrespondence (worldAt sched f_step w₀ s₀ os₀ step)
        (worldAt sched f_step w₀ s₀ os₀ (step + 1))).answer
        (f_step (stateAt f_step s₀ os₀ step, os₀[step]))
        (m_step (stateAt m_step m₀ os step, os[step]'(by omega)))
  reason : RefinedReason
  reason_holds :
    reason.HoldsVia
      (K.stepCorrespondence (worldAt sched f_step w₀ s₀ os₀ step)
        (worldAt sched f_step w₀ s₀ os₀ (step + 1)))
      (T (worldAt sched f_step w₀ s₀ os₀ step))
      f_step m_step
      (stateAt f_step s₀ os₀ step, os₀[step])

private theorem find_first_divergence {K : KripkeRel W S₀ O₀ V₀ S O V}
    {sched : KripkeSchedule W S₀ O₀}
    {f_step : S₀ × O₀ → S₀ × V₀} {m_step : S × O → S × V}
    {w₀ : W} {s₀ : S₀} {m₀ : S} {os₀ : List O₀} {os : List O}
    (hlen : os₀.length = os.length) (hinit : K.sim w₀ s₀ m₀)
    (hdiv : ¬ K.sim (worldAt sched f_step w₀ s₀ os₀ os₀.length)
              (runObs f_step s₀ os₀).1 (runObs m_step m₀ os).1 ∨
            ¬ ListRel (K.obsRel (worldAt sched f_step w₀ s₀ os₀ os₀.length))
              (runObs f_step s₀ os₀).2 (runObs m_step m₀ os).2) :
    ∃ (k : Nat) (hk : k < os₀.length),
      (∀ (i : Nat), i < k →
        K.sim (worldAt sched f_step w₀ s₀ os₀ (i + 1))
          (stateAt f_step s₀ os₀ (i + 1)) (stateAt m_step m₀ os (i + 1))) ∧
      (∀ (i : Nat) (hi : i < k),
        K.obsRel (worldAt sched f_step w₀ s₀ os₀ (i + 1))
          ((runObs f_step s₀ os₀).2[i]'(by rw [runObs_snd_length]; exact Nat.lt_trans hi hk))
          ((runObs m_step m₀ os).2[i]'(by rw [runObs_snd_length, ← hlen]; exact Nat.lt_trans hi hk))) ∧
      K.sim (worldAt sched f_step w₀ s₀ os₀ k)
        (stateAt f_step s₀ os₀ k) (stateAt m_step m₀ os k) ∧
      ¬ (K.stepCorrespondence (worldAt sched f_step w₀ s₀ os₀ k)
          (worldAt sched f_step w₀ s₀ os₀ (k + 1))).answer
          (f_step (stateAt f_step s₀ os₀ k, os₀[k]))
          (m_step (stateAt m_step m₀ os k, os[k]'(by omega))) := by
  induction os₀ generalizing w₀ s₀ m₀ os with
  | nil =>
    cases os with
    | nil =>
      rcases hdiv with hns | hno
      · exact absurd hinit hns
      · exact absurd ListRel.nil hno
    | cons _ _ => cases hlen
  | cons o₀ rest₀ ih =>
    cases os with
    | nil => cases hlen
    | cons o rest =>
      let w₁ := sched.advance w₀ (s₀, o₀)
      let res₀ := f_step (s₀, o₀)
      let res := m_step (m₀, o)
      by_cases hhead : K.sim w₁ res₀.1 res.1 ∧ K.obsRel w₁ res₀.2 res.2
      · have hdiv_tail :
            ¬ K.sim (worldAt sched f_step w₁ res₀.1 rest₀ rest₀.length)
                (runObs f_step res₀.1 rest₀).1 (runObs m_step res.1 rest).1 ∨
            ¬ ListRel (K.obsRel (worldAt sched f_step w₁ res₀.1 rest₀ rest₀.length))
                (runObs f_step res₀.1 rest₀).2 (runObs m_step res.1 rest).2 := by
          by_cases hs : K.sim (worldAt sched f_step w₁ res₀.1 rest₀ rest₀.length)
              (runObs f_step res₀.1 rest₀).1 (runObs m_step res.1 rest).1
          · right
            intro hobs_tail
            rcases hdiv with hns | hno
            · exact hns hs
            · have hw_le : Preorder.le w₁ (worldAt sched f_step w₁ res₀.1 rest₀ rest₀.length) :=
                worldAt_ge_start sched f_step w₁ res₀.1 rest₀ rest₀.length
              exact hno (ListRel.cons (K.obsRel_mono hw_le hhead.2) hobs_tail)
          · exact Or.inl hs
        obtain ⟨k', hk', hps, hpo, henter, hbad⟩ :=
          ih (Nat.succ.inj hlen) hhead.1 hdiv_tail
        refine ⟨k' + 1, Nat.succ_lt_succ hk', ?_, ?_, henter, hbad⟩
        · intro i hi
          cases i with
          | zero => simpa [worldAt, stateAt] using hhead.1
          | succ i' => exact hps i' (Nat.lt_of_succ_lt_succ hi)
        · intro i hi
          cases i with
          | zero => simpa [worldAt, runObs] using hhead.2
          | succ i' => exact hpo i' (Nat.lt_of_succ_lt_succ hi)
      · refine ⟨0, Nat.zero_lt_succ _, fun i hi => absurd hi (Nat.not_lt_zero i),
          fun i hi => absurd hi (Nat.not_lt_zero i), hinit, ?_⟩
        simpa [KripkeRel.stepCorrespondence, worldAt, stateAt] using hhead

/-- Contrapositive First-Divergence Localization Theorem: any trace-level
discrepancy (either a broken final state simulation or a disagreeing external
observation) localizes to a first failing step `k < os₀.length` and future
world `w_k ≥ w₀` where `RefinedReason` classifies the exact single-step
handler/theorem failure over `K.stepCorrespondence w_k w_{k+1}`. -/
theorem kripke_first_divergence {K : KripkeRel W S₀ O₀ V₀ S O V}
    {sched : KripkeSchedule W S₀ O₀}
    (T : W → List (Claim (S × O) (S × V)))
    {f_step : S₀ × O₀ → S₀ × V₀} {m_step : S × O → S × V}
    {w₀ : W} {s₀ : S₀} {m₀ : S} {os₀ : List O₀} {os : List O}
    (hlen : os₀.length = os.length) (hinit : K.sim w₀ s₀ m₀)
    (hdiv : ¬ K.sim (worldAt sched f_step w₀ s₀ os₀ os₀.length)
              (runObs f_step s₀ os₀).1 (runObs m_step m₀ os).1 ∨
            ¬ ListRel (K.obsRel (worldAt sched f_step w₀ s₀ os₀ os₀.length))
              (runObs f_step s₀ os₀).2 (runObs m_step m₀ os).2) :
    Nonempty (FirstDivergence K sched T f_step m_step w₀ s₀ m₀ os₀ os hlen) := by
  obtain ⟨k, hk, hps, hpo, henter, hbad⟩ := find_first_divergence hlen hinit hdiv
  obtain ⟨r, hr⟩ := refined_exhaustive_via
    (K.stepCorrespondence (worldAt sched f_step w₀ s₀ os₀ k)
      (worldAt sched f_step w₀ s₀ os₀ (k + 1)))
    (T (worldAt sched f_step w₀ s₀ os₀ k))
    f_step m_step
    (stateAt f_step s₀ os₀ k, os₀[k])
  exact ⟨{
    step := k
    step_lt := hk
    world_ge := worldAt_ge_start sched f_step w₀ s₀ os₀ k
    world_step_le := worldAt_step_le sched f_step w₀ s₀ os₀ k
    prefix_sim := hps
    prefix_obs := hpo
    enter_sim := henter
    step_diverges := hbad
    reason := r
    reason_holds := hr
  }⟩

/-- If the localized first-divergence step has a represented operation
(`K.opRel w_k o₀_k o_k`), then `unrepresentedInput` is ruled out: the failure
must be one of the five represented theorem/handler reasons. -/
theorem kripke_first_divergence_represented {K : KripkeRel W S₀ O₀ V₀ S O V}
    {sched : KripkeSchedule W S₀ O₀} {T : W → List (Claim (S × O) (S × V))}
    {f_step : S₀ × O₀ → S₀ × V₀} {m_step : S × O → S × V}
    {w₀ : W} {s₀ : S₀} {m₀ : S} {os₀ : List O₀} {os : List O}
    {hlen : os₀.length = os.length}
    (d : FirstDivergence K sched T f_step m_step w₀ s₀ m₀ os₀ os hlen)
    (hop : K.opRel (worldAt sched f_step w₀ s₀ os₀ d.step)
      (os₀[d.step]'d.step_lt) (os[d.step]'(by have := d.step_lt; omega))) :
    d.reason ≠ .unrepresentedInput := by
  intro heq
  have hu := heq ▸ d.reason_holds
  exact hu.2 ⟨(stateAt m_step m₀ os d.step, os[d.step]'(by have := d.step_lt; omega)),
    d.enter_sim, hop⟩

/-- If the localized first-divergence step's concrete operation has NO model
counterpart at `w_k` (and `T w_k ≠ []`), then the localized reason is uniquely
`RefinedReason.unrepresentedInput`. -/
theorem kripke_first_divergence_unrepresented {K : KripkeRel W S₀ O₀ V₀ S O V}
    {sched : KripkeSchedule W S₀ O₀} {T : W → List (Claim (S × O) (S × V))}
    {f_step : S₀ × O₀ → S₀ × V₀} {m_step : S × O → S × V}
    {w₀ : W} {s₀ : S₀} {m₀ : S} {os₀ : List O₀} {os : List O}
    {hlen : os₀.length = os.length}
    (d : FirstDivergence K sched T f_step m_step w₀ s₀ m₀ os₀ os hlen)
    (hne : T (worldAt sched f_step w₀ s₀ os₀ d.step) ≠ [])
    (hjunk : ¬ ∃ o, K.opRel (worldAt sched f_step w₀ s₀ os₀ d.step) (os₀[d.step]'d.step_lt) o) :
    d.reason = .unrepresentedInput := by
  have hu : RefinedReason.unrepresentedInput.HoldsVia
      (K.stepCorrespondence (worldAt sched f_step w₀ s₀ os₀ d.step)
        (worldAt sched f_step w₀ s₀ os₀ (d.step + 1)))
      (T (worldAt sched f_step w₀ s₀ os₀ d.step))
      f_step m_step (stateAt f_step s₀ os₀ d.step, os₀[d.step]'d.step_lt) := by
    refine ⟨hne, ?_⟩
    rintro ⟨⟨_, o⟩, _, ho⟩
    exact hjunk ⟨o, ho⟩
  exact unrepresentedInput_exclusive hu d.reason_holds

/-- Degenerate `Unit`-world Kripke relation recovering homogeneous `Metatheory.Reachable`. -/
def KripkeRel.homogeneous (S O : Type) : KripkeRel Unit S O Unit S O Unit where
  sim _ := Eq
  opRel _ := Eq
  obsRel _ := Eq
  sim_mono _ h := h
  obsRel_mono _ h := h

theorem kripke_of_reachable {g : S × O → S} {s₀ : S} {os : List O} :
    (runObs (fun p => (g p, ())) s₀ os).1 = run g s₀ os := by
  induction os generalizing s₀ with
  | nil => rfl
  | cons o os ih => simp [runObs, run, ih]

end KripkeSimulation

end Metatheory

#print axioms Metatheory.exhaustive
#print axioms Metatheory.overlap
#print axioms Metatheory.none_redundant
#print axioms Metatheory.none_redundant_of_differ
#print axioms Metatheory.violation_is_difference
#print axioms Metatheory.agree_on_list_only
#print axioms Metatheory.GroupClaim.broken_iff
#print axioms Metatheory.group_exhaustive
#print axioms Metatheory.group_overlap
#print axioms Metatheory.toGroup_trueOf
#print axioms Metatheory.toGroup_observes
#print axioms Metatheory.toGroup_holds
#print axioms Metatheory.group_none_redundant
#print axioms Metatheory.roundTrip_observes
#print axioms Metatheory.monotone_observes
#print axioms Metatheory.reachable_iff
#print axioms Metatheory.invariant_trueOf
#print axioms Metatheory.invariant_observes
#print axioms Metatheory.exhaustive_via
#print axioms Metatheory.overlap_via
#print axioms Metatheory.via_same
#print axioms Metatheory.agree_via
#print axioms Metatheory.PartialDecoder.dom_iff_some
#print axioms Metatheory.PartialDecoder.junk_iff_none
#print axioms Metatheory.PartialRetraction.per_roundtrip
#print axioms Metatheory.PartialGaloisConnection.galoisRel_iff_right
#print axioms Metatheory.PartialGaloisConnection.unit
#print axioms Metatheory.PartialGaloisConnection.unit_galoisRel
#print axioms Metatheory.PartialGaloisConnection.counit
#print axioms Metatheory.PartialGaloisConnection.dom_galoisRel_iff
#print axioms Metatheory.PartialRetraction.toPartialGaloisEquiv
#print axioms Metatheory.PartialRetraction.toPartialGaloisEquiv_galoisRel_iff
#print axioms Metatheory.Correspondence.input_galois_adj
#print axioms Metatheory.refined_exhaustive_via
#print axioms Metatheory.refined_overlap_via
#print axioms Metatheory.unrepresentedInput_exclusive
#print axioms Metatheory.refined_broken_mono
#print axioms Metatheory.unrepresentedInput_mono
#print axioms Metatheory.leavesOut_via_iff_refined
#print axioms Metatheory.refined_toReason_holdsVia
#print axioms Metatheory.reason_holdsVia_iff_refined
#print axioms Metatheory.refined_iff_reason_of_inputDom
#print axioms Metatheory.refined_iff_reason_of_leftTotal
#print axioms Metatheory.refined_via_same
#print axioms Metatheory.refined_unrepresentedInput_iff_decode_none
#print axioms Metatheory.refined_leavesOut_iff_decode_some
#print axioms Metatheory.refined_unrepresentedInput_iff_not_inDom_galois
#print axioms Metatheory.refined_leavesOut_iff_inDom_galois
#print axioms Metatheory.refined_none_redundant_represented
#print axioms Metatheory.refined_unrepresentedInput_sole
#print axioms Metatheory.refined_none_redundant
#print axioms Metatheory.kripke_sim_trace_transfer
#print axioms Metatheory.kripke_trace_transfer
#print axioms Metatheory.kripke_trace_agree_of_claims
#print axioms Metatheory.kripke_first_divergence
#print axioms Metatheory.kripke_first_divergence_represented
#print axioms Metatheory.kripke_first_divergence_unrepresented
#print axioms Metatheory.kripke_of_reachable
