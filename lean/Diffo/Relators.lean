import Metatheory

/-!
# Compositional higher-order relator algebra for `Metatheory.Correspondence`

Builds a typeclass-driven binary relator hierarchy (`ValRel X₀ X`) over `Eq`,
`Prod`, `Sum`, `Option`, `Except`, `List`, `Array`, `Subtype` / refinement
predicates, quotients / PERs / partial decoders (`ByteArray` ↔ decoded record),
and higher-order functions (`ValRel.arr`).

Declaring leaf value relations (`RawSlotBytes ↔ ChainAcct`) automatically
synthesizes verified `Metatheory.Correspondence` instances, composes them across
curried `n`-ary handlers, pipelines, and container transformers, and transfers
`Metatheory.Reason.HoldsVia` and `Metatheory.RefinedReason.HoldsVia`
exhaustiveness, overlap, and left-total projection theorems.
-/

namespace Diffo

open Metatheory

/-! ## Explicit binary relation combinators -/

namespace Rel

/-- Identity relation on a single type. -/
abbrev eq {X : Type u} : X → X → Prop := Eq

/-- Product relator: both components are related. -/
def prod {A₀ : Type u₁} {A : Type v₁} {B₀ : Type u₂} {B : Type v₂}
    (R : A₀ → A → Prop) (S : B₀ → B → Prop) : A₀ × B₀ → A × B → Prop :=
  fun p q => R p.1 q.1 ∧ S p.2 q.2

/-- Disjoint-union (`Sum`) relator. -/
inductive sum {A₀ : Type u₁} {A : Type v₁} {B₀ : Type u₂} {B : Type v₂}
    (R : A₀ → A → Prop) (S : B₀ → B → Prop) : A₀ ⊕ B₀ → A ⊕ B → Prop
  | inl {a₀ a} : R a₀ a → sum R S (.inl a₀) (.inl a)
  | inr {b₀ b} : S b₀ b → sum R S (.inr b₀) (.inr b)

/-- `Option` relator. -/
inductive option {A₀ : Type u} {A : Type v} (R : A₀ → A → Prop) : Option A₀ → Option A → Prop
  | none : option R none none
  | some {a₀ a} : R a₀ a → option R (some a₀) (some a)

/-- `Except` relator (models Rust `Result<T, E>` ↔ Lean `Except E' T'`). -/
inductive except {ε₀ : Type u₁} {ε : Type v₁} {α₀ : Type u₂} {α : Type v₂}
    (E : ε₀ → ε → Prop) (R : α₀ → α → Prop) : Except ε₀ α₀ → Except ε α → Prop
  | error {e₀ e} : E e₀ e → except E R (.error e₀) (.error e)
  | ok {a₀ a} : R a₀ a → except E R (.ok a₀) (.ok a)

/-- `List` relator (elementwise `Metatheory.ListRel`). -/
abbrev list {A₀ A : Type} (R : A₀ → A → Prop) : List A₀ → List A → Prop :=
  Metatheory.ListRel R

/-- `Array` relator (elementwise over underlying lists). -/
def array {A₀ A : Type} (R : A₀ → A → Prop) (xs : Array A₀) (ys : Array A) : Prop :=
  Metatheory.ListRel R xs.toList ys.toList

theorem array_iff_size_get {A₀ A : Type} {R : A₀ → A → Prop} {xs : Array A₀} {ys : Array A} :
    Rel.array R xs ys ↔
      ∃ h : xs.size = ys.size, ∀ (i : Nat) (hi : i < xs.size), R xs[i] (ys[i]'(h ▸ hi)) := by
  constructor
  · intro h
    have hlen : xs.size = ys.size := by
      simpa [Array.length_toList] using h.length_eq
    refine ⟨hlen, fun i hi => ?_⟩
    have hi' : i < xs.toList.length := by simpa [Array.length_toList] using hi
    simpa [Array.getElem_toList] using h.getElem i hi'
  · rintro ⟨hsz, hget⟩
    refine Metatheory.ListRel.of_getElem (by simpa [Array.length_toList] using hsz) fun i hi => ?_
    have hi' : i < xs.size := by simpa [Array.length_toList] using hi
    simpa [Array.getElem_toList] using hget i hi'

/-- Two-sided `Subtype` relator comparing underlying values. -/
def subtype {X₀ : Type u} {X : Type v} (R : X₀ → X → Prop)
    {P₀ : X₀ → Prop} {P : X → Prop} (a : Subtype P₀) (b : Subtype P) : Prop :=
  R a.1 b.1

/-- Right-refined relator: relates concrete `X₀` to a refined model type `Subtype P`.
Concrete values whose counterpart fails `P` become unrepresented inputs. -/
def refineRight {X₀ : Type u} {X : Type v} (R : X₀ → X → Prop) (P : X → Prop)
    (x₀ : X₀) (b : Subtype P) : Prop :=
  R x₀ b.1

/-- Left-refined relator: relates refined concrete `Subtype P₀` to `X`. -/
def refineLeft {X₀ : Type u} {X : Type v} (R : X₀ → X → Prop) (P₀ : X₀ → Prop)
    (a : Subtype P₀) (x : X) : Prop :=
  R a.1 x

/-- Predicate-guarded relator: restricts both sides to well-formed invariants. -/
def guard {X₀ : Type u} {X : Type v} (R : X₀ → X → Prop)
    (P₀ : X₀ → Prop) (P : X → Prop) (x₀ : X₀) (x : X) : Prop :=
  P₀ x₀ ∧ P x ∧ R x₀ x

/-- Lift a relation invariant under `r` on the left to `Quot r`. -/
def quotLeft {X₀ : Type u} {X : Type v} (R : X₀ → X → Prop) {r : X₀ → X₀ → Prop}
    (hresp : ∀ a b x, r a b → (R a x ↔ R b x)) (q : Quot r) (x : X) : Prop :=
  Quot.lift (fun a => R a x) (fun a b hab => propext (hresp a b x hab)) q

/-- Lift a relation invariant under `r` on the right to `Quot r`. -/
def quotRight {X₀ : Type u} {X : Type v} (R : X₀ → X → Prop) {r : X → X → Prop}
    (hresp : ∀ x₀ a b, r a b → (R x₀ a ↔ R x₀ b)) (x₀ : X₀) (q : Quot r) : Prop :=
  Quot.lift (fun a => R x₀ a) (fun a b hab => propext (hresp x₀ a b hab)) q

/-- Lift a relation respecting setoid equivalences on both sides to `Quotient`. -/
def quotient {X₀ : Type u} {X : Type v} [s₀ : Setoid X₀] [s : Setoid X]
    (R : X₀ → X → Prop)
    (hresp : ∀ a₀ b₀ a b, s₀.r a₀ b₀ → s.r a b → (R a₀ a ↔ R b₀ b))
    (q₀ : Quotient s₀) (q : Quotient s) : Prop :=
  Quotient.lift₂ R (fun a₀ a b₀ b h₀ h => propext (hresp a₀ b₀ a b h₀ h)) q₀ q

/-- Setoid induced by a `PER` on its well-formed domain `{ x // p.dom x }`. -/
def perDomSetoid {α : Type u} (p : PER α) : Setoid { x : α // p.dom x } where
  r a b := p.rel a.1 b.1
  iseqv :=
    { refl := fun a => a.2
      symm := fun h => p.symm h
      trans := fun h₁ h₂ => p.trans h₁ h₂ }

/-- Canonical relation between concrete `X₀` and the PER quotient of its well-formed domain.
Every `x₀` in `p.dom` relates to its equivalence class `⟦⟨x₀, h⟩⟧`; junk elements
outside `p.dom` have no representative in the quotient. -/
def perQuotient {X₀ : Type u} (p : PER X₀) (x₀ : X₀)
    (q : @Quotient { x : X₀ // p.dom x } (perDomSetoid p)) : Prop :=
  ∃ (h : p.dom x₀), q = @Quotient.mk _ (perDomSetoid p) ⟨x₀, h⟩

theorem perQuotient_dom_iff {X₀ : Type u} (p : PER X₀) (x₀ : X₀) :
    (∃ q, perQuotient p x₀ q) ↔ p.dom x₀ :=
  ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨Quotient.mk (perDomSetoid p) ⟨x₀, h⟩, h, rfl⟩⟩

theorem perQuotient_eq_iff {X₀ : Type u} (p : PER X₀) {a b : X₀}
    {q : @Quotient { x : X₀ // p.dom x } (perDomSetoid p)}
    (ha : perQuotient p a q) (hb : perQuotient p b q) : p.rel a b := by
  obtain ⟨hda, rfl⟩ := ha
  obtain ⟨hdb, hq⟩ := hb
  exact @Quotient.exact _ (perDomSetoid p) ⟨a, hda⟩ ⟨b, hdb⟩ hq

/-- Higher-order function relator: related inputs map to related outputs. -/
def arr {X₀ : Type u₁} {X : Type v₁} {Y₀ : Type u₂} {Y : Type v₂}
    (R_in : X₀ → X → Prop) (R_out : Y₀ → Y → Prop) : (X₀ → Y₀) → (X → Y) → Prop :=
  fun f m => ∀ x₀ x, R_in x₀ x → R_out (f x₀) (m x)

/-- Relational composition. -/
def comp {A : Type u₁} {B : Type u₂} {C : Type u₃}
    (R : A → B → Prop) (S : B → C → Prop) (a : A) (c : C) : Prop :=
  ∃ b, R a b ∧ S b c

/-- Relational converse. -/
def conv {A : Type u} {B : Type v} (R : A → B → Prop) (b : B) (a : A) : Prop :=
  R a b

/-- Concrete values with at least one representative under `R`. -/
def Dom {X₀ : Type u} {X : Type v} (R : X₀ → X → Prop) (x₀ : X₀) : Prop :=
  ∃ x, R x₀ x

/-- Concrete values with no representative under `R` (representation junk). -/
def Junk {X₀ : Type u} {X : Type v} (R : X₀ → X → Prop) (x₀ : X₀) : Prop :=
  ¬ ∃ x, R x₀ x

/-- Every concrete value has at least one model representative. -/
def LeftTotal {X₀ : Type u} {X : Type v} (R : X₀ → X → Prop) : Prop :=
  ∀ x₀, ∃ x, R x₀ x

/-- Every concrete value has at most one model representative. -/
def Functional {X₀ : Type u} {X : Type v} (R : X₀ → X → Prop) : Prop :=
  ∀ x₀ x₁ x₂, R x₀ x₁ → R x₀ x₂ → x₁ = x₂

/-- Difunctional (zig-zag closed) relation: induces a PER on `X₀`. -/
def Difunctional {X₀ : Type u} {X : Type v} (R : X₀ → X → Prop) : Prop :=
  ∀ a b c d, R a c → R b c → R b d → R a d

theorem difunctional_of_functional {X₀ : Type u} {X : Type v} {R : X₀ → X → Prop}
    (hf : Functional R) : Difunctional R := by
  intro a b c d hac hbc hbd
  have hcd : c = d := hf b c d hbc hbd
  exact hcd ▸ hac

/-- PER induced on `X₀` by a difunctional relation `R : X₀ → X → Prop`. -/
def inducedPER {X₀ : Type u} {X : Type v} (R : X₀ → X → Prop) (hd : Difunctional R) : PER X₀ where
  rel a b := ∃ x, R a x ∧ R b x
  symm := fun ⟨x, ha, hb⟩ => ⟨x, hb, ha⟩
  trans := fun {a b _} ⟨x, ha, hb⟩ ⟨y, hb', hc⟩ => ⟨y, hd a b x y ha hb hb', hc⟩

theorem inducedPER_dom_iff {X₀ : Type u} {X : Type v} (R : X₀ → X → Prop)
    (hd : Difunctional R) (x₀ : X₀) :
    (inducedPER R hd).dom x₀ ↔ Dom R x₀ :=
  ⟨fun ⟨x, hx, _⟩ => ⟨x, hx⟩, fun ⟨x, hx⟩ => ⟨x, hx, hx⟩⟩

/-- Multi-argument domain decomposition: a pair is represented iff both components are. -/
theorem prod_dom_iff {A₀ : Type u₁} {A : Type v₁} {B₀ : Type u₂} {B : Type v₂}
    {R : A₀ → A → Prop} {S : B₀ → B → Prop} {a₀ : A₀} {b₀ : B₀} :
    Dom (Rel.prod R S) (a₀, b₀) ↔ Dom R a₀ ∧ Dom S b₀ :=
  ⟨fun ⟨⟨a, b⟩, ha, hb⟩ => ⟨⟨a, ha⟩, ⟨b, hb⟩⟩, fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ => ⟨(a, b), ha, hb⟩⟩

/-- Multi-argument junk localization: a pair is unrepresented iff at least one
argument is unrepresented. -/
theorem prod_junk_iff {A₀ : Type u₁} {A : Type v₁} {B₀ : Type u₂} {B : Type v₂}
    {R : A₀ → A → Prop} {S : B₀ → B → Prop} {a₀ : A₀} {b₀ : B₀} :
    Junk (Rel.prod R S) (a₀, b₀) ↔ Junk R a₀ ∨ Junk S b₀ := by
  constructor
  · intro hj
    by_cases ha : Dom R a₀
    · right
      intro hb
      exact hj (prod_dom_iff.mpr ⟨ha, hb⟩)
    · exact Or.inl ha
  · rintro (hja | hjb) hdom
    · exact hja (prod_dom_iff.mp hdom).1
    · exact hjb (prod_dom_iff.mp hdom).2

end Rel

/-- Partial Galois codec between raw bytes (`ByteArray`) and a decoded model record `X`. -/
abbrev ByteCodec (X : Type) := PartialGalois ByteArray X

/-! ## Typeclass-driven `ValRel` hierarchy -/

/-- Canonical binary representation relation between an original type `X₀` and
a model type `X`. -/
class ValRel (X₀ : Type) (X : Type) where
  rel : X₀ → X → Prop

/-- Higher-order function relator alias exposed directly under `ValRel`. -/
abbrev ValRel.arr {X₀ X Y₀ Y : Type}
    (R_in : X₀ → X → Prop) (R_out : Y₀ → Y → Prop) : (X₀ → Y₀) → (X → Y) → Prop :=
  Rel.arr R_in R_out

/-- Construct a `ValRel` from a `PartialDecoder` (raw concrete input → optional model value). -/
@[instance_reducible]
def ValRel.ofDecoder {X₀ X : Type} (d : PartialDecoder X₀ X) : ValRel X₀ X :=
  ⟨d.rel⟩

/-- Construct a `ValRel` from a `PartialGalois` / `ByteCodec`. -/
@[instance_reducible]
def ValRel.ofGalois {X₀ X : Type} (g : PartialGalois X₀ X) : ValRel X₀ X :=
  ⟨g.rel⟩

/-- Construct a `ValRel` from a `PER` into its well-formed quotient. -/
@[instance_reducible]
def ValRel.ofPER {X₀ : Type} (p : PER X₀) :
    ValRel X₀ (@Quotient { x : X₀ // p.dom x } (Rel.perDomSetoid p)) :=
  ⟨Rel.perQuotient p⟩

instance (priority := low) instValRelEq {X : Type} : ValRel X X :=
  ⟨Eq⟩

instance instValRelProd {A₀ A B₀ B : Type} [ValRel A₀ A] [ValRel B₀ B] :
    ValRel (A₀ × B₀) (A × B) :=
  ⟨Rel.prod ValRel.rel ValRel.rel⟩

instance instValRelSum {A₀ A B₀ B : Type} [ValRel A₀ A] [ValRel B₀ B] :
    ValRel (A₀ ⊕ B₀) (A ⊕ B) :=
  ⟨Rel.sum ValRel.rel ValRel.rel⟩

instance instValRelOption {A₀ A : Type} [ValRel A₀ A] :
    ValRel (Option A₀) (Option A) :=
  ⟨Rel.option ValRel.rel⟩

instance instValRelExcept {ε₀ ε α₀ α : Type} [ValRel ε₀ ε] [ValRel α₀ α] :
    ValRel (Except ε₀ α₀) (Except ε α) :=
  ⟨Rel.except ValRel.rel ValRel.rel⟩

instance instValRelList {A₀ A : Type} [ValRel A₀ A] :
    ValRel (List A₀) (List A) :=
  ⟨Rel.list ValRel.rel⟩

instance instValRelArray {A₀ A : Type} [ValRel A₀ A] :
    ValRel (Array A₀) (Array A) :=
  ⟨Rel.array ValRel.rel⟩

instance instValRelSubtype {X₀ X : Type} [ValRel X₀ X] {P₀ : X₀ → Prop} {P : X → Prop} :
    ValRel (Subtype P₀) (Subtype P) :=
  ⟨Rel.subtype ValRel.rel⟩

instance (priority := default - 10) instValRelRefineRight {X₀ X : Type} [ValRel X₀ X]
    {P : X → Prop} : ValRel X₀ (Subtype P) :=
  ⟨Rel.refineRight ValRel.rel P⟩

instance (priority := default - 10) instValRelRefineLeft {X₀ X : Type} [ValRel X₀ X]
    {P₀ : X₀ → Prop} : ValRel (Subtype P₀) X :=
  ⟨Rel.refineLeft ValRel.rel P₀⟩

instance instValRelFun {X₀ X Y₀ Y : Type} [ValRel X₀ X] [ValRel Y₀ Y] :
    ValRel (X₀ → Y₀) (X → Y) :=
  ⟨ValRel.arr ValRel.rel ValRel.rel⟩

/-! ## Compositional left-totality and functionality typeclasses -/

/-- Witness that `ValRel.rel` on `(X₀, X)` is left-total (no representation junk). -/
class LeftTotalValRel (X₀ X : Type) [ValRel X₀ X] : Prop where
  leftTotal : Rel.LeftTotal (ValRel.rel (X₀ := X₀) (X := X))

/-- Witness that `ValRel.rel` on `(X₀, X)` is functional (at most one model value per input). -/
class FunctionalValRel (X₀ X : Type) [ValRel X₀ X] : Prop where
  functional : Rel.Functional (ValRel.rel (X₀ := X₀) (X := X))

instance (priority := low) instLeftTotalEq {X : Type} : LeftTotalValRel X X :=
  ⟨fun x => ⟨x, rfl⟩⟩

instance instLeftTotalProd {A₀ A B₀ B : Type} [ValRel A₀ A] [ValRel B₀ B]
    [LeftTotalValRel A₀ A] [LeftTotalValRel B₀ B] : LeftTotalValRel (A₀ × B₀) (A × B) where
  leftTotal := fun ⟨a₀, b₀⟩ =>
    let ⟨a, ha⟩ := LeftTotalValRel.leftTotal (X₀ := A₀) (X := A) a₀
    let ⟨b, hb⟩ := LeftTotalValRel.leftTotal (X₀ := B₀) (X := B) b₀
    ⟨(a, b), ha, hb⟩

instance instLeftTotalSum {A₀ A B₀ B : Type} [ValRel A₀ A] [ValRel B₀ B]
    [LeftTotalValRel A₀ A] [LeftTotalValRel B₀ B] : LeftTotalValRel (A₀ ⊕ B₀) (A ⊕ B) where
  leftTotal
    | .inl a₀ =>
      let ⟨a, ha⟩ := LeftTotalValRel.leftTotal (X₀ := A₀) (X := A) a₀
      ⟨.inl a, .inl ha⟩
    | .inr b₀ =>
      let ⟨b, hb⟩ := LeftTotalValRel.leftTotal (X₀ := B₀) (X := B) b₀
      ⟨.inr b, .inr hb⟩

instance instLeftTotalOption {A₀ A : Type} [ValRel A₀ A] [LeftTotalValRel A₀ A] :
    LeftTotalValRel (Option A₀) (Option A) where
  leftTotal
    | none => ⟨none, .none⟩
    | some a₀ =>
      let ⟨a, ha⟩ := LeftTotalValRel.leftTotal (X₀ := A₀) (X := A) a₀
      ⟨some a, .some ha⟩

instance instLeftTotalExcept {ε₀ ε α₀ α : Type} [ValRel ε₀ ε] [ValRel α₀ α]
    [LeftTotalValRel ε₀ ε] [LeftTotalValRel α₀ α] :
    LeftTotalValRel (Except ε₀ α₀) (Except ε α) where
  leftTotal
    | .error e₀ =>
      let ⟨e, he⟩ := LeftTotalValRel.leftTotal (X₀ := ε₀) (X := ε) e₀
      ⟨.error e, .error he⟩
    | .ok a₀ =>
      let ⟨a, ha⟩ := LeftTotalValRel.leftTotal (X₀ := α₀) (X := α) a₀
      ⟨.ok a, .ok ha⟩

instance instLeftTotalList {A₀ A : Type} [ValRel A₀ A] [LeftTotalValRel A₀ A] :
    LeftTotalValRel (List A₀) (List A) where
  leftTotal xs := by
    induction xs with
    | nil => exact ⟨[], .nil⟩
    | cons a₀ rest ih =>
      obtain ⟨a, ha⟩ := LeftTotalValRel.leftTotal (X₀ := A₀) (X := A) a₀
      obtain ⟨ys, hys⟩ := ih
      exact ⟨a :: ys, .cons ha hys⟩

instance instLeftTotalArray {A₀ A : Type} [ValRel A₀ A] [LeftTotalValRel A₀ A] :
    LeftTotalValRel (Array A₀) (Array A) where
  leftTotal xs := by
    obtain ⟨ys, hys⟩ := LeftTotalValRel.leftTotal (X₀ := List A₀) (X := List A) xs.toList
    exact ⟨ys.toArray, by simpa [ValRel.rel, Rel.array] using hys⟩

instance (priority := low) instFunctionalEq {X : Type} : FunctionalValRel X X :=
  ⟨fun _ _ _ h₁ h₂ => h₁.symm.trans h₂⟩

instance instFunctionalProd {A₀ A B₀ B : Type} [ValRel A₀ A] [ValRel B₀ B]
    [FunctionalValRel A₀ A] [FunctionalValRel B₀ B] : FunctionalValRel (A₀ × B₀) (A × B) where
  functional := fun ⟨a₀, b₀⟩ ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ⟨ha₁, hb₁⟩ ⟨ha₂, hb₂⟩ => by
    have ha := FunctionalValRel.functional a₀ a₁ a₂ ha₁ ha₂
    have hb := FunctionalValRel.functional b₀ b₁ b₂ hb₁ hb₂
    subst ha; subst hb; rfl

instance instFunctionalSum {A₀ A B₀ B : Type} [ValRel A₀ A] [ValRel B₀ B]
    [FunctionalValRel A₀ A] [FunctionalValRel B₀ B] : FunctionalValRel (A₀ ⊕ B₀) (A ⊕ B) where
  functional x₀ x₁ x₂ h₁ h₂ := by
    cases h₁ with
    | inl ha₁ =>
      cases h₂ with
      | inl ha₂ => exact congrArg Sum.inl (FunctionalValRel.functional _ _ _ ha₁ ha₂)
    | inr hb₁ =>
      cases h₂ with
      | inr hb₂ => exact congrArg Sum.inr (FunctionalValRel.functional _ _ _ hb₁ hb₂)

instance instFunctionalOption {A₀ A : Type} [ValRel A₀ A] [FunctionalValRel A₀ A] :
    FunctionalValRel (Option A₀) (Option A) where
  functional x₀ x₁ x₂ h₁ h₂ := by
    cases h₁ with
    | none => cases h₂; rfl
    | some ha₁ =>
      cases h₂ with
      | some ha₂ => exact congrArg Option.some (FunctionalValRel.functional _ _ _ ha₁ ha₂)

instance instFunctionalExcept {ε₀ ε α₀ α : Type} [ValRel ε₀ ε] [ValRel α₀ α]
    [FunctionalValRel ε₀ ε] [FunctionalValRel α₀ α] :
    FunctionalValRel (Except ε₀ α₀) (Except ε α) where
  functional x₀ x₁ x₂ h₁ h₂ := by
    cases h₁ with
    | error he₁ =>
      cases h₂ with
      | error he₂ => exact congrArg Except.error (FunctionalValRel.functional _ _ _ he₁ he₂)
    | ok ha₁ =>
      cases h₂ with
      | ok ha₂ => exact congrArg Except.ok (FunctionalValRel.functional _ _ _ ha₁ ha₂)

instance instFunctionalList {A₀ A : Type} [ValRel A₀ A] [FunctionalValRel A₀ A] :
    FunctionalValRel (List A₀) (List A) where
  functional xs ys₁ ys₂ h₁ h₂ := by
    induction h₁ generalizing ys₂ with
    | nil => cases h₂; rfl
    | cons ha₁ _ ih =>
      cases h₂ with
      | cons ha₂ hrest =>
        rw [FunctionalValRel.functional _ _ _ ha₁ ha₂, ih _ hrest]

instance instFunctionalArray {A₀ A : Type} [ValRel A₀ A] [FunctionalValRel A₀ A] :
    FunctionalValRel (Array A₀) (Array A) where
  functional xs ys₁ ys₂ h₁ h₂ := by
    have hl : ys₁.toList = ys₂.toList :=
      FunctionalValRel.functional (X₀ := List A₀) (X := List A) xs.toList ys₁.toList ys₂.toList h₁ h₂
    exact Array.ext' hl

/-! ## Typeclass-synthesized `Correspondence` and higher-order composition -/

/-- Automatically synthesize a `Metatheory.Correspondence` from `ValRel` instances. -/
def correspondenceOf (X₀ Y₀ X Y : Type) [ValRel X₀ X] [ValRel Y₀ Y] :
    Correspondence X₀ Y₀ X Y where
  input := ValRel.rel
  answer := ValRel.rel

/-- `(f, m)` preserves correspondence `ρ` iff it satisfies `ValRel.arr ρ.input ρ.answer`. -/
def _root_.Metatheory.Correspondence.Preserves {X₀ Y₀ X Y : Type}
    (ρ : Correspondence X₀ Y₀ X Y) (f : X₀ → Y₀) (m : X → Y) : Prop :=
  ValRel.arr ρ.input ρ.answer f m

/-- Identity correspondence for a relation `R`. -/
def _root_.Metatheory.Correspondence.ofRel {X₀ X : Type} (R : X₀ → X → Prop) :
    Correspondence X₀ X₀ X X :=
  ⟨R, R⟩

/-- Pipeline composition of two correspondences. -/
def _root_.Metatheory.Correspondence.comp {X₀ Y₀ Z₀ X Y Z : Type}
    (ρ₁ : Correspondence X₀ Y₀ X Y) (ρ₂ : Correspondence Y₀ Z₀ Y Z) :
    Correspondence X₀ Z₀ X Z :=
  ⟨ρ₁.input, ρ₂.answer⟩

/-- Parallel product of two correspondences. -/
def _root_.Metatheory.Correspondence.prod {A₀ B₀ C₀ D₀ A B C D : Type}
    (ρ₁ : Correspondence A₀ B₀ A B) (ρ₂ : Correspondence C₀ D₀ C D) :
    Correspondence (A₀ × C₀) (B₀ × D₀) (A × C) (B × D) :=
  ⟨Rel.prod ρ₁.input ρ₂.input, Rel.prod ρ₁.answer ρ₂.answer⟩

/-! ### Higher-order combinator / Reader-applicative laws for `ValRel.arr` -/

theorem arr_id {X₀ X : Type} (R : X₀ → X → Prop) :
    ValRel.arr R R id id :=
  fun _ _ h => h

theorem arr_const {A₀ A B₀ B : Type} (R_A : A₀ → A → Prop) (R_B : B₀ → B → Prop) :
    ValRel.arr R_B (ValRel.arr R_A R_B) (fun b _ => b) (fun b _ => b) :=
  fun _ _ hb _ _ _ => hb

theorem arr_ap {A₀ A B₀ B C₀ C : Type}
    (R_A : A₀ → A → Prop) (R_B : B₀ → B → Prop) (R_C : C₀ → C → Prop) :
    ValRel.arr (ValRel.arr R_A (ValRel.arr R_B R_C))
      (ValRel.arr (ValRel.arr R_A R_B) (ValRel.arr R_A R_C))
      (fun f g a => f a (g a)) (fun f g a => f a (g a)) :=
  fun _ _ hf _ _ hg a₀ a ha => hf a₀ a ha _ _ (hg a₀ a ha)

theorem arr_comp {A₀ A B₀ B C₀ C : Type}
    (R_A : A₀ → A → Prop) (R_B : B₀ → B → Prop) (R_C : C₀ → C → Prop) :
    ValRel.arr (ValRel.arr R_B R_C) (ValRel.arr (ValRel.arr R_A R_B) (ValRel.arr R_A R_C))
      Function.comp Function.comp :=
  fun _ _ hg _ _ hf a₀ a ha => hg _ _ (hf a₀ a ha)

/-! ### Pipeline composition -/

/-- Pipeline composition law: if `(f₁, m₁)` preserves `ρ₁`, `(f₂, m₂)` preserves
`ρ₂`, and `ρ₁.answer` entails `ρ₂.input`, then `(f₂ ∘ f₁, m₂ ∘ m₁)` preserves
`ρ₁.comp ρ₂`. -/
theorem compose_correspondence {X₀ Y₀ Z₀ X Y Z : Type}
    {ρ₁ : Correspondence X₀ Y₀ X Y} {ρ₂ : Correspondence Y₀ Z₀ Y Z}
    {f₁ : X₀ → Y₀} {m₁ : X → Y} {f₂ : Y₀ → Z₀} {m₂ : Y → Z}
    (hmid : ∀ y₀ y, ρ₁.answer y₀ y → ρ₂.input y₀ y)
    (h₁ : ρ₁.Preserves f₁ m₁) (h₂ : ρ₂.Preserves f₂ m₂) :
    (ρ₁.comp ρ₂).Preserves (f₂ ∘ f₁) (m₂ ∘ m₁) :=
  fun x₀ x hx => h₂ _ _ (hmid _ _ (h₁ x₀ x hx))

/-- Typeclass-synthesized pipeline composition. -/
theorem valRel_compose_correspondence {X₀ Y₀ Z₀ X Y Z : Type}
    [ValRel X₀ X] [ValRel Y₀ Y] [ValRel Z₀ Z]
    {f₁ : X₀ → Y₀} {m₁ : X → Y} {f₂ : Y₀ → Z₀} {m₂ : Y → Z}
    (h₁ : (correspondenceOf X₀ Y₀ X Y).Preserves f₁ m₁)
    (h₂ : (correspondenceOf Y₀ Z₀ Y Z).Preserves f₂ m₂) :
    (correspondenceOf X₀ Z₀ X Z).Preserves (f₂ ∘ f₁) (m₂ ∘ m₁) :=
  compose_correspondence (fun _ _ h => h) h₁ h₂

/-! ### Curried `n`-ary function correspondences -/

/-- Currying equivalence for 2-argument handlers: higher-order curried preservation
is equivalent to uncurried `Correspondence` preservation over `Rel.prod`. -/
theorem curry_correspondence {A₀ A B₀ B Y₀ Y : Type}
    {R_A : A₀ → A → Prop} {R_B : B₀ → B → Prop} {R_Y : Y₀ → Y → Prop}
    {f : A₀ → B₀ → Y₀} {m : A → B → Y} :
    ValRel.arr R_A (ValRel.arr R_B R_Y) f m ↔
      (⟨Rel.prod R_A R_B, R_Y⟩ : Correspondence (A₀ × B₀) Y₀ (A × B) Y).Preserves
        (Function.uncurry f) (Function.uncurry m) :=
  ⟨fun h ⟨a₀, b₀⟩ ⟨a, b⟩ ⟨ha, hb⟩ => h a₀ a ha b₀ b hb,
   fun h a₀ a ha b₀ b hb => h (a₀, b₀) (a, b) ⟨ha, hb⟩⟩

/-- Typeclass-synthesized 2-argument currying equivalence. -/
theorem valRel_curry_correspondence {A₀ A B₀ B Y₀ Y : Type}
    [ValRel A₀ A] [ValRel B₀ B] [ValRel Y₀ Y]
    {f : A₀ → B₀ → Y₀} {m : A → B → Y} :
    ValRel.rel f m ↔
      (correspondenceOf (A₀ × B₀) Y₀ (A × B) Y).Preserves
        (Function.uncurry f) (Function.uncurry m) :=
  curry_correspondence

/-- Currying equivalence for 3-argument handlers. -/
theorem curry3_correspondence {A₀ A B₀ B C₀ C Y₀ Y : Type}
    {R_A : A₀ → A → Prop} {R_B : B₀ → B → Prop} {R_C : C₀ → C → Prop} {R_Y : Y₀ → Y → Prop}
    {f : A₀ → B₀ → C₀ → Y₀} {m : A → B → C → Y} :
    ValRel.arr R_A (ValRel.arr R_B (ValRel.arr R_C R_Y)) f m ↔
      (⟨Rel.prod R_A (Rel.prod R_B R_C), R_Y⟩ :
        Correspondence (A₀ × B₀ × C₀) Y₀ (A × B × C) Y).Preserves
        (fun p => f p.1 p.2.1 p.2.2) (fun p => m p.1 p.2.1 p.2.2) :=
  ⟨fun h ⟨a₀, b₀, c₀⟩ ⟨a, b, c⟩ ⟨ha, hb, hc⟩ => h a₀ a ha b₀ b hb c₀ c hc,
   fun h a₀ a ha b₀ b hb c₀ c hc => h (a₀, b₀, c₀) (a, b, c) ⟨ha, hb, hc⟩⟩

/-- General `n`-ary relational argument descriptor. -/
structure RelArg where
  orig : Type
  model : Type
  rel : orig → model → Prop

/-- Right-nested tuple of original arguments for an `n`-ary handler. -/
def TupleL : List RelArg → Type
  | [] => Unit
  | a :: rest => a.orig × TupleL rest

/-- Right-nested tuple of model arguments for an `n`-ary handler. -/
def TupleR : List RelArg → Type
  | [] => Unit
  | a :: rest => a.model × TupleR rest

/-- Curried original function type over `args`. -/
def CurriedL : List RelArg → Type → Type
  | [], Y₀ => Y₀
  | a :: rest, Y₀ => a.orig → CurriedL rest Y₀

/-- Curried model function type over `args`. -/
def CurriedR : List RelArg → Type → Type
  | [], Y => Y
  | a :: rest, Y => a.model → CurriedR rest Y

/-- Uncurry an `n`-ary original function to take `TupleL args`. -/
def uncurryL : {args : List RelArg} → {Y₀ : Type} → CurriedL args Y₀ → TupleL args → Y₀
  | [], _, y, () => y
  | _ :: _, _, f, (x, xs) => uncurryL (f x) xs

/-- Uncurry an `n`-ary model function to take `TupleR args`. -/
def uncurryR : {args : List RelArg} → {Y : Type} → CurriedR args Y → TupleR args → Y
  | [], _, y, () => y
  | _ :: _, _, m, (x, xs) => uncurryR (m x) xs

/-- Tuple relation lifted over `args`. -/
def Rel.tuple : (args : List RelArg) → TupleL args → TupleR args → Prop
  | [], (), () => True
  | a :: rest, (x₀, xs₀), (x, xs) => a.rel x₀ x ∧ Rel.tuple rest xs₀ xs

/-- Higher-order `n`-ary curried function relator. -/
def Rel.arrN : (args : List RelArg) → {Y₀ Y : Type} → (Y₀ → Y → Prop) →
    CurriedL args Y₀ → CurriedR args Y → Prop
  | [], _, _, R_out, y₀, y => R_out y₀ y
  | a :: rest, _, _, R_out, f, m =>
      ValRel.arr a.rel (Rel.arrN rest R_out) f m

/-- General `n`-ary currying equivalence: `n`-fold iterated `ValRel.arr` coincides
with `Correspondence.Preserves` over the uncurried tuple correspondence. -/
theorem curryN_correspondence (args : List RelArg) {Y₀ Y : Type} (R_out : Y₀ → Y → Prop)
    (f : CurriedL args Y₀) (m : CurriedR args Y) :
    Rel.arrN args R_out f m ↔
      (⟨Rel.tuple args, R_out⟩ : Correspondence (TupleL args) Y₀ (TupleR args) Y).Preserves
        (uncurryL f) (uncurryR m) := by
  induction args with
  | nil =>
    constructor
    · intro h () () _; exact h
    · intro h; exact h () () trivial
  | cons a rest ih =>
    constructor
    · intro h ⟨x₀, xs₀⟩ ⟨x, xs⟩ ⟨hx, hxs⟩
      exact (ih (f x₀) (m x)).mp (h x₀ x hx) xs₀ xs hxs
    · intro h x₀ x hx
      exact (ih (f x₀) (m x)).mpr fun xs₀ xs hxs => h (x₀, xs₀) (x, xs) ⟨hx, hxs⟩

/-! ### Bifunctor, container functor, and monad relator laws -/

theorem prod_correspondence {A₀ B₀ C₀ D₀ A B C D : Type}
    {ρ₁ : Correspondence A₀ B₀ A B} {ρ₂ : Correspondence C₀ D₀ C D}
    {f₁ : A₀ → B₀} {m₁ : A → B} {f₂ : C₀ → D₀} {m₂ : C → D}
    (h₁ : ρ₁.Preserves f₁ m₁) (h₂ : ρ₂.Preserves f₂ m₂) :
    (ρ₁.prod ρ₂).Preserves (Prod.map f₁ f₂) (Prod.map m₁ m₂) :=
  fun ⟨a₀, c₀⟩ ⟨a, c⟩ ⟨ha, hc⟩ => ⟨h₁ a₀ a ha, h₂ c₀ c hc⟩

theorem fanout_correspondence {X₀ A₀ B₀ X A B : Type}
    {R : X₀ → X → Prop} {S₁ : A₀ → A → Prop} {S₂ : B₀ → B → Prop}
    {f₁ : X₀ → A₀} {m₁ : X → A} {f₂ : X₀ → B₀} {m₂ : X → B}
    (h₁ : ValRel.arr R S₁ f₁ m₁) (h₂ : ValRel.arr R S₂ f₂ m₂) :
    ValRel.arr R (Rel.prod S₁ S₂) (fun x => (f₁ x, f₂ x)) (fun x => (m₁ x, m₂ x)) :=
  fun x₀ x hx => ⟨h₁ x₀ x hx, h₂ x₀ x hx⟩

theorem sum_map_correspondence {A₀ A B₀ B C₀ C D₀ D : Type}
    {R_A : A₀ → A → Prop} {R_B : B₀ → B → Prop} {R_C : C₀ → C → Prop} {R_D : D₀ → D → Prop}
    {f₁ : A₀ → C₀} {m₁ : A → C} {f₂ : B₀ → D₀} {m₂ : B → D}
    (h₁ : ValRel.arr R_A R_C f₁ m₁) (h₂ : ValRel.arr R_B R_D f₂ m₂) :
    ValRel.arr (Rel.sum R_A R_B) (Rel.sum R_C R_D) (Sum.map f₁ f₂) (Sum.map m₁ m₂) := by
  intro x₀ x hx
  cases hx with
  | inl ha => exact .inl (h₁ _ _ ha)
  | inr hb => exact .inr (h₂ _ _ hb)

theorem option_pure_correspondence {A₀ A : Type} (R : A₀ → A → Prop) :
    ValRel.arr R (Rel.option R) Option.some Option.some :=
  fun _ _ h => .some h

theorem option_map_correspondence {A₀ A B₀ B : Type}
    {R : A₀ → A → Prop} {S : B₀ → B → Prop} {f : A₀ → B₀} {m : A → B}
    (h : ValRel.arr R S f m) :
    ValRel.arr (Rel.option R) (Rel.option S) (Option.map f) (Option.map m) := by
  intro x₀ x hx
  cases hx with
  | none => exact .none
  | some ha => exact .some (h _ _ ha)

theorem option_bind_correspondence {A₀ A B₀ B : Type}
    {R : A₀ → A → Prop} {S : B₀ → B → Prop}
    {f : A₀ → Option B₀} {m : A → Option B}
    (h : ValRel.arr R (Rel.option S) f m) :
    ValRel.arr (Rel.option R) (Rel.option S) (fun o => o.bind f) (fun o => o.bind m) := by
  intro x₀ x hx
  cases hx with
  | none => exact .none
  | some ha => exact h _ _ ha

theorem except_pure_correspondence {ε₀ ε α₀ α : Type}
    (E : ε₀ → ε → Prop) (R : α₀ → α → Prop) :
    ValRel.arr R (Rel.except E R) Except.ok Except.ok :=
  fun _ _ h => .ok h

theorem except_map_correspondence {ε₀ ε α₀ α β₀ β : Type}
    {E : ε₀ → ε → Prop} {R : α₀ → α → Prop} {S : β₀ → β → Prop}
    {f : α₀ → β₀} {m : α → β} (h : ValRel.arr R S f m) :
    ValRel.arr (Rel.except E R) (Rel.except E S) (Except.map f) (Except.map m) := by
  intro x₀ x hx
  cases hx with
  | error he => exact .error he
  | ok ha => exact .ok (h _ _ ha)

theorem except_bind_correspondence {ε₀ ε α₀ α β₀ β : Type}
    {E : ε₀ → ε → Prop} {R : α₀ → α → Prop} {S : β₀ → β → Prop}
    {f : α₀ → Except ε₀ β₀} {m : α → Except ε β}
    (h : ValRel.arr R (Rel.except E S) f m) :
    ValRel.arr (Rel.except E R) (Rel.except E S)
      (fun e => e.bind f) (fun e => e.bind m) := by
  intro x₀ x hx
  cases hx with
  | error he => exact .error he
  | ok ha => exact h _ _ ha

theorem list_map_correspondence {A₀ A B₀ B : Type}
    {R : A₀ → A → Prop} {S : B₀ → B → Prop} {f : A₀ → B₀} {m : A → B}
    (h : ValRel.arr R S f m) :
    ValRel.arr (Rel.list R) (Rel.list S) (List.map f) (List.map m) := by
  intro xs₀ xs hxs
  induction hxs with
  | nil => exact .nil
  | cons ha _ ih => exact .cons (h _ _ ha) ih

theorem list_foldl_correspondence {A₀ A S₀ S : Type}
    {R_S : S₀ → S → Prop} {R_A : A₀ → A → Prop}
    {f : S₀ → A₀ → S₀} {m : S → A → S}
    (h : ValRel.arr R_S (ValRel.arr R_A R_S) f m) :
    ValRel.arr R_S (ValRel.arr (Rel.list R_A) R_S) (List.foldl f) (List.foldl m) := by
  intro s₀ s hs xs₀ xs hxs
  induction hxs generalizing s₀ s with
  | nil => exact hs
  | cons ha _ ih => exact ih _ _ (h s₀ s hs _ _ ha)

theorem list_filter_correspondence {A₀ A : Type} {R : A₀ → A → Prop}
    {p₀ : A₀ → Bool} {p : A → Bool} (hp : ValRel.arr R Eq p₀ p) :
    ValRel.arr (Rel.list R) (Rel.list R) (List.filter p₀) (List.filter p) := by
  intro xs₀ xs hxs
  induction hxs with
  | nil => exact .nil
  | cons ha _ ih =>
    have hpeq : p₀ _ = p _ := hp _ _ ha
    simp only [List.filter_cons, hpeq]
    cases p _ with
    | false => exact ih
    | true => exact .cons ha ih

theorem array_map_correspondence {A₀ A B₀ B : Type}
    {R : A₀ → A → Prop} {S : B₀ → B → Prop} {f : A₀ → B₀} {m : A → B}
    (h : ValRel.arr R S f m) :
    ValRel.arr (Rel.array R) (Rel.array S) (Array.map f) (Array.map m) := by
  intro xs₀ xs hxs
  simpa [Rel.array, Array.toList_map] using list_map_correspondence h xs₀.toList xs.toList hxs

/-! ## Transfer of `Metatheory` theorems via synthesized `ValRel` correspondences -/

/-- Automatic 5-way exhaustiveness over typeclass-synthesized `ValRel` correspondence. -/
theorem valRel_exhaustive_via {X₀ Y₀ X Y : Type} [ValRel X₀ X] [ValRel Y₀ Y]
    (T : List (Claim X Y)) (f : X₀ → Y₀) (m : X → Y) (x₀ : X₀) :
    ∃ r : Reason, r.HoldsVia (correspondenceOf X₀ Y₀ X Y) T f m x₀ :=
  exhaustive_via (correspondenceOf X₀ Y₀ X Y) T f m x₀

/-- Automatic 5-way overlap over typeclass-synthesized `ValRel` correspondence. -/
theorem valRel_overlap_via {X₀ Y₀ X Y : Type} [ValRel X₀ X] [ValRel Y₀ Y]
    {T : List (Claim X Y)} {f : X₀ → Y₀} {m : X → Y} {x₀ : X₀} {r s : Reason}
    (hr : r.HoldsVia (correspondenceOf X₀ Y₀ X Y) T f m x₀)
    (hs : s.HoldsVia (correspondenceOf X₀ Y₀ X Y) T f m x₀) :
    r = s ∨ r = .falseOfOriginal ∨ s = .falseOfOriginal :=
  overlap_via hr hs

/-- Automatic 6-way representation-aware exhaustiveness over `ValRel` correspondence. -/
theorem valRel_refined_exhaustive_via {X₀ Y₀ X Y : Type} [ValRel X₀ X] [ValRel Y₀ Y]
    (T : List (Claim X Y)) (f : X₀ → Y₀) (m : X → Y) (x₀ : X₀) :
    ∃ r : RefinedReason, r.HoldsVia (correspondenceOf X₀ Y₀ X Y) T f m x₀ :=
  refined_exhaustive_via (correspondenceOf X₀ Y₀ X Y) T f m x₀

/-- Automatic 6-way minimal overlap over `ValRel` correspondence. -/
theorem valRel_refined_overlap_via {X₀ Y₀ X Y : Type} [ValRel X₀ X] [ValRel Y₀ Y]
    {T : List (Claim X Y)} {f : X₀ → Y₀} {m : X → Y} {x₀ : X₀} {r s : RefinedReason}
    (hr : r.HoldsVia (correspondenceOf X₀ Y₀ X Y) T f m x₀)
    (hs : s.HoldsVia (correspondenceOf X₀ Y₀ X Y) T f m x₀) :
    r = s ∨ r = .falseOfOriginal ∨ s = .falseOfOriginal :=
  refined_overlap_via hr hs

/-- Automatic exact projection from 6-way `RefinedReason` to 5-way `Reason`
whenever the input `ValRel` is synthesized as `LeftTotalValRel`. -/
theorem valRel_refined_iff_reason {X₀ Y₀ X Y : Type} [ValRel X₀ X] [ValRel Y₀ Y]
    [LeftTotalValRel X₀ X] {T : List (Claim X Y)} {f : X₀ → Y₀} {m : X → Y} {x₀ : X₀} :
    (¬ RefinedReason.unrepresentedInput.HoldsVia (correspondenceOf X₀ Y₀ X Y) T f m x₀) ∧
    (∀ r : Reason,
      r.toRefined.HoldsVia (correspondenceOf X₀ Y₀ X Y) T f m x₀ ↔
      r.HoldsVia (correspondenceOf X₀ Y₀ X Y) T f m x₀) :=
  refined_iff_reason_of_leftTotal (ρ := correspondenceOf X₀ Y₀ X Y)
    (LeftTotalValRel.leftTotal (X₀ := X₀) (X := X))

/-- Transfer 5-way exhaustiveness to curried 2-argument handlers automatically
from leaf `ValRel` instances. -/
theorem valRel_uncurry_exhaustive {A₀ A B₀ B Y₀ Y : Type}
    [ValRel A₀ A] [ValRel B₀ B] [ValRel Y₀ Y]
    (T : List (Claim (A × B) Y)) (f : A₀ → B₀ → Y₀) (m : A → B → Y) (a₀ : A₀) (b₀ : B₀) :
    ∃ r : Reason,
      r.HoldsVia (correspondenceOf (A₀ × B₀) Y₀ (A × B) Y) T
        (Function.uncurry f) (Function.uncurry m) (a₀, b₀) :=
  valRel_exhaustive_via T (Function.uncurry f) (Function.uncurry m) (a₀, b₀)

/-- Transfer 6-way representation-aware exhaustiveness to curried 2-argument handlers. -/
theorem valRel_uncurry_refined_exhaustive {A₀ A B₀ B Y₀ Y : Type}
    [ValRel A₀ A] [ValRel B₀ B] [ValRel Y₀ Y]
    (T : List (Claim (A × B) Y)) (f : A₀ → B₀ → Y₀) (m : A → B → Y) (a₀ : A₀) (b₀ : B₀) :
    ∃ r : RefinedReason,
      r.HoldsVia (correspondenceOf (A₀ × B₀) Y₀ (A × B) Y) T
        (Function.uncurry f) (Function.uncurry m) (a₀, b₀) :=
  valRel_refined_exhaustive_via T (Function.uncurry f) (Function.uncurry m) (a₀, b₀)

/-- Transfer 6-way minimal overlap to curried 2-argument handlers. -/
theorem valRel_uncurry_refined_overlap {A₀ A B₀ B Y₀ Y : Type}
    [ValRel A₀ A] [ValRel B₀ B] [ValRel Y₀ Y]
    {T : List (Claim (A × B) Y)} {f : A₀ → B₀ → Y₀} {m : A → B → Y}
    {a₀ : A₀} {b₀ : B₀} {r s : RefinedReason}
    (hr : r.HoldsVia (correspondenceOf (A₀ × B₀) Y₀ (A × B) Y) T
      (Function.uncurry f) (Function.uncurry m) (a₀, b₀))
    (hs : s.HoldsVia (correspondenceOf (A₀ × B₀) Y₀ (A × B) Y) T
      (Function.uncurry f) (Function.uncurry m) (a₀, b₀)) :
    r = s ∨ r = .falseOfOriginal ∨ s = .falseOfOriginal :=
  valRel_refined_overlap_via hr hs

/-- Transfer 6-way representation-aware exhaustiveness to curried 3-argument handlers. -/
theorem valRel_uncurry3_refined_exhaustive {A₀ A B₀ B C₀ C Y₀ Y : Type}
    [ValRel A₀ A] [ValRel B₀ B] [ValRel C₀ C] [ValRel Y₀ Y]
    (T : List (Claim (A × B × C) Y))
    (f : A₀ → B₀ → C₀ → Y₀) (m : A → B → C → Y) (a₀ : A₀) (b₀ : B₀) (c₀ : C₀) :
    ∃ r : RefinedReason,
      r.HoldsVia (correspondenceOf (A₀ × B₀ × C₀) Y₀ (A × B × C) Y) T
        (fun p => f p.1 p.2.1 p.2.2) (fun p => m p.1 p.2.1 p.2.2) (a₀, b₀, c₀) :=
  valRel_refined_exhaustive_via T (fun p => f p.1 p.2.1 p.2.2) (fun p => m p.1 p.2.1 p.2.2)
    (a₀, b₀, c₀)

/-- Pinpoint which argument failed representation when `unrepresentedInput` fires
on a 2-argument handler. -/
theorem valRel_uncurry_junk_arg {A₀ A B₀ B Y₀ Y : Type}
    [ValRel A₀ A] [ValRel B₀ B] [ValRel Y₀ Y]
    {T : List (Claim (A × B) Y)} {f : A₀ → B₀ → Y₀} {m : A → B → Y} {a₀ : A₀} {b₀ : B₀}
    (h : RefinedReason.unrepresentedInput.HoldsVia (correspondenceOf (A₀ × B₀) Y₀ (A × B) Y) T
      (Function.uncurry f) (Function.uncurry m) (a₀, b₀)) :
    Rel.Junk (ValRel.rel (X₀ := A₀) (X := A)) a₀ ∨
    Rel.Junk (ValRel.rel (X₀ := B₀) (X := B)) b₀ :=
  Rel.prod_junk_iff.mp h.2

/-- Claim-driven agreement lifted directly into `ValRel.arr` preservation, so
claim-verified handlers compose inside `compose_correspondence`, container maps,
and Kripke simulations. -/
theorem valRel_preserves_of_claims {X₀ Y₀ X Y : Type} [ValRel X₀ X] [ValRel Y₀ Y]
    {T : List (Claim X Y)} {eqv : Y → Y → Prop} {f : X₀ → Y₀} {m : X → Y}
    (respects : ∀ (y₀ : Y₀) (y y' : Y), ValRel.rel y₀ y → eqv y y' → ValRel.rel y₀ y')
    (hpoint : ∀ x₀ x, ValRel.rel x₀ x →
      ∃ y, ValRel.rel (f x₀) y ∧ Allows T x y ∧ Allows T x (m x) ∧ Determines T eqv x) :
    (correspondenceOf X₀ Y₀ X Y).Preserves f m := by
  intro x₀ x hx
  obtain ⟨y, hrel, horig, hmod, hdet⟩ := hpoint x₀ x hx
  exact agree_via (ρ := correspondenceOf X₀ Y₀ X Y) hrel horig hmod hdet respects

/-! ## Kripke combinators built from `ValRel` -/

/-- Lift static `ValRel` instances into a constant-world `KripkeRel` over any `Preorder W`. -/
def _root_.Metatheory.KripkeRel.ofValRel (W : Type) [Preorder W] (S₀ O₀ V₀ S O V : Type)
    [ValRel S₀ S] [ValRel O₀ O] [ValRel V₀ V] : KripkeRel W S₀ O₀ V₀ S O V where
  sim _ := ValRel.rel
  opRel _ := ValRel.rel
  obsRel _ := ValRel.rel
  sim_mono _ h := h
  obsRel_mono _ h := h

/-- Tighten a `KripkeRel` with an additional monotone world-indexed state invariant. -/
def _root_.Metatheory.KripkeRel.withInvariant {W : Type} [Preorder W] {S₀ O₀ V₀ S O V : Type}
    (K : KripkeRel W S₀ O₀ V₀ S O V)
    (inv : W → S₀ → S → Prop)
    (inv_mono : ∀ {w w' s₀ s}, Preorder.le w w' → inv w s₀ s → inv w' s₀ s) :
    KripkeRel W S₀ O₀ V₀ S O V where
  sim w s₀ s := K.sim w s₀ s ∧ inv w s₀ s
  opRel := K.opRel
  obsRel := K.obsRel
  sim_mono hw h := ⟨K.sim_mono hw h.1, inv_mono hw h.2⟩
  obsRel_mono := K.obsRel_mono

/-- Parallel product of two Kripke stateful simulation relations sharing world `W`. -/
def _root_.Metatheory.KripkeRel.prod {W : Type} [Preorder W]
    {S₀₁ O₀₁ V₀₁ S₁ O₁ V₁ S₀₂ O₀₂ V₀₂ S₂ O₂ V₂ : Type}
    (K₁ : KripkeRel W S₀₁ O₀₁ V₀₁ S₁ O₁ V₁)
    (K₂ : KripkeRel W S₀₂ O₀₂ V₀₂ S₂ O₂ V₂) :
    KripkeRel W (S₀₁ × S₀₂) (O₀₁ × O₀₂) (V₀₁ × V₀₂) (S₁ × S₂) (O₁ × O₂) (V₁ × V₂) where
  sim w s₀ s := K₁.sim w s₀.1 s.1 ∧ K₂.sim w s₀.2 s.2
  opRel w o₀ o := K₁.opRel w o₀.1 o.1 ∧ K₂.opRel w o₀.2 o.2
  obsRel w v₀ v := K₁.obsRel w v₀.1 v.1 ∧ K₂.obsRel w v₀.2 v.2
  sim_mono hw h := ⟨K₁.sim_mono hw h.1, K₂.sim_mono hw h.2⟩
  obsRel_mono hw h := ⟨K₁.obsRel_mono hw h.1, K₂.obsRel_mono hw h.2⟩

end Diffo

#print axioms Diffo.Rel.array_iff_size_get
#print axioms Diffo.Rel.perQuotient_dom_iff
#print axioms Diffo.Rel.perQuotient_eq_iff
#print axioms Diffo.Rel.inducedPER_dom_iff
#print axioms Diffo.Rel.prod_dom_iff
#print axioms Diffo.Rel.prod_junk_iff
#print axioms Diffo.arr_id
#print axioms Diffo.arr_const
#print axioms Diffo.arr_ap
#print axioms Diffo.arr_comp
#print axioms Diffo.compose_correspondence
#print axioms Diffo.valRel_compose_correspondence
#print axioms Diffo.curry_correspondence
#print axioms Diffo.valRel_curry_correspondence
#print axioms Diffo.curry3_correspondence
#print axioms Diffo.curryN_correspondence
#print axioms Diffo.prod_correspondence
#print axioms Diffo.fanout_correspondence
#print axioms Diffo.sum_map_correspondence
#print axioms Diffo.option_map_correspondence
#print axioms Diffo.option_bind_correspondence
#print axioms Diffo.except_map_correspondence
#print axioms Diffo.except_bind_correspondence
#print axioms Diffo.list_map_correspondence
#print axioms Diffo.list_foldl_correspondence
#print axioms Diffo.list_filter_correspondence
#print axioms Diffo.array_map_correspondence
#print axioms Diffo.valRel_exhaustive_via
#print axioms Diffo.valRel_overlap_via
#print axioms Diffo.valRel_refined_exhaustive_via
#print axioms Diffo.valRel_refined_overlap_via
#print axioms Diffo.valRel_refined_iff_reason
#print axioms Diffo.valRel_uncurry_exhaustive
#print axioms Diffo.valRel_uncurry_refined_exhaustive
#print axioms Diffo.valRel_uncurry_refined_overlap
#print axioms Diffo.valRel_uncurry3_refined_exhaustive
#print axioms Diffo.valRel_uncurry_junk_arg
#print axioms Diffo.valRel_preserves_of_claims
