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

/-- Dependent function relator over heterogeneous Π-types `(x₀ : X₀) → Y₀ x₀`
and `(x : X) → Y x`: related inputs (with witness `hx : R₁ x₀ x`) map to
outputs related by `R₂ x₀ x hx`. -/
def darr {X₀ : Type u₁} {X : Type v₁} {Y₀ : X₀ → Type u₂} {Y : X → Type v₂}
    (R₁ : X₀ → X → Prop) (R₂ : ∀ x₀ x, R₁ x₀ x → Y₀ x₀ → Y x → Prop) :
    ((x₀ : X₀) → Y₀ x₀) → ((x : X) → Y x) → Prop :=
  fun f m => ∀ x₀ x (hx : R₁ x₀ x), R₂ x₀ x hx (f x₀) (m x)

/-- Kappelmann §3.2 Eq. (10) dependent function relator `[x y :: R] ⇛ S` for
simply-typed codomains whose relation `S` depends on both inputs. -/
def darrSimple {X₀ : Type u₁} {X : Type v₁} {Y₀ : Type u₂} {Y : Type v₂}
    (R₁ : X₀ → X → Prop) (R₂ : X₀ → X → Y₀ → Y → Prop) :
    (X₀ → Y₀) → (X → Y) → Prop :=
  fun f m => ∀ x₀ x, R₁ x₀ x → R₂ x₀ x (f x₀) (m x)

/-- Kappelmann §3.2 Eq. (13) conditional dependent function relator `[x y :: R | B] ⇛ S`. -/
def darrCond {X₀ : Type u₁} {X : Type v₁} {Y₀ : X₀ → Type u₂} {Y : X → Type v₂}
    (R₁ : X₀ → X → Prop) (B : X₀ → X → Prop)
    (R₂ : ∀ x₀ x, R₁ x₀ x → B x₀ x → Y₀ x₀ → Y x → Prop) :
    ((x₀ : X₀) → Y₀ x₀) → ((x : X) → Y x) → Prop :=
  fun f m => ∀ x₀ x (hx : R₁ x₀ x) (hb : B x₀ x), R₂ x₀ x hx hb (f x₀) (m x)

/-- Kappelmann §3.2 Eq. (12) non-dependent monotone function relator `R ⇛⊕ S`. -/
def monotoneFunRel {A : Type u₁} {B : Type u₂}
    (R : A → A → Prop) (S : B → B → Prop) (f g : A → B) : Prop :=
  Rel.arr R S f g ∧ MonotoneRel R S f ∧ MonotoneRel R S g

/-- Kappelmann §3.2 Eq. (12) dependent monotone function relator `[x y :: R] ⇛⊕ S`. -/
def darrMonotone {A : Type u₁} {B : Type u₂}
    (R : A → A → Prop) (S : A → A → B → B → Prop) (f g : A → B) : Prop :=
  darrSimple R S f g ∧ darrSimple R S f f ∧ darrSimple R S g g

theorem darr_nondep {X₀ : Type u₁} {X : Type v₁} {Y₀ : Type u₂} {Y : Type v₂}
    (R₁ : X₀ → X → Prop) (R₂ : Y₀ → Y → Prop) (f : X₀ → Y₀) (m : X → Y) :
    Rel.darr R₁ (fun _ _ _ => R₂) f m ↔ Rel.arr R₁ R₂ f m :=
  Iff.rfl

end Rel

/-- Strict partial-retraction codec between raw bytes (`ByteArray`) and a decoded model record `X`. -/
abbrev ByteCodec (X : Type) := PartialRetraction ByteArray X

/-! ## Typeclass-driven `ValRel` hierarchy -/

/-- Canonical binary representation relation between an original type `X₀` and
a model type `X`. -/
class ValRel (X₀ : Type) (X : Type) where
  rel : X₀ → X → Prop

/-- Higher-order function relator alias exposed directly under `ValRel`. -/
abbrev ValRel.arr {X₀ X Y₀ Y : Type}
    (R_in : X₀ → X → Prop) (R_out : Y₀ → Y → Prop) : (X₀ → Y₀) → (X → Y) → Prop :=
  Rel.arr R_in R_out

/-- Dependent higher-order function relator alias exposed directly under `ValRel`. -/
abbrev ValRel.darr {X₀ X : Type} {Y₀ : X₀ → Type} {Y : X → Type}
    (R_in : X₀ → X → Prop) (R_out : ∀ x₀ x, R_in x₀ x → Y₀ x₀ → Y x → Prop) :
    ((x₀ : X₀) → Y₀ x₀) → ((x : X) → Y x) → Prop :=
  Rel.darr R_in R_out

/-- Construct a `ValRel` from a `PartialDecoder` (raw concrete input → optional model value). -/
@[instance_reducible]
def ValRel.ofDecoder {X₀ X : Type} (d : PartialDecoder X₀ X) : ValRel X₀ X :=
  ⟨d.rel⟩

/-- Construct a `ValRel` from a `PartialRetraction` / `ByteCodec`. -/
@[instance_reducible]
def ValRel.ofRetraction {X₀ X : Type} (g : PartialRetraction X₀ X) : ValRel X₀ X :=
  ⟨g.rel⟩

/-- Construct a `ValRel` from Kappelmann's `PartialGaloisConnection` via its
asymmetric `GaloisRel`. -/
@[instance_reducible]
def ValRel.ofGaloisConnection {X₀ X : Type} (G : PartialGaloisConnection X₀ X) : ValRel X₀ X :=
  ⟨G.galoisRel⟩

/-- Construct a `ValRel` from Kappelmann's `PartialGaloisEquiv` via its `GaloisRel`. -/
@[instance_reducible]
def ValRel.ofGaloisEquiv {X₀ X : Type} (E : PartialGaloisEquiv X₀ X) : ValRel X₀ X :=
  ⟨E.galoisRel⟩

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

/-! ## Kappelmann (2023/2025) Closure of `PartialGaloisConnection` & `PartialGaloisEquiv` -/

section KappelmannClosure

/-- Non-dependent function-space closure of `PartialGaloisConnection` (Kappelmann §4.1):
lifts `G₁ : A₀ ↔ A` and `G₂ : B₀ ↔ B` to a `PartialGaloisConnection` between
`Rel.monotoneFunRel G₁.L_le G₂.L_le` and `Rel.monotoneFunRel G₁.R_le G₂.R_le`
with `L f := G₂.L ∘ f ∘ G₁.R` and `R g := G₂.R ∘ g ∘ G₁.L`. -/
def _root_.Metatheory.PartialGaloisConnection.arr {A₀ A B₀ B : Type}
    (G₁ : PartialGaloisConnection A₀ A) (G₂ : PartialGaloisConnection B₀ B)
    (hL₁_refl : ∀ x, inDom G₁.L_le x → G₁.L_le x x)
    (hL₂_trans : ∀ {a b c}, G₂.L_le a b → G₂.L_le b c → G₂.L_le a c)
    (hR₂_trans : ∀ {a b c}, G₂.R_le a b → G₂.R_le b c → G₂.R_le a c) :
    PartialGaloisConnection (A₀ → B₀) (A → B) where
  L_le := Rel.monotoneFunRel G₁.L_le G₂.L_le
  R_le := Rel.monotoneFunRel G₁.R_le G₂.R_le
  L f a := G₂.L (f (G₁.R a))
  R g a₀ := G₂.R (g (G₁.L a₀))
  L_mono := fun f₁ f₂ ⟨hfg, hf, hg⟩ =>
    ⟨fun a₁ a₂ ha => G₂.L_mono _ _ (hfg _ _ (G₁.R_mono a₁ a₂ ha)),
     fun a₁ a₂ ha => G₂.L_mono _ _ (hf _ _ (G₁.R_mono a₁ a₂ ha)),
     fun a₁ a₂ ha => G₂.L_mono _ _ (hg _ _ (G₁.R_mono a₁ a₂ ha))⟩
  R_mono := fun g₁ g₂ ⟨hfg, hf, hg⟩ =>
    ⟨fun a₁ a₂ ha => G₂.R_mono _ _ (hfg _ _ (G₁.L_mono a₁ a₂ ha)),
     fun a₁ a₂ ha => G₂.R_mono _ _ (hf _ _ (G₁.L_mono a₁ a₂ ha)),
     fun a₁ a₂ ha => G₂.R_mono _ _ (hg _ _ (G₁.L_mono a₁ a₂ ha))⟩
  galois_prop := fun f g ⟨_, _, hf_mono, _⟩ ⟨_, _, _, hg_mono⟩ => by
    constructor
    · rintro ⟨harr, _, _⟩
      refine ⟨?_, hf_mono, fun a₁ a₂ ha => G₂.R_mono _ _ (hg_mono _ _ (G₁.L_mono a₁ a₂ ha))⟩
      intro a₁ a₂ ha
      have ha₁_refl : G₁.L_le a₁ a₁ := hL₁_refl a₁ ⟨a₂, ha⟩
      have hunit₁ : G₁.L_le a₁ (G₁.R (G₁.L a₁)) := G₁.unit ha₁_refl
      have hstep1 : G₂.L_le (f a₁) (f (G₁.R (G₁.L a₁))) := hf_mono _ _ hunit₁
      have hR1 : G₁.R_le (G₁.L a₁) (G₁.L a₂) := G₁.L_mono a₁ a₂ ha
      have hmidR : G₂.R_le (G₂.L (f (G₁.R (G₁.L a₁)))) (g (G₁.L a₂)) := harr _ _ hR1
      have hdom_f : inDom G₂.L_le (f (G₁.R (G₁.L a₁))) :=
        ⟨f (G₁.R (G₁.L a₂)), hf_mono _ _ (G₁.R_mono _ _ hR1)⟩
      have hcod_g : inCodom G₂.R_le (g (G₁.L a₂)) :=
        ⟨g (G₁.L a₁), hg_mono _ _ hR1⟩
      have hstep2 : G₂.L_le (f (G₁.R (G₁.L a₁))) (G₂.R (g (G₁.L a₂))) :=
        (G₂.galois_prop _ _ hdom_f hcod_g).mp hmidR
      exact hL₂_trans hstep1 hstep2
    · rintro ⟨harr, _, _⟩
      refine ⟨?_, fun a₁ a₂ ha => G₂.L_mono _ _ (hf_mono _ _ (G₁.R_mono a₁ a₂ ha)), hg_mono⟩
      intro a₁ a₂ ha
      have hRa : G₁.L_le (G₁.R a₁) (G₁.R a₂) := G₁.R_mono a₁ a₂ ha
      have hRa₁_refl : G₁.L_le (G₁.R a₁) (G₁.R a₁) := hL₁_refl (G₁.R a₁) ⟨G₁.R a₂, hRa⟩
      have hmidL : G₂.L_le (f (G₁.R a₁)) (G₂.R (g (G₁.L (G₁.R a₁)))) := harr _ _ hRa₁_refl
      have hcounit : G₁.R_le (G₁.L (G₁.R a₁)) a₂ := G₁.counit ha
      have hdom_f : inDom G₂.L_le (f (G₁.R a₁)) := ⟨_, hmidL⟩
      have hcod_g : inCodom G₂.R_le (g (G₁.L (G₁.R a₁))) := by
        have hself : G₁.R_le (G₁.L (G₁.R a₁)) (G₁.L (G₁.R a₁)) := G₁.L_mono _ _ hRa₁_refl
        exact ⟨g (G₁.L (G₁.R a₁)), hg_mono _ _ hself⟩
      have hstep1 : G₂.R_le (G₂.L (f (G₁.R a₁))) (g (G₁.L (G₁.R a₁))) :=
        (G₂.galois_prop _ _ hdom_f hcod_g).mpr hmidL
      have hstep2 : G₂.R_le (g (G₁.L (G₁.R a₁))) (g a₂) := hg_mono _ _ hcounit
      exact hR₂_trans hstep1 hstep2

/-- Kappelmann Theorem 2 (non-dependent function Galois-relator alignment):
on monotone functions (`inDom L_fun f`, `inCodom R_fun g`), the Galois relator
of `G₁.arr G₂` coincides identically with `Rel.arr G₁.galoisRel G₂.galoisRel`! -/
theorem _root_.Metatheory.PartialGaloisConnection.galoisRel_arr_iff {A₀ A B₀ B : Type}
    (G₁ : PartialGaloisConnection A₀ A) (G₂ : PartialGaloisConnection B₀ B)
    (hL₁_refl : ∀ x, inDom G₁.L_le x → G₁.L_le x x)
    (hR₁_refl : ∀ y, inCodom G₁.R_le y → G₁.R_le y y)
    (hL₂_trans : ∀ {a b c}, G₂.L_le a b → G₂.L_le b c → G₂.L_le a c)
    (hR₂_trans : ∀ {a b c}, G₂.R_le a b → G₂.R_le b c → G₂.R_le a c)
    {f : A₀ → B₀} {g : A → B}
    (hf : inDom (Rel.monotoneFunRel G₁.L_le G₂.L_le) f)
    (hg : inCodom (Rel.monotoneFunRel G₁.R_le G₂.R_le) g) :
    (G₁.arr G₂ hL₁_refl hL₂_trans hR₂_trans).galoisRel f g ↔
      Rel.arr G₁.galoisRel G₂.galoisRel f g := by
  have ⟨_, _, hf_mono, _⟩ := hf
  have ⟨_, _, _, hg_mono⟩ := hg
  constructor
  · rintro ⟨_, harr, _, _⟩ a₀ a ⟨hcod_a, hl_a⟩
    have ha_refl : G₁.R_le a a := hR₁_refl a hcod_a
    have hcod_ga : inCodom G₂.R_le (g a) := ⟨g a, hg_mono a a ha_refl⟩
    have hstep1 : G₂.L_le (f a₀) (G₂.R (g (G₁.L (G₁.R a)))) := harr a₀ (G₁.R a) hl_a
    have hcounit : G₁.R_le (G₁.L (G₁.R a)) a := G₁.counit ha_refl
    have hstep2 : G₂.L_le (G₂.R (g (G₁.L (G₁.R a)))) (G₂.R (g a)) :=
      G₂.R_mono _ _ (hg_mono _ _ hcounit)
    exact ⟨hcod_ga, hL₂_trans hstep1 hstep2⟩
  · intro harr
    refine ⟨hg, ?_, hf_mono, fun a₁ a₂ ha => G₂.R_mono _ _ (hg_mono _ _ (G₁.L_mono a₁ a₂ ha))⟩
    intro a₁ a₂ ha
    have hgal : G₁.galoisRel a₁ (G₁.L a₂) := G₁.unit_galoisRel ha
    exact (harr a₁ (G₁.L a₂) hgal).2

/-- Two-sided `PartialGaloisEquiv` closure under the non-dependent monotone
function relator (Kappelmann §4.1 Theorem 1, non-dependent case). -/
def _root_.Metatheory.PartialGaloisEquiv.arr {A₀ A B₀ B : Type}
    (E₁ : PartialGaloisEquiv A₀ A) (E₂ : PartialGaloisEquiv B₀ B)
    (hL₁_refl : ∀ x, inDom E₁.L_le x → E₁.L_le x x)
    (hR₁_refl : ∀ y, inDom E₁.R_le y → E₁.R_le y y)
    (hL₂_trans : ∀ {a b c}, E₂.L_le a b → E₂.L_le b c → E₂.L_le a c)
    (hR₂_trans : ∀ {a b c}, E₂.R_le a b → E₂.R_le b c → E₂.R_le a c) :
    PartialGaloisEquiv (A₀ → B₀) (A → B) :=
  let fwd := E₁.toPartialGaloisConnection.arr E₂.toPartialGaloisConnection
    hL₁_refl hL₂_trans hR₂_trans
  let bwd := E₁.symm.toPartialGaloisConnection.arr E₂.symm.toPartialGaloisConnection
    hR₁_refl hR₂_trans hL₂_trans
  { fwd with galois_prop_inv := bwd.galois_prop }

/-- Kappelmann §4.1 Eq. (19) & Theorem 1: Dependent function relator closure for
`PartialGaloisEquiv` on partial preorders with inter-argument dependencies
`L₂, R₂, l₂, r₂` satisfying Kappelmann's Monotonicity Conditions (i)–(iv). -/
def _root_.Metatheory.PartialGaloisEquiv.darr {A₀ A B₀ B : Type}
    (E₁ : PartialGaloisEquiv A₀ A)
    (L₂ : A₀ → A₀ → B₀ → B₀ → Prop)
    (R₂ : A → A → B → B → Prop)
    (l₂ : A → A₀ → B₀ → B)
    (r₂ : A₀ → A → B → B₀)
    (hL₁_refl : ∀ x, inField E₁.L_le x → E₁.L_le x x)
    (hL₁_trans : ∀ {a b c}, E₁.L_le a b → E₁.L_le b c → E₁.L_le a c)
    (hR₁_refl : ∀ y, inField E₁.R_le y → E₁.R_le y y)
    (hR₁_trans : ∀ {a b c}, E₁.R_le a b → E₁.R_le b c → E₁.R_le a c)
    (hE₂ : ∀ a₀ a, E₁.galoisRel a₀ a → PartialGaloisEquiv B₀ B)
    (hE₂_L_le : ∀ a₀ a (h : E₁.galoisRel a₀ a), (hE₂ a₀ a h).L_le = L₂ a₀ (E₁.R a))
    (hE₂_R_le : ∀ a₀ a (h : E₁.galoisRel a₀ a), (hE₂ a₀ a h).R_le = R₂ (E₁.L a₀) a)
    (hE₂_L : ∀ a₀ a (h : E₁.galoisRel a₀ a), (hE₂ a₀ a h).L = l₂ a a₀)
    (hE₂_R : ∀ a₀ a (h : E₁.galoisRel a₀ a), (hE₂ a₀ a h).R = r₂ a₀ a)
    -- Monotonicity condition (i): L₂ antimonotone in 1st arg, monotone in 2nd
    (hmono_L₂ : ∀ {a₁ a₂ a₃ a₄ b₁ b₂},
      E₁.L_le a₁ a₂ → E₁.L_le a₂ a₃ → E₁.L_le a₃ a₄ → L₂ a₂ a₃ b₁ b₂ → L₂ a₁ a₄ b₁ b₂)
    -- Monotonicity condition (ii): R₂ antimonotone in 1st arg, monotone in 2nd
    (hmono_R₂ : ∀ {a₁ a₂ a₃ a₄ b₁ b₂},
      E₁.R_le a₁ a₂ → E₁.R_le a₂ a₃ → E₁.R_le a₃ a₄ → R₂ a₂ a₃ b₁ b₂ → R₂ a₁ a₄ b₁ b₂)
    -- Monotonicity condition (iii): l₂ monotone in both parameters
    (hmono_l₂ : ∀ {a₁ a₂ a'₁ a'₂ b},
      E₁.L_le a₁ a₂ → E₁.galoisRel a₂ a'₁ → E₁.R_le a'₁ a'₂ →
      inField (L₂ a₁ (E₁.R a'₂)) b → R₂ (E₁.L a₁) a'₂ (l₂ a'₁ a₁ b) (l₂ a'₂ a₂ b))
    -- Monotonicity condition (iv): r₂ monotone in both parameters
    (hmono_r₂ : ∀ {a₁ a₂ a'₁ a'₂ b'},
      E₁.L_le a₁ a₂ → E₁.galoisRel a₂ a'₁ → E₁.R_le a'₁ a'₂ →
      inField (R₂ (E₁.L a₁) a'₂) b' → L₂ a₁ (E₁.R a'₂) (r₂ a₁ a'₁ b') (r₂ a₂ a'₂ b'))
    -- Transitivity of each fiber L₂ a₁ a₂ and R₂ a'₁ a'₂
    (hL₂_trans : ∀ {a₁ a₂ b₁ b₂ b₃},
      L₂ a₁ a₂ b₁ b₂ → L₂ a₁ a₂ b₂ b₃ → L₂ a₁ a₂ b₁ b₃)
    (hR₂_trans : ∀ {a₁ a₂ b₁ b₂ b₃},
      R₂ a₁ a₂ b₁ b₂ → R₂ a₁ a₂ b₂ b₃ → R₂ a₁ a₂ b₁ b₃) :
    PartialGaloisEquiv (A₀ → B₀) (A → B) := by
  have hL_step : ∀ p q, Rel.darrSimple E₁.L_le L₂ p q →
      Rel.darrSimple E₁.R_le R₂ (fun a => l₂ a (E₁.R a) (p (E₁.R a)))
        (fun a => l₂ a (E₁.R a) (q (E₁.R a))) := by
    intro p q hpq a₁ a₂ ha
    have ha11 : E₁.R_le a₁ a₁ := hR₁_refl a₁ (Or.inl ⟨a₂, ha⟩)
    have ha22 : E₁.R_le a₂ a₂ := hR₁_refl a₂ (Or.inr ⟨a₁, ha⟩)
    have hx12 : E₁.L_le (E₁.R a₁) (E₁.R a₂) := E₁.R_mono a₁ a₂ ha
    have hx11 : E₁.L_le (E₁.R a₁) (E₁.R a₁) := hL₁_refl _ (Or.inl ⟨_, hx12⟩)
    have hx22 : E₁.L_le (E₁.R a₂) (E₁.R a₂) := hL₁_refl _ (Or.inr ⟨_, hx12⟩)
    have hgal11 : E₁.galoisRel (E₁.R a₁) a₁ := ⟨⟨a₁, ha11⟩, hx11⟩
    have hgal12 : E₁.galoisRel (E₁.R a₁) a₂ := ⟨⟨a₂, ha22⟩, hx12⟩
    have hgal22 : E₁.galoisRel (E₁.R a₂) a₂ := ⟨⟨a₂, ha22⟩, hx22⟩
    have hpq_val : L₂ (E₁.R a₁) (E₁.R a₂) (p (E₁.R a₁)) (q (E₁.R a₂)) := hpq _ _ hx12
    have hs1 : R₂ (E₁.L (E₁.R a₁)) a₂ (l₂ a₁ (E₁.R a₁) (p (E₁.R a₁)))
        (l₂ a₂ (E₁.R a₁) (p (E₁.R a₁))) :=
      hmono_l₂ hx11 hgal11 ha (Or.inl ⟨_, hpq_val⟩)
    have hs2 : R₂ (E₁.L (E₁.R a₁)) a₂ (l₂ a₂ (E₁.R a₁) (p (E₁.R a₁)))
        (l₂ a₂ (E₁.R a₁) (q (E₁.R a₂))) := by
      have hm := (hE₂ (E₁.R a₁) a₂ hgal12).L_mono (p (E₁.R a₁)) (q (E₁.R a₂))
      rw [hE₂_L_le, hE₂_R_le, hE₂_L] at hm
      exact hm hpq_val
    have hs3 : R₂ (E₁.L (E₁.R a₁)) a₂ (l₂ a₂ (E₁.R a₁) (q (E₁.R a₂)))
        (l₂ a₂ (E₁.R a₂) (q (E₁.R a₂))) :=
      hmono_l₂ hx12 hgal22 ha22 (Or.inr ⟨_, hpq_val⟩)
    have hcomb := hR₂_trans (hR₂_trans hs1 hs2) hs3
    exact hmono_R₂ (E₁.symm.unit ha11) (E₁.counit ha) ha22 hcomb
  have hR_step : ∀ p q, Rel.darrSimple E₁.R_le R₂ p q →
      Rel.darrSimple E₁.L_le L₂ (fun x => r₂ x (E₁.L x) (p (E₁.L x)))
        (fun x => r₂ x (E₁.L x) (q (E₁.L x))) := by
    intro p q hpq x₁ x₂ hx
    have hx11 : E₁.L_le x₁ x₁ := hL₁_refl x₁ (Or.inl ⟨x₂, hx⟩)
    have hx22 : E₁.L_le x₂ x₂ := hL₁_refl x₂ (Or.inr ⟨x₁, hx⟩)
    have ha12 : E₁.R_le (E₁.L x₁) (E₁.L x₂) := E₁.L_mono x₁ x₂ hx
    have ha22 : E₁.R_le (E₁.L x₂) (E₁.L x₂) := hR₁_refl _ (Or.inr ⟨_, ha12⟩)
    have hgal11 : E₁.galoisRel x₁ (E₁.L x₁) := E₁.unit_galoisRel hx11
    have hgal12 : E₁.galoisRel x₁ (E₁.L x₂) := E₁.unit_galoisRel hx
    have hgal22 : E₁.galoisRel x₂ (E₁.L x₂) := E₁.unit_galoisRel hx22
    have hpq_val : R₂ (E₁.L x₁) (E₁.L x₂) (p (E₁.L x₁)) (q (E₁.L x₂)) := hpq _ _ ha12
    have hs1 : L₂ x₁ (E₁.R (E₁.L x₂)) (r₂ x₁ (E₁.L x₁) (p (E₁.L x₁)))
        (r₂ x₁ (E₁.L x₂) (p (E₁.L x₁))) :=
      hmono_r₂ hx11 hgal11 ha12 (Or.inl ⟨_, hpq_val⟩)
    have hs2 : L₂ x₁ (E₁.R (E₁.L x₂)) (r₂ x₁ (E₁.L x₂) (p (E₁.L x₁)))
        (r₂ x₁ (E₁.L x₂) (q (E₁.L x₂))) := by
      have hm := (hE₂ x₁ (E₁.L x₂) hgal12).R_mono (p (E₁.L x₁)) (q (E₁.L x₂))
      rw [hE₂_L_le, hE₂_R_le, hE₂_R] at hm
      exact hm hpq_val
    have hs3 : L₂ x₁ (E₁.R (E₁.L x₂)) (r₂ x₁ (E₁.L x₂) (q (E₁.L x₂)))
        (r₂ x₂ (E₁.L x₂) (q (E₁.L x₂))) :=
      hmono_r₂ hx hgal22 ha22 (Or.inr ⟨_, hpq_val⟩)
    have hcomb := hL₂_trans (hL₂_trans hs1 hs2) hs3
    exact hmono_L₂ hx11 (E₁.unit hx) (E₁.symm.counit hx22) hcomb
  refine
    { L_le := Rel.darrMonotone E₁.L_le L₂
      R_le := Rel.darrMonotone E₁.R_le R₂
      L f a := l₂ a (E₁.R a) (f (E₁.R a))
      R g x := r₂ x (E₁.L x) (g (E₁.L x))
      L_mono := fun f₁ f₂ ⟨hfg, hf, hg⟩ => ⟨hL_step f₁ f₂ hfg, hL_step f₁ f₁ hf, hL_step f₂ f₂ hg⟩
      R_mono := fun g₁ g₂ ⟨hfg, hf, hg⟩ => ⟨hR_step g₁ g₂ hfg, hR_step g₁ g₁ hf, hR_step g₂ g₂ hg⟩
      galois_prop := ?_
      galois_prop_inv := ?_ }
  · intro f g ⟨_, _, hf_mono, _⟩ ⟨_, _, _, hg_mono⟩
    constructor
    · rintro ⟨harr, _, _⟩
      refine ⟨?_, hf_mono, hR_step g g hg_mono⟩
      intro x₁ x₂ hx
      have hx11 : E₁.L_le x₁ x₁ := hL₁_refl x₁ (Or.inl ⟨x₂, hx⟩)
      have hx22 : E₁.L_le x₂ x₂ := hL₁_refl x₂ (Or.inr ⟨x₁, hx⟩)
      have ha12 : E₁.R_le (E₁.L x₁) (E₁.L x₂) := E₁.L_mono x₁ x₂ hx
      have ha11 : E₁.R_le (E₁.L x₁) (E₁.L x₁) := hR₁_refl _ (Or.inl ⟨_, ha12⟩)
      have ha22 : E₁.R_le (E₁.L x₂) (E₁.L x₂) := hR₁_refl _ (Or.inr ⟨_, ha12⟩)
      have hRL1_le : E₁.L_le (E₁.R (E₁.L x₁)) x₁ := E₁.symm.counit hx11
      have h1_le_RL1 : E₁.L_le x₁ (E₁.R (E₁.L x₁)) := E₁.unit hx11
      have hRL1_refl : E₁.L_le (E₁.R (E₁.L x₁)) (E₁.R (E₁.L x₁)) := hL₁_refl _ (Or.inl ⟨x₁, hRL1_le⟩)
      have hRL1_x2 : E₁.L_le (E₁.R (E₁.L x₁)) x₂ := hL₁_trans hRL1_le hx
      have h1_RL2 : E₁.L_le x₁ (E₁.R (E₁.L x₂)) := E₁.unit hx
      have hRL2_x2 : E₁.L_le (E₁.R (E₁.L x₂)) x₂ := E₁.symm.counit hx22
      have hgal_rl1_a1 : E₁.galoisRel (E₁.R (E₁.L x₁)) (E₁.L x₁) := ⟨⟨_, ha11⟩, hRL1_refl⟩
      have hgal11 : E₁.galoisRel x₁ (E₁.L x₁) := E₁.unit_galoisRel hx11
      have hgal12 : E₁.galoisRel x₁ (E₁.L x₂) := E₁.unit_galoisRel hx
      have hgal22 : E₁.galoisRel x₂ (E₁.L x₂) := E₁.unit_galoisRel hx22
      -- Step 1: f x₁ ≤L₂ f (R (L x₁))
      have hs1 : L₂ x₁ x₂ (f x₁) (f (E₁.R (E₁.L x₁))) :=
        hmono_L₂ hx11 h1_le_RL1 hRL1_x2 (hf_mono _ _ h1_le_RL1)
      -- Step 2: f (R (L x₁)) ≤L₂ r₂ (R (L x₁)) (L x₁) (g (L x₁)) via hE₂ at (R (L x₁), L x₁)
      have hrg11 : R₂ (E₁.L (E₁.R (E₁.L x₁))) (E₁.L x₁)
          (l₂ (E₁.L x₁) (E₁.R (E₁.L x₁)) (f (E₁.R (E₁.L x₁)))) (g (E₁.L x₁)) :=
        hmono_R₂ (E₁.counit ha11) ha11 ha11 (harr _ _ ha11)
      have hdom_f : inDom (hE₂ (E₁.R (E₁.L x₁)) (E₁.L x₁) hgal_rl1_a1).L_le (f (E₁.R (E₁.L x₁))) := by
        rw [hE₂_L_le]; exact ⟨_, hf_mono _ _ hRL1_refl⟩
      have hcod_g : inCodom (hE₂ (E₁.R (E₁.L x₁)) (E₁.L x₁) hgal_rl1_a1).R_le (g (E₁.L x₁)) := by
        rw [hE₂_R_le]; exact ⟨_, hrg11⟩
      have hgal2_res : L₂ (E₁.R (E₁.L x₁)) (E₁.R (E₁.L x₁))
          (f (E₁.R (E₁.L x₁))) (r₂ (E₁.R (E₁.L x₁)) (E₁.L x₁) (g (E₁.L x₁))) := by
        have hp := (hE₂ (E₁.R (E₁.L x₁)) (E₁.L x₁) hgal_rl1_a1).galois_prop _ _ hdom_f hcod_g
        rw [hE₂_L_le, hE₂_R_le, hE₂_L, hE₂_R] at hp
        exact hp.mp hrg11
      have hs2 : L₂ x₁ x₂ (f (E₁.R (E₁.L x₁))) (r₂ (E₁.R (E₁.L x₁)) (E₁.L x₁) (g (E₁.L x₁))) :=
        hmono_L₂ h1_le_RL1 hRL1_refl hRL1_x2 hgal2_res
      -- Step 3: r₂ (R (L x₁)) (L x₁) (g (L x₁)) ≤L₂ r₂ x₂ (L x₂) (g (L x₂))
      have hg12 : R₂ (E₁.L x₁) (E₁.L x₂) (g (E₁.L x₁)) (g (E₁.L x₂)) := hg_mono _ _ ha12
      have hrg_field : R₂ (E₁.L (E₁.R (E₁.L x₁))) (E₁.L x₂) (g (E₁.L x₁)) (g (E₁.L x₂)) :=
        hmono_R₂ (E₁.counit ha11) ha12 ha22 hg12
      have hs3a : L₂ x₁ x₂ (r₂ (E₁.R (E₁.L x₁)) (E₁.L x₁) (g (E₁.L x₁)))
          (r₂ x₁ (E₁.L x₂) (g (E₁.L x₁))) :=
        hmono_L₂ h1_le_RL1 (hL₁_trans hRL1_le h1_RL2) hRL2_x2
          (hmono_r₂ hRL1_le hgal11 ha12 (Or.inl ⟨_, hrg_field⟩))
      have hs3b : L₂ x₁ x₂ (r₂ x₁ (E₁.L x₂) (g (E₁.L x₁))) (r₂ x₁ (E₁.L x₂) (g (E₁.L x₂))) := by
        have hm := (hE₂ x₁ (E₁.L x₂) hgal12).R_mono (g (E₁.L x₁)) (g (E₁.L x₂))
        rw [hE₂_L_le, hE₂_R_le, hE₂_R] at hm
        exact hmono_L₂ hx11 h1_RL2 hRL2_x2 (hm hg12)
      have hs3c : L₂ x₁ x₂ (r₂ x₁ (E₁.L x₂) (g (E₁.L x₂))) (r₂ x₂ (E₁.L x₂) (g (E₁.L x₂))) :=
        hmono_L₂ hx11 h1_RL2 hRL2_x2 (hmono_r₂ hx hgal22 ha22 (Or.inr ⟨_, hg12⟩))
      exact hL₂_trans (hL₂_trans (hL₂_trans (hL₂_trans hs1 hs2) hs3a) hs3b) hs3c
    · rintro ⟨harr, _, _⟩
      refine ⟨?_, hL_step f f hf_mono, hg_mono⟩
      intro a₁ a₂ ha
      have ha11 : E₁.R_le a₁ a₁ := hR₁_refl a₁ (Or.inl ⟨a₂, ha⟩)
      have ha22 : E₁.R_le a₂ a₂ := hR₁_refl a₂ (Or.inr ⟨a₁, ha⟩)
      have hx12 : E₁.L_le (E₁.R a₁) (E₁.R a₂) := E₁.R_mono a₁ a₂ ha
      have hx11 : E₁.L_le (E₁.R a₁) (E₁.R a₁) := hL₁_refl _ (Or.inl ⟨_, hx12⟩)
      have hLR1_a1 : E₁.R_le (E₁.L (E₁.R a₁)) a₁ := E₁.counit ha11
      have ha1_LR1 : E₁.R_le a₁ (E₁.L (E₁.R a₁)) := E₁.symm.unit ha11
      have hLR1_a2 : E₁.R_le (E₁.L (E₁.R a₁)) a₂ := E₁.counit ha
      have hgal11 : E₁.galoisRel (E₁.R a₁) a₁ := ⟨⟨a₁, ha11⟩, hx11⟩
      -- f (R a₁) ≤L₂ r₂ (R a₁) (L (R a₁)) (g (L (R a₁)))
      have hmidL : L₂ (E₁.R a₁) (E₁.R a₁) (f (E₁.R a₁))
          (r₂ (E₁.R a₁) (E₁.L (E₁.R a₁)) (g (E₁.L (E₁.R a₁)))) := harr _ _ hx11
      have hg_step : R₂ (E₁.L (E₁.R a₁)) a₁ (g (E₁.L (E₁.R a₁))) (g a₁) := hg_mono _ _ hLR1_a1
      have hgal_ra1_lr1 : E₁.galoisRel (E₁.R a₁) (E₁.L (E₁.R a₁)) := E₁.unit_galoisRel hx11
      have hr_shift1 : L₂ (E₁.R a₁) (E₁.R a₁)
          (r₂ (E₁.R a₁) (E₁.L (E₁.R a₁)) (g (E₁.L (E₁.R a₁))))
          (r₂ (E₁.R a₁) a₁ (g (E₁.L (E₁.R a₁)))) :=
        hmono_r₂ hx11 hgal_ra1_lr1 hLR1_a1 (Or.inl ⟨_, hg_step⟩)
      have hr_shift2 : L₂ (E₁.R a₁) (E₁.R a₁)
          (r₂ (E₁.R a₁) a₁ (g (E₁.L (E₁.R a₁)))) (r₂ (E₁.R a₁) a₁ (g a₁)) := by
        have hm := (hE₂ (E₁.R a₁) a₁ hgal11).R_mono (g (E₁.L (E₁.R a₁))) (g a₁)
        rw [hE₂_L_le, hE₂_R_le, hE₂_R] at hm
        exact hm hg_step
      have hL_combined : L₂ (E₁.R a₁) (E₁.R a₁) (f (E₁.R a₁)) (r₂ (E₁.R a₁) a₁ (g a₁)) :=
        hL₂_trans (hL₂_trans hmidL hr_shift1) hr_shift2
      have hdom_f : inDom (hE₂ (E₁.R a₁) a₁ hgal11).L_le (f (E₁.R a₁)) := by
        rw [hE₂_L_le]; exact ⟨_, hL_combined⟩
      have hcod_g : inCodom (hE₂ (E₁.R a₁) a₁ hgal11).R_le (g a₁) := by
        rw [hE₂_R_le]; exact ⟨_, hg_step⟩
      have hR_gal : R₂ (E₁.L (E₁.R a₁)) a₁ (l₂ a₁ (E₁.R a₁) (f (E₁.R a₁))) (g a₁) := by
        have hp := (hE₂ (E₁.R a₁) a₁ hgal11).galois_prop _ _ hdom_f hcod_g
        rw [hE₂_L_le, hE₂_R_le, hE₂_L, hE₂_R] at hp
        exact hp.mpr hL_combined
      have hs1 : R₂ a₁ a₂ (l₂ a₁ (E₁.R a₁) (f (E₁.R a₁))) (g a₁) :=
        hmono_R₂ ha1_LR1 hLR1_a1 ha hR_gal
      have hs2 : R₂ a₁ a₂ (g a₁) (g a₂) := hg_mono a₁ a₂ ha
      exact hR₂_trans hs1 hs2
  · -- galois_prop_inv: symmetric to galois_prop!
    intro g f ⟨_, _, hg_mono, _⟩ ⟨_, _, _, hf_mono⟩
    constructor
    · rintro ⟨harr, _, _⟩
      refine ⟨?_, hg_mono, hL_step f f hf_mono⟩
      intro a₁ a₂ ha
      have ha11 : E₁.R_le a₁ a₁ := hR₁_refl a₁ (Or.inl ⟨a₂, ha⟩)
      have ha22 : E₁.R_le a₂ a₂ := hR₁_refl a₂ (Or.inr ⟨a₁, ha⟩)
      have hx12 : E₁.L_le (E₁.R a₁) (E₁.R a₂) := E₁.R_mono a₁ a₂ ha
      have hx11 : E₁.L_le (E₁.R a₁) (E₁.R a₁) := hL₁_refl _ (Or.inl ⟨_, hx12⟩)
      have hx22 : E₁.L_le (E₁.R a₂) (E₁.R a₂) := hL₁_refl _ (Or.inr ⟨_, hx12⟩)
      have hLR2_a2 : E₁.R_le (E₁.L (E₁.R a₂)) a₂ := E₁.counit ha22
      have ha2_LR2 : E₁.R_le a₂ (E₁.L (E₁.R a₂)) := E₁.symm.unit ha22
      have hgal22 : E₁.galoisRel (E₁.R a₂) a₂ := ⟨⟨a₂, ha22⟩, hx22⟩
      have hgal_ra2_lr2 : E₁.galoisRel (E₁.R a₂) (E₁.L (E₁.R a₂)) := E₁.unit_galoisRel hx22
      -- g a₁ ≤R₂ g (L (R a₂))
      have hs1 : R₂ a₁ a₂ (g a₁) (g (E₁.L (E₁.R a₂))) :=
        hmono_R₂ ha11 (hR₁_trans ha ha2_LR2) hLR2_a2 (hg_mono _ _ (hR₁_trans ha ha2_LR2))
      -- r₂ (R a₂) (L (R a₂)) (g (L (R a₂))) ≤L₂ f (R a₂)
      have hmidL : L₂ (E₁.R a₂) (E₁.R a₂)
          (r₂ (E₁.R a₂) (E₁.L (E₁.R a₂)) (g (E₁.L (E₁.R a₂)))) (f (E₁.R a₂)) := harr _ _ hx22
      have hlr2_refl : E₁.R_le (E₁.L (E₁.R a₂)) (E₁.L (E₁.R a₂)) :=
        hR₁_refl _ (Or.inr ⟨a₂, ha2_LR2⟩)
      have hg_self : R₂ (E₁.L (E₁.R a₂)) a₂ (g (E₁.L (E₁.R a₂))) (g (E₁.L (E₁.R a₂))) :=
        hmono_R₂ hlr2_refl hlr2_refl hLR2_a2 (hg_mono _ _ hlr2_refl)
      -- Shift g (L (R a₂)) along r₂ from a₂ to L (R a₂) via galois_prop_inv at (R a₂, a₂)
      have hdom_g : inDom (hE₂ (E₁.R a₂) a₂ hgal22).R_le (g (E₁.L (E₁.R a₂))) := by
        rw [hE₂_R_le]; exact ⟨_, hg_self⟩
      have hcod_f : inCodom (hE₂ (E₁.R a₂) a₂ hgal22).L_le (f (E₁.R a₂)) := by
        rw [hE₂_L_le]; exact ⟨_, hf_mono _ _ hx22⟩
      -- Need r₂ (R a₂) a₂ (g (L (R a₂))) ≤L₂ f (R a₂): use hmono_r₂ on a₂ ≤ L (R a₂)
      have hg_a2_lr2 : R₂ (E₁.L (E₁.R a₂)) (E₁.L (E₁.R a₂)) (g (E₁.L (E₁.R a₂))) (g (E₁.L (E₁.R a₂))) :=
        hg_mono _ _ (hR₁_refl _ (Or.inr ⟨a₂, ha2_LR2⟩))
      have hr_back : L₂ (E₁.R a₂) (E₁.R (E₁.L (E₁.R a₂)))
          (r₂ (E₁.R a₂) a₂ (g (E₁.L (E₁.R a₂))))
          (r₂ (E₁.R a₂) (E₁.L (E₁.R a₂)) (g (E₁.L (E₁.R a₂)))) :=
        hmono_r₂ hx22 hgal22 ha2_LR2 (Or.inl ⟨_, hg_a2_lr2⟩)
      have hr_back' : L₂ (E₁.R a₂) (E₁.R a₂)
          (r₂ (E₁.R a₂) a₂ (g (E₁.L (E₁.R a₂))))
          (r₂ (E₁.R a₂) (E₁.L (E₁.R a₂)) (g (E₁.L (E₁.R a₂)))) :=
        hmono_L₂ hx22 (E₁.unit hx22) (E₁.symm.counit hx22) hr_back
      have hL_tot : L₂ (E₁.R a₂) (E₁.R a₂) (r₂ (E₁.R a₂) a₂ (g (E₁.L (E₁.R a₂)))) (f (E₁.R a₂)) :=
        hL₂_trans hr_back' hmidL
      have hR_gal : R₂ (E₁.L (E₁.R a₂)) a₂ (g (E₁.L (E₁.R a₂))) (l₂ a₂ (E₁.R a₂) (f (E₁.R a₂))) := by
        have hp := (hE₂ (E₁.R a₂) a₂ hgal22).galois_prop_inv _ _ hdom_g hcod_f
        rw [hE₂_L_le, hE₂_R_le, hE₂_L, hE₂_R] at hp
        exact hp.mp hL_tot
      have hs2 : R₂ a₁ a₂ (g (E₁.L (E₁.R a₂))) (l₂ a₂ (E₁.R a₂) (f (E₁.R a₂))) :=
        hmono_R₂ (hR₁_trans ha ha2_LR2) hLR2_a2 ha22 hR_gal
      exact hR₂_trans hs1 hs2
    · rintro ⟨harr, _, _⟩
      refine ⟨?_, hR_step g g hg_mono, hf_mono⟩
      intro x₁ x₂ hx
      have hx11 : E₁.L_le x₁ x₁ := hL₁_refl x₁ (Or.inl ⟨x₂, hx⟩)
      have hx22 : E₁.L_le x₂ x₂ := hL₁_refl x₂ (Or.inr ⟨x₁, hx⟩)
      have ha12 : E₁.R_le (E₁.L x₁) (E₁.L x₂) := E₁.L_mono x₁ x₂ hx
      have ha11 : E₁.R_le (E₁.L x₁) (E₁.L x₁) := hR₁_refl _ (Or.inl ⟨_, ha12⟩)
      have ha22 : E₁.R_le (E₁.L x₂) (E₁.L x₂) := hR₁_refl _ (Or.inr ⟨_, ha12⟩)
      have hgal11 : E₁.galoisRel x₁ (E₁.L x₁) := E₁.unit_galoisRel hx11
      have hgal12 : E₁.galoisRel x₁ (E₁.L x₂) := E₁.unit_galoisRel hx
      have hgal22 : E₁.galoisRel x₂ (E₁.L x₂) := E₁.unit_galoisRel hx22
      have h1_RL1 : E₁.L_le x₁ (E₁.R (E₁.L x₁)) := E₁.unit hx11
      have hRL1_x1 : E₁.L_le (E₁.R (E₁.L x₁)) x₁ := E₁.symm.counit hx11
      have hRL2_x2 : E₁.L_le (E₁.R (E₁.L x₂)) x₂ := E₁.symm.counit hx22
      have hx2_RL2 : E₁.L_le x₂ (E₁.R (E₁.L x₂)) := E₁.unit hx22
      have hRL1_x2 : E₁.L_le (E₁.R (E₁.L x₁)) x₂ := hL₁_trans hRL1_x1 hx
      -- g (L x₁) ≤R₂ l₂ (L x₂) (R (L x₂)) (f (R (L x₂)))
      have hgf : R₂ (E₁.L x₁) (E₁.L x₂) (g (E₁.L x₁))
          (l₂ (E₁.L x₂) (E₁.R (E₁.L x₂)) (f (E₁.R (E₁.L x₂)))) := harr _ _ ha12
      -- Shift l₂ from (L x₂, R (L x₂)) to (L x₂, x₁): use hgal at (x₂, L x₂) instead!
      have hgf22 : R₂ (E₁.L x₂) (E₁.L x₂) (g (E₁.L x₂))
          (l₂ (E₁.L x₂) (E₁.R (E₁.L x₂)) (f (E₁.R (E₁.L x₂)))) := harr _ _ ha22
      -- Use hmono_l₂ on x₂ ≤ R (L x₂) L₁/ L x₂ ≤ L x₂? Wait: need l₂ (L x₂) (R (L x₂)) ≤ l₂ (L x₂) x₂!
      -- Since R (L x₂) ≤L₁ x₂ and x₂ L₁/ L x₂:
      have hf_self : L₂ (E₁.R (E₁.L x₂)) (E₁.R (E₁.L x₂)) (f (E₁.R (E₁.L x₂))) (f (E₁.R (E₁.L x₂))) :=
        hf_mono _ _ (hL₁_refl _ (Or.inl ⟨x₂, hRL2_x2⟩))
      have hl_shift : R₂ (E₁.L (E₁.R (E₁.L x₂))) (E₁.L x₂)
          (l₂ (E₁.L x₂) (E₁.R (E₁.L x₂)) (f (E₁.R (E₁.L x₂))))
          (l₂ (E₁.L x₂) x₂ (f (E₁.R (E₁.L x₂)))) :=
        hmono_l₂ hRL2_x2 hgal22 ha22 (Or.inl ⟨_, hf_self⟩)
      have hl_shift' : R₂ (E₁.L x₂) (E₁.L x₂)
          (l₂ (E₁.L x₂) (E₁.R (E₁.L x₂)) (f (E₁.R (E₁.L x₂))))
          (l₂ (E₁.L x₂) x₂ (f (E₁.R (E₁.L x₂)))) :=
        hmono_R₂ (E₁.symm.unit ha22) (E₁.counit ha22) ha22 hl_shift
      have hgf_shifted : R₂ (E₁.L x₂) (E₁.L x₂) (g (E₁.L x₂))
          (l₂ (E₁.L x₂) x₂ (f (E₁.R (E₁.L x₂)))) :=
        hR₂_trans hgf22 hl_shift'
      -- Also lift g (L x₁) ≤R₂ g (L x₂) then apply galois_prop_inv at (x₂, L x₂)
      have hdom_g2 : inDom (hE₂ x₂ (E₁.L x₂) hgal22).R_le (g (E₁.L x₂)) := by
        rw [hE₂_R_le]; exact ⟨_, hgf_shifted⟩
      have hcod_f2 : inCodom (hE₂ x₂ (E₁.L x₂) hgal22).L_le (f (E₁.R (E₁.L x₂))) := by
        rw [hE₂_L_le]; exact ⟨_, hf_mono _ _ hx2_RL2⟩
      have hL_gal2 : L₂ x₂ (E₁.R (E₁.L x₂)) (r₂ x₂ (E₁.L x₂) (g (E₁.L x₂))) (f (E₁.R (E₁.L x₂))) := by
        have hp := (hE₂ x₂ (E₁.L x₂) hgal22).galois_prop_inv _ _ hdom_g2 hcod_f2
        rw [hE₂_L_le, hE₂_R_le, hE₂_L, hE₂_R] at hp
        exact hp.mpr hgf_shifted
      -- Chain: r₂ x₁ (L x₁) (g (L x₁)) ≤ r₂ x₂ (L x₂) (g (L x₂)) ≤ f (R (L x₂)) ≤ f x₂
      have hs1 : L₂ x₁ x₂ (r₂ x₁ (E₁.L x₁) (g (E₁.L x₁))) (r₂ x₂ (E₁.L x₂) (g (E₁.L x₂))) :=
        hR_step g g hg_mono x₁ x₂ hx
      have hs2 : L₂ x₁ x₂ (r₂ x₂ (E₁.L x₂) (g (E₁.L x₂))) (f (E₁.R (E₁.L x₂))) :=
        hmono_L₂ hx hx2_RL2 hRL2_x2 hL_gal2
      have hs3 : L₂ x₁ x₂ (f (E₁.R (E₁.L x₂))) (f x₂) :=
        hmono_L₂ (hL₁_trans hx hx2_RL2) hRL2_x2 hx22 (hf_mono _ _ hRL2_x2)
      exact hL₂_trans (hL₂_trans hs1 hs2) hs3

/-- Kappelmann §4.2 Theorem 3: Product closure of `PartialGaloisConnection`. -/
def _root_.Metatheory.PartialGaloisConnection.prod {A₀ A B₀ B : Type}
    (G₁ : PartialGaloisConnection A₀ A) (G₂ : PartialGaloisConnection B₀ B) :
    PartialGaloisConnection (A₀ × B₀) (A × B) where
  L_le := Rel.prod G₁.L_le G₂.L_le
  R_le := Rel.prod G₁.R_le G₂.R_le
  L p := (G₁.L p.1, G₂.L p.2)
  R q := (G₁.R q.1, G₂.R q.2)
  L_mono p₁ p₂ h := ⟨G₁.L_mono p₁.1 p₂.1 h.1, G₂.L_mono p₁.2 p₂.2 h.2⟩
  R_mono q₁ q₂ h := ⟨G₁.R_mono q₁.1 q₂.1 h.1, G₂.R_mono q₁.2 q₂.2 h.2⟩
  galois_prop p q hp hq := by
    obtain ⟨p', hp1, hp2⟩ := hp
    obtain ⟨q', hq1, hq2⟩ := hq
    exact and_congr
      (G₁.galois_prop p.1 q.1 ⟨p'.1, hp1⟩ ⟨q'.1, hq1⟩)
      (G₂.galois_prop p.2 q.2 ⟨p'.2, hp2⟩ ⟨q'.2, hq2⟩)

/-- Kappelmann §4.2 Theorem 4: the Galois relator of `G₁.prod G₂` coincides
identically with `Rel.prod G₁.galoisRel G₂.galoisRel`! -/
theorem _root_.Metatheory.PartialGaloisConnection.galoisRel_prod_iff {A₀ A B₀ B : Type}
    (G₁ : PartialGaloisConnection A₀ A) (G₂ : PartialGaloisConnection B₀ B)
    (p : A₀ × B₀) (q : A × B) :
    (G₁.prod G₂).galoisRel p q ↔ Rel.prod G₁.galoisRel G₂.galoisRel p q := by
  constructor
  · rintro ⟨⟨⟨q₁, q₂⟩, hq1, hq2⟩, hl1, hl2⟩
    exact ⟨⟨⟨q₁, hq1⟩, hl1⟩, ⟨⟨q₂, hq2⟩, hl2⟩⟩
  · rintro ⟨⟨⟨q₁, hq1⟩, hl1⟩, ⟨⟨q₂, hq2⟩, hl2⟩⟩
    exact ⟨⟨(q₁, q₂), hq1, hq2⟩, hl1, hl2⟩

/-- Kappelmann §4.2 Theorem 3: Product closure of `PartialGaloisEquiv`. -/
def _root_.Metatheory.PartialGaloisEquiv.prod {A₀ A B₀ B : Type}
    (E₁ : PartialGaloisEquiv A₀ A) (E₂ : PartialGaloisEquiv B₀ B) :
    PartialGaloisEquiv (A₀ × B₀) (A × B) :=
  let fwd := E₁.toPartialGaloisConnection.prod E₂.toPartialGaloisConnection
  let bwd := E₁.symm.toPartialGaloisConnection.prod E₂.symm.toPartialGaloisConnection
  { fwd with galois_prop_inv := bwd.galois_prop }

end KappelmannClosure

/-! ## Trocq (Cohen-Crance-Mahboubi 2024): Choice-Free Asymmetric `(2a, 2b)` Arrow Transport -/

/-- Trocq map class `M2a R`: a constructive transport map `m : A → B` producing
`R`-related outputs (`G2a m R := ∀ a b, m a = b → R a b`). -/
structure HasG2a {A : Type u} {B : Type v} (R : A → B → Prop) where
  map : A → B
  map_rel : ∀ a b, map a = b → R a b

/-- Trocq map class `M2b R`: a constructive transport map `m : A → B` uniquely
determined on all `R`-related pairs (`G2b m R := ∀ a b, R a b → m a = b`). -/
structure HasG2b {A : Type u} {B : Type v} (R : A → B → Prop) where
  map : A → B
  rel_map : ∀ a b, R a b → map a = b

/-- Trocq map class `M3 R`: combined `G2a` and `G2b` on the same map `m : A → B`. -/
structure HasG3 {A : Type u} {B : Type v} (R : A → B → Prop) where
  map : A → B
  map_rel : ∀ a b, map a = b → R a b
  rel_map : ∀ a b, R a b → map a = b

def HasG3.toG2a {A : Type u} {B : Type v} {R : A → B → Prop} (h : HasG3 R) : HasG2a R :=
  ⟨h.map, h.map_rel⟩

def HasG3.toG2b {A : Type u} {B : Type v} {R : A → B → Prop} (h : HasG3 R) : HasG2b R :=
  ⟨h.map, h.rel_map⟩

/-- Trocq `D→(2a, 0) = ((0, 2b), (2a, 0))` (Figure 2, Cohen-Crance-Mahboubi 2024):
choice-free, axiom-free asymmetric arrow lifting! Needs `2b` contravariantly on
the domain (`Rel.conv R_A`) and `2a` covariantly on the codomain (`R_B`). -/
def HasG2a.arr {A₀ : Type u₁} {A : Type v₁} {B₀ : Type u₂} {B : Type v₂}
    {R_A : A₀ → A → Prop} {R_B : B₀ → B → Prop}
    (hA : HasG2b (Rel.conv R_A)) (hB : HasG2a R_B) :
    HasG2a (Rel.arr R_A R_B) where
  map f a := hB.map (f (hA.map a))
  map_rel f g hfg a₀ a ha := by
    have ha_eq : hA.map a = a₀ := hA.rel_map a a₀ ha
    subst hfg
    dsimp only
    rw [ha_eq]
    exact hB.map_rel (f a₀) (hB.map (f a₀)) rfl

/-- Pointwise axiom-free core of Trocq `D→(2b, 0) = ((0, 2a), (2b, 0))`:
needs `2a` contravariantly on the domain (`Rel.conv R_A`) and `2b` covariantly
on the codomain (`R_B`). -/
theorem HasG2b.arr_pointwise {A₀ : Type u₁} {A : Type v₁} {B₀ : Type u₂} {B : Type v₂}
    {R_A : A₀ → A → Prop} {R_B : B₀ → B → Prop}
    (hA : HasG2a (Rel.conv R_A)) (hB : HasG2b R_B)
    {f : A₀ → B₀} {g : A → B} (hfg : Rel.arr R_A R_B f g) (a : A) :
    hB.map (f (hA.map a)) = g a :=
  hB.rel_map (f (hA.map a)) (g a) (hfg (hA.map a) a (hA.map_rel a (hA.map a) rfl))

/-- Trocq `D→(2b, 0) = ((0, 2a), (2b, 0))` (Figure 2, Cohen-Crance-Mahboubi 2024):
choice-free asymmetric arrow lifting using only `funext` (zero `Classical.choice`). -/
def HasG2b.arr {A₀ : Type u₁} {A : Type v₁} {B₀ : Type u₂} {B : Type v₂}
    {R_A : A₀ → A → Prop} {R_B : B₀ → B → Prop}
    (hA : HasG2a (Rel.conv R_A)) (hB : HasG2b R_B) :
    HasG2b (Rel.arr R_A R_B) where
  map f a := hB.map (f (hA.map a))
  rel_map _ _ hfg := funext (HasG2b.arr_pointwise hA hB hfg)

/-- Trocq `D→(3, 0) = ((0, 3), (3, 0))` (choice-free, zero `Classical.choice`). -/
def HasG3.arr {A₀ : Type u₁} {A : Type v₁} {B₀ : Type u₂} {B : Type v₂}
    {R_A : A₀ → A → Prop} {R_B : B₀ → B → Prop}
    (hA : HasG3 (Rel.conv R_A)) (hB : HasG3 R_B) :
    HasG3 (Rel.arr R_A R_B) where
  map f a := hB.map (f (hA.map a))
  map_rel := (HasG2a.arr hA.toG2b hB.toG2a).map_rel
  rel_map := (HasG2b.arr hA.toG2a hB.toG2b).rel_map

/-- Symmetric converse arrow lifting `D→(0, 2a) = ((2b, 0), (0, 2a))` (axiom-free). -/
def HasG2a.arr_conv {A₀ : Type u₁} {A : Type v₁} {B₀ : Type u₂} {B : Type v₂}
    {R_A : A₀ → A → Prop} {R_B : B₀ → B → Prop}
    (hA : HasG2b R_A) (hB : HasG2a (Rel.conv R_B)) :
    HasG2a (Rel.conv (Rel.arr R_A R_B)) where
  map g a₀ := hB.map (g (hA.map a₀))
  map_rel g f hgf a₀ a ha := by
    have ha_eq : hA.map a₀ = a := hA.rel_map a₀ a ha
    subst hgf
    dsimp only
    rw [ha_eq]
    exact hB.map_rel (g a) (hB.map (g a)) rfl

/-- Symmetric converse arrow lifting `D→(0, 2b) = ((2a, 0), (0, 2b))` (zero `Classical.choice`). -/
def HasG2b.arr_conv {A₀ : Type u₁} {A : Type v₁} {B₀ : Type u₂} {B : Type v₂}
    {R_A : A₀ → A → Prop} {R_B : B₀ → B → Prop}
    (hA : HasG2a R_A) (hB : HasG2b (Rel.conv R_B)) :
    HasG2b (Rel.conv (Rel.arr R_A R_B)) where
  map g a₀ := hB.map (g (hA.map a₀))
  rel_map g f hfg := funext fun a₀ =>
    hB.rel_map (g (hA.map a₀)) (f a₀) (hfg a₀ (hA.map a₀) (hA.map_rel a₀ (hA.map a₀) rfl))

/-- Trocq dependent Π-type lifting `DΠ(2b, 0) = ((0, 2a), (2b, 0))` (Figure 2):
choice-free lifting over `Rel.darr` where `hA : HasG2a (Rel.conv R_A)` supplies
the proof witness indexing the dependent codomain relation `R_B`. -/
def HasG2b.darr {A₀ : Type u₁} {A : Type v₁} {B₀ : A₀ → Type u₂} {B : A → Type v₂}
    {R_A : A₀ → A → Prop} {R_B : ∀ a₀ a, R_A a₀ a → B₀ a₀ → B a → Prop}
    (hA : HasG2a (Rel.conv R_A))
    (hB : ∀ a, HasG2b (R_B (hA.map a) a (hA.map_rel a (hA.map a) rfl))) :
    HasG2b (Rel.darr R_A R_B) where
  map f a := (hB a).map (f (hA.map a))
  rel_map f g hfg := funext fun a =>
    (hB a).rel_map (f (hA.map a)) (g a) (hfg (hA.map a) a (hA.map_rel a (hA.map a) rfl))

/-- Transport a function `f : A₀ → B₀` via `HasG2a.arr` and obtain an axiom-free
`Correspondence.Preserves` proof for `(f, m)`! -/
theorem HasG2a.toCorrespondencePreserves {A₀ A B₀ B : Type}
    {R_A : A₀ → A → Prop} {R_B : B₀ → B → Prop}
    (hA : HasG2b (Rel.conv R_A)) (hB : HasG2a R_B) (f : A₀ → B₀) :
    (⟨R_A, R_B⟩ : Correspondence A₀ B₀ A B).Preserves f ((HasG2a.arr hA hB).map f) :=
  (HasG2a.arr hA hB).map_rel f _ rfl

/-- Trocq `HasG2a`/`HasG2b` combinators for `Eq`, `Prod`, `Option`, `Except`, `List`. -/
def HasG2a.eq {X : Type u} : HasG2a (Eq (α := X)) := ⟨id, fun _ _ h => h⟩
def HasG2b.eq {X : Type u} : HasG2b (Eq (α := X)) := ⟨id, fun _ _ h => h⟩
def HasG3.eq {X : Type u} : HasG3 (Eq (α := X)) := ⟨id, fun _ _ h => h, fun _ _ h => h⟩

def HasG2a.prod {A₀ : Type u₁} {A : Type v₁} {B₀ : Type u₂} {B : Type v₂}
    {R : A₀ → A → Prop} {S : B₀ → B → Prop} (h₁ : HasG2a R) (h₂ : HasG2a S) :
    HasG2a (Rel.prod R S) where
  map p := (h₁.map p.1, h₂.map p.2)
  map_rel p q h := by subst h; exact ⟨h₁.map_rel p.1 _ rfl, h₂.map_rel p.2 _ rfl⟩

def HasG2b.prod {A₀ : Type u₁} {A : Type v₁} {B₀ : Type u₂} {B : Type v₂}
    {R : A₀ → A → Prop} {S : B₀ → B → Prop} (h₁ : HasG2b R) (h₂ : HasG2b S) :
    HasG2b (Rel.prod R S) where
  map p := (h₁.map p.1, h₂.map p.2)
  rel_map p q h := Prod.ext (h₁.rel_map p.1 q.1 h.1) (h₂.rel_map p.2 q.2 h.2)

def HasG2a.option {A₀ : Type u} {A : Type v} {R : A₀ → A → Prop} (h : HasG2a R) :
    HasG2a (Rel.option R) where
  map := Option.map h.map
  map_rel a b hab := by
    subst hab
    cases a with
    | none => exact .none
    | some x => exact .some (h.map_rel x _ rfl)

def HasG2b.option {A₀ : Type u} {A : Type v} {R : A₀ → A → Prop} (h : HasG2b R) :
    HasG2b (Rel.option R) where
  map := Option.map h.map
  rel_map a b hab := by
    cases hab with
    | none => rfl
    | some hx => exact congrArg Option.some (h.rel_map _ _ hx)

def HasG2a.except {ε₀ : Type u₁} {ε : Type v₁} {α₀ : Type u₂} {α : Type v₂}
    {E : ε₀ → ε → Prop} {R : α₀ → α → Prop} (hE : HasG2a E) (hR : HasG2a R) :
    HasG2a (Rel.except E R) where
  map
    | .error e => .error (hE.map e)
    | .ok a => .ok (hR.map a)
  map_rel x y h := by
    subst h
    cases x with
    | error e => exact .error (hE.map_rel e _ rfl)
    | ok a => exact .ok (hR.map_rel a _ rfl)

def HasG2b.except {ε₀ : Type u₁} {ε : Type v₁} {α₀ : Type u₂} {α : Type v₂}
    {E : ε₀ → ε → Prop} {R : α₀ → α → Prop} (hE : HasG2b E) (hR : HasG2b R) :
    HasG2b (Rel.except E R) where
  map
    | .error e => .error (hE.map e)
    | .ok a => .ok (hR.map a)
  rel_map x y h := by
    cases h with
    | error he => exact congrArg Except.error (hE.rel_map _ _ he)
    | ok ha => exact congrArg Except.ok (hR.rel_map _ _ ha)

def HasG2a.list {A₀ A : Type} {R : A₀ → A → Prop} (h : HasG2a R) :
    HasG2a (Rel.list R) where
  map := List.map h.map
  map_rel xs ys hxy := by
    subst hxy
    induction xs with
    | nil => exact .nil
    | cons a rest ih => exact .cons (h.map_rel a _ rfl) ih

def HasG2b.list {A₀ A : Type} {R : A₀ → A → Prop} (h : HasG2b R) :
    HasG2b (Rel.list R) where
  map := List.map h.map
  rel_map xs ys hxy := by
    induction hxy with
    | nil => rfl
    | cons ha _ ih => simp [List.map, h.rel_map _ _ ha, ih]

/-- Bridge: any `PartialGaloisConnection` whose left relation is globally reflexive
gives `HasG2a G.galoisRel` with map `G.L` (axiom-free). -/
def HasG2a.ofPartialGalois {X₀ : Type u} {X : Type v} (G : PartialGaloisConnection X₀ X)
    (hrefl : ∀ x₀, G.L_le x₀ x₀) : HasG2a G.galoisRel where
  map := G.L
  map_rel x₀ x h := by subst h; exact G.unit_galoisRel (hrefl x₀)

/-- Bridge: any `PartialGaloisConnection` whose right relation is globally reflexive
gives `HasG2a (Rel.conv G.galoisRel)` with map `G.R` (axiom-free). -/
def HasG2a.ofPartialGaloisConv {X₀ : Type u} {X : Type v} (G : PartialGaloisConnection X₀ X)
    (hrefl : ∀ x, G.R_le x x) : HasG2a (Rel.conv G.galoisRel) where
  map := G.R
  map_rel x x₀ h := by subst h; exact ⟨⟨x, hrefl x⟩, G.R_mono x x (hrefl x)⟩

/-- Bridge: any `PartialRetraction` yields `HasG2a (Rel.conv g.rel)` via `g.encode`
and `HasG2b g.rel` via `(g.decode ·).getD default` (both axiom-free). -/
def HasG2a.ofPartialRetractionConv {X₀ X : Type} (g : PartialRetraction X₀ X) :
    HasG2a (Rel.conv g.rel) where
  map := g.encode
  map_rel x x₀ h := by subst h; exact g.rel_encode x

def HasG2b.ofPartialRetraction {X₀ X : Type} [Inhabited X]
    (g : PartialRetraction X₀ X) : HasG2b g.rel where
  map x₀ := (g.decode x₀).getD default
  rel_map x₀ x h := by
    change (g.decode x₀).getD default = x
    rw [h]; rfl

end Diffo

#print axioms Diffo.Rel.array_iff_size_get
#print axioms Diffo.Rel.perQuotient_dom_iff
#print axioms Diffo.Rel.perQuotient_eq_iff
#print axioms Diffo.Rel.inducedPER_dom_iff
#print axioms Diffo.Rel.prod_dom_iff
#print axioms Diffo.Rel.prod_junk_iff
#print axioms Diffo.Rel.darr_nondep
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
#print axioms Metatheory.PartialGaloisConnection.arr
#print axioms Metatheory.PartialGaloisConnection.galoisRel_arr_iff
#print axioms Metatheory.PartialGaloisEquiv.arr
#print axioms Metatheory.PartialGaloisEquiv.darr
#print axioms Metatheory.PartialGaloisConnection.prod
#print axioms Metatheory.PartialGaloisConnection.galoisRel_prod_iff
#print axioms Metatheory.PartialGaloisEquiv.prod
#print axioms Diffo.HasG2a.arr
#print axioms Diffo.HasG2b.arr_pointwise
#print axioms Diffo.HasG2b.arr
#print axioms Diffo.HasG3.arr
#print axioms Diffo.HasG2a.arr_conv
#print axioms Diffo.HasG2b.arr_conv
#print axioms Diffo.HasG2b.darr
#print axioms Diffo.HasG2a.toCorrespondencePreserves
#print axioms Diffo.HasG2a.ofPartialGalois
#print axioms Diffo.HasG2a.ofPartialGaloisConv
#print axioms Diffo.HasG2a.ofPartialRetractionConv
#print axioms Diffo.HasG2b.ofPartialRetraction
