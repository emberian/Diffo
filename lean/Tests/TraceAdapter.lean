import Diffo.TraceAdapter

namespace Tests.TraceAdapter

open Diffo Metatheory Lean

private def counter (forget : Bool) : Diffo.TraceAdapter Nat Nat where
  initial := fromWire
  step := fun (n, amount) =>
    (if forget then n else n + amount, .ok (toWire n))
  check := some fun n _ obs => obs == .ok (toWire n)

private abbrev State := Option Nat
private abbrev Output := Protocol Observation
private def schedule : KripkeSchedule Nat State Value where
  advance w _ := w + 1
  advance_mono _ _ := Nat.le_succ _

private def relation (R : State → State → Prop) :
    KripkeRel Nat State Value Output State Value Output where
  sim _ := R
  opRel _ := Eq
  obsRel _ := Eq
  sim_mono _ h := h
  obsRel_mono _ h := h

private abbrev good := (counter false).transition
private abbrev bad := (counter true).transition

private theorem sim : KripkeTraceSim (relation Eq) schedule good good := by
  rintro _ s t x y ⟨hs, ho⟩
  change s = t at hs
  change x = y at ho
  subst t y
  exact ⟨rfl, rfl⟩

example (s : Nat) (ops : List Value) :
    ListRel Eq ((counter false).evaluate s ops).2 ((counter false).evaluate s ops).2 := by
  have hops : TraceOpsRelated (relation Eq) schedule good 0 (some s) ops ops :=
    ⟨rfl, fun _ _ => rfl⟩
  exact (kripke_trace_transfer sim (m₀ := some s) rfl hops).2.2.2

private def ops : List Value := [.integer 7, .integer 0]
private def visible := relation (fun _ _ => True)
private def claims (_ : Nat) : List (Claim (State × Value) (State × Output)) := []

-- Forgetting the increment changes private state immediately. The observational
-- relation ignores private state, so every first-divergence witness points to
-- the second transition. The executable adapter below also reports 0 then 7.
example : ∃ d : FirstDivergence visible schedule claims good bad 0
    (some 0) (some 0) ops ops rfl, d.step = 1 := by
  have h : ¬ ListRel Eq ((counter false).evaluate 0 ops).2
                        ((counter true).evaluate 0 ops).2 := by
    intro he
    have impossible := he.getElem 1 (by exact Nat.lt_succ_self 1)
    change (Except.ok (.ok (.integer 7)) : Output) = .ok (.ok (.integer 0)) at impossible
    cases impossible
  obtain ⟨d⟩ := kripke_first_divergence (K := visible) (sched := schedule) claims
    (f_step := good) (m_step := bad) (w₀ := 0) (s₀ := some 0) (m₀ := some 0)
    (os₀ := ops) (os := ops) rfl trivial (.inr h)
  refine ⟨d, ?_⟩
  have hlt : d.step < 2 := d.step_lt
  have hn : d.step ≠ 0 := by
    intro hz
    have hd := d.step_diverges
    simp only [hz] at hd
    exact hd ⟨trivial, rfl⟩
  omega

private def input : Value := .record [("init", .integer 0), ("steps", .list ops)]
private def request (a : Diffo.TraceAdapter Nat Nat) (op : String)
    (outputs : Array Json := #[]) : Json :=
  handleJsonlLine [] (Json.mkObj [("op", op), ("theorem", "counter"),
    ("value", encode input), ("outputs", .arr outputs)]).compress [("counter", a.handler)]

#guard request (counter false) "run_trace" ==
  tagged "steps" (.arr #[result (.integer 0), result (.integer 7)])
#guard request (counter true) "run_trace" ==
  tagged "steps" (.arr #[result (.integer 0), result (.integer 0)])
#guard request { counter false with admit := fun s _ => s == 0 } "run_trace" ==
  tagged "steps" (.arr #[result (.integer 0), rejected "precondition"])
#guard request (counter false) "check_trace_q" #[result (.integer 0), result (.integer 3)] ==
  tagged "checks" (.arr #[Json.mkObj [("original", true), ("model", true)],
                          Json.mkObj [("original", false), ("model", true)]])

end Tests.TraceAdapter
