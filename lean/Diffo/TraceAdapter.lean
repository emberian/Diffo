import Diffo.Codecs
import Metatheory

namespace Diffo

open Lean Metatheory

/-- A model carries private state between operations, never between requests.
The postcondition sees the state *before* the operation. Supplying no claim
is distinct from a claim which accepts both observations. -/
structure TraceAdapter (S O : Type) where
  initial : Value → WireDecode S
  step : S × O → S × Observation
  admit : S → O → Bool := fun _ _ => true
  check : Option (S → O → Observation → Bool) := none

namespace TraceAdapter

variable {S O : Type} [FromWire O] (a : TraceAdapter S O)

private def advance (s : S) (raw : Value) :
    Protocol (Option S × Observation × Option (Observation → Bool)) := do
  match fromWire (α := O) raw with
  | .error (.schemaError msg) => throw msg
  | .error (.typeRejected _) => return (none, .rejected "type", none)
  | .ok op =>
    unless a.admit s op do return (none, .rejected "precondition", none)
    let (next, obs) := a.step (s, op)
    if let .rejected _ := obs then throw "use admit for trace preconditions"
    return (some next, obs, a.check.map (fun q => q s op))

/-- Total transition for the trace theory. The terminal state is absorbing.
Schema faults propagate as protocol failures, outside the observation table. -/
def transition : Option S × Value → Option S × Protocol Observation
  | (none, _) => (none, .ok (.rejected "type"))
  | (some s, raw) =>
    match a.advance s raw with
    | .error msg => (none, .error msg)
    | .ok (next, obs, _) => (next, .ok obs)

/-- The actual adapter evaluator, with the same indices as stateAt and worldAt. -/
def evaluate (s : S) (ops : List Value) :=
  runObs a.transition (some s) ops

private def answers (xs : List (Protocol Observation)) : Protocol Json := do
  let mut steps := #[]
  for x in xs do
    match ← x with
    | .ok v => steps := steps.push (result v)
    | .error msg => steps := steps.push (errorReply msg)
    | .rejected why =>
      steps := steps.push (rejected why)
      break
  return tagged "steps" (.arr steps)

def handler : TraceHandler where
  run v := do
    let (init, ops) ← traceInput v
    match a.initial init with
    | .error (.typeRejected _) => answers [.ok (.rejected "type")]
    | .error (.schemaError msg) => throw msg
    | .ok s => answers (a.evaluate s ops).2
  checkQ v outputs := do
    let (init, ops) ← traceInput v
    unless !outputs.isEmpty && outputs.length ≤ ops.length do throw "invalid prefix length"
    let .ok start := a.initial init | throw "invalid initial state"
    let mut s := start
    let mut checks := #[]
    for op in ops, original in outputs do
      if let .rejected _ := original then throw "cannot check a rejection"
      let (some next, model, claim) ← a.advance s op | throw "prefix outside domain"
      let decision := match claim with
        | none => Json.null
        | some q => Json.mkObj [("original", .bool (q original)), ("model", .bool (q model))]
      checks := checks.push decision
      s := next
    return tagged "checks" (.arr checks)

end TraceAdapter
end Diffo
