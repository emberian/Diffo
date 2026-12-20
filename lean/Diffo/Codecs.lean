/-
General wire codecs (`FromWire` / `ToWire`), field-named `Record` helpers,
`1..6`-ary curried function adapter combinators, and a reusable JSONL worker
dispatcher for Lean adapters.
-/
import Diffo.Message
import Diffo.Reply

namespace Diffo

open Lean

/-! ## Typed wire decode outcomes -/

/-- Distinguishes values outside a Lean domain (`{"rejected": "type"}`) from
wire/schema mismatches (`{"protocol_error": ...}`). -/
inductive WireDecodeError where
  | typeRejected (why : String)
  | schemaError (why : String)
  deriving BEq, Repr, Inhabited

abbrev WireDecode := Except WireDecodeError

class FromWire (α : Type) where
  fromWire : Value → WireDecode α

class ToWire (α : Type) where
  toWire : α → Value

export FromWire (fromWire)
export ToWire (toWire)

def fromWire? [FromWire α] (v : Value) : Option α :=
  match fromWire v with
  | .ok a => some a
  | .error _ => none

private def rejectType (expected : String) : WireDecode α :=
  .error (.typeRejected s!"expected {expected}")

/-! ## Core scalar & systems instances -/

instance : FromWire Value where
  fromWire v := .ok v

instance : ToWire Value where
  toWire v := v

instance : FromWire Unit where
  fromWire
    | .nilValue => .ok ()
    | _ => rejectType "none"

instance : ToWire Unit where
  toWire _ := .nilValue

instance : FromWire Bool where
  fromWire
    | .boolean b => .ok b
    | _ => rejectType "bool"

instance : ToWire Bool where
  toWire b := .boolean b

instance : FromWire Int where
  fromWire
    | .integer i => .ok i
    | _ => rejectType "int"

instance : ToWire Int where
  toWire i := .integer i

instance : FromWire Nat where
  fromWire
    | .integer i =>
      if i ≥ 0 then .ok i.toNat else rejectType "non-negative int (Nat)"
    | _ => rejectType "Nat"

instance : ToWire Nat where
  toWire n := .integer (Int.ofNat n)

instance : FromWire String where
  fromWire
    | .text s => .ok s
    | _ => rejectType "str"

instance : ToWire String where
  toWire s := .text s

instance : FromWire ByteArray where
  fromWire
    | .bytes bs => .ok bs
    | _ => rejectType "bytes"

instance : ToWire ByteArray where
  toWire bs := .bytes bs

instance : FromWire WireFloat where
  fromWire
    | .float x => .ok x
    | _ => rejectType "float"

instance : ToWire WireFloat where
  toWire x := .float x

instance : FromWire Float where
  fromWire
    | .float x => .ok x.toFloat
    | _ => rejectType "float"

instance : ToWire Float where
  toWire x := .float (WireFloat.ofFloat x)

/-! ## Fixed-width unsigned, signed, and `BitVec` codecs -/

private def decodeBoundedNat (bits : Nat) (label : String) (v : Value) : WireDecode Nat :=
  match v with
  | .integer i =>
    if 0 ≤ i ∧ i < Int.ofNat (2 ^ bits) then .ok i.toNat
    else rejectType s!"{label} in [0, 2^{bits})"
  | _ => rejectType label

private def decodeBoundedInt (bits : Nat) (label : String) (v : Value) : WireDecode Int :=
  let half : Int := Int.ofNat (2 ^ (bits - 1))
  match v with
  | .integer i =>
    if -half ≤ i ∧ i < half then .ok i
    else rejectType s!"{label} in [-2^{bits - 1}, 2^{bits - 1})"
  | _ => rejectType label

instance : FromWire UInt8 where
  fromWire v := UInt8.ofNat <$> decodeBoundedNat 8 "UInt8" v

instance : ToWire UInt8 where
  toWire x := .integer (Int.ofNat x.toNat)

instance : FromWire UInt16 where
  fromWire v := UInt16.ofNat <$> decodeBoundedNat 16 "UInt16" v

instance : ToWire UInt16 where
  toWire x := .integer (Int.ofNat x.toNat)

instance : FromWire UInt32 where
  fromWire v := UInt32.ofNat <$> decodeBoundedNat 32 "UInt32" v

instance : ToWire UInt32 where
  toWire x := .integer (Int.ofNat x.toNat)

instance : FromWire UInt64 where
  fromWire v := UInt64.ofNat <$> decodeBoundedNat 64 "UInt64" v

instance : ToWire UInt64 where
  toWire x := .integer (Int.ofNat x.toNat)

instance : FromWire Int8 where
  fromWire v := Int8.ofInt <$> decodeBoundedInt 8 "Int8" v

instance : ToWire Int8 where
  toWire x := .integer x.toInt

instance : FromWire Int16 where
  fromWire v := Int16.ofInt <$> decodeBoundedInt 16 "Int16" v

instance : ToWire Int16 where
  toWire x := .integer x.toInt

instance : FromWire Int32 where
  fromWire v := Int32.ofInt <$> decodeBoundedInt 32 "Int32" v

instance : ToWire Int32 where
  toWire x := .integer x.toInt

instance : FromWire Int64 where
  fromWire v := Int64.ofInt <$> decodeBoundedInt 64 "Int64" v

instance : ToWire Int64 where
  toWire x := .integer x.toInt

instance {n : Nat} : FromWire (BitVec n) where
  fromWire v := BitVec.ofNat n <$> decodeBoundedNat n s!"BitVec {n}" v

instance {n : Nat} : ToWire (BitVec n) where
  toWire bv := .integer (Int.ofNat bv.toNat)

/-! ## Algebraic & container codecs -/

instance [FromWire α] : FromWire (Option α) where
  fromWire
    | .nilValue => .ok none
    | v => some <$> fromWire v

instance [ToWire α] : ToWire (Option α) where
  toWire
    | none => .nilValue
    | some x => toWire x

instance [FromWire ε] [FromWire α] : FromWire (Except ε α) where
  fromWire
    | .record [("ok", v)] => .ok <$> fromWire v
    | .record [("err", e)] => .error <$> fromWire e
    | _ => rejectType "Except record ({\"ok\": ...} or {\"err\": ...})"

instance [ToWire ε] [ToWire α] : ToWire (Except ε α) where
  toWire
    | .ok a => .record [("ok", toWire a)]
    | .error e => .record [("err", toWire e)]

instance [FromWire α] : FromWire (List α) where
  fromWire
    | .list xs => xs.mapM fromWire
    | _ => rejectType "list"

instance [ToWire α] : ToWire (List α) where
  toWire xs := .list (xs.map toWire)

instance [FromWire α] : FromWire (Array α) where
  fromWire
    | .list xs => List.toArray <$> xs.mapM fromWire
    | _ => rejectType "list (Array)"

instance [ToWire α] : ToWire (Array α) where
  toWire xs := .list (xs.toList.map toWire)

instance [FromWire α] [FromWire β] : FromWire (α × β) where
  fromWire
    | .tuple [a, b] => do
      return (← fromWire a, ← fromWire b)
    | _ => rejectType "2-element tuple"

instance [ToWire α] [ToWire β] : ToWire (α × β) where
  toWire
    | (a, b) => .tuple [toWire a, toWire b]

/-! ## Field-named `Record` helpers -/

/-- Build a key-value entry for `Value.record`. -/
def kv [ToWire α] (key : String) (x : α) : String × Value :=
  (key, toWire x)

/-- Build a `Value.record` from encoded `(key, value)` entries. -/
def mkRecord (fields : List (String × Value)) : Value :=
  .record fields

/-- Validate that `v` is a `Value.record` containing exactly `expectedKeys` (once each).
Non-records trigger a type rejection; mismatched field sets trigger a schema error. -/
def expectRecordExact (expectedKeys : List String) (v : Value) :
    WireDecode (List (String × Value)) := do
  let .record fields := v | rejectType "record"
  unless expectedKeys.eraseDups.length == expectedKeys.length do
    throw (.schemaError "duplicate key in record schema")
  unless fields.length == expectedKeys.length &&
      expectedKeys.all (fun k => (fields.find? (fun (k', _) => k' == k)).isSome) do
    throw (.schemaError s!"expected record fields {expectedKeys}, got {fields.map Prod.fst}")
  return fields

/-- Extract and decode a required field `key` from `fields`. -/
def recordField (α : Type) [FromWire α] (fields : List (String × Value)) (key : String) :
    WireDecode α := do
  let some (_, raw) := fields.find? (fun (k, _) => k == key)
    | throw (.schemaError s!"missing record field: {key}")
  fromWire raw

/-- Extract and decode an optional field `key` (absent or `none` yields `none`). -/
def recordOptField (α : Type) [FromWire α] (fields : List (String × Value)) (key : String) :
    WireDecode (Option α) := do
  match fields.find? (fun (k, _) => k == key) with
  | none => return none
  | some (_, .nilValue) => return none
  | some (_, raw) => some <$> fromWire raw

/-! ## Multi-argument (`1..6`-ary) adapter combinators & JSONL loop -/

/-- Reply helper turning an `Except String ρ` computation into `{"ok": ...}` or
`{"error": ...}` (`err` must follow `"ErrorName: details"`). -/
def replyOfExcept [ToWire ρ] : Except String ρ → Json
  | .ok v => result (toWire v)
  | .error msg => errorReply msg

/-- One stateful unit. Both operations start from the supplied initial state. -/
structure TraceHandler where
  run : Value → Protocol Json
  checkQ : Value → List Observation → Protocol Json

/-- One unit's Lean worker handlers for `run` and `check_q`. -/
structure UnitHandler where
  run : Value → Protocol Json
  checkQ : Value → Observation → Protocol Json

private def liftDecode (d : WireDecode α) (onTypeReject : Json) (k : α → Protocol Json) :
    Protocol Json :=
  match d with
  | .ok a => k a
  | .error (.typeRejected _) => .ok onTypeReject
  | .error (.schemaError msg) => .error msg

private def evalQWith [FromWire ρ] (obs : Observation) (check? : Option (ρ → Option Bool)) :
    Json :=
  match check? with
  | none => unchecked "no executable postcondition supplied"
  | some check =>
    match obs with
    | .ok rawOut =>
      match fromWire (α := ρ) rawOut with
      | .ok y =>
        match check y with
        | some b => verdict b
        | none => unchecked "conclusion decision unavailable"
      | .error _ => unchecked "original output has no model representation"
    | .error _ => unchecked "error output not checked by pure postcondition"
    | .rejected reason => unchecked s!"original rejected: {reason}"

private def mkHandler [ToWire ρ] [FromWire ρ]
    (decodeArgs : Value → WireDecode Args)
    (admit : Args → Option Bool)
    (evalRun : Args → Option ρ)
    (evalQ : Option (Args → ρ → Option Bool)) : UnitHandler where
  run v :=
    liftDecode (decodeArgs v) (rejected "type") fun args =>
      match admit args with
      | some false => .ok (rejected "precondition")
      | none => .error "premise is not executable"
      | some true =>
        match evalRun args with
        | some y => .ok (result (toWire y))
        | none => .error "observation is not executable"
  checkQ v obs :=
    liftDecode (decodeArgs v) (unchecked "outside domain: type") fun args =>
      match admit args with
      | some false => .ok (unchecked "outside domain: precondition")
      | none => .ok (unchecked "unchecked premise")
      | some true => .ok (evalQWith obs (evalQ.map fun f => f args))

/-- 1-ary pure curried function adapter (takes bare `α₁` wire value). -/
def adaptFn1 [FromWire α₁] [ToWire ρ] [FromWire ρ]
    (f : α₁ → ρ)
    (pre : α₁ → Bool := fun _ => true)
    (post? : Option (α₁ → ρ → Bool) := none) : UnitHandler :=
  mkHandler (fromWire (α := α₁))
    (fun a₁ => some (pre a₁))
    (fun a₁ => some (f a₁))
    (post?.map fun q a₁ y => some (q a₁ y))

/-- 1-ary named-field record adapter (`{"k₁": v₁}`). -/
def adaptRecord1 [FromWire α₁] [ToWire ρ] [FromWire ρ]
    (k₁ : String) (f : α₁ → ρ)
    (pre : α₁ → Bool := fun _ => true)
    (post? : Option (α₁ → ρ → Bool) := none) : UnitHandler :=
  mkHandler
    (fun v => do
      let fs ← expectRecordExact [k₁] v
      recordField α₁ fs k₁)
    (fun a₁ => some (pre a₁))
    (fun a₁ => some (f a₁))
    (post?.map fun q a₁ y => some (q a₁ y))

/-- 2-ary named-field record adapter (`{"k₁": v₁, "k₂": v₂}`). -/
def adaptRecord2 [FromWire α₁] [FromWire α₂] [ToWire ρ] [FromWire ρ]
    (keys : String × String) (f : α₁ → α₂ → ρ)
    (pre : α₁ → α₂ → Bool := fun _ _ => true)
    (post? : Option (α₁ → α₂ → ρ → Bool) := none) : UnitHandler :=
  let (k₁, k₂) := keys
  mkHandler
    (fun v => do
      let fs ← expectRecordExact [k₁, k₂] v
      return (← recordField α₁ fs k₁, ← recordField α₂ fs k₂))
    (fun (a₁, a₂) => some (pre a₁ a₂))
    (fun (a₁, a₂) => some (f a₁ a₂))
    (post?.map fun q (a₁, a₂) y => some (q a₁ a₂ y))

/-- 3-ary named-field record adapter. -/
def adaptRecord3 [FromWire α₁] [FromWire α₂] [FromWire α₃] [ToWire ρ] [FromWire ρ]
    (keys : String × String × String) (f : α₁ → α₂ → α₃ → ρ)
    (pre : α₁ → α₂ → α₃ → Bool := fun _ _ _ => true)
    (post? : Option (α₁ → α₂ → α₃ → ρ → Bool) := none) : UnitHandler :=
  let (k₁, k₂, k₃) := keys
  mkHandler
    (fun v => do
      let fs ← expectRecordExact [k₁, k₂, k₃] v
      return (← recordField α₁ fs k₁, ← recordField α₂ fs k₂, ← recordField α₃ fs k₃))
    (fun (a₁, a₂, a₃) => some (pre a₁ a₂ a₃))
    (fun (a₁, a₂, a₃) => some (f a₁ a₂ a₃))
    (post?.map fun q (a₁, a₂, a₃) y => some (q a₁ a₂ a₃ y))

/-- 4-ary named-field record adapter. -/
def adaptRecord4 [FromWire α₁] [FromWire α₂] [FromWire α₃] [FromWire α₄]
    [ToWire ρ] [FromWire ρ]
    (keys : String × String × String × String) (f : α₁ → α₂ → α₃ → α₄ → ρ)
    (pre : α₁ → α₂ → α₃ → α₄ → Bool := fun _ _ _ _ => true)
    (post? : Option (α₁ → α₂ → α₃ → α₄ → ρ → Bool) := none) : UnitHandler :=
  let (k₁, k₂, k₃, k₄) := keys
  mkHandler
    (fun v => do
      let fs ← expectRecordExact [k₁, k₂, k₃, k₄] v
      return (← recordField α₁ fs k₁, ← recordField α₂ fs k₂,
              ← recordField α₃ fs k₃, ← recordField α₄ fs k₄))
    (fun (a₁, a₂, a₃, a₄) => some (pre a₁ a₂ a₃ a₄))
    (fun (a₁, a₂, a₃, a₄) => some (f a₁ a₂ a₃ a₄))
    (post?.map fun q (a₁, a₂, a₃, a₄) y => some (q a₁ a₂ a₃ a₄ y))

/-- 5-ary named-field record adapter. -/
def adaptRecord5 [FromWire α₁] [FromWire α₂] [FromWire α₃] [FromWire α₄] [FromWire α₅]
    [ToWire ρ] [FromWire ρ]
    (keys : String × String × String × String × String)
    (f : α₁ → α₂ → α₃ → α₄ → α₅ → ρ)
    (pre : α₁ → α₂ → α₃ → α₄ → α₅ → Bool := fun _ _ _ _ _ => true)
    (post? : Option (α₁ → α₂ → α₃ → α₄ → α₅ → ρ → Bool) := none) : UnitHandler :=
  let (k₁, k₂, k₃, k₄, k₅) := keys
  mkHandler
    (fun v => do
      let fs ← expectRecordExact [k₁, k₂, k₃, k₄, k₅] v
      return (← recordField α₁ fs k₁, ← recordField α₂ fs k₂, ← recordField α₃ fs k₃,
              ← recordField α₄ fs k₄, ← recordField α₅ fs k₅))
    (fun (a₁, a₂, a₃, a₄, a₅) => some (pre a₁ a₂ a₃ a₄ a₅))
    (fun (a₁, a₂, a₃, a₄, a₅) => some (f a₁ a₂ a₃ a₄ a₅))
    (post?.map fun q (a₁, a₂, a₃, a₄, a₅) y => some (q a₁ a₂ a₃ a₄ a₅ y))

/-- 6-ary named-field record adapter. -/
def adaptRecord6 [FromWire α₁] [FromWire α₂] [FromWire α₃] [FromWire α₄] [FromWire α₅] [FromWire α₆]
    [ToWire ρ] [FromWire ρ]
    (keys : String × String × String × String × String × String)
    (f : α₁ → α₂ → α₃ → α₄ → α₅ → α₆ → ρ)
    (pre : α₁ → α₂ → α₃ → α₄ → α₅ → α₆ → Bool := fun _ _ _ _ _ _ => true)
    (post? : Option (α₁ → α₂ → α₃ → α₄ → α₅ → α₆ → ρ → Bool) := none) : UnitHandler :=
  let (k₁, k₂, k₃, k₄, k₅, k₆) := keys
  mkHandler
    (fun v => do
      let fs ← expectRecordExact [k₁, k₂, k₃, k₄, k₅, k₆] v
      return (← recordField α₁ fs k₁, ← recordField α₂ fs k₂, ← recordField α₃ fs k₃,
              ← recordField α₄ fs k₄, ← recordField α₅ fs k₅, ← recordField α₆ fs k₆))
    (fun (a₁, a₂, a₃, a₄, a₅, a₆) => some (pre a₁ a₂ a₃ a₄ a₅ a₆))
    (fun (a₁, a₂, a₃, a₄, a₅, a₆) => some (f a₁ a₂ a₃ a₄ a₅ a₆))
    (post?.map fun q (a₁, a₂, a₃, a₄, a₅, a₆) y => some (q a₁ a₂ a₃ a₄ a₅ a₆ y))

/-- 2-ary positional tuple adapter (`{"tuple": [v₁, v₂]}`). -/
def adaptTuple2 [FromWire α₁] [FromWire α₂] [ToWire ρ] [FromWire ρ]
    (f : α₁ → α₂ → ρ)
    (pre : α₁ → α₂ → Bool := fun _ _ => true)
    (post? : Option (α₁ → α₂ → ρ → Bool) := none) : UnitHandler :=
  mkHandler
    (fun
      | .tuple [v₁, v₂] => do return (← fromWire v₁, ← fromWire v₂)
      | _ => rejectType "2-tuple")
    (fun (a₁, a₂) => some (pre a₁ a₂))
    (fun (a₁, a₂) => some (f a₁ a₂))
    (post?.map fun q (a₁, a₂) y => some (q a₁ a₂ y))

/-- 3-ary positional tuple adapter (`{"tuple": [v₁, v₂, v₃]}`). -/
def adaptTuple3 [FromWire α₁] [FromWire α₂] [FromWire α₃] [ToWire ρ] [FromWire ρ]
    (f : α₁ → α₂ → α₃ → ρ)
    (pre : α₁ → α₂ → α₃ → Bool := fun _ _ _ => true)
    (post? : Option (α₁ → α₂ → α₃ → ρ → Bool) := none) : UnitHandler :=
  mkHandler
    (fun
      | .tuple [v₁, v₂, v₃] => do return (← fromWire v₁, ← fromWire v₂, ← fromWire v₃)
      | _ => rejectType "3-tuple")
    (fun (a₁, a₂, a₃) => some (pre a₁ a₂ a₃))
    (fun (a₁, a₂, a₃) => some (f a₁ a₂ a₃))
    (post?.map fun q (a₁, a₂, a₃) y => some (q a₁ a₂ a₃ y))

/-- Connect `diffo_derive` outputs (`admit`, `run`, `checkQ`) for a 2-argument theorem
over a named-field record input. -/
def adaptDerivedRecord2 [FromWire α₁] [FromWire α₂] [ToWire ρ] [FromWire ρ]
    (keys : String × String)
    (admitFn : α₁ → α₂ → Option Bool)
    (runFn : α₁ → α₂ → Option ρ)
    (checkQFn : α₁ → α₂ → ρ → Option Bool) : UnitHandler :=
  let (k₁, k₂) := keys
  mkHandler
    (fun v => do
      let fs ← expectRecordExact [k₁, k₂] v
      return (← recordField α₁ fs k₁, ← recordField α₂ fs k₂))
    (fun (a₁, a₂) => admitFn a₁ a₂)
    (fun (a₁, a₂) => runFn a₁ a₂)
    (some fun (a₁, a₂) y => checkQFn a₁ a₂ y)

/-- Connect `diffo_derive` outputs (`admit`, `run`, `checkQ`) for a 3-argument theorem
over a named-field record input. -/
def adaptDerivedRecord3 [FromWire α₁] [FromWire α₂] [FromWire α₃] [ToWire ρ] [FromWire ρ]
    (keys : String × String × String)
    (admitFn : α₁ → α₂ → α₃ → Option Bool)
    (runFn : α₁ → α₂ → α₃ → Option ρ)
    (checkQFn : α₁ → α₂ → α₃ → ρ → Option Bool) : UnitHandler :=
  let (k₁, k₂, k₃) := keys
  mkHandler
    (fun v => do
      let fs ← expectRecordExact [k₁, k₂, k₃] v
      return (← recordField α₁ fs k₁, ← recordField α₂ fs k₂, ← recordField α₃ fs k₃))
    (fun (a₁, a₂, a₃) => admitFn a₁ a₂ a₃)
    (fun (a₁, a₂, a₃) => runFn a₁ a₂ a₃)
    (some fun (a₁, a₂, a₃) y => checkQFn a₁ a₂ a₃ y)

/-- Handle one JSONL request line for a stateless or trace unit, turning any
`Protocol` error into `{"protocol_error": ...}`. -/
def handleJsonlLine (units : List (String × UnitHandler)) (line : String)
    (traces : List (String × TraceHandler) := []) : Json :=
  let step : Protocol Json := do
    let req ← Json.parse line
    let op ← (← req.getObjVal? "op").getStr?
    match op with
    | "echo" =>
      let valJson ← req.getObjVal? "value"
      let v ← decode valJson
      return result v
    | "run_trace" | "check_trace_q" =>
      let thm ← (← req.getObjVal? "theorem").getStr?
      let some (_, handler) := traces.find? (fun (t, _) => t == thm)
        | throw s!"unknown trace theorem: {thm}"
      let v ← decode (← req.getObjVal? "value")
      if op == "run_trace" then handler.run v
      else handler.checkQ v (← (← (← req.getObjVal? "outputs").getArr?).toList.mapM observation)
    | "run" =>
      let thm ← (← req.getObjVal? "theorem").getStr?
      let some (_, handler) := units.find? (fun (t, _) => t == thm)
        | throw s!"unknown theorem: {thm}"
      let v ← decode (← req.getObjVal? "value")
      handler.run v
    | "check_q" =>
      let thm ← (← req.getObjVal? "theorem").getStr?
      let some (_, handler) := units.find? (fun (t, _) => t == thm)
        | throw s!"unknown theorem: {thm}"
      let v ← decode (← req.getObjVal? "value")
      let obs ← observation (← req.getObjVal? "output")
      handler.checkQ v obs
    | other => throw s!"unknown op: {other}"
  match step with
  | .ok reply => reply
  | .error why => tagged "protocol_error" (.str why)

/-- Run a persistent line-delimited JSONL Lean worker over `stdin` / `stdout`. -/
partial def serveJsonl (units : List (String × UnitHandler))
    (traces : List (String × TraceHandler) := []) : IO Unit := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let trimmed := String.ofList (line.toList.reverse.dropWhile (fun c => c == '\n' || c == '\r')).reverse
    if trimmed.isEmpty then continue
    let reply := handleJsonlLine units trimmed traces
    stdout.putStrLn reply.compress
    stdout.flush

end Diffo
