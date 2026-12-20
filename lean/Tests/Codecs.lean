import Diffo.Codecs
import Diffo.TheoremAdapter

open Diffo Lean

namespace CodecsTests

private instance : BEq ByteArray := ⟨fun a b => a.data == b.data⟩

private instance {ε α : Type} [BEq ε] [BEq α] : BEq (Except ε α) where
  beq
    | .ok a, .ok b => a == b
    | .error e₁, .error e₂ => e₁ == e₂
    | _, _ => false

private def roundTripEq {α : Type} [ToWire α] [FromWire α] [BEq α] (x : α) : Bool :=
  match fromWire (α := α) (toWire x) with
  | .ok y => x == y
  | .error _ => false

private def isTypeRejected {α : Type} [FromWire α] (v : Value) : Bool :=
  match fromWire (α := α) v with
  | .error (.typeRejected _) => true
  | _ => false

#guard roundTripEq (0 : Nat)
#guard roundTripEq (2 ^ 80 : Nat)
#guard isTypeRejected (α := Nat) (.integer (-1))

#guard roundTripEq (-9223372036854775809 : Int)
#guard roundTripEq true
#guard roundTripEq "héllo"
#guard roundTripEq (ByteArray.mk #[0x00, 0xde, 0xad, 0xbe, 0xef])
#guard roundTripEq (WireFloat.ofFloat 3.0)
#guard roundTripEq (WireFloat.ofFloat (-0.0))

#guard roundTripEq (255 : UInt8)
#guard isTypeRejected (α := UInt8) (.integer 256)
#guard isTypeRejected (α := UInt8) (.integer (-1))

#guard roundTripEq (65535 : UInt16)
#guard isTypeRejected (α := UInt16) (.integer 65536)

#guard roundTripEq (4294967295 : UInt32)
#guard isTypeRejected (α := UInt32) (.integer 4294967296)

#guard roundTripEq (18446744073709551615 : UInt64)
#guard isTypeRejected (α := UInt64) (.integer 18446744073709551616)

#guard roundTripEq (-9223372036854775808 : Int64)
#guard roundTripEq (9223372036854775807 : Int64)
#guard isTypeRejected (α := Int64) (.integer 9223372036854775808)
#guard isTypeRejected (α := Int64) (.integer (-9223372036854775809))

#guard roundTripEq (BitVec.ofNat 13 8191)
#guard isTypeRejected (α := BitVec 13) (.integer 8192)
#guard roundTripEq (BitVec.ofNat 64 0xdeadbeefcafebabe)

#guard roundTripEq (none : Option UInt32)
#guard roundTripEq (some (42 : UInt32))
#guard roundTripEq (Except.ok (ByteArray.mk #[1, 2]) : Except String ByteArray)
#guard roundTripEq (Except.error "bad" : Except String ByteArray)
#guard roundTripEq ([1, 2, 3] : List Int)
#guard roundTripEq (#[10, 20] : Array UInt16)
#guard roundTripEq ((7 : Nat), ByteArray.mk #[0xaa])

-- Multi-argument (`4`-ary and `6`-ary) named-record & derived combinator checks
private def stepVm4 (code : ByteArray) (ro : ByteArray) (mem : ByteArray) (cu : UInt64) :
    Value :=
  mkRecord [
    kv "ok_len" (code.size + ro.size),
    kv "cu_rem" (cu - 1),
    kv "mem_out" mem
  ]

private def handler4 : UnitHandler :=
  adaptRecord4 ("text", "rodata", "mem_in", "cu") stepVm4
    (pre := fun code _ _ cu => code.size > 0 && cu > 0)

private def sum6 (a : UInt8) (b : UInt16) (c : UInt32) (d : UInt64) (e : Int64) (f : Nat) : Int :=
  Int.ofNat a.toNat + Int.ofNat b.toNat + Int.ofNat c.toNat +
  Int.ofNat d.toNat + e.toInt + Int.ofNat f

private def handler6 : UnitHandler :=
  adaptRecord6 ("a", "b", "c", "d", "e", "f") sum6

def addClamp (x y : Nat) : Nat := x + y
theorem addClamp_spec (x y : Nat) (_ : x > 0) : addClamp x y = x + y := rfl
diffo_derive addClampDerived from addClamp_spec

private def derived2 : UnitHandler :=
  adaptDerivedRecord2 ("x", "y")
    addClampDerived.admit addClampDerived.run addClampDerived.checkQ

private def units : List (String × UnitHandler) := [
  ("vm4", handler4),
  ("sum6", handler6),
  ("addClamp", derived2)
]

#guard handleJsonlLine units
    "{\"op\":\"echo\",\"value\":{\"bytes\":\"deadbeef\"}}" ==
  Json.mkObj [("ok", Json.mkObj [("bytes", .str "deadbeef")])]

#guard handleJsonlLine units
    "{\"op\":\"run\",\"theorem\":\"vm4\",\"value\":{\"record\":{\"text\":{\"bytes\":\"9500000000000000\"},\"rodata\":{\"bytes\":\"\"},\"mem_in\":{\"bytes\":\"cafe\"},\"cu\":{\"int\":\"10\"}}}}" ==
  result (mkRecord [kv "ok_len" (8 : Nat), kv "cu_rem" (9 : UInt64), kv "mem_out" (ByteArray.mk #[0xca, 0xfe])])

#guard handleJsonlLine units
    "{\"op\":\"run\",\"theorem\":\"vm4\",\"value\":{\"record\":{\"text\":{\"bytes\":\"\"},\"rodata\":{\"bytes\":\"\"},\"mem_in\":{\"bytes\":\"\"},\"cu\":{\"int\":\"10\"}}}}" ==
  rejected "precondition"

#guard handleJsonlLine units
    "{\"op\":\"run\",\"theorem\":\"sum6\",\"value\":{\"record\":{\"a\":{\"int\":\"1\"},\"b\":{\"int\":\"2\"},\"c\":{\"int\":\"3\"},\"d\":{\"int\":\"4\"},\"e\":{\"int\":\"-5\"},\"f\":{\"int\":\"6\"}}}}" ==
  result (.integer 11)

#guard handleJsonlLine units
    "{\"op\":\"run\",\"theorem\":\"addClamp\",\"value\":{\"record\":{\"x\":{\"int\":\"3\"},\"y\":{\"int\":\"4\"}}}}" ==
  result (.integer 7)

#guard handleJsonlLine units
    "{\"op\":\"check_q\",\"theorem\":\"addClamp\",\"value\":{\"record\":{\"x\":{\"int\":\"3\"},\"y\":{\"int\":\"4\"}}},\"output\":{\"ok\":{\"int\":\"7\"}}}" ==
  verdict true

#guard handleJsonlLine units
    "{\"op\":\"check_q\",\"theorem\":\"addClamp\",\"value\":{\"record\":{\"x\":{\"int\":\"3\"},\"y\":{\"int\":\"4\"}}},\"output\":{\"ok\":{\"int\":\"8\"}}}" ==
  verdict false

-- A failed conversion gives no model answer on which to check the claim.
#guard handleJsonlLine units
    "{\"op\":\"check_q\",\"theorem\":\"addClamp\",\"value\":{\"record\":{\"x\":{\"int\":\"3\"},\"y\":{\"int\":\"4\"}}},\"output\":{\"ok\":{\"int\":\"-1\"}}}" ==
  unchecked "original output has no model representation"

private def unknownPremise : UnitHandler :=
  adaptDerivedRecord2 ("x", "y") (fun (_ _ : Nat) => none)
    (fun _ _ => (none : Option Nat)) (fun _ _ _ => none)

#guard match unknownPremise.run (mkRecord [kv "x" 1, kv "y" 2]) with
  | .error "premise is not executable" => true
  | _ => false

#guard match expectRecordExact ["x", "x"] (mkRecord [kv "x" 1, kv "y" 2]) with
  | .error (.schemaError _) => true
  | _ => false

end CodecsTests
