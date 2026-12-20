/-
Tests for the Diffo library, run by `lake build` (a default target).

`rejectedIf`, the helper the library exists for, is checked by `example`s the
kernel proves by reduction. Json itself has no kernel-decidable equality —
its `BEq` is well-founded and opaque to the kernel — so every wire shape
(encoder outputs and the reply helpers) runs as a `#guard` in the
compiler instead, compared with `==` against the exact bytes the message
format spells.
-/
import Diffo
import Lean
import Tests.TheoremMap
import Tests.TheoremAdapter
import Tests.RoundTrip
import Tests.Relators
import Tests.Codecs
import Tests.TraceAdapter
import Tests.MutateGen
import Tests.AutoClassify

open Diffo Lean

/-- `x` is the reply `j`. -/
private def protocolIs : Protocol Json → Json → Bool
  | .ok j', j => j' == j
  | .error _, _ => false

/-- `decode j` produces exactly `v`. -/
private def decodesTo (j : Json) (v : Value) : Bool :=
  match decode j with
  | .ok v' => v' == v
  | .error _ => false

/-- `decode j` refuses with exactly `msg`. -/
private def refusesWith (j : Json) (msg : String) : Bool :=
  match decode j with
  | .error m => m == msg
  | .ok _ => false

/-- `observation j` produces exactly `o`. -/
private def observesAs (j : Json) (o : Observation) : Bool :=
  match observation j with
  | .ok o' => o' == o
  | .error _ => false

/-- `observation j` refuses with exactly `msg`. -/
private def observationFailsWith (j : Json) (msg : String) : Bool :=
  match observation j with
  | .error m => m == msg
  | .ok _ => false

-- -- rejectedIf, kernel-checked --------------------------------------------------

-- The design's `if h : P x then f x h else rejected` for decidable P: `f`
-- receives the proof, and a failing condition answers `rejected`.
example : rejectedIf (P := (1 : Int) < 2) (fun _ => (1 : Nat)) 0 = 1 := rfl
example : rejectedIf (P := (2 : Int) < 1) (fun _ => (1 : Nat)) 0 = 0 := rfl
example : rejectedIf (P := "ab".length = 2) (fun _ => (2 : Nat)) 99 = 2 := rfl

private def replies : Bool :=
  -- the encoders: integers travel as canonical decimal strings, past 2^53
  (encode (.integer 5) == tagged "int" (.str "5"))
  && (encode (.integer (-9223372036854775809)) == tagged "int" (.str "-9223372036854775809"))
  && (encode (.integer (2 ^ 100)) == tagged "int" (.str (toString (2 ^ 100 : Nat))))
  && (encode (.boolean true) == tagged "bool" (.bool true))
  && (encode (.text "héllo") == tagged "str" (.str "héllo"))
  && (encode (.bytes (ByteArray.mk #[0x78, 0x9c, 0x4b, 0x4c])) == tagged "bytes" (.str "789c4b4c"))
  && (encode (.float (WireFloat.ofFloat 3.0)) == tagged "float" (.str "0x1.8p+1"))
  && (encode (.float (WireFloat.ofFloat (-0.0))) == tagged "float" (.str "-0x0p+0"))
  && (encode .nilValue == tagged "none" .null)
  && (encode (.tuple [.integer 1, .nilValue]) ==
        tagged "tuple" (.arr #[tagged "int" (.str "1"), tagged "none" .null]))
  && (result (.list [.integer 1, .integer 1]) ==
        tagged "ok" (tagged "list" (.arr #[tagged "int" (.str "1"), tagged "int" (.str "1")])))
  && (encode (.record [("a", .integer 1), ("b", .nilValue)]) ==
        tagged "record" (Json.mkObj [("a", tagged "int" (.str "1")),
                                     ("b", tagged "none" .null)]))
  -- the reply helpers: wire answer shapes
  && (result (.integer 7) == tagged "ok" (encode (.integer 7)))
  && (errorReply "ValueError: range() arg 3 must not be zero" ==
        tagged "error" (.str "ValueError: range() arg 3 must not be zero"))
  && (verdict true == tagged "q" (.str "holds"))
  && (verdict false == tagged "q" (.str "fails"))
  && (unchecked "setup" == Json.mkObj [("q", "unchecked"), ("why", .str "setup")])
  && (rejected "type" == tagged "rejected" (.str "type"))
  && (refused none "type" == tagged "rejected" (.str "type"))
  && (refused (some (.ok (.integer 1))) "precondition" ==
        unchecked "outside domain: precondition")
  -- and `rejectedIf` over the reply type: proof in, computed reply in
  && protocolIs (rejectedIf (P := (0 : Int) = 0)
       (fun _ => pure (result (.integer 1))) (pure (rejected "precondition")))
       (result (.integer 1))
  && protocolIs (rejectedIf (P := (0 : Int) = 1)
       (fun _ => pure (result (.integer 1))) (pure (rejected "precondition")))
       (rejected "precondition")

#guard replies

private def roundTrips : Bool :=
  ([0, 1, -1, 2 ^ 63 - 1, -(2 ^ 63) - 1, 2 ^ 100].all fun x =>
    decodesTo (encode (.integer x)) (.integer x))
  && decodesTo (encode (.text "héllo")) (.text "héllo")
  && decodesTo (encode (.boolean false)) (.boolean false)
  && decodesTo (encode .nilValue) .nilValue
  && decodesTo (encode (.tuple [.integer 1, .text "x", .nilValue]))
        (.tuple [.integer 1, .text "x", .nilValue])
  && decodesTo (encode (.list [.tuple [], .list []])) (.list [.tuple [], .list []])
  && decodesTo (encode (.record [("a", .integer 1), ("b", .nilValue)]))
        (.record [("a", .integer 1), ("b", .nilValue)])
  && decodesTo (encode (.bytes (ByteArray.mk #[0x78, 0x9c, 0x4b, 0x4c])))
        (.bytes (ByteArray.mk #[0x78, 0x9c, 0x4b, 0x4c]))
  && decodesTo (encode (.float (WireFloat.ofFloat 3.0)))
        (.float (WireFloat.ofFloat 3.0))
  && decodesTo (tagged "float" (.str "0x1.8000000000000p+1"))
        (.float (WireFloat.ofFloat 3.0))
  && decodesTo (tagged "float" (.str "0x0.0000000000001p-1022"))
        (.float (WireFloat.ofBits 0x0000000000000001))
  && decodesTo (tagged "float" (.str "nan"))
        (.float ⟨WireFloat.canonicalNanBits⟩)
  && decodesTo (tagged "float" (.str "-inf"))
        (.float (WireFloat.ofBits 0xfff0000000000000))

#guard roundTrips

private def refuses : Bool :=
  -- canonical decimal integers only; a JSON number is refused
  refusesWith (tagged "int" (.str "01")) "noncanonical decimal integer"
  && refusesWith (tagged "int" (.str "-0")) "noncanonical decimal integer"
  && refusesWith (tagged "int" (.str "+1")) "expected a decimal integer string"
  && refusesWith (tagged "int" (.str "1.5")) "expected a decimal integer string"
  && refusesWith (tagged "int" (.str " 1")) "expected a decimal integer string"
  && refusesWith (tagged "int" (.num 5)) "String expected"
  -- exactly one tag per value
  && refusesWith (Json.mkObj [("int", .str "1"), ("bool", .bool true)])
        "expected a single-key object"
  && refusesWith (.arr #[tagged "int" (.str "1")]) "object expected"
  -- unknown tags are named, not guessed
  && refusesWith (tagged "set" (.arr #[])) "unknown value tag: set"
  -- strict bytes and exact hexadecimal floats
  && refusesWith (tagged "bytes" (.str "789C")) "expected lowercase hexadecimal bytes"
  && refusesWith (tagged "bytes" (.str "abc")) "expected lowercase hexadecimal bytes"
  && refusesWith (tagged "float" (.str "1.5")) "expected an exact hexadecimal float"
  && refusesWith (tagged "float" (.str "-nan")) "expected an exact hexadecimal float"
  && refusesWith (tagged "float" (.str "0x1.00000000000008p+0")) "expected an exact hexadecimal float"
  -- per-tag strictness
  && refusesWith (tagged "none" (.bool false)) "expected null for none"
  && refusesWith (tagged "bool" (.str "true")) "Bool expected"
  && refusesWith (tagged "str" (.bool true)) "String expected"
  && refusesWith (tagged "tuple" (.str "[]")) "array expected"
  && refusesWith (tagged "list" (.str "[]")) "array expected"
  && refusesWith (tagged "record" (.arr #[])) "object expected"

#guard refuses

private def observes : Bool :=
  observesAs (tagged "ok" (encode (.integer 3))) (.ok (.integer 3))
  && observesAs (result (.bytes ⟨#[0, 255]⟩)) (.ok (.bytes ⟨#[0, 255]⟩))
  && observesAs (tagged "ok" (tagged "float" (.str "-0x0p+0")))
       (.ok (.float (WireFloat.ofBits 0x8000000000000000)))
  && observesAs (result (.record [("z", .bytes ⟨#[]⟩), ("a", .float (WireFloat.ofFloat 3.0))]))
       (.ok (.record [("a", .float (WireFloat.ofFloat 3.0)), ("z", .bytes ⟨#[]⟩)]))
  && observationFailsWith (tagged "ok" (tagged "record" (tagged "field" (tagged "bytes" "ff0"))))
       "expected lowercase hexadecimal bytes"
  && observesAs (tagged "error" (.str "IndexError: list index out of range"))
        (.error "IndexError: list index out of range")
  && observesAs (tagged "rejected" (.str "type")) (.rejected "type")
  && observationFailsWith (tagged "bogus" (.str "x")) "invalid original reply"

#guard observes

-- Check imported declarations, including the proof fields of structures
-- and definitions. A new dependency must fail the build even if it never
-- appears in the selected `#print axioms` examples.
run_meta do
  let env ← getEnv
  let mut count : Nat := 0
  let mut totals : Nat := 0
  for mod in [`Metatheory, `Diffo.Relators, `Diffo.Message, `Diffo.Codecs, `Diffo.MutateGen,
      `Diffo.TraceAdapter, `Tests.TraceAdapter, `Diffo.AuditHints, `Diffo.AutoClassify, `Tests.Relators, `Tests.Codecs, `Tests.MutateGen,
      `Tests.AutoClassify] do
    let some idx := env.getModuleIdx? mod | throwError "missing module {mod}"
    for name in env.header.moduleData[idx.toNat]!.constNames do
      let some ci := env.find? name | continue
      if let .thmInfo _ := ci then count := count + 1
      totals := totals + 1
      let axioms ← collectAxioms name
      for ax in axioms do
        unless [`propext, `Classical.choice, `Quot.sound].contains ax do
          logError m!"{name} depends on {ax}"
      if [`Diffo.HasG2a, `Diffo.HasG2b, `Diffo.HasG3].any (·.isPrefixOf name) &&
          axioms.contains `Classical.choice then
        logError m!"{name} must be choice-free"
  logInfo m!"Checked {totals} declarations including {count} theorems"
