/-
The message format's tagged values on the Lean side: one encoding per value,
and a decoder that refuses anything else instead of guessing
(docs/system-design.md, "The message format"). Integers travel as decimal
strings because JSON numbers lose precision past 2^53; bytes travel as
lowercase hexadecimal pairs; floats travel as exact hexadecimal (`%a`, `inf`,
`-inf`, `nan`) with a single canonical NaN.
-/
import Lean.Data.Json

namespace Diffo

open Lean

/-! ## Hexadecimal byte encoding -/

private def lowerHexNib? (c : Char) : Option UInt8 :=
  if '0' ≤ c ∧ c ≤ '9' then some (UInt8.ofNat (c.toNat - '0'.toNat))
  else if 'a' ≤ c ∧ c ≤ 'f' then some (UInt8.ofNat (10 + (c.toNat - 'a'.toNat)))
  else none

private def lowerHexChar (n : UInt8) : Char :=
  let v := (n &&& 0x0f).toNat
  if v < 10 then Char.ofNat ('0'.toNat + v) else Char.ofNat ('a'.toNat + (v - 10))

private def parseHexBytesAux : List Char → Array UInt8 → Option ByteArray
  | [], acc => some ⟨acc⟩
  | [_], _ => none
  | c₁ :: c₂ :: rest, acc => do
    let hi ← lowerHexNib? c₁
    let lo ← lowerHexNib? c₂
    parseHexBytesAux rest (acc.push ((hi <<< 4) ||| lo))

/-- Decode lowercase hexadecimal text (two digits per byte) into a `ByteArray`. -/
def bytesFromHex (s : String) : Option ByteArray :=
  parseHexBytesAux s.toList #[]

/-- Encode a `ByteArray` as lowercase hexadecimal text (two digits per byte). -/
def bytesToHex (bs : ByteArray) : String := Id.run do
  let mut chars : Array Char := Array.mkEmpty (bs.size * 2)
  for i in [0:bs.size] do
    let b := bs.get! i
    chars := chars.push (lowerHexChar (b >>> 4))
    chars := chars.push (lowerHexChar (b &&& 0x0f))
  return String.ofList chars.toList

/-! ## Exact IEEE-754 binary64 wire float -/

/-- A 64-bit IEEE-754 float compared by its raw bits, with a single canonical NaN
(`0x7ff8000000000000`), matching `diffo_core::value::Float`. -/
structure WireFloat where
  bits : UInt64
  deriving Inhabited, BEq, DecidableEq, Repr

namespace WireFloat

def canonicalNanBits : UInt64 := 0x7ff8000000000000
private def fractionMask : UInt64 := 0x000fffffffffffff
private def maxExpField : UInt64 := 0x7ff

/-- Construct from raw IEEE-754 binary64 bits, collapsing any NaN payload/sign
to `canonicalNanBits`. -/
def ofBits (b : UInt64) : WireFloat :=
  let exp := (b >>> 52) &&& maxExpField
  let frac := b &&& fractionMask
  if exp == maxExpField && frac != 0 then ⟨canonicalNanBits⟩ else ⟨b⟩

def ofFloat (x : Float) : WireFloat := ofBits x.toBits

def toFloat (w : WireFloat) : Float := Float.ofBits w.bits

private def fracHex13 (frac : UInt64) : List Char :=
  (List.range 13).map fun idx =>
    let shift := UInt64.ofNat ((12 - idx) * 4)
    lowerHexChar ((frac >>> shift) &&& 0x0f).toUInt8

private def trimRightZeros (cs : List Char) : List Char :=
  (cs.reverse.dropWhile (· == '0')).reverse

/-- Shortest exact hexadecimal float spelling (`0x1.8p+1`, `-0x0p+0`, `inf`, `-inf`, `nan`),
matching `diffo_core::value::Float::to_hex`. -/
def toHex (w : WireFloat) : String :=
  let b := w.bits
  let neg := (b >>> 63) == 1
  let sign := if neg then "-" else ""
  let exp := (b >>> 52) &&& maxExpField
  let frac := b &&& fractionMask
  if exp == maxExpField then
    if frac == 0 then s!"{sign}inf" else "nan"
  else if exp == 0 && frac == 0 then
    s!"{sign}0x0p+0"
  else
    let (lead, expVal) : Nat × Int :=
      if exp == 0 then (0, -1022) else (1, Int.ofNat exp.toNat - 1023)
    let digits := trimRightZeros (fracHex13 frac)
    let fracPart := if digits.isEmpty then "" else "." ++ String.ofList digits
    let expText := if expVal ≥ 0 then s!"+{expVal}" else toString expVal
    s!"{sign}0x{lead}{fracPart}p{expText}"

private partial def natTrailingZeros (n : Nat) (acc : Nat := 0) : Nat :=
  if n == 0 || n % 2 == 1 then acc else natTrailingZeros (n / 2) (acc + 1)

private partial def natBitLength (n : Nat) (acc : Nat := 0) : Nat :=
  if n == 0 then acc else natBitLength (n / 2) (acc + 1)

private def parseHexNat (cs : List Char) : Option Nat :=
  if cs.isEmpty then none
  else cs.foldlM (init := 0) fun acc c => do
    let d ← lowerHexNib? c
    return acc * 16 + d.toNat

private def parseDecNat (cs : List Char) : Option Nat :=
  if cs.isEmpty then none
  else cs.foldlM (init := 0) fun acc c =>
    if '0' ≤ c ∧ c ≤ '9' then some (acc * 10 + (c.toNat - '0'.toNat)) else none

/-- Parse an exact hexadecimal float without rounding, matching
`diffo_core::value::Float::from_hex`. -/
def fromHex (s : String) : Option WireFloat := do
  if s == "inf" then return ⟨0x7ff0000000000000⟩
  if s == "-inf" then return ⟨0xfff0000000000000⟩
  if s == "nan" then return ⟨canonicalNanBits⟩
  let (neg, rest) := match s.toList with
    | '-' :: cs => (true, cs)
    | cs => (false, cs)
  let ('0' :: 'x' :: afterPrefix) := rest | none
  let [mantStr, expStr] := (String.ofList afterPrefix).splitOn "p" | none
  let (wholeChars, fracChars) ← match mantStr.splitOn "." with
    | [w] => some (w.toList, ([] : List Char))
    | [w, f] => some (w.toList, f.toList)
    | _ => none
  let mantissa ← parseHexNat (wholeChars ++ fracChars)
  let (expNeg, expDigitChars) := match expStr.toList with
    | '+' :: cs => (false, cs)
    | '-' :: cs => (true, cs)
    | cs => (false, cs)
  let expMag ← parseDecNat expDigitChars
  let expVal : Int := if expNeg then -(Int.ofNat expMag) else Int.ofNat expMag
  let signBit : UInt64 := if neg then (1 : UInt64) <<< 63 else 0
  if mantissa == 0 then
    return ⟨signBit⟩
  let tz := natTrailingZeros mantissa
  let m := mantissa / (2 ^ tz)
  let low : Int := expVal - 4 * Int.ofNat fracChars.length + Int.ofNat tz
  let width := natBitLength m
  if width > 53 then none
  let high : Int := low + Int.ofNat width - 1
  if high > 1023 || low < -1074 then none
  let m64 := UInt64.ofNat m
  let bodyBits : UInt64 :=
    if high ≥ -1022 then
      let frac := (m64 <<< UInt64.ofNat (53 - width)) &&& fractionMask
      ((UInt64.ofNat (high + 1023).toNat) <<< 52) ||| frac
    else
      m64 <<< UInt64.ofNat (low + 1074).toNat
  return ⟨signBit ||| bodyBits⟩

end WireFloat

/-! ## Tagged wire values -/

/-- Tagged values exchanged by the Lean worker. Lists, tuples, and records have distinct tags. -/
inductive Value where
  | integer (x : Int)
  | boolean (x : Bool)
  | text (s : String)
  | bytes (bs : ByteArray)
  | float (x : WireFloat)
  | nilValue
  | list (xs : List Value)
  | tuple (xs : List Value)
  | record (fields : List (String × Value))
  deriving Inhabited

mutual
private partial def valueEq : Value → Value → Bool
  | .integer a, .integer b => a == b
  | .boolean a, .boolean b => a == b
  | .text a, .text b => a == b
  | .bytes a, .bytes b => a.data == b.data
  | .float a, .float b => a == b
  | .nilValue, .nilValue => true
  | .list xs, .list ys => valueListEq xs ys
  | .tuple xs, .tuple ys => valueListEq xs ys
  | .record fs, .record gs =>
    fs.length == gs.length && recordFieldsMatch fs gs
  | _, _ => false

private partial def valueListEq : List Value → List Value → Bool
  | [], [] => true
  | x :: xs, y :: ys => valueEq x y && valueListEq xs ys
  | _, _ => false

private partial def recordFieldsMatch : List (String × Value) → List (String × Value) → Bool
  | [], _ => true
  | (k, v) :: rest, gs =>
    match gs.find? (fun (k', _) => k' == k) with
    | some (_, v') => valueEq v v' && recordFieldsMatch rest gs
    | none => false
end

instance : BEq Value := ⟨valueEq⟩

mutual
private partial def valueRepr (v : Value) (prec : Nat) : Std.Format :=
  match v with
  | .integer x => Repr.addAppParen ("Value.integer " ++ repr x) prec
  | .boolean x => Repr.addAppParen ("Value.boolean " ++ repr x) prec
  | .text s => Repr.addAppParen ("Value.text " ++ repr s) prec
  | .bytes bs => Repr.addAppParen ("Value.bytes 0x" ++ bytesToHex bs) prec
  | .float x => Repr.addAppParen ("Value.float " ++ x.toHex) prec
  | .nilValue => "Value.nilValue"
  | .list xs => Repr.addAppParen ("Value.list [" ++ Std.Format.joinSep (xs.map (valueRepr · 0)) ", " ++ "]") prec
  | .tuple xs => Repr.addAppParen ("Value.tuple [" ++ Std.Format.joinSep (xs.map (valueRepr · 0)) ", " ++ "]") prec
  | .record fs => Repr.addAppParen ("Value.record [" ++ Std.Format.joinSep (recordRepr fs) ", " ++ "]") prec

private partial def recordRepr : List (String × Value) → List Std.Format
  | [] => []
  | (k, v) :: rest => ("(" ++ repr k ++ ", " ++ valueRepr v 0 ++ ")") :: recordRepr rest
end

instance : Repr Value := ⟨valueRepr⟩

/-- One step of the worker protocol: the error text is the reply's
`protocol_error`. -/
abbrev Protocol := Except String

/-- `{"key": value}` — exactly one tag per value. -/
def tagged (key : String) (value : Json) : Json := Json.mkObj [(key, value)]

/-- The single entry of a one-key object; anything else is refused. -/
def oneField (j : Json) : Protocol (String × Json) := do
  let obj ← j.getObj?
  let [entry] := obj.toList | throw "expected a single-key object"
  return entry

/-- Decode one tagged value.

Canonical decimal integers only: a JSON number is refused, and so is any
spelling a re-encoded integer would not reproduce. Bytes must be lowercase
hexadecimal pairs; floats must be exact hexadecimal floats (`%a`, `inf`,
`-inf`, `nan`). A tagged value has exactly one tag, `none` is null, and an
unknown tag is a protocol error naming it. Matches `diffo-core`. -/
partial def decode (j : Json) : Protocol Value := do
  let (key, v) ← oneField j
  match key with
  | "int" =>
    let s ← v.getStr?
    let some x := s.toInt? | throw "expected a decimal integer string"
    unless toString x == s do throw "noncanonical decimal integer"
    return .integer x
  | "bool" => return .boolean (← v.getBool?)
  | "str" => return .text (← v.getStr?)
  | "bytes" =>
    let s ← v.getStr?
    let some bs := bytesFromHex s | throw "expected lowercase hexadecimal bytes"
    return .bytes bs
  | "float" =>
    let s ← v.getStr?
    let some x := WireFloat.fromHex s | throw "expected an exact hexadecimal float"
    return .float x
  | "none" =>
    unless v == Json.null do throw "expected null for none"
    return .nilValue
  | "list" => return .list (← (← v.getArr?).toList.mapM decode)
  | "tuple" => return .tuple (← (← v.getArr?).toList.mapM decode)
  | "record" =>
    let fields ← (← v.getObj?).toList.mapM fun (k, val) => do return (k, ← decode val)
    return .record fields
  | _ => throw s!"unknown value tag: {key}"

mutual
/-- Encode one tagged value. -/
def encode : Value → Json
  | .integer x => tagged "int" (.str (toString x))
  | .boolean x => tagged "bool" (.bool x)
  | .text x => tagged "str" (.str x)
  | .bytes bs => tagged "bytes" (.str (bytesToHex bs))
  | .float x => tagged "float" (.str x.toHex)
  | .nilValue => tagged "none" .null
  | .list xs => tagged "list" (.arr ((xs.map encode).toArray))
  | .tuple xs => tagged "tuple" (.arr ((xs.map encode).toArray))
  | .record fields => tagged "record" (Json.mkObj (encodeFields fields))

/-- The record's fields, encoded. A record field is a pair, so the recursion
over its value needs a second equation to stay structural (and reducible by
the kernel in proofs). -/
def encodeFields : List (String × Value) → List (String × Json)
  | [] => []
  | (key, v) :: rest => (key, encode v) :: encodeFields rest
end

/-- The trace envelope is a tagged record. Steps stay raw until reached,
so a later type rejection cannot erase earlier observations. -/
def traceInput (v : Value) : Protocol (Value × List Value) := do
  let .record fields := v | throw "expected trace record"
  let some (_, init) := fields.find? (·.1 == "init") | throw "missing init"
  let some (_, .list ops) := fields.find? (·.1 == "steps") | throw "expected steps list"
  unless fields.length == 2 && !ops.isEmpty do throw "expected init and nonempty steps"
  return (init, ops)

end Diffo
