import Diffo.MutateGen

open Diffo.MutateGen Lean

namespace MutateGenTests

def checkHelper (x : Nat) (allowTen : Bool) : Bool :=
  if x > 10 then false
  else if x == 10 && !allowTen then false
  else true

def sampleGate (x y : Nat) (flag : Bool) : Nat :=
  if checkHelper x flag || y == 0 then
    x + y
  else
    x - 1

diffo_synthesize_mutants gateMutants for sampleGate unfolding [checkHelper] limit 24

-- Must synthesize a rich set of type-valid compiled single-site mutants
#guard gateMutants.count ≥ 8
#guard gateMutants.names.size == gateMutants.count
#guard gateMutants.mutants.size == gateMutants.count

-- Dispatch `none` and `some 0` preserve exact baseline behavior
private def probeInputs : List (Nat × Nat × Bool) := [
  (5, 3, false),
  (10, 3, false),
  (10, 3, true),
  (11, 3, true),
  (11, 0, false),
  (12, 2, false)
]

#guard probeInputs.all fun (x, y, f) =>
  gateMutants.dispatch none x y f == sampleGate x y f &&
  gateMutants.dispatch (some 0) x y f == sampleGate x y f

-- Probe battery kills synthesized mutants without any rebuild
private def killedCount : Nat :=
  (List.range gateMutants.count).countP fun idx =>
    probeInputs.any fun (x, y, f) =>
      gateMutants.dispatch (some (idx + 1)) x y f != sampleGate x y f

#guard killedCount * 100 / gateMutants.count ≥ 90

-- Source-level `planted-errors.json` synthesizer produces unique `find` lines
private def sampleLeanSource : String :=
  "def guardReg (dst src : Nat) : Bool :=\n" ++
  "  if dst > 10 || src > 10 then false\n" ++
  "  else if dst == 10 && src != 0 then false\n" ++
  "  else true\n"

private def sourceRewrites := synthesizeSourceRewrites "Guard.lean" sampleLeanSource 16

#guard sourceRewrites.size ≥ 4
#guard sourceRewrites.all fun e =>
  occursUnique sampleLeanSource e.find && e.find != e.replace

end MutateGenTests
