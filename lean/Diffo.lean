import Diffo.Message
import Diffo.Reply
import Diffo.Codecs
import Diffo.TraceAdapter
import Diffo.MutateGen
import Diffo.AutoClassify
import Diffo.Relators

/-!
# Diffo

The Lean side of Diffo implements the message format, typed adapters,
compiled mutations, theorem classification and compositional relators.
See `docs/system-design.md`.

`Diffo.Message` holds the tagged values and their strict decoder;
`Diffo.Reply` the `Observation`, the reply shapes, and `rejectedIf`. Tests
run as part of `lake build` (`Tests` is a default target).

Targets built on Lean 4.35.0 can import `Diffo` directly; targets pinned to
other toolchains (or standalone adapters such as
`targets/pyform-range/lean/DiffoAdapter.lean`) may embed a local copy of
these definitions. Templates for the four canonical `Finding.lean` forms live
in `Diffo/Templates`, explained in that directory's README.
-/
