# Stateful conformance tests

Add `trace = true` to a unit to compare an operation sequence from one initial state. A single manifest can also contain ordinary units. The generator sends a tagged record with exactly two fields, `init` and a nonempty list `steps`. Both can contain any Diffo values. Each worker starts from scratch on every request and keeps its private state between operations.

```toml
[[unit]]
name = "counter"
theorem = "Counter.step_spec"
trace = true
```

## Wire example

A counter returns its current value, then adds the operand. An implementation that forgets the first update still answers the first operation correctly.

```json
{"op":"run_trace","theorem":"Counter.step_spec","value":{"record":{"init":{"int":"0"},"steps":{"list":[{"int":"7"},{"int":"0"}]}}}}
```

The original returns the following line.

```json
{"steps":[{"ok":{"int":"0"}},{"ok":{"int":"7"}}]}
```

A model that forgets the update returns this line.

```json
{"steps":[{"ok":{"int":"0"}},{"ok":{"int":"0"}}]}
```

Each entry is an ordinary `ok`, declared `error`, or `rejected` answer. A rejection terminates the trace and must be the final entry. All other replies must cover every requested step. Invalid lengths, invalid answers and worker failures are incidents.

Diffo compares answers in order. It asks Lean to replay the covered prefix through the first unequal pair, stopping before a rejection. It sends the original answers in `outputs`. A single replay lets the checker use the reached state at each step, including on a fresh worker.

```json
{"op":"check_trace_q","theorem":"Counter.step_spec","value":{"record":{"init":{"int":"0"},"steps":{"list":[{"int":"7"},{"int":"0"}]}}},"outputs":[{"ok":{"int":"0"}},{"ok":{"int":"7"}}]}
```

For the claim that the output equals the model's incoming counter, the reply is

```json
{"checks":[{"original":true,"model":true},{"original":false,"model":true}]}
```

The two booleans evaluate the same conclusion on both observations in the same pre-state. A `null` entry explicitly means no attached claim. A missing check, or different decisions on equal observations, is a protocol failure. A failed check on an equal pair is itself a `q_failure` and takes precedence over a later mismatch.

## Interpreting a finding

| Evidence at the first discrepancy | `refined_reason` |
| --- | --- |
| Accepted input has no model representation (`type`) | `unrepresented_input` |
| Reached state and operation fail the model's guard (`precondition`) | `leaves_out` |
| Both sides answered and no claim was attached | `no_theorem` |
| Q fails on the original | `false_of_original` |
| Q holds on the original and fails on the tested model | `another_copy` |
| Q holds on both unequal observations | `too_weak` |

These reasons describe the supplied check at the observed state. For example, `another_copy` indicates that the tested handler violates the claim. Establishing which declaration the proof covers requires inspecting the adapter. A driver setup rejection has no original output and retains the existing `covered_setup_rejection` verdict. Driver budget and precondition refusals remain omissions.

The JSONL row records `initial_steps` and the selected pair of answers. On agreement it uses the last pair. Findings include the zero-based `first_divergence_step`, the original index in `initial_first_divergence_step`, and the model's decision in `model_q` when available. The summary's reduction witness and `finding.json` also include `minimized_steps`. The witness index refers to the reduced sequence.

Random campaigns truncate after the first discrepancy, delete chunks of earlier operations down to single steps, then shrink the initial state and each remaining operation. Every edit must reproduce the finding class, both Q decisions and the restriction bits. A shorter trace may move the index. Passes repeat until no edit succeeds. An incident interrupts reduction and retains the last verified witness.

## Lean and qualification

Use [TraceAdapter](../lean/Diffo/TraceAdapter.lean) with a typed operation codec, `initial`, `step`, `admit` and an optional `check`. Register it with `serveJsonl ordinaryUnits [(theoremName, machine.handler)]`. The evaluator uses `Metatheory.runObs`. The [Lean tests](../lean/Tests/TraceAdapter.lean) apply `kripke_trace_transfer` and prove the counter's divergence index with `kripke_first_divergence`. The runtime observes external answers. To compare private state, expose the relevant state projection in an observation.

For `check-adapter`, include trace probes in `adapter-fixtures.json`. The first index of a cited fixture's `path` selects its step. The remaining indices select fields of the answer as usual. Diffo adds a control for every operation run alone from the same initial state. Both baselines must show a history-dependent observation, and the first answer must be independent of the suffix.

Trace units require `planted-errors.json`. Each theorem must detect at least 95% of counted mutants, or the manifest's higher threshold. A mutant may specify `theorem` to limit its scope. At least one detected mutant must change a later step while leaving every first step and singleton control unchanged. An incident earns no detection credit. See the [account target](../targets/lean-svm-trace/README.md) for a runnable example.
