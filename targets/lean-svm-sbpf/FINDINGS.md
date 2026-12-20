# Differential Conformance Audit: `lean-svm` sBPF v3 vs. `solana-sbpf` `v0.23.0`

## 1. Audited Revisions & Harness Qualification

| Component | Repository | Revision |
|---|---|---|
| Original Implementation | `anza-xyz/sbpf` (`solana-sbpf` `v0.23.0`) | `9476336b901181d68e00c5b38252a15694d4d6aa` |
| Formal Model | `aeyakovenko/lean-svm` (`LeanSVM.SBPF.{V3Decode,RequisiteVerifier,V3Machine}`) | `b3780e3da49655e275412826ab3afdefbda2ae26` |
| Runner | `diffo` `v0.2.0` (`random` + automatic shrinking, seed `17`) | `2,000` random draws + boundary seeds per unit (`4,044` total cases) |

### Anti-Masking Adapter Qualification (`diffo check-adapter --target targets/lean-svm-sbpf`)
- **Check 1 (Codec round-trip):** `PASS` (`43` round-trips per adapter)
- **Check 2 (Determinism):** `PASS` (`32` observations × `3` passes per adapter)
- **Check 3 (Upstream citations & examples):** `PASS` (`8` upstream fixtures per adapter verified)
- **Check 4 (Blinded single-site semantic mutants via `Diffo.MutateGen`):** `PASS` — **`9 / 9 = 100.0%` detected** (threshold `95.0%`), covering `RequisiteVerifier.verifyProgram` (`#1..#5`) and `v3StepWithHelpers` (`#1..#4`).

---

## 2. Campaign Summary (`4,044` Inputs in `1.52 s`)

| Unit | Proved Lean Theorem | Total Inputs | Agree / Both Reject | Value Mismatch | Spec Excludes Input | Covered Setup Rejection |
|---|---|---:|---:|---:|---:|---:|
| `verify_v3` | `RequisiteVerifier.verifyProgram_size_aligned` | `2,030` | `1,768` | **`262`** (`2` classes) | `0` | `0` |
| `exec_v3` | `V3Machine.v3_agrees_with_raw` | `2,014` | `1,722` | **`28`** (`5` classes) | **`218`** | **`46`** |

Mean request latencies: `driver` (`solana-sbpf-0.23.0`) `82.3 µs`, `lean` (`diffo-adapter`) `136.4 µs`, `check_q` `124.0 µs`.

---

## 3. Shrunk Discrepancy Catalog & 6-Way `RefinedReason` Classification

### V1. `verify_v3` Over-Acceptance: Conditional `JMP64`/`JMP32` With `dst = r10` (`58` hits)
- **Shrunk Witness (`16 B`):** `150a000000000000 9500000000000000` (`jeq64 r10, 0, +0; exit`)
- **`solana-sbpf` `v0.23.0`:** `"reject"` (`VerifierError::CannotWriteR10` — `verifier.rs` forbids `dst = r10` on conditional jumps in sBPF v3).
- **`lean-svm` `RequisiteVerifier.verifyProgram`:** `true` (`RequisiteVerifier.lean:33-37` sets `allowsDstR10 = true` across all `JMP64` and `JMP32` conditional opcodes).
- **Classification:** `tooWeak` (`q_row = holds`: `verifyProgram_size_aligned` only concludes `bytes.size > 0 ∧ bytes.size % 8 = 0`, placing zero soundness obligation on instruction-level verifier acceptance).

### V2. `verify_v3` Over-Rejection: Non-Zero `LDDW` Second-Slot Header & Missing-`EXIT` Fall-Off (`204` hits)
- **Shrunk Witness (`16 B`):** `180000002a000000 0001000000000000` (`lddw r0, 42` with slot-2 `dst = 1`, no trailing `exit`)
- **`solana-sbpf` `v0.23.0`:** `true` (`verifier.rs` checks only `slot2.opc == 0` for `LDDW` and does not statically require the final slot to be an unconditional jump/exit; fall-off faults dynamically as `ExecutionOverrun` only if reached).
- **`lean-svm` `RequisiteVerifier.verifyProgram`:** `"reject"` (`V3Decode.lean` requires `slot2` `dst/src/off == 0`, and `RequisiteVerifier.lean:133-138` invents a static `.cannotFallOffEnd` check).
- **Classification:** `tooWeak` on `verify_v3` (`q_row = holds`), inducing `unrepresentedInput` / `leavesOut` (`218` hits) downstream on `exec_v3`.

### E1. `exec_v3` Syscall Bypass of Read-Only `.rodata` Region (`q_row = fails` — `falseOfOriginal`)
- **Shrunk Witness (`56 B`, `cu = 17`, `16 B` zero `.rodata`):**
  `b701000008000000 b7020000aa000000 b703000008000000 8500000022fb7037 b704000008000000 7940000000000000 9500000000000000`
  (`mov64 r1, 8; mov64 r2, 0xaa; mov64 r3, 8; syscall sol_memset_; mov64 r4, 8; ldx64 r0, [r4+0]; exit`)
- **`solana-sbpf` `v0.23.0`:** `fault:access_violation` (`cu_rem = 3`, `r0 = 0`) — `.rodata` at virtual address `0x8` is mapped read-only, so `sol_memset_` faults cleanly.
- **`lean-svm` `V3Machine`:** `status = ok`, `r0 = 0xaaaaaaaaaaaaaaaa` (`12297829382473034410`), `cu_rem = 0` (`V3Machine.lean:107-119` delegates syscalls directly to `RawSbpfMachine`, bypassing `vs.regions` write-permission checks and mutating `.rodata`).
- **Classification:** **`falseOfOriginal`** (`q_row = fails`). `v3_agrees_with_raw` proves `V3Machine` agrees with `RawSbpfMachine` — which shares the exact same read-only bypass bug and therefore disagrees with `solana-sbpf`!

### E2. `exec_v3` Unknown Static Syscall Compute-Unit Drain (`q_row = holds` — `tooWeak`, & `q_row = unchecked` Fault Flip)
- **Shrunk Witness A (`16 B`, `cu = 101`):** `85000000efbeadde 9500000000000000` (`syscall 0xdeadbeef; exit`)
  - **`solana-sbpf` `v0.23.0`:** `fault:unsupported_or_syscall` with **`cu_rem = 100`** (charges `1` instruction CU before rejecting the unregistered syscall hash).
  - **`lean-svm` `V3Machine`:** `fault:unsupported_or_syscall` with **`cu_rem = 0`** (`v3_agrees_with_raw` projects away `cuRemaining`, so `q_row = holds` → **`tooWeak`**).
- **Shrunk Witness B (`16 B`, `cu = 1` & `cu = 2`):** `85000000dec03713 9500000000000000`
  - **`solana-sbpf` `v0.23.0`:** `fault:unsupported_or_syscall` (`cu_rem = 0` / `1`).
  - **`lean-svm` `V3Machine`:** `fault:computational_budget` (charges a synthetic `100`-CU syscall cost *before* checking whether the syscall hash exists, turning an invalid-syscall abort into an out-of-compute fault whenever `1 ≤ cu < 100`; `v3CoreStepSafe` excludes syscalls → `leavesOut` / `unchecked`).

### E3. `exec_v3` Covered Setup Rejection (`46` hits) & Precondition Exclusion (`218` hits)
- **Covered Setup Rejection (`32 B`):** `4e3a000000000000 9f60000000000000 dc03000020000000 0500ffff00000000` (`cu = 0`) — `RequisiteVerifier` accepts (`r10` written by conditional `JMP32` `0x4e`), whereas `solana-sbpf` rejects during `Executable::verify` before VM setup (`rejected_covered`).
- **Precondition Exclusion (`16 B`):** `1805000000000000 0000000001000000` (`lddw r5, 0x1_0000_0000` without trailing `exit`) — `solana-sbpf` verifies and executes cleanly, while the Lean adapter precondition rejects on `RequisiteVerifier.cannotFallOffEnd` / `V3Decode` (`unrepresentedInput` / `leavesOut`).
