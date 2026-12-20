# Account transitions across transactions

This [trace unit](../../docs/traces.md) compares a single persistent account in Agave's `solana-transaction-context` 4.3.2 with `LeanSVM.Verify.World`. Each operation gets a fresh transaction context. The Rust driver carries the resulting `AccountSharedData` to the next operation. Lean carries a `Chain` through `executeChainTxn` and `commitTx`. Its adapter caches the one account after each commit. The theorem `cached_eq` proves that this preserves the entire chain.

The harness supplies the instructions and arithmetic. The upstream libraries supply the account, permission, serialization and writeback primitives. This scope excludes transaction signatures, fee processing and execution of the Token-2022 program.

## Run

Use Rust 1.97.1 or newer for the driver, Python 3 and the Lean 4.36 toolchain. Place a lean-svm Git checkout next to Diffo or set `LEAN_SVM_DIR`. The build exports the model revision from Git into the ignored vendor directory and verifies the archive containing the Agave tests. The pins are recorded in [diffo.toml](diffo.toml).

From the Diffo root, run

```sh
cargo build -p diffo-cli
targets/lean-svm-trace/build.sh
target/debug/diffo check-adapter --target targets/lean-svm-trace
target/debug/diffo run --target targets/lean-svm-trace --unit account \
  --count 100 --seed 17 --output targets/lean-svm-trace/runs/example
```

For a repeatability check, run `python3 -B targets/lean-svm-trace/verify.py`. It qualifies the workers, runs the campaign twice in temporary directories, compares finding documents and attempt counts, and replays the reduced input and both singleton controls. It also checks the step and Q classification for four delayed mutants.

## Operations

The account starts under program 1. The initial record contains a UInt64 `balance` and a boolean `token`. When `token` is true, the 170-byte data buffer holds an initialized token account with the amount at bytes 64–71 and the five-byte suffix `02 07 00 00 00` for the account type and empty ImmutableOwner extension. The other variant starts zero-filled except for the balance. Every operation has a string `kind`, a UInt8 `program` and a UInt64 `amount`.

| Kind | Observation and persistent effect |
| --- | --- |
| `read` | Returns the balance, program owner tag and all 170 bytes. |
| `credit` | Adds to the balance for the owning program. A foreign program receives `ExternalAccountDataModified`. |
| `assign` | Attempts to assign a zeroed writable account to program 2. Subsequent credits exercise both the former and new owners. |
| `readonly` | Checks that the write guard refuses the operation. The adapter maps Lean's guard failure to `ReadonlyDataModified`. |
| `stage` | Agave refuses a read-only write. Lean deliberately writes the temporary serialized slot without a guard and commits with read-only metadata. Both observations are unit values so a following read tests preservation of the persistent data separately. |

## Expected evidence

The [generator](generator.py) supplies five seeds plus random traces of 8–10 operations, with operands drawn from zero, one, the UInt64 maximum and random 64-bit values. [AccountTrace.step_spec](lean-adapter/DiffoAdapter.lean) checks the amount on reads and excludes overflow on admitted credits. Its guard requires the reached balance plus an authorized credit to fit in UInt64.

With seed 17 and 100 random draws, 79 traces agreed and 26 hit this guard. The selected eight-step trace first differed at index 4. Reduction took 83 attempts and left two credits from balance zero, first 1 and then 18446744073709551615. Both credits succeed alone. Together the driver reports `Overflow` at index 1 and Lean rejects that step on its precondition. This `leaves_out` finding demonstrates the scope of the local theorem. It makes no error claim about either upstream project.

The [six mutants](planted-errors.json) exercise lost updates, read-only writeback, owner checks, reassignment, extension preservation and overflow admission. Five require a preceding operation in the probe battery. For example, clearing the extension on credit only becomes visible on read. The amount claim still holds, so the exact byte discrepancy is classified as `too_weak`.
