# Checking the verifier

Run from the repository root. The core crate has no third-party dependencies.
The [Wasm differential tests](../tests/wasm.rs) use Node.js when installed.
The [sandbox tests](sandbox.md) use a local Python environment with Wasmtime.
The [model adapter tests](agents.md#checks) use an offline model stand-in.
None of these checks require sending a batch to another party.

```sh
cargo fmt --all -- --check
cargo clippy --locked --offline --all-targets -- -D warnings
cargo test --locked --offline --all-targets
cargo test --locked --offline --doc
cargo test --locked --offline --release --all-targets
cargo test --locked --offline --release --doc
```

## Generated cases

The [structured tests](../tests/structured_fuzz.rs) run 128 seeds per suite
by default. To run a larger campaign, set both the first seed and the
number of consecutive seeds. A failure prints a one-case replay command.

```sh
PASCO_FUZZ_SEED=20261225 PASCO_FUZZ_ROUNDS=10000 cargo test --locked --test structured_fuzz
```

- Generate weight services and graphs together, then change a range,
  exchange output slots or invalidate a node index. Check valid rewrites
  against an independently sorted batch.
- Rotate tagged merges over a shuffled priority order. Compare the
  resulting selection with the first minimum in that order.
- Mix comparisons and probes on four wires and remove probe suffixes.
  At threshold 2, test admission against all 81 assignments of 0, 1 and 2.
- Split messages across streaming writes around padding and block
  boundaries. Compare both SHA-256 entry points with known answers.

## Bounded model checking

The following harnesses run on the actual Rust implementation with Kani
0.68.0 and CBMC 6.11.0. Run them individually to control peak memory or
use `cargo kani --lib` to check all of them. Keep unwinding assertions
enabled. The larger harnesses can take several minutes.

```sh
cargo kani --lib --harness frontend_yard_policy --output-format terse
cargo kani --lib --harness pgr1_projection_preflight --output-format terse
cargo kani --lib --harness replay_preserves_tagged_wires --output-format terse
cargo kani --lib --harness pair_coverage_matches_three_wire_permutations --output-format terse
cargo kani --lib --harness sha256_streaming_vector --output-format terse
```

| Boundary | What the harness checks |
| --- | --- |
| [Frontend](../src/frontend/check.rs) | For any two u16 thresholds, first polarity and declared quota, only the approved predicate satisfies the first yard check. The second post always exceeds quota. The join reaches Difference exactly when the thresholds differ. |
| [Graph wire](../src/graph/wire.rs) | Check a 52-byte header with symbolic magic, width, node and output counts, byte cap and fuel. Check exact header charges. Independently check the five-byte body of a width-four scan and projection with arbitrary parent, opcode and output bytes. This covers preflight before allocation. |
| [Proof replay](../src/proof/replay.rs) | Two valid merges on four wires, arbitrary u16 weights and distinct source identities. Accepted primitive rotations, independent commutations and identity deletions preserve all live values and tags. A tagged operand swap is forbidden. |
| [Pair coverage](../src/proof/spread.rs) | Every three-wire program of up to three comparisons or probes. Check exact verifier fuel and compare the decision with all six permutations of 0, 1 and 2 at threshold 2. |
| [SHA-256](../src/digest.rs) | Check the one-shot digest of the standard three-byte test vector. For every split across two writes, check that the full streaming state before finalization is identical to a single write. This is a functional compatibility check. |

These are local properties at explicit bounds. They leave the rest of the
parser, larger proofs, compiler, operating system and runtime outside the
model. The generated tests provide separate evidence on larger inputs.
