# Checking the verifier

Run from the repository root. The core crate has no third-party dependencies.
The [decision proposer tests](../tests/decision_agent.rs) use Python 3
with its standard library. The [Wasm differential tests](../tests/wasm.rs) use Node.js when installed.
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
- Fuzz ordered tagged selection fast paths (`Fold`, `Balanced`, reusable
  lemmas) and arbitrary-priority schedules across all four contracts against
  a reference merge oracle.
- Fuzz certified endpoint tournaments, crafted/malformed comparator schedules,
  and dynamic widths against a reference compare-swap oracle.
- Compare fused endpoint views and shared rank sorting networks against
  unfused shadow graphs and direct selection across widths `1..=65` and `128`.

## Physical plan replay

Run the [physical artifact checks](plans.md) with a separately approved
typed law. The pinned Lean build includes the decoder, cost and execution
proofs, theory budgets, plan soundness and the [temporal model](temporal.md).
After a debug build, `python3 -I tools/test_plans.py` compares Rust and Lean
verdicts on valid and altered artifacts. Rust also tests every truncation
of the latency artifact and the ledger behavior after a plan change.

## Independent decision replay

With Elan and Lean 4.10.0 installed, type-check the proofs and run the
binary decoder, disclosure and budget tests. Pass PDC1, PDC2 or PDC3 paths to check
specific certificates as described in [Lean replay](lean.md). The separate
rank test compares the Lean model with both Rust decision plans and the
legacy Rust, scalar Wasm and SIMD Wasm graphs on 404 synthetic windows. It also requires Node.js.

```sh
sh proofs/check.sh
cargo build --locked --offline --release --bin pasco
python3 -I proofs/check_rank.py
```

## Bounded model checking

Fourteen harnesses run on the Rust implementation with Kani 0.68.0 and
CBMC 6.11.0. Run them individually to control peak memory or use
`cargo kani --lib` to check them all. Keep unwinding assertions enabled.
The larger harnesses can take a couple of minutes.

```sh
cargo kani --lib --harness decision_rank_normalization --output-format terse
cargo kani --lib --harness decision_count_normalization --output-format terse
cargo kani --lib --harness decision_postfix_stack --output-format terse
cargo kani --lib --harness decision_postfix_depth --output-format terse
cargo kani --lib --harness frontend_yard_policy --output-format terse
cargo kani --lib --harness frontend_classify_any_observation --output-format terse
cargo kani --lib --harness cost_improvement_is_strict_partial_order --output-format terse
cargo kani --lib --harness ledger_upgrade_always_preserves_rollback_headroom --output-format terse
cargo kani --lib --harness pgq1_header_decode_preflight --output-format terse
cargo kani --lib --harness psr1_reply_envelope_preflight --output-format terse
cargo kani --lib --harness pgr1_projection_preflight --output-format terse
cargo kani --lib --harness replay_preserves_tagged_wires --output-format terse
cargo kani --lib --harness pair_coverage_matches_three_wire_permutations --output-format terse
cargo kani --lib --harness sha256_streaming_vector --output-format terse
```

| Boundary | What the harness checks |
| --- | --- |
| [Rank normalization](../src/decision/kani.rs) | For all supported scalar types, widths, rank indices and in-range literals, normalize a single rank, minimum or maximum comparison. Check the required count and the result against the direct comparison on a symbolic rank value, including strict comparisons at the scalar maximum. |
| [Count normalization](../src/decision/kani.rs) | For any achievable count at one threshold, both count directions and any u64 comparison literal, normalization agrees with comparing the count or its complement. Surviving atoms have legal thresholds and count cutoffs. |
| [Postfix stack](../src/decision/kani.rs) | A nested expression with negation agrees with ordinary Boolean evaluation for all 16 assignments to four inputs and all eight combinations of AND and OR. |
| [Postfix depth](../src/decision/kani.rs) | Exercise the deepest legal PDC1 stack with 64 symbolic pushes, 63 OR reductions and one NOT. All 128 instructions together must test whether the input word is zero. |
| [Frontend yard policy](../src/frontend/check.rs) | For any two u16 thresholds, first polarity and declared quota, only the approved predicate satisfies the first yard check. The second post always exceeds quota. The join reaches Difference exactly when the thresholds differ. |
| [Frontend classify](../src/frontend/check.rs) | Across all 13 `Observation` variants, both roles, and arbitrary prior `InfoClass`, ceilings, posts, and quotas, `classify` enforces the disclosure join lattice and quota limits without panicking. |
| [Evolution order](../src/evolution.rs) | `CostImprovement` (`Work`, `Depth`, `Pareto`) forms a strict partial order (irreflexive, asymmetric, transitive) over arbitrary `(work, depth)` pairs. |
| [Ledger rollback headroom](../src/evolution/ledger.rs) | In both full-frame and compact hash-chained modes, any accepted upgrade preserves space for a subsequent rollback record within `max_ledger_bytes`. |
| [Graph protocol `PGQ1`](../src/protocol.rs) | Symbolic `PGQ1` request headers fail closed on invalid magic, versions, or oversized/mismatched lengths before allocating bodies. |
| [Selection protocol `PSR1`](../src/selection_protocol.rs) | Symbolic `PSR1` reply envelopes fail closed on bad magic, invalid kinds, or lengths exceeding declared caps before decoding inner payloads. |
| [Graph wire `PGR1`](../src/graph/wire.rs) | Check a 52-byte header with symbolic magic, width, node and output counts, byte cap and fuel. Check exact header charges. Independently check the five-byte body of a width-four scan and projection with arbitrary parent, opcode and output bytes. This covers preflight before allocation. |
| [Proof replay](../src/proof/replay.rs) | Two valid merges on four wires, arbitrary u16 weights and distinct source identities. Accepted primitive rotations, independent commutations and identity deletions preserve all live values and tags. A tagged operand swap is forbidden. |
| [Pair coverage](../src/proof/spread.rs) | Every three-wire program of up to three comparisons or probes. Check exact verifier fuel and compare the decision with all six permutations of 0, 1 and 2 at threshold 2. |
| [SHA-256](../src/digest.rs) | Check the one-shot digest of the standard three-byte test vector. For every split across two writes, check that the full streaming state before finalization is identical to a single write. This is a functional compatibility check. |

The normalization harnesses cover `<`, `<=`, `>` and `>=` using the rank
and count semantics in [Bucket.lean](../proofs/Bucket.lean). They start
with a typed comparison and a symbolic statistic. Computing that statistic
from readings, parsing equality into multiple tests and translating a
whole service into PDC evidence remain outside these harnesses. The stack checks
cover two expression shapes. The compiler, operating system and runtime
are outside the model.
