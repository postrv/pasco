# Farm graphs and tagged selection

The farm example asks how far an optimizer can change a private
calculation while preserving everything the owner promised to each
recipient. Follow a batch of 16 sheep through two verified upgrades,
a replay and a rollback. For the release gate example, start with
[the Pasco quickstart](../README.md#catch-a-regression-in-five-minutes).

## A farm graph in 21 lines

The [complete contract](../examples/farm.pasco) fixes who may see
which results, how much work the computation may spend, and which
changes the verifier may accept.

```pasco
service YardWeighIn<16> {
    grant {
        fuel <= 46
        cost oblivious
        domain owner { observe Extrema; quota 0 }
        domain yard  { observe SpreadFlag(10); quota 1 }
    }

    graph {
        root = Extrema(batch)
        gap = Diff(root)
        emit owner <- Min(root), Max(root), gap, Band(gap, 10..20)
        emit yard  <- SpreadFlag(gap, 10)
    }

    evolve {
        preserves exact_output
        improves pareto(work, depth)
        verify <= 2000
    }
}
```

- **Inputs and grants.** Each weight is an unsigned 16-bit integer. The
  computation costs at most 46 fuel and its logical cost must be independent
  of the readings. The owner sees four views derived from the extrema. The
  yard may receive one bit indicating whether the spread reached 10 kg.
- **Replacements.** A proposal must preserve all five ordered outputs. It
  must improve work or depth without making either worse, under a limit of
  2,000 verifier units per attempt.
- **Result.** The built-in proposer bypasses `gap` and replaces the
  endpoint scan with a certified 22-comparison tournament. Work falls from
  **46 to 38** and depth from **17 to 5**. The two upgrades cost 91 and 307
  verifier units. The [search proposer](agents.md) combines them into one
  307-unit upgrade.

## Farm graph quickstart

Use a source checkout with a Rust 2024 toolchain. The Rust host,
verifier and Wasm emitter have no third-party crate dependencies and
forbid unsafe code. Run from the repository root. The Wasm benchmark
uses Node.js. Skip that command if Node.js is unavailable.

```sh
cargo build --locked --offline --release --bin pasco
pasco=target/release/pasco
law=examples/farm.pasco
work=$(mktemp -d)
book="$work/farm.logbook"

# Check the contract, disclosure lattice and fuel budget.
"$pasco" check "$law"

# Run the original graph.
"$pasco" run "$law" --batch 52 61 48 55 63 50 57 60 49 54 58 51 56 62 53 59

# Evolve twice, then replay every accepted proof from the source contract.
"$pasco" evolve "$law" --logbook "$book"
"$pasco" verify "$law" --logbook "$book"

# Run revision 3 on the same batch.
"$pasco" run "$law" --logbook "$book" --batch 52 61 48 55 63 50 57 60 49 54 58 51 56 62 53 59

# Emit an import-free Wasm kernel and compare original and evolved graphs.
"$pasco" emit "$law" --logbook "$book" --wasm "$work/farm.wasm"
"$pasco" bench "$law" --logbook "$book"
"$pasco" bench "$law" --logbook "$book" --wasm

# Roll back to the original graph, retaining the earlier proofs.
"$pasco" rollback "$law" --logbook "$book"
```

Both runs give the owner a minimum of 48 kg, a maximum of 63 kg, a
difference of 15 kg and a true result for the band [10, 20). The yard
receives `SpreadFlag(10) = true`. The final rollback appends revision 4
at 46 fuel and depth 17.

Each command that creates a Logbook or Wasm module needs a fresh file
path. Use `--batch -` to read private weights from stdin and keep them
out of shell history. Try `evolve` with `--proposer COMMAND` for a trusted
native optimizer or `--sandbox MODULE.wasm` for a [sandboxed graph
proposer](sandbox.md). Add `--scalar` to Wasm commands for engines
without SIMD.

## How farm graphs and tagged selection work

```text
.pasco source ──▶ Frontend & Grant Checker ──▶ Anchor Service (rev 1)
                         │                              │
                  freezes slots,                public plan + head
                 disclosure & quota                     ▼
                         │                Untrusted Proposer (builtin,
                         │                  Wasmtime sandbox, or LLM)
                         │                              │
                         │                  PGR1 / NLG1 proof frame
                         ▼                              ▼
                 Owner-Side Kernels ◀─── Metered Verifier & Logbook
                 (Rust Arena / Wasm)       (admit, replay, rollback)
                         │
                  host permit only
                         ▼
                  Yard Noticeboard (≤ 1 bit)
```

### Signalbook

[Signalbook](signalbook.md) defines the meaning of observations. Weight
graphs support extrema, differences, flags, bands, buckets, ranks,
sorted values, top-k selection, counts and clamped sums. Tagged selectors
distinguish `MinSheepCanonical` and `MinSheepIndependent`. A named
`theory` can refine a projection. [Composition rules](composition.md)
connect physical decision plans to consecutive evidence, deadlines and
single-use effects.

### Proof-carrying evolution

Graph proposers submit bounded `PGR1` construction proofs with endpoint
and pair coverage certificates. Tagged flock proposals carry `NLG1`
local rewrite proofs with reusable certified lemmas. The [verifier](../DESIGN.md#proof-carrying-upgrades)
meters the work, checks output equivalence and requires a cost improvement.

When two sheep tie for minimum weight, the choice of tag can leak
information. Checking the 16 binary inputs of a four-sheep selector
can miss a choice that depends on the actual weights. This is an
example of the [refinement paradox](https://cgi.cse.unsw.edu.au/~carrollm/probs/Papers/Morgan-06.pdf).
Pasco checks small selectors across all 75 rank orderings and replays
tie-preserving rewrites for large flocks. A change in tie policy requires
an explicit owner migration permit.

### Authority and information flow

[Grants](../DESIGN.md#compositional-contract-graphs) constrain four
different aspects of execution.

- The host reserves linear fuel up front. Refusal leaves the balance intact.
- Private batches require oblivious cost because early exits can leak data
  through variable fuel.
- The checker combines observations for each domain using `InfoClass`.
  Several flags or aggregates together can exceed the disclosure ceiling.
- Only the host may post a result. Both true and false consume the yard's
  single permission.

### Logbooks and sandboxed proposers

The [proposer protocol](proposer.md) sends length-prefixed `PGQ1` or
`PSQ1` requests with public plan information, costs, the objective and
a SHA-256 head digest. Readings, keys and boards stay with the host.
The [PLB1 Logbook](logbook.md) stores proofs and replays them from source
on every load. An optional compact ledger stores 134-byte hash-chained
`NLR3` records. Keep an independently trusted head to detect stale archives.

The [Wasmtime sandbox](sandbox.md) runs import-free graph proposers
under fuel and memory caps. The [model adapter](agents.md) lets an LLM
choose among candidate IDs on a fixed menu. Native proposer commands
retain the privileges of the local account.

### Native and Wasm kernels

[Owner-side kernels](kernels.md) specialize checked plans from public
structure. The Rust runtime uses precompiled execution plans, inline
stack storage, eight-wide auto-vectorized sorting networks up to width
64 and a reusable arena for allocation-free runs. The import-free Wasm
emitter uses fixed 64 KiB memory, fused SIMD reductions and in-register
sorting networks up to width 64. A scalar fallback supports Wasm 1.0.
Both backends use two-stage oblivious byte-split selection for larger
ranks. Faster logical schedules can have similar measured run times.

## Performance

**Prepared latency decisions** on 100 borrowed `u32` readings took
**564.3 ns per window for rank selection and 18.1 ns for counting**
(31.2×) on an Apple M1 Max with Rust 1.98.0. Each call includes a new
permit, fuel reservation, execution and an in-memory ledger claim.
Preparation, disk sync and delivery are outside the measurement.
Reproduce with `cargo run --locked --release --example windows -- --bench`.
These numbers are the medians of three runs, each reporting the median of
seven samples of 100,000 windows. See [measurement details](windows.md#shadowing-and-timing).

The [historical comparison](https://github.com/postrv/pasco/tree/94fcdca)
measured the [initial release](https://github.com/postrv/pasco/tree/6d41d82)
and two optimization passes on the same saved revisions. The machine was
an Apple M1 Max running Rust 1.98.0 and Node.js 26.13.0. Each cell reports
the median of three alternating runs, each with seven samples of 500,000
batches (`--iterations 500000`) and byte-for-byte identical Logbooks.

| Workload | Backend | `6d41d82` (ns) | `34826a5` (ns) | `94fcdca` (ns) | Speedup vs. `34826a5` | Speedup vs. `6d41d82` |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| Farm scan, r1 | Rust | 107.41 | 42.94 | **13.60** | 3.16× | 7.90× |
| Farm tournament, r3 | Rust | 242.78 | 41.37 | **13.64** | 3.03× | 17.80× |
| Farm scan, r1 | Wasm (SIMD) | 32.87 | 18.59 | **12.26** | 1.52× | 2.68× |
| Farm tournament, r3 | Wasm (SIMD) | 39.32 | 18.70 | **12.58** | 1.49× | 3.13× |
| Harvest, r3 | Rust | 328.84 | 77.19 | **16.31** | 4.73× | 20.16× |
| Harvest, r3 | Wasm (SIMD) | 175.24 | 19.83 | **13.12** | 1.51× | 13.36× |
| Flock fold, r1 | Rust | 79.22 | 6.04 | **2.62** | 2.31× | 30.24× |
| Flock tree, r3 | Rust | 51.42 | 3.81 | **2.62** | 1.45× | 19.63× |
| `Sorted(64)` | Rust | — | 391.32 | **77.89** | 5.02× | — |
| `Sorted(64)` | Wasm (SIMD) | 25,293 | 283.64 | **42.82** | 6.62× | 590.68× |
| `OrderStatistic(4096, 2048)` | Rust | 1,499 | 1,459.35 | **958.60** | 1.52× | 1.56× |
| `FusedAgg(4096)` | Rust | — | 380.60 | **229.24** | 1.66× | — |

On the evolved farm kernel, native Rust reaches ~73 million batches/s (13.6 ns/batch) and Wasm SIMD reaches ~79 million batches/s (12.6 ns/batch). Tagged flock selection reaches ~382 million batches/s (2.6 ns/batch). Timing samples never alter admission or grants. See [docs/kernels.md](kernels.md#release-comparison) for methodology, scalar Wasm timings, and width-64 / width-4096 benchmarks.

## Explore the Repo

### `.pasco` Language Examples

| File | Demonstrates | Try it |
| --- | --- | --- |
| [Latency](../examples/latency.law.pasco) | 100 whole-millisecond readings, one p95 breach bit | `cargo run -- evolve examples/latency.law.pasco` |
| [Evaluation](../examples/evaluation.law.pasco) | 95 passing scores and a floor on every score | `cargo run -- diff --law examples/evaluation.law.pasco --impl examples/evaluation.impl.pasco` |
| [Quality](../examples/quality.law.pasco) | Two independently checked manufacturing tolerance rules | `cargo run -- theories examples/quality.law.pasco` |
| [`examples/farm.pasco`](../examples/farm.pasco) | 16-sheep shared `Extrema`, 4 owner views, 1 yard bit, evolves 46→38 fuel, depth 17→5 | `cargo run -- evolve examples/farm.pasco` |
| [`examples/harvest.pasco`](../examples/harvest.pasco) | Named `theory` refinements, `Sorted`, `TopK`, `CountAtLeast`, `SumClamped`, evolves 498→336 fuel | `cargo run -- run examples/harvest.pasco --batch 1 50 65535 42` |
| [`examples/flock.pasco`](../examples/flock.pasco) | Tagged `Flock<16>` selection (`MinSheepCanonical`), reusable lemma cuts depth 15→4 | `cargo run -- evolve examples/flock.pasco` |

### Focused Rust Experiments

| Experiment | What it tests | Command |
| --- | --- | --- |
| [`windows`](../examples/windows.rs) | Shadow a legacy predicate, enforce a one-use permit and refuse a duplicate | `cargo run --release --example windows` |
| [`windows --bench`](../examples/windows.rs) | Compare prepared rank and count plans on fresh borrowed u32 windows with in-memory claims | `cargo run --release --example windows -- --bench` |
| [`session_cost`](../examples/session_cost.rs) | Measure opening and replay separately from executing an already bound graph | `cargo run --release --example session_cost` |
| 4-sheep CLI | Zero-one principle comparator search (`449` checks keeps 6-step fallback, `450` finds 4-step `Extrema4`) | `cargo run -- search 450` |
| [`tags`](../examples/tags.rs) | Refinement paradox & 75-ordering tie verifier for tagged ear-tag selectors | `cargo run --example tags` |
| [`evolution`](../examples/evolution.rs) | Live `Service` tie-preservation rules vs. owner-authorized epoch migration | `cargo run --example evolution` |
| [`census`](../examples/census.rs) | Exhaustive census of all 216 3-gate selectors (18 valid, 6 tie policies, 3 fit depth 2) | `cargo run --example census` |
| [`fuel`](../examples/fuel.rs) | Why adaptive early exits leak data through fuel and are rejected on private batches | `cargo run --example fuel` |
| [`proofs`](../examples/proofs.rs) | 16-sheep proof-carrying rotation replay (depth 15→4) and symbolic spread certificates | `cargo run --example proofs` |
| [`lemmas`](../examples/lemmas.rs) | Certifying an 8-wire rewrite once and applying it 4× on 32 sheep (496 → 300 verify units) | `cargo run --example lemmas` |
| [`contracts`](../examples/contracts.rs) | Deriving owner/yard child contracts from one grant and rejecting escalations | `cargo run --example contracts` |
| [`graph`](../examples/graph.rs) | 10 derived nodes sharing one 46-fuel root (vs. 460 unshared) + collusion rejection | `cargo run --example graph` |
| [`live_graph`](../examples/live_graph.rs) | Full private batch lifecycle with deployment, 2 upgrades, rollback, and epoch migration | `cargo run --example live_graph` |

### Documentation & Verification

| Document | Topic |
| --- | --- |
| [`DESIGN.md`](../DESIGN.md) | 75-ordering and zero-one proofs, refinement paradox, symbolic spread, compositional graphs |
| [`docs/signalbook.md`](signalbook.md) | Surface language grammar, observation catalog, disclosure lattice, named theories, and tagged flocks |
| [`docs/proposer.md`](proposer.md) | Binary `PGQ1`/`PGR1` and `PSQ1`/`PSR1` external proposer protocol, limits, and `NLR3` ledgers |
| [`docs/logbook.md`](logbook.md) | `PLB1` archive format, deterministic replay from source, atomic saves, and rollback semantics |
| [`docs/kernels.md`](kernels.md) | Native Rust & Wasm SIMD/scalar execution kernels, ABI exports, and paired release benchmarks |
| [`docs/sandbox.md`](sandbox.md) | Zero-import WebAssembly proposer guest interface and Wasmtime fuel/memory limits |
| [`docs/agents.md`](agents.md) | Bounded search proposer (`examples/search_proposer.rs`) and menu-only LLM adapter (`tools/llm_proposer.py`) |
| [`docs/verification.md`](verification.md) | Test suites (`cargo test --all-targets`, `--doc`), 8 structured fuzz suites, and 14 bounded Kani harnesses |
