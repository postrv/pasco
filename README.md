# Pasco

[![CI](https://github.com/postrv/pasco/actions/workflows/ci.yml/badge.svg)](https://github.com/postrv/pasco/actions/workflows/ci.yml) [![License: MITNC-1.0](https://img.shields.io/badge/license-MITNC--1.0-blue.svg)](LICENSE)

**Fixed intent. Freedom of execution.**

Could a pull request let a build through that you meant to stop? Pasco
generates boundary tests from the release rule you approved. Start with
your existing Python or Rust code and synthetic inputs.

## Catch a regression in five minutes

[Install v0.2.0](docs/install.md) for Linux x86-64 or Apple Silicon macOS
under the [MIT + NO CLAUDE license](LICENSE). The archive includes this
example. Run it from the extracted directory with Python 3.10+. From a
source checkout, first run `cargo build --locked --offline --bin pasco`.

The [owner's rule](examples/evaluation.law.pasco) requires at least 95 of
100 scores to reach 80 and **every** score to reach 40. Try weakening the
floor in [Python](examples/test_evaluation.py) by one point.

```sh
work=$(mktemp -d)
python3 -I examples/test_evaluation.py --floor 39 --save "$work/failure.json"
```

The test exits 1 and shows exactly what got through.

```text
release.pass failed on synthetic input [39, 80 × 99]
Expected false from evaluation.law.pasco. Python returned True.
99/100 reached 80 (need 95). Minimum score 39 (need 40).
```

Remove the override to restore the correct threshold. Check the saved
regression offline and run the full suite.

```sh
python3 -I examples/test_evaluation.py --fixture "$work/failure.json"
python3 -I examples/test_evaluation.py
```

[Keep the test in pytest](docs/evaluation.md) or [review changes in your
own CI](docs/review.md). Passing examples establish agreement on those
inputs. For a proof over every valid input, express the decision in Pasco.

## How Pasco works

Pasco is a small language for reviewing and improving decisions over
private data. An owner specifies the result, who may see it and the
resource budget. An agent proposes an implementation. Pasco checks
whether every permitted input gives the same result and whether each
recipient can learn only what the owner approved.

The project grew out of Geoff Huntley’s (`@GeoffreyHuntley`) questions
about shipping a standard theory and letting agents improve algorithms
without gaining authority. The Rust crate has zero third-party dependencies
and forbids unsafe code.

An owner can also permit several actions at a rollout stage. Pasco
checks that a new controller honors every obligation inherited from a
previous one. Agents can [learn strategies from counterexamples](docs/agency.md)
and compete on the owner's workloads. See the [temporal model](docs/temporal.md) and [roadmap](ROADMAP.md).

## Review an agent's change

Suppose a release bot may learn whether p95 exceeded 200 ms. The
[owner’s law](examples/latency.law.pasco) selects reading 95 in ascending
order. An [agent's proposal](examples/latency.impl.pasco) counts the slow
readings instead. For a window of 100 whole-millisecond readings, which
count makes those decisions equivalent?

```sh
cargo build --locked --bin pasco
pasco=target/debug/pasco
"$pasco" diff --law examples/latency.law.pasco --impl examples/latency.impl.pasco --json
```

**Six**. If the 95th reading is at least 201 ms, readings 95 through 100
all clear the threshold. The reverse holds too. Pasco admits this change
with exit 0 and reduces logical work from **3,232 to 100**. Review needs
no private input. Try an incorrect cutoff in a temporary file.

```sh
work=$(mktemp -d)
echo 'implement breach = CountAtLeast(batch, 201ms) >= 5' > "$work/wrong.impl.pasco"
"$pasco" diff --law examples/latency.law.pasco --impl "$work/wrong.impl.pasco" --json
```

This diff exits **2** with a synthetic window containing 95
readings at 200 ms and five at 201 ms. The original law reports no
breach. The proposed change would raise a false alarm.

| What to try next | Guide |
| --- | --- |
| Test existing Rust and Python code against a law | [Generate synthetic cases](docs/cases.md) |
| Block an agent change that reveals which clause of a private evaluation failed | [Two-window counterexamples and the decision language](docs/decisions.md) |
| Check a proposal against the protected base revision | [Review outcomes](docs/diff.md) and [CI setup](docs/ci.md) |
| Run the old Rust predicate in parallel, then release one bit per scheduled window | [Prepared services and ledgers](docs/windows.md) |
| Let a proposer learn the cutoff from failed attempts, replay and roll back | [Decision histories and the agent protocol](docs/decision-history.md) |
| Verify and load the approved executable expressions and price | [Physical plan review](docs/plans.md) |
| Check normalized evidence independently, including larger gates | [Lean proofs and their scope](docs/lean.md) |
| Replay a canary and check whether a strategy can inherit a failure | [Temporal contracts](docs/monitors.md) |
| Compare admitted strategies against an incumbent and a frozen holdout | [Strategy trials](docs/agency.md) |
| Give a controller permission to roll back once and recover a lost receipt | [Durable delivery](docs/delivery.md) |
| Use one streak and deadline rule for both latency and an agent evaluation | [Signalbook composition](docs/composition.md) |
| Define a quality gate without a compiler change | [Derived theories](docs/theories.md) |

## Would a rollout advance too early?

```sh
cargo build --locked --offline --bin pasco
python3 -I tools/argo_shadow.py --run examples/argo/late-failure.json
```

The simulated baseline promotes after two healthy minutes. Pasco holds.
The next two windows fail, so Pasco proposes rollback. Try the full
[offline Argo Rollouts demo](docs/argo.md) to see what waiting costs.
The playbacks are synthetic and never change cluster state.

## Can an agent improve the controller?

An import-free Wasm agent proposes actions without seeing a single
rollout. Pasco returns four counterexamples before the agent learns
a legal three-window strategy. On ten frozen synthetic Argo runs it
advances three safe builds that the incumbent left open or paused.
Neither controller advances either unsafe build.

[Run the demo](docs/agency.md#run-the-canary-demo) to inspect each repair,
compare the scores, and replay both controllers through the same verified
sensor. The owner sets the constraints before search. Only one finalist
gets a holdout comparison. The result is a recommendation for review.

## What if the rollback succeeded but the receipt was lost?

```sh
cargo build --locked --offline --bin pasco
python3 -I tools/delivery_demo.py
```

The owner allows rollback and pause. Slow sees a failure, then Fast
inherits it and sees another. Pasco records a rollback and changes a
local canary register from 5% to 0%. The worker exits before acknowledging
the change. A fresh process recovers the receipt and finishes without
changing the register again.

The [demo](docs/delivery.md#run-the-demo) also shows what happens when
the same controller wants to advance after three healthy windows.
The owner withheld that permission, so the candidate stays at 5%.
All three runs use synthetic Argo data and leave live traffic alone.

## Can an agent earn promotion?

An [evaluation service](examples/signalbook/evaluation.law.pasco)
requires 95 of 100 scores to reach 80 and every score to reach 40.
Only the combined pass bit leaves the sensor. The owner can turn that
decision into a policy over successive evaluations.

```pasco
compose EvaluationGate {
    sensor release pass failed_when false
    streak healthy 2 to 3 failed 2
    deadline 4 ticks
    work <= 800
    effects release { advance, rollback, pause }
}
```

```sh
cargo build --locked --offline --bin pasco
python3 -I tools/signalbook_demo.py
```

The [same strategy](examples/signalbook/three.strategy.pasco) works
with a latency breach or an evaluation pass. The two owners give those
bits opposite meanings. The demo carries a passing result through a
strategy change, refuses a rollback outside the evaluation grant and
freezes the candidate when evidence alternates until the deadline.
Add `--lean` to [replay both physical plans and all four scenarios](docs/composition.md#run-the-demo)
in Lean. All changes stay in temporary local registers.

## A farm graph in 21 lines

Here is the complete [`examples/farm.pasco`](examples/farm.pasco) contract for weighing 16 sheep:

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

- **Host freezes (`grant` & `emit` slots):** 16 unsigned 16-bit weights, a hard 46-fuel ceiling, `oblivious` (input-independent) cost, an `Extrema` disclosure ceiling for `owner` (0 external posts), and at most one `SpreadFlag(10)` bit posted to `yard`.
- **Untrusted agent may rewrite (`evolve`):** Any replacement DAG that proves exact equivalence on all five ordered outputs, strictly Pareto-improves `(work, depth)`, and clears verification within 2,000 verifier units per attempt.
- **Result:** `pasco evolve` bypasses `gap` and replaces the endpoint scan with a certified 22-comparison tournament, cutting fuel **46 → 38** and dependency depth **17 → 5** (398 verifier units in two steps, or 307 in one shot via [`search_proposer`](docs/agents.md)). The yard still learns at most one bit, the owner receives all four private views, and the entire Rust host, verifier, and Wasm emitter ship with **zero third-party crate dependencies** and `unsafe_code = "forbid"`.

## Why "Pasco"?

At Trafalgar in 1805, Admiral Nelson wanted to signal *"England confides that every man will do his duty."* As [Lieutenant John Pasco recalled](https://www.rnars.org.uk/documents/Communicator/The%20Communicator%20Summer%201953.pdf#page=23), *confides* had to be spelled out letter by letter, whereas *expects* already had a code in the fleet's signal book; Pasco suggested the faster word, and Nelson had to approve it because the two words carried different shades of meaning. In Pasco, an optimizer proposes a faster implementation, the checker adopts it automatically only when it proves equivalence, and changing what a contract promises remains an owner decision.

## Farm graph quickstart

Requires Rust 2024 (`cargo`, no external crate downloads). Node.js is optional for `--wasm` benchmarks.

```sh
# 1. Check the contract, disclosure lattice, and fuel budget
cargo run -- check examples/farm.pasco

# 2. Run the anchor graph on 16 sample weights (46 fuel, depth 17)
cargo run -- run examples/farm.pasco --batch 52 61 48 55 63 50 57 60 49 54 58 51 56 62 53 59

# 3. Evolve via the built-in external proposer and save proofs (r1 → r3: 38 fuel, depth 5)
cargo run -- evolve examples/farm.pasco --logbook farm.logbook

# 4. Replay and verify every accepted proof from the source contract
cargo run -- verify examples/farm.pasco --logbook farm.logbook

# 5. Run the evolved graph on the same batch (identical outputs at 38 fuel, depth 5)
cargo run -- run examples/farm.pasco --logbook farm.logbook --batch 52 61 48 55 63 50 57 60 49 54 58 51 56 62 53 59

# 6. Emit an import-free Wasm kernel and benchmark anchor vs. evolved (Rust & Wasm)
cargo run -- emit examples/farm.pasco --logbook farm.logbook --wasm farm.wasm
cargo run --release -- bench examples/farm.pasco --logbook farm.logbook
cargo run --release -- bench examples/farm.pasco --logbook farm.logbook --wasm

# 7. Roll back to the anchor (appends r4 at 46 fuel while preserving r1–r3)
cargo run -- rollback examples/farm.pasco --logbook farm.logbook
```

Expected readings for steps 2 and 5: owner sees `48 kg`, `63 kg`, `15 kg`, and `Band [10, 20) = true`; yard receives `SpreadFlag(10) = true`. Pass `--batch -` to read private weights from stdin (keeping them out of shell history), `--proposer COMMAND` or `--sandbox MODULE.wasm` to run another optimizer, and `--scalar` on Wasm commands for non-SIMD engines. Both `farm.logbook` and `farm.wasm` must be fresh paths when created.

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
[Signalbook](docs/signalbook.md) is Pasco's standard theory of observations (`Extrema`, `Min`/`Max`/`Diff`, `SpreadFlag`, `WithinRange`, `Band`, `Bucket`, `OrderStatistic`, `Sorted`, `TopK`, `CountAtLeast`, `SumClamped`, and tagged `MinSheepCanonical`/`MinSheepIndependent`) plus checked named refinements (`theory`). Clients depend on mathematical meaning, never on a concrete schedule.
Its [composition rules](docs/composition.md) connect physical decision
plans to consecutive evidence, deadlines and single-use effects.

### Proof-Carrying Evolution
Proposers submit bounded binary frames: `PGR1` DAG construction proofs with endpoint/pair-coverage certificates for weight graphs, and `NLG1` local rewrite proofs with reusable `CertifiedLemma`s for tagged flocks ([DESIGN.md](DESIGN.md#proof-carrying-upgrades)). Admission meters every byte and step before allocation, verifies exact output equivalence, and requires cost improvement. Under tagged selection, choosing among tied minima is a hyperproperty ([refinement paradox](https://cgi.cse.unsw.edu.au/~carrollm/probs/Papers/Morgan-06.pdf)): 16 binary inputs miss weight-dependent tie leaks, so small selectors are checked across all 75 rank orderings while large flocks replay tie-preserving rewrites. Only an explicit owner migration permit can change tie policy.

### Authority & Information-Flow Boundaries
Grants separate four independent controls ([DESIGN.md](DESIGN.md#compositional-contract-graphs)): linear `Fuel` reserved up front (refusal leaves the balance untouched), `oblivious` vs. `adaptive` cost modes (early exits are rejected on private batches because variable fuel leaks data), a per-domain disclosure semilattice (`InfoClass`, joining distinct flags or aggregates upward so colluding outputs fail statically), and host-only effects (guests have no I/O or board handles; the yard noticeboard accepts at most one post covering both `true` and `false`).

### Logbooks & Sandboxed Proposers
External proposers speak a length-prefixed binary pipe protocol (`PGQ1`/`PSQ1`) carrying only the public plan, cost, objective, and SHA-256 head digest—never readings, keys, or boards ([docs/proposer.md](docs/proposer.md)). Accepted proofs persist in source-bound `PLB1` Logbooks replayed from scratch on every load ([docs/logbook.md](docs/logbook.md)) and 134-byte hash-chained `NLR3` ledgers. Untrusted graph proposers run as zero-import Wasm guests under Wasmtime fuel and memory caps ([docs/sandbox.md](docs/sandbox.md)), and a menu-only Python adapter lets an LLM pick only among pre-verified candidate IDs ([docs/agents.md](docs/agents.md)).

### Zero-Dependency Native & Wasm Kernels
Both the native Rust runtime (precompiled execution plans, inline stack storage, 8-wide auto-vectorized sorting networks up to width 64, two-stage oblivious byte-split selection above 64, and a reusable `Arena` for zero-allocation runs) and the import-free Wasm emitter (fixed 64 KiB memory, fused single-pass SIMD reductions, in-register SIMD sorting networks up to width 64, byte-split rank selection above 64, and pure Wasm 1.0 SWAR `--scalar` fallback) specialize checked plans from public structure only ([docs/kernels.md](docs/kernels.md)). Logical fuel and circuit depth govern admission, not wall-clock latency: a backend can compile anchor and evolved graphs to similar native speed.

## Performance

**Prepared latency decisions** on 100 borrowed `u32` readings took
**564.3 ns per window for rank selection and 18.1 ns for counting**
(31.2×) on an Apple M1 Max with Rust 1.98.0. Each call includes a new
permit, fuel reservation, execution and an in-memory ledger claim.
Preparation, disk sync and delivery are outside the measurement.
Reproduce with `cargo run --locked --release --example windows -- --bench`.
These numbers are the medians of three runs, each reporting the median of
seven samples of 100,000 windows. See [measurement details](docs/windows.md#shadowing-and-timing).

Paired timings on Apple M1 Max (Rust 1.98.0, Node.js 26.13.0), comparing the [initial release (`6d41d82`)](https://github.com/postrv/pasco/tree/6d41d82) and previous release (`34826a5`) against the current build on the **same saved revisions** (median of 3 alternating runs × 7 samples × 500,000 batches; `--iterations 500000`, with identical byte-for-byte Logbooks):

| Workload | Backend | `6d41d82` (ns) | `34826a5` (ns) | Current (ns) | Speedup vs. `34826a5` | Speedup vs. `6d41d82` |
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

On the evolved farm kernel, native Rust reaches ~73 million batches/s (13.6 ns/batch) and Wasm SIMD reaches ~79 million batches/s (12.6 ns/batch); tagged flock selection reaches ~382 million batches/s (2.6 ns/batch). Timing samples never alter admission or grants; see [docs/kernels.md](docs/kernels.md#release-comparison) for methodology, scalar Wasm timings, and width-64 / width-4096 benchmarks.

## Explore the Repo

### `.pasco` Language Examples

| File | Demonstrates | Try it |
| --- | --- | --- |
| [Latency](examples/latency.law.pasco) | 100 whole-millisecond readings, one p95 breach bit | `cargo run -- evolve examples/latency.law.pasco` |
| [Evaluation](examples/evaluation.law.pasco) | 95 passing scores and a floor on every score | `cargo run -- diff --law examples/evaluation.law.pasco --impl examples/evaluation.impl.pasco` |
| [Quality](examples/quality.law.pasco) | Two independently checked manufacturing tolerance rules | `cargo run -- theories examples/quality.law.pasco` |
| [`examples/farm.pasco`](examples/farm.pasco) | 16-sheep shared `Extrema`, 4 owner views, 1 yard bit; evolves 46→38 fuel, depth 17→5 | `cargo run -- evolve examples/farm.pasco` |
| [`examples/harvest.pasco`](examples/harvest.pasco) | Named `theory` refinements, `Sorted`, `TopK`, `CountAtLeast`, `SumClamped`; evolves 498→336 fuel | `cargo run -- run examples/harvest.pasco --batch 1 50 65535 42` |
| [`examples/flock.pasco`](examples/flock.pasco) | Tagged `Flock<16>` selection (`MinSheepCanonical`); reusable lemma cuts depth 15→4 | `cargo run -- evolve examples/flock.pasco` |

### Focused Rust Experiments

| Experiment | What it tests | Command |
| --- | --- | --- |
| [`windows`](examples/windows.rs) | Shadow a legacy predicate, enforce a one-use permit and refuse a duplicate | `cargo run --release --example windows` |
| [`windows --bench`](examples/windows.rs) | Compare prepared rank and count plans on fresh borrowed u32 windows with in-memory claims | `cargo run --release --example windows -- --bench` |
| [`session_cost`](examples/session_cost.rs) | Measure opening and replay separately from executing an already bound graph | `cargo run --release --example session_cost` |
| 4-sheep CLI | Zero-one principle comparator search (`449` checks keeps 6-step fallback; `450` finds 4-step `Extrema4`) | `cargo run -- search 450` |
| [`tags`](examples/tags.rs) | Refinement paradox & 75-ordering tie verifier for tagged ear-tag selectors | `cargo run --example tags` |
| [`evolution`](examples/evolution.rs) | Live `Service` tie-preservation rules vs. owner-authorized epoch migration | `cargo run --example evolution` |
| [`census`](examples/census.rs) | Exhaustive census of all 216 3-gate selectors (18 valid, 6 tie policies, 3 fit depth 2) | `cargo run --example census` |
| [`fuel`](examples/fuel.rs) | Why adaptive early exits leak data through fuel and are rejected on private batches | `cargo run --example fuel` |
| [`proofs`](examples/proofs.rs) | 16-sheep proof-carrying rotation replay (depth 15→4) and symbolic spread certificates | `cargo run --example proofs` |
| [`lemmas`](examples/lemmas.rs) | Certifying an 8-wire rewrite once and applying it 4× on 32 sheep (496 → 300 verify units) | `cargo run --example lemmas` |
| [`contracts`](examples/contracts.rs) | Deriving owner/yard child contracts from one grant and rejecting escalations | `cargo run --example contracts` |
| [`graph`](examples/graph.rs) | 10 derived nodes sharing one 46-fuel root (vs. 460 unshared) + collusion rejection | `cargo run --example graph` |
| [`live_graph`](examples/live_graph.rs) | Full private batch lifecycle: deploy, 2 upgrades, rollback, and epoch migration | `cargo run --example live_graph` |

### Documentation & Verification

| Document | Topic |
| --- | --- |
| [`DESIGN.md`](DESIGN.md) | Mathematical foundations: 75-ordering & zero-one proofs, refinement paradox, symbolic spread, compositional graphs |
| [`docs/signalbook.md`](docs/signalbook.md) | Surface language grammar, observation catalog, disclosure lattice, named theories, and tagged flocks |
| [`docs/proposer.md`](docs/proposer.md) | Binary `PGQ1`/`PGR1` and `PSQ1`/`PSR1` external proposer protocol, limits, and `NLR3` ledgers |
| [`docs/logbook.md`](docs/logbook.md) | `PLB1` archive format, deterministic replay from source, atomic saves, and rollback semantics |
| [`docs/kernels.md`](docs/kernels.md) | Native Rust & Wasm SIMD/scalar execution kernels, ABI exports, and paired release benchmarks |
| [`docs/sandbox.md`](docs/sandbox.md) | Zero-import WebAssembly proposer guest interface and Wasmtime fuel/memory limits |
| [`docs/agents.md`](docs/agents.md) | Bounded search proposer (`examples/search_proposer.rs`) and menu-only LLM adapter (`tools/llm_proposer.py`) |
| [`docs/verification.md`](docs/verification.md) | Test suites (`cargo test --all-targets`, `--doc`), 8 structured fuzz suites, and 14 bounded Kani harnesses |

## Trust Boundary & Limitations

- **Evidence.** Lean checks normalized PDC1, PDC2 and PDC3 statements. For
  [PDP1 plans](docs/plans.md), it also proves agreement, disclosure and
  logical costs for the modeled instructions under a separate typed law.
  Rust translates source, runs the native evaluator, binds physical sinks
  and replays history. The graph and tagged-selection checkers run in Rust. See the [verification
  guide](docs/verification.md) for the exact checks and their bounds.
- **Resource limits.** Proof search is bounded. A review can return
  `unknown` and block admission. Oblivious work means input-independent
  logical charges. Processor timing, caches and physical erasure remain
  outside the model.
- **Releases.** The trusted host controls input selection, clocks, sink
  identities, epochs and actual delivery. The file ledger supports at-most-once
  claims on a trusted local filesystem. The [local rollout register](docs/delivery.md)
  commits an effect and its receipt together. External receivers still
  need their own deduplication or reconciliation protocol.
- **History.** PLB1 and PLB2 detect inconsistent records. A valid old
  archive can still replay. Preserve an independent trusted head and
  protect the release ledger against rollback.
- **Processes.** Native proposers run with the local account's OS privileges.
  Use implementation files for untrusted decision proposals. The existing
  Wasmtime sandbox accepts graph proposers only.

## License

Pasco is source-available under the [MIT + NO CLAUDE License (MITNC-1.0)](LICENSE). Section 2 excludes Anthropic, PBC, its affiliates, and parties acting on their behalf. Independent third-party licensees may use the work with their own chosen tools for their own non-Anthropic purposes (Section 2(c)); any redistribution or derivative work must preserve Section 2.
