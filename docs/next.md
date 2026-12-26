# A direction for Pasco

**Design record based on `94fcdca`.** The original proposal and experiment
measurements below describe the starting point. The five phases now have
working implementations. Use the following guides for current syntax,
limits and guarantees.

| Phase | Implementation |
| --- | --- |
| 1 | [Semantic review and CI exit codes](diff.md) |
| 2 | [Typed decisions and disclosure](decisions.md) |
| 3 | [Prepared windows and durable claims](windows.md) |
| 4 | [Pinned history and proposer feedback](decision-history.md), [Lean replay](lean.md), [CI setup](ci.md) |
| 5 | [Derived theories](theories.md) |

The latency service now uses u32 whole milliseconds. Its reference costs
3,232 work units, double the original u16 experiment. Both counting
implementations cost 100. The independent checker consumes PDC1, the
normalized decision statement inside PLB2. The original PLB1 and PGR1
formats remain on the Rust path.

## What would make someone install Pasco?

An engineer lets an agent replace a decision in a service. The review question
is deceptively simple. **Could this change who learns what, for any input?**
Today a reviewer might read the implementation, inspect tests and hope they
remember all the boundaries. Pasco can give them a checked answer for a
deliberately small language and a concrete example when a decision changes.

Start with one decision inside an ordinary Rust application. The application
owns the input stream, credentials and effects. An owner specifies the result
each recipient may see. An agent supplies a plan. CI checks the proposed change
against the owner's version. The host checks it again before use.

This creates two useful ways into Pasco. A team can get value from a read-only
review on the first day. A team that also needs automated optimization can let
the existing evolution service choose among admitted plans. A correct change
can be useful to a reviewer even when it saves no fuel.

The smallest useful unit of adoption is a pair of Pasco descriptions inside
an existing repository. A team moving an existing decision from Rust must
review the initial specification and compare it with the old behavior in
parallel. The first comparison cannot prove arbitrary Rust code equivalent.

## What the project already tells us

| Evidence in the repository | Consequence for the next version |
| --- | --- |
| [Graph admission](../src/graph/admission.rs) rebuilds untrusted plans and compares **ordered, parameterized observations**. [Tagged selection](../src/proof/replay.rs) preserves identity through ties. | Keep both. A stable choice of *which* item matters even when its value is unchanged. Reuse this for deterministic routing and selection. |
| [Local theories](../src/frontend/parser/refinements.rs) expand a chain of projections on one argument. [Threshold](../src/contract/projection.rs) only applies to spread. A simple aggregate such as `CountAtLeast` appears in ten Rust source files. | Let authors build new decisions from a few typed operations. Requiring compiler work for each business concept makes a standard theory difficult to grow. |
| The graph layer already supports [multiple trust domains](../src/graph.rs). The [frontend](../src/frontend/check.rs) and [private host](../src/farm/input.rs) agree on just owner and yard, with exactly `SpreadFlag(10)` for the yard. The [CLI](../src/cli.rs) prints a rank in kg. | Keep farm as a compatibility adapter. Add a domain-neutral input type and an exact host-approved predicate. Renaming the yard alone would leave the wrong authority model. |
| The [model adapter](agents.md) chooses from a bounded menu. The [wire protocol](proposer.md) already keeps readings away from the proposer. | Let an agent author a candidate in a text file, get a diagnostic and try again without a live service. Keep untrusted plans as data. |
| [Logbook replay](logbook.md) binds the compiled deployment, including its anchor. A valid earlier history can replay. Release state remains in memory. | Separate the identity of the promise, the identity of an implementation and the currently trusted head. Keep durable effect accounting on the host. |
| [Benchmarks](kernels.md) show the optimized scan and tournament running at nearly the same speed despite different fuel. | Keep logical costs deterministic. Measure application throughput and actual latency independently before recommending a plan for speed. |

## A first application for private performance measurements

A platform team runs a candidate build on a private workload. A release bot
may see whether the build breached the latency target. The bot has no need
for individual timings, the measured percentile or even the count of slow
requests. The platform team wants to review the measurement rule once.

Fix a window of **100 successful requests** with exact unsigned integer
milliseconds. Define p95 as the 95th smallest reading with duplicates, and
breach as **strictly greater than 200 ms**. The collector owns sampling,
timeouts and window identity. It must refuse an incomplete or invalid window
as a separate host failure. Silently dropping errors or rounding measurements
would change the question.

The owner can reason in percentiles. The implementation can count. For
zero-based ascending rank `i < n` and a fixed threshold `t`,

```text
sorted(xs)[i] ≥ t   ⇔   count(x ≥ t, xs) ≥ n − i
```

If the 95th reading crosses the threshold, so do the last five. Conversely,
six slow readings leave at most 94 readings at or below 200 ms. The count
cutoff must be six. This rule covers *exact* ranks. Interpolated percentiles
from a monitoring system can disagree, as the
[Prometheus guide](https://prometheus.io/docs/practices/histograms/#errors-of-quantile-estimation)
illustrates.

### Try the review today

```sh
cargo run --locked --example latency -- 6
cargo run --locked --example latency -- 5
cargo run --locked --example latency -- 7
cargo test --locked --example latency
elan run leanprover/lean4:v4.10.0 lean -DwarningAsError=true proofs/RankThreshold.lean
```

The runs with cutoffs five and seven intentionally exit 1. Five gives a false alarm
on 95 readings of 200 ms and five of 201 ms. Seven misses a breach on 94
readings of 200 ms and six of 201 ms. These examples are generated without
accessing the workload. Both graphs run on each witness.

The [Lean model](../proofs/RankThreshold.lean) defines its own ascending sort
and counter on lists of natural numbers. `rank_iff_count` proves the rule
for all valid ranks and thresholds. `check_iff` also proves that, for a
**positive** threshold and fixed rank, no other count cutoff agrees on every
window. A witness needs exactly `min(proposed, n − i)` readings at the
threshold, with the rest one unit below. At zero every reading qualifies,
so several cutoffs can agree. Both theorems use only Lean's standard axioms.

The [Rust example](../examples/latency.rs) fixes the window, rank, threshold
and comparator. The only candidate parameter is the count cutoff. It executes
two existing Pasco graphs, each with its own owner-only scalar view. The Rust
host compares the results. **The one-bit release and automatic rewrite are
still future work.** The roots cost 1,616 and 100 logical fuel respectively.
The proof covers the mathematics. The Rust implementation, its mapping to
the model and the Wasm emitter remain separate verification obligations.

The optional [differential check](../proofs/check_rank.py) runs the Lean
model, the existing Rust CLI and both Wasm backends on the same 404 windows.
It compares the exact rank and count before the final Boolean test. All
agreed locally. The corpus covers every possible hit count in both input
orders, shuffled readings, ties and unsigned endpoints. This is finite test
evidence. Reproduce it with Python 3, Node.js and the Lean toolchain above.

```sh
cargo build --locked --release --bin pasco
python3 -I proofs/check_rank.py
```

## The language change

The owner should be able to specify a decision without supplying an initial
algorithm. For example, this proposed syntax uses integer milliseconds as
a unit attached to `u16`. The compiler can synthesize the obvious reference
plan directly from the law.

```pasco
service Latency {
    input batch: Batch<Milliseconds, 100>

    law breach = OrderStatistic(batch, 94) >= 201ms

    grant {
        fuel <= 1616
        cost oblivious
        domain release { observe breach; quota 1 }
    }

    emit release <- breach

    evolve {
        preserves exact_output
        improves pareto(work, depth)
        verify <= 2000
    }
}
```

A candidate file would contain just the implementation.

```pasco
implement breach = CountAtLeast(batch, 201ms) >= 6
```

For this first form, the law is the complete meaning of the result. A list
of examples or partial properties could leave many inequivalent answers
open. Keep stable tags, ties, arithmetic, units, output order, multiplicity
and polarity explicit. Retain the current `graph` form as an explicit anchor.

### Give reviewers a command they can use in CI

```sh
pasco diff --against approved/latency.pasco candidate.pasco --json
```

The CI owner supplies a protected baseline independently of the patch.
The baseline includes the meaning of imported definitions and the version
of the theory. Editing a helper on both sides must never silently move the
goalposts. Show the normalized statement to the reviewer.

| Question | What a report should say |
| --- | --- |
| Does every ordered result agree? | Equivalent with checked evidence, different with a replayable synthetic input, or unknown with the missing proof or exhausted limit. |
| What is released? | Exact predicate, recipient, quota and any change. For example, four and five slow readings both pass, but releasing the count distinguishes them. |
| Is the candidate within bounds? | Worst-case work, depth, mode, verification spent and applicable limits. Show cost improvement separately from semantic equality. |
| May this replace the live plan? | Compare against the live head and improvement policy again at admission. A review report grants no authority. |

Reject invalid input distinctly. Unsupported rules, timeouts and unmatched
syntax cannot establish a difference. Return a nonzero status for unresolved
or denied changes. Report a changed owner policy as requiring an explicit
migration. Produce a concise human diagnostic with the source span alongside
stable JSON for agents. Every failure leaves the active plan untouched.

The first pull request can ship before any syntax change. Compare two
existing graph services using their checked output slots and declared
grants. Use these three variations on [farm.pasco](../examples/farm.pasco)
as acceptance tests. All three run in the current CLI.

- Pass `root` directly to both `Band` and the yard's `SpreadFlag`. The
  ordered observations agree and depth falls from 17 to 16.
- Replace the owner's band with `SpreadFlag(gap, 10)` in one file and
  `WithinRange(gap, 10)` in the other. They share an information class.
  Sixteen readings of 54 give false and true respectively. The review
  should show that witness.
- Raise `verify` from 2,000 to 2,001. Results still agree. The review
  should flag a policy change.

Share the comparison rules with admission so CI and the runtime agree.

## How to build it

### Separate meaning, plan and permission

1. **Meaning.** Lower the owner's source to a small, total, typed expression
   language. Start with fixed-size batches, bounded integers with nominal
   units, counts, Boolean predicates and ordered output tuples. Check all
   bounds before evaluation. Record the exact predicate independently of the
   coarser information class. A predicate and its negation disclose the same
   information but give opposite decisions.
2. **Plan.** Keep the actual computation graph. Derive a meaning for each
   node from checked parent meanings. For the first rule check the same
   input, width, unit, rank bound, direction, threshold and cutoff. Normalize
   the **meaning** of both tests to one predicate. Retain the two different
   schedules so the host can compare costs. Meter the derivation before
   accepting it and record enough to replay it. A claimed theorem name has
   no authority.
3. **Permission.** The host resolves the symbolic recipient to a real sink
   and trust domain. Check the exact authorized predicate, then join all
   outputs to each real domain, including aliased names. Reserve fuel before
   the read. Consume a one-use permit on a sealed result bound to that
   window and destination. Both Boolean values spend one release. Keep the
   existing [farm permit](../src/farm.rs) intact.

The [current rebuild check](../src/graph/admission.rs) already compares
slots and reattaches host grants. Extend what counts as a checked meaning
there. Never accept a raw rank in place of a count or infer permission to
publish either operand of an authorized test. If another slot needs the
raw rank, retain that producer and price the **whole** graph again.

Give the approved law and grant a canonical, versioned identity independent
of the anchor. Retain a separate implementation identity and revision head.
Bind all three in new evidence. Preserve the old replay path for existing
PLB1 archives. Pin the expected head outside the archive when freshness is
required. Keep capability identities, private inputs and spent releases off
the proposal channel.

### Prepare once, authorize each window

The existing [benchmark](../src/cli/kernels.rs) measures a prebound graph.
[Session::open](../src/logbook.rs) takes a batch and reconstructs the
service and any saved history. Here is what a Rust client pays on this path.

```sh
cargo run --locked --release --example session_cost
```

| Farm graph | Repeat an already bound batch | Create batch, open, run and drop |
| --- | ---: | ---: |
| r1, no saved history | 45.1 ns | 3.51 µs |
| r3, saved history with two upgrades | 45.0 ns | 11.76 µs |

These are local measurements on an M1 Max with Rust 1.98.0, medians of
three runs of [this example](../examples/session_cost.rs). Each run takes
seven samples of 500,000 bound or 10,000 fresh calls after warmup. Both
reuse the compiled source, board, arena and synthetic values. The fresh
case allocates a new input and owner and includes any in-memory replay.
Neither case measures file I/O or posting. This comparison measures
different operations and sets a baseline for a new API. The external example
calls the public private-service API across a crate boundary, including
construction and drop of a result with a reference-counted batch handle.
The CLI's 13.6 ns figure uses its own optimized loop. These measurements
cannot isolate the cost of an atomic operation.

Split `Session` into an immutable `PreparedGraph` holding checked public
evidence and a short-lived binding for each new input. At preparation,
verify against the pinned contract, rule set, verification limits and head.
At binding, check the active epoch, grant, width, unit, owner, destination
and available budget. Cache no readings, permits, board identities or
release state. Reject stale handles after migration. Measure fresh binding
plus execution separately from replay at startup.

For a durable sink the host must define window identity and atomically
record the release with a pending delivery. Deduplicate retries at the
destination. Upgrades and rollbacks cannot reset this allowance. In-process
ownership alone cannot enforce it across restarts. Repeated, overlapping or
attacker-chosen windows can reveal more information than a single bit.
The pilot should use host-selected disjoint windows and fixed reporting
times. Keep failures and detailed diagnostics on the owner side.

### Make the proof boundary visible

| Inspiration | What to use in Pasco |
| --- | --- |
| [Rust ownership](https://doc.rust-lang.org/book/ch04-01-what-is-ownership.html) | Share immutable checked plans. Move opaque, non-cloneable authority into each release attempt. Back it with host state so minting another handle cannot spend the same allowance twice. |
| [Lean's kernel](https://lean-lang.org/doc/reference/latest/Elaboration-and-Compilation/) and [proof validation](https://lean-lang.org/doc/reference/latest/ValidatingProofs/) | Prove reusable rules once. Accept only small instances checked against fixed premises. Pin theorem statements and inspect their axioms in CI. Keep proof discovery out of the runtime. |
| [Bend 2 laws](https://github.com/bendlang/bend/blob/main/guide/GUIDE.md#laws-and-proofs) and [limitations](https://github.com/bendlang/bend#limitations) | Separate owner-authored laws from changeable implementations and proofs. Report open obligations. State which translation and backend are still trusted. Use the existing depth metric to explore balanced reductions. |
| [Cedar verification](https://aws.amazon.com/blogs/opensource/lean-into-verified-software-development/) and [policy comparison](https://aws.amazon.com/blogs/opensource/introducing-cedar-analysis-open-source-tools-for-verifying-authorization-policies/) | Pair an executable Lean specification with a Rust implementation, compare them continuously, and turn semantic differences into actionable examples for reviewers. |

Grow the assurance story in small independently useful steps.

- **Rule correctness.** Start with the two Lean theorems here. Add a
  model of the checked predicate language. For each accepted projection,
  prove its executable meaning matches the observation derived by the
  type checker. Prove by induction that a well-typed, accepted replacement
  preserves every ordered result on well-formed inputs with sufficient
  fuel, assuming correct primitive kernels.
- **Disclosure.** Prove separately that two valid inputs agreeing on the
  approved view induce identical recipient-visible traces under the same
  public conditions. Include whether a message appears, its destination,
  order, multiplicity and payload. Model public logical charges explicitly.
  This leaves CPU timing and microarchitectural channels outside the claim.
- **Implementation agreement.** Replay the actual normalized rules in a
  separate Lean checker in CI. Compare model, Rust and both Wasm paths on
  generated examples. Keep [Kani and fuzzing](verification.md) for bounded
  Rust properties, arithmetic, metering and malformed evidence. Pilot
  [Aeneas](https://github.com/AeneasVerif/aeneas) on the small safe Rust
  rule checker to test whether the implementation can be connected to the
  Lean proof. Report any translation assumptions separately.

A review should say which rules are proved, which certificates were replayed,
which paths were tested and what is trusted. Keep the default Rust build
dependency-free. The first application developer should need no Lean setup.

## Delivery order after design review

1. **Semantic review.** Ship read-only `pasco diff` on existing services.
   Give CI a versioned JSON report and distinct outcomes for acceptance,
   invalid input, a real counterexample, policy changes and unknowns.
2. **Decisions.** Separate protected laws from candidate implementations.
   Use bounded unsigned scalars and nominal units. Reduce rank, minimum,
   maximum and count comparisons to Boolean tests on counts above cutoffs.
   Feasible assignments respect the nesting of those counts. Check each
   domain's combined outputs against the partition induced by its allowed
   views, with paired windows as evidence of extra disclosure. Keep the
   original information lattice for existing graph services.
3. **Embedding.** Prepare once, borrow each input, consume an affine permit
   and enforce window identity, disjointness, cadence and epoch budgets
   in the host ledger. Shadow the old decision with owner-only counters.
4. **Replay and evolution.** Bind contract, implementation and revision
   separately. Recheck bounded evidence in Rust and independently in Lean.
   Only then integrate proposal, diagnostics, retry and rollback.
5. **Theories.** Bundle derived predicates with reference meanings, checked
   rewrites and derived costs. Prove each specialization with the same core.

The second pilot is a hidden evaluation gate. At least 95 of 100 held-out
scores must reach a cutoff **and** all scores must reach a lower floor.
Publish only the conjunction. Neither the failed clause nor an individual
score is authorized. Bound resubmissions against the same suite.

Equivalence of arbitrary Boolean formulas can require exponential work.
Meter the search explicitly. Do not promise a universal linear-size proof,
a particular wall-clock speedup, or end-to-end compiler verification.
Prefer an independent Lean evidence checker in CI before exploring Aeneas.

The adoption test is a maintainer using Pasco on a second change without
our help. Track time to first useful diff, the fraction of real changes
that return unknown, how often witnesses resolve a review and fresh-window
cost. If every new decision needs a Rust patch, fix composition before
expanding the catalog.
