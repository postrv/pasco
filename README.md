# Pasco

[![CI](https://github.com/postrv/pasco/actions/workflows/ci.yml/badge.svg)](https://github.com/postrv/pasco/actions/workflows/ci.yml) · [MITNC-1.0](LICENSE)

**Fixed intent. Freedom of execution.**

Pasco is a Rust experiment in letting an agent replace an algorithm while the
host enforces the contract, the execution budget and the rules for sharing
the result.

## Why Pasco?

At Trafalgar in 1805, Nelson wanted to signal “England confides that every
man will do his duty.” He was in a hurry. As [Lieutenant John Pasco
recalled](https://www.rnars.org.uk/documents/Communicator/The%20Communicator%20Summer%201953.pdf#page=23),
*confides* would have to be spelt out letter by letter. *Expects* already
had a code in the fleet’s signal book. Pasco suggested the change. Nelson
approved it.

That last step matters. The two words carry different shades of meaning.
Pasco knew how to send the signal faster. Nelson had to decide whether it
still said what he meant.

In this experiment an agent can propose a faster program. If the checker
can prove it meets the same contract, the host can adopt it automatically.
Changing what the contract promises remains the owner’s decision.

| Try it | What happens |
| --- | --- |
| [Farm](examples/farm.pasco) | One [sandboxed proposal](docs/sandbox.md) cuts fuel from 46 to 38 and depth from 17 to 5. The yard still learns just one bit. |
| [Harvest](examples/harvest.pasco) | The owner sees sorted weights, a count and a bounded sum. Two named theories define the yard’s review flag. |
| [Lightest](examples/flock.pasco) | A reusable proof cuts depth from 15 to 4 while keeping the same winning ear tag, even in a tie. |
| [Benchmark](docs/kernels.md) | On an M1 Max the evolved farm processed 53 million batches per second in Wasm. The same graph ran 5.9× faster in Rust than on the first release. |
| [Check the verifier](docs/verification.md) | Four generated test suites and five bounded Kani proofs exercise the checker. The Rust host and Wasm emitter use no third-party crates. |

## Signalbook, a standard theory for a flock of sheep

The experiment began with a question from Australian sheep farmer and
programmer Geoff Huntley (@GeoffreyHuntley).

> What if a programming language shipped a standard theory instead of a
> standard library?

Huntley’s second idea was that an agent could keep getting smarter and more
efficient without gaining permission to spend more, reveal more or take new
actions in the world.

Suppose a farm weighs four sheep. A private application needs the lightest and
heaviest weights. The yard may learn just one fact about an approved batch.
Is the difference at least 10 kg?

**What could we let an optimizer replace overnight?** In this experiment it
can replace the entire algorithm for finding the endpoints. It cannot change
the meaning of an endpoint, the threshold, the recipient, the fuel allowance or
the number of posts. Those decisions belong to different parts of the system.

[Signalbook](docs/signalbook.md) names the mathematical contracts a client
can depend on. For example, `Band(gap, 10..20)` includes 10 kg and excludes
20 kg regardless of how an optimizer computes the gap.

## Try it

Check [farm.pasco](examples/farm.pasco) without a batch, then run it as the
owner with 16 sample readings.

```sh
cargo run -- check examples/farm.pasco
cargo run -- run examples/farm.pasco --batch 52 61 48 55 63 50 57 60 49 54 58 51 56 62 53 59
```

The owner reads 48 kg, 63 kg, a 15 kg gap and a true band test. The
in-memory yard receives only the 10 kg flag. Use `--batch -` for standard
input. Each invocation starts a new batch and board.

Let a separate process propose improvements to the checked service.

```sh
cargo run -- evolve examples/farm.pasco --proposer builtin
```

The host accepts two upgrades, taking the graph from **46 fuel and depth
17** to **38 fuel and depth 5**. Checking both proposals costs 398 verifier
units. Put `--batch -` before `--proposer` to run the final graph on
standard input, or `--ledger FILE` to save the three linked revision records.
The [proposer protocol](docs/proposer.md) also works with an external
executable. Native programs run with your account’s privileges.
Use the [Wasmtime sandbox](docs/sandbox.md) for untrusted graph proposers.

To keep an implementation across invocations, use a [Logbook](docs/logbook.md).
Each command rechecks the accepted proofs from the source contract.

```sh
cargo run -- evolve examples/farm.pasco --logbook farm.logbook --attempts 1
cargo run -- evolve examples/farm.pasco --logbook farm.logbook
cargo run -- verify examples/farm.pasco --logbook farm.logbook
cargo run -- run examples/farm.pasco --logbook farm.logbook --batch 52 61 48 55 63 50 57 60 49 54 58 51 56 62 53 59
cargo run -- rollback examples/farm.pasco --logbook farm.logbook
```

The crate uses Rust 2024 and has no third-party dependencies. Run these from
the project directory.

```sh
cargo run
cargo run -- check 01 23 02 13
cargo run -- search 449
cargo run -- search 450
cargo run -- propose 01 23 02 13
cargo run --example tags
cargo run --example proofs
cargo run --example lemmas
cargo run --example contracts
cargo run --example graph
cargo run --example live_graph
cargo test --all-targets
cargo test --doc
```

The most revealing comparison is the last two searches. With 449 candidate
checks per contract the system keeps a correct six-step fallback. That costs
too much to run. At 450 it discovers a four-step implementation of
`Extrema4` and the weigh-in can go ahead. A person or agent who knows the
trick can submit the same solution in **one** proposal. All three runs have
the same authority and the same four-step execution budget.

Try adding `12` to the proposal. The resulting five-step program is correct,
improves the fallback and still costs too much. Try removing `13` from the
four-step proposal to get a counterexample. Each CLI invocation starts fresh.

## What changes when the result identifies a sheep?

The [ear-tag experiment](examples/tags.rs) runs three selectors on two
batches. Tags 20 and 30 both weigh 41 kg. Only the heavier sheep trade
weights. All three selectors always find a minimum, yet the third changes
which tag it returns. The first two stick to their choices and disagree with
each other.

```sh
cargo run --example tags
cargo run --example tags -- '03 ? 01 02 03 : 02 13 01'
cargo run --example tags -- '03 ? 01 : 01 02 03'
```

The last proposal passes all 16 binary inputs and fails on three distinct
weight levels. The [tagged checker](src/tags.rs) covers all 75 orderings
including ties. [DESIGN.md](DESIGN.md) explains the two-run law, the
separate replacement check, and why the proof differs from the original
sorting experiment below.

## Can an optimizer replace the live selector?

```sh
cargo run --example evolution
cargo run --example census
```

The [service](src/evolution.rs) checks an implementation against its
contract and checks a change against the owner's evolution rules. The
first example compares two ways to reduce parallel depth. Only one keeps
the winning tag. A separate owner permit can start a new epoch with a
different tie policy. The census measures which initial policies leave
room for a shallower implementation at the same work budget.

## Can we stop as soon as the answer is known?

```sh
cargo run --example fuel
```

The [fuel experiment](examples/fuel.rs) searches six possible early exits
plus a fixed four-step baseline. On its eight synthetic public batches the
winner averages 1.5 steps, but its worst case rises from four to five. Two
batches produce the same review flag and spend different amounts of fuel.
With a single unit, only one finishes.

The [spread checker](src/spread.rs) proves the flag and measures the
shortest and longest paths over 27,741 representative inputs. The farm
accepts only a program whose cost is independent of the readings. The
[design notes](DESIGN.md#when-is-an-early-exit-allowed) explain why this
reduction covers all four-weight inputs.

```rust
use pasco::{Fuel, farm::{Disclosure, WeighIn}, spread::{Oblivious, verify}};

let fixed = verify::<Oblivious>(&"01 23 02 13".parse().unwrap()).unwrap();
let (batch, owner) = WeighIn::owned([50, 60, 55, 55], Disclosure::Private);
let review = batch.review(&fixed, &mut Fuel::new(4)).unwrap();
assert_eq!(owner.read_review(&review), Some(true));
```

## What happens at 16 sheep?

```sh
cargo run --example proofs
```

The [proposer](examples/proofs.rs) sends the host a balanced tree and 17
local rewrites of the live scan. The [checker](src/proof.rs) accepts the
upgrade with 133 units for admission and decoding plus 63 for proof
replay. It preserves which sheep wins every tie. Both programs spend
15 comparisons, while the longest chain of
dependent comparisons falls from 15 to 4.

Now cross two wires. The very same proof of that change succeeds for a
weight client and fails for a tag client. When tags 1 and 2 tie for the
minimum, the crossed tree chooses tag 2. Only an owner migration can make
that change on the running tagged service.

The example also checks two ways to decide whether 16 readings span at
least 100 kg. A fixed program always spends 22 steps. A public early exit
takes 1 to 23. Execution also pays one unit per input wire,
so the two fuel budgets are 38 and 17 to 39. The [symbolic checker](src/proof/spread.rs) verifies them in
38 and 39 units, respectively. The farm still discloses only its original
10 kg flag and requires fixed work.

The [proof rules](DESIGN.md#proof-carrying-upgrades) explain what each unit
pays for, why the rewrites preserve ties and which correct programs the
checker can miss.

## Where does an agent submit a proposal?

The owner lends a `ProofAutoUpgrade` handle. Its only operation takes
bounded [proposal bytes](src/proof/wire.rs). Every funded attempt pays
one unit and every decoded byte costs one more. The host screens the
header before allocating a body. The owner can inspect refusals and
commit migrations, or separately delegate a single rollback.

```rust
use pasco::evolution::{CostImprovement, Declined, ProofService};
use pasco::proof::{Merge, Rewrite, VerifyFuel, wire::encode_upgrade};
use pasco::tags::MinSheepIndependent;

let mut fuel = VerifyFuel::new(200);
let scan = [Merge(0, 1), Merge(0, 2), Merge(0, 3)];
let mut service = ProofService::<MinSheepIndependent, 4>::deploy(
    &scan, 3, CostImprovement::Depth, &mut fuel,
).unwrap();
let tree = [Merge(0, 1), Merge(2, 3), Merge(0, 2)];
let frame = encode_upgrade::<MinSheepIndependent, 4>(
    service.revision(), &tree, &[Rewrite::AssocRight(1)],
).unwrap();

service.auto_upgrade(&mut fuel).try_upgrade(&frame).unwrap();
assert_eq!(service.cost().depth, 2);
service.rollback_handle().rollback().unwrap();
assert_eq!(service.cost().depth, 3);
assert_eq!(service.auto_upgrade(&mut fuel).try_upgrade(&frame), Err(Declined));
assert_eq!(service.history().len(), 3);
```

[The ledger](src/evolution/certified.rs) stores exact canonical record
bytes in memory, capped at 1 MiB per service and 8 KiB per proof.
Rollback appends a revision. The [policy tests](tests/security.rs)
cover admission, frame validation, ownership of history and stale revisions.

## Can the optimizer teach the checker a new rule?

```sh
cargo run --example lemmas
```

The [32-sheep example](examples/lemmas.rs) submits an eight-wire
transformation as a sequence of primitive edits. The checker proves it
once and returns a `CertifiedLemma<MinSheepIndependent>`. The owner
registers it and the next proposal applies it to four groups. A lemma
that relies on exchanging tied sheep under `MinWeight` cannot enter
this library.

| Route to the same tree | Verification fuel including ingress |
| --- | ---: |
| Inline all 64 edits | 496 |
| Certify the eight-wire lemma once | 181 |
| Upgrade with four uses of the lemma | 300 |

Both routes keep tag 5 as the winner, reduce dependency depth from 9
to 5 and execute 31 merges. These figures measure the project's fuel
model. The [design notes](DESIGN.md#reusable-rewrite-proofs) explain
the cost of matching a pattern and what the host still pays separately.

The example also verifies `01 23 ?01 ?23 ?12`. On `[10, 5, 5, 0]` the
outer wires finish at 5 and 5. The last probe sees 10 and 0. Tracking
[which pairs could hold the two extremes](DESIGN.md#covering-extreme-pairs)
proves this program correct even when the final comparison misses the gap.

## Can an agent derive a new client contract?

```sh
cargo run --example contracts
```

The [16-sheep demonstration](examples/contracts.rs) starts with an owner
who can see both endpoints. The farm allows one 10 kg review flag on
the yard's board. From the endpoints an agent derives two clients. One
returns the minimum to the owner. The other answers the yard's question.

The [derivation checker](src/contract.rs) follows the meaning of each
result. A 10 kg flag can be inverted to answer “within 10 kg?” It cannot
tell whether a gap reaches 100 kg. The checker also rejects a switch
to variable work, a different board or a true-only posting rule.

The first flag implementation computes both endpoints and applies the
threshold. A direct verified network then reduces worst-case execution
fuel from **46 to 38**. The same batch, destination and single release
allowance apply before and after replacement.

```rust
use pasco::contract::{ContractSpec, Effects, Observation, Projection, Value};
use pasco::farm::{Noticeboard, WeighIn};
use pasco::Fuel;

let mut yard = Noticeboard::default();
let (batch, owner) = WeighIn::owned([48, 51, 56, 58], yard.disclosure());
let endpoints = batch.extrema_contract(&owner, 10).unwrap();
let minimum = endpoints.derive(Projection::Min, ContractSpec {
    obs: Observation::MinWeight,
    effects: Effects::NoEffect,
    ..endpoints.spec().clone()
}).unwrap();
let result = minimum.run(&mut Fuel::new(10)).unwrap();
assert_eq!(owner.read_selection(&result), Some(Value::Weight(48)));

let flag = endpoints.derive(Projection::Threshold(10), ContractSpec {
    obs: Observation::SpreadFlag(10),
    ..endpoints.spec().clone()
}).unwrap();
let review = flag.review(&mut Fuel::new(10)).unwrap();
yard.permit().post_review(&review).unwrap();
assert_eq!(yard.posted(), Some(true));
```

The [design notes](DESIGN.md#deriving-a-client-contract) explain why the
checker requires a single authorized parent for joint observations.

## Can ten derived contracts share one grant safely?

```sh
cargo run --example graph
```

The [graph experiment](examples/graph.rs) builds ten derived contracts from
one 16-sheep root grant (nine owner views plus one yard review flag) inside
a single 46-fuel oblivious budget. Because the derived nodes share one
`Extrema(16)` compute root, all ten execute in **46 fuel** (versus 460
unshared) in a single zero-allocation [Arena](src/memory.rs) pass.

[ContractGraph](src/graph.rs) mechanically enforces linear fuel and quota
conservation, graph-wide cost-mode limits, and per-trust-domain disclosure
joins (`InfoClass`) so colluding outputs such as `SpreadFlag(10)` and
`SpreadFlag(20)` — or `MinWeight` and `Difference` — are rejected before a
single sheep is weighed. Meanwhile [ProofService::deploy_compact](src/evolution/certified.rs)
commits every revision into a fixed 134-byte SHA-256 hash chain, lifting
the 8 KiB proof ceiling without bloating hot ledger memory.

## Can a live graph change without changing its clients?

Run `cargo run --example live_graph` to watch a [Rust proposer](src/graph/proposer.rs)
optimize four private results and one yard flag. It gets the public plan and
revision. The host keeps the weights, bindings and release authority.

| Live graph | Fuel | Dependency depth | Verification units |
| --- | ---: | ---: | ---: |
| Start with the endpoint scan | 46 | 17 | — |
| Read both predicates directly from the endpoints | 46 | 16 | 91 |
| Replace the scan with a certified 22-comparison network | 38 | 5 | 307 |
| Roll back to the original graph | 46 | 17 | — |

The yard receives exactly one post across all four revisions and a later
owner migration. Depth counts dependencies. Timing the interpreter is a
separate experiment.

The key to [Milestone 7](docs/milestone-7.md) is what the proof promises.
Computing just the yard flag for 38 fuel would leave the owner without
endpoints. Adding it to the owner's scan would cost 84. The new certificate
proves the network puts the minimum and maximum on its outer wires, so
**all five results fit in 38 fuel**.

Deploy a checked graph with [GraphService::deploy](src/evolution/graph.rs)
or use [PrivateGraph::deploy](src/farm/service.rs) for a sealed batch.
The [live example](examples/live_graph.rs) builds [farm.pasco](examples/farm.pasco)
in Rust. The [frontend](src/frontend.rs) compiles the source to the same
graph and checks its policy before opening a batch.

## What a client depends on

The [theory](src/theory.rs) defines the values a client may observe, the laws
they obey, and an implication between two contracts. Both operations are
total on four unsigned 16-bit inputs given sufficient execution fuel.

| Contract | Observable output | Laws |
| --- | --- | --- |
| `Sort4` | Four values | Nondecreasing, with every input value occurring exactly as many times as before |
| `Extrema4` | A pair `(lo, hi)` | Both occur in the input and every input lies between them, inclusive |

Every sorted permutation has the right endpoints. That implication is a
trusted Rust conversion from `Verified<Sort4>` to `Verified<Extrema4>`.
Going the other way requires checking the stronger claim.

```rust
use pasco::{Extrema4, Fuel, Sort4, Verified, verify};

let plan = "01 12 23 01 12 01".parse().unwrap();
let sorted = verify::<Sort4>(&plan).unwrap();
let mut service: Verified<Extrema4> = sorted.into();

// The client contract stays Extrema4 through both replacements.
assert_eq!(service.try_improve(&"01 23 02 13 12".parse().unwrap()), Ok(true));
assert_eq!(service.try_improve(&"01 23 02 13".parse().unwrap()), Ok(true));
let result = service.run([42, 65, 48, 57], &mut Fuel::new(4));
assert_eq!(result, Ok((42, 65)));
```

The last program leaves the four wires at `[42, 57, 48, 65]`. If the interface
returned all four, clients might depend on the incidental order of 57 and 48.
Returning a pair makes that dependency impossible through the result type.
Meanwhile, a client that asked for `Sort4` keeps its full guarantee.

## Why 16 inputs are enough

An [untrusted program](src/plan.rs) is data. Its only instruction `ij` places
the smaller of wires `i` and `j` on `i` and the larger on `j`. There are six
possible pairs, up to six instructions and a 64-byte limit on the source.
Every instruction preserves all input values, including duplicates.

Imagine the output contains a pair in the wrong order, with `a > b`.
Replace every input greater than `b` by 1 and everything else by 0. Taking
the minimum or maximum commutes with this transformation. The same program
on those binary inputs must therefore put a 1 where `a` was and a 0 where
`b` was. The error survives. A wrong first or last value also creates just
such an inversion with another wire.

That is the [zero-one principle](https://www.cst.cam.ac.uk/teaching/1920/AdvAlgo/sorting.pdf).
Checking all 16 binary inputs suffices for **these** contracts and instructions.
Adding an operation such as addition would require a new argument. This is
why the `Theory` trait is sealed. The checker and runtime use the same
interpreter, and `Verified<T>` owns the exact plan it checked.

The [search](src/search.rs) enumerates every cheaper program shortest first.
It finds a five-step sorter after 2,699 checks and the four-step endpoint
program after 450. Minimality follows from the enumeration order. A good
direct suggestion passes the same correctness check without establishing
minimality. Cost here means comparator count. Wall-clock performance is a
separate experiment.

## Who can do what

The [farm host](src/farm.rs) owns the readings, policy and noticeboard. The
guest language has no I/O, callbacks, clock or way to name a board.

| Decision | Enforcement |
| --- | --- |
| May the proposal replace the incumbent? | `try_improve` checks the same contract and requires strictly lower cost. A failed proposal leaves the incumbent intact. |
| Can this private batch run? | `Fuel` reserves the entire known cost up front. A refusal leaves the balance untouched. Search has its own check limit. |
| Where can a result go? | `board.disclosure()` names the only destination. A post also consumes a permit for that board. |
| Who can inspect a result? | `WeighIn::owned` issues a batch-specific `OwnerKey`. It reads the range from a `Finding` or the flag from a `Review`. The key cannot authorize a post. |
| How much can happen? | Each approved batch can release one flag across all its evaluations. Both true and false fill the board's single slot. |

Allowing the optimizer to choose *any* Boolean would let it reveal an
arbitrary bit of a reading. Even the choice to post only sometimes can convey
information. Fixing the predicate and posting both outcomes closes those
choices in this model. [Jif's treatment of implicit flows](https://research.cs.cornell.edu/jif/doc/jif-3.3.0/language.html)
shows how the issue extends to general control flow.

The trust boundary is the submitted plan and any accompanying proof data.
Native Rust, the checker, the implication above and the host remain
trusted. The batch quota and board slot are both in memory. The example does not isolate arbitrary Rust,
model timing channels, restrict the host from creating more boards, or
guarantee delivery across a crash. Rust ownership helps implement the policy.
The restricted instruction set is what confines proposals.

## From this experiment to a language

1. **Ship a versioned theory.** Give each operation a domain, observable
   results, laws, failure and termination rules, and relationships to other
   operations. Keep a checked fallback. [Specware](https://www.kestrel.edu/research/specware/)
   is a precedent for refining abstract specifications into implementations.
2. **Let agents propose.** Supply the contract, allowed instructions, cost
   model and public counterexamples. A model, enumerator or solver can all
   suggest candidates. [SyGuS](https://sygus-org.github.io/language/) makes
   this separation of grammar and semantic constraints explicit.
3. **Check and install independently.** For richer code, use a small proof
   checker or verify selected Rust with [Verus](https://verus-lang.github.io/verus/guide/verus-guarantees.html).
   Record assumptions and distinguish proofs from sampled tests. Pin the
   theory version, program, checker and cost model for replay. Benchmark
   eligible replacements on the target and retain a rollback path.
4. **Enforce effects at the boundary.** The [Wasmtime guest](docs/sandbox.md)
   receives a public graph and has separate fuel and memory limits.
   Real external writes would also need a durable operation identity,
   a quota and a retry policy.

The [design notes](DESIGN.md) record what the current experiments establish
and which assumptions a future optimizer must preserve.

## More Signalbook examples

- [Harvest](examples/harvest.pasco) combines named theories, sorted and
  top-k outputs, threshold counts and saturating sums. Try
  `cargo run -- run examples/harvest.pasco --batch 1 50 65535 42`.
- [Lightest](examples/flock.pasco) optimizes tagged selection using a
  reusable certified lemma. Try `cargo run -- evolve examples/flock.pasco`.
  The [Signalbook guide](docs/signalbook.md) explains ties, fuel and the
  precise disclosure limits for each query.

## Measure the implementation

Compare the anchor and active graph on the same synthetic input. The first
command creates a Logbook or upgrades the graph again after the rollback
above. Use a fresh output path for the Wasm file.
The [kernel guide](docs/kernels.md) explains the
timed operations, the owner-only Wasm interface and the optional Node.js
measurement. Fuel and depth predict different things from elapsed time.

```sh
cargo run --release -- evolve examples/farm.pasco --logbook farm.logbook
cargo run --release -- bench examples/farm.pasco --logbook farm.logbook
cargo run --release -- emit examples/farm.pasco --logbook farm.logbook --wasm farm.wasm
cargo run --release -- bench examples/farm.pasco --logbook farm.logbook --wasm
cargo run --release -- evolve examples/flock.pasco --logbook flock.logbook
cargo run --release -- bench examples/flock.pasco --logbook flock.logbook
```

The default Wasm backend uses SIMD for widths of eight or more.
Add `--scalar` to either Wasm command to target an older engine.
Tagged flocks run in Rust. See [before and after timings](docs/kernels.md#release-comparison)
for the farm, harvest and flock examples.

## Run a search from outside the host

The [search proposer](docs/agents.md) explores combinations of rewrites
before choosing a complete candidate. Starting at the farm anchor it can
reach 38 fuel and depth 5 in one submission for 307 verification units.
The built-in strategy takes two submissions costing 398 units in total.

```sh
cargo build --release --example search_proposer --bin pasco
target/release/pasco evolve examples/farm.pasco --proposer target/release/examples/search_proposer
```

The same search runs as an [import-free Wasm guest](docs/sandbox.md).
A separate [model adapter](docs/agents.md#let-a-model-choose-a-plan) lets a
configured model choose among proposed proofs. See [checking the verifier](docs/verification.md)
for reproducible generated tests, independent oracles and bounded Kani checks.

## License

Pasco is source-available under the [MIT + NO CLAUDE License (MITNC-1.0)](LICENSE).
Section 2 excludes Anthropic, its affiliates and parties acting on their
behalf. Independent users can choose their own tools for their own purposes
under section 2(c). Redistribution must preserve the exclusion.
