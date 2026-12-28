# Signalbook

Signalbook is Pasco’s standard theory. Each entry specifies what a client
can observe. An implementation can change while that entry stays fixed.
The first entries describe a batch of 1 to 4,096 unsigned 16-bit weights.
The [Rust definitions](../src/contract/projection.rs) are shared by the
source checker, interpreter and graph admission rules.

## Decisions over typed batches

A [decision service](decisions.md) uses a fixed batch of unsigned
16-, 32- or 64-bit readings with an optional nominal unit. Comparisons
on ranks, extrema and counts compose into Boolean laws. The checker
proves ordered output agreement and bounds what each recipient can
distinguish. [Derived theories](theories.md) pair an executable law with
a checked alternative. Both costs follow from the operations used.

## From an observation to an effect

A [composition](composition.md) connects one emitted bit to a streak
rule, a deadline and an effect ceiling for the same recipient. The
host carries the history through controller and sensor replacements.
The separate [effect grant](delivery.md) can narrow that ceiling.
Use `pasco compose` to check the entire combination before provisioning.

## Farm observations

Let `root = Extrema(batch)`, `lo = Min(root)`, `hi = Max(root)` and
`d = hi − lo`. An input named `x` in the table can be either the endpoints
or their difference. Parameters are unsigned 16-bit integers.

| Expression | Promise |
| --- | --- |
| `Extrema(batch)` | Return the least and greatest weights in the batch. A singleton supplies both. |
| `Min(root)`, `Max(root)` | Return the indicated weight. Equal values reveal no tag. |
| `Diff(root)` | Return `d`. |
| `SpreadFlag(x, k)` | Return whether `d ≥ k`. |
| `WithinRange(x, k)` | Return whether `d < k`. This lowers to a flag followed by `Not`. |
| `Band(x, a..b)` | Return whether `a ≤ d < b`, with `a < b`. |
| `Bucket(x, w)` | Return the integer quotient of `d` by positive `w`. |
| `Not(flag)` | Exchange a threshold predicate with its complement. |
| `Pair(root, Min, Diff)` | Return two ordered components. Choose each from `Min`, `Max` and `Diff`. |
| `First(pair)`, `Second(pair)` | Preserve the selected component’s meaning. |
| `Identity(value)` | Preserve the entire observation. |

Two equivalent ways to ask for a threshold are
`SpreadFlag(root, 10)` and `SpreadFlag(Diff(root), 10)`.
A scan followed by a projection and a certified direct flag can both
satisfy the same request. Returning the endpoints themselves requires
stronger evidence than returning the flag.

## Reading a service

See [farm.pasco](../examples/farm.pasco). Each source file contains one
service. Use ASCII identifiers, decimal literals, optional semicolons and
line comments starting with `//` or `#`. Clauses follow the example’s order.

1. **grant** sets the execution fuel and requires `cost oblivious` for
   private inputs. Declare the `owner` domain with quota zero. An optional
   `yard` requires exactly `SpreadFlag(10)` and at most one post.
   A ceiling may be `Extrema`, `MinWeight`, `MaxWeight`, `Difference`,
   `SpreadFlag(k)`, `WithinRange(k)`, `Sorted`, `SumClamped`,
   `OrderStatistic(k)` or `CountAtLeast(k)`. The checker joins all observations
   for each domain. Adding a second, distinct yard flag exceeds both the
   disclosure ceiling and the quota.
2. **graph** defines names once in dependency order. Mentioning a name
   again shares its node. Calling `Extrema(batch)` again pays for another
   scan, even when unused. Each `emit` appends slots in source order.
3. **evolve** requires `preserves exact_output`. Choose `improves work`,
   `improves depth` or `improves pareto(work, depth)`. The `verify` limit
   applies separately to each attempted upgrade. The host also supplies a
   total verification balance.

The frontend bounds source size at 64 KiB, tokens at 4,096, expression
nesting at 32 calls, graph nodes at 64 and output slots at 64. It reports
source positions and related declarations. A successful check grants no
access to a batch or board.

## Deployment

Rust hosts call `frontend::compile` and supply a `HostGrant` to
`CompiledService::deploy` or `deploy_runtime`. Both bind the checked width,
owner key, ceilings, board identity and budgets through the private farm
builder. The service keeps its actual width through verification, execution
and rollback. The internal const marker zero represents a runtime binding.
An actual zero-width batch is always invalid.

The local CLI acts as the owner and creates an in-memory board for one
invocation. It displays private views to that owner. Only the approved flag
can reach the board. Use `--batch -` to read weights from standard input
when the values should stay out of command arguments and shell history.

## More observations

[Harvest](../examples/harvest.pasco) illustrates ordered slots and bounded
aggregates. The owner must have a ceiling that covers the combined outputs.
A quota never overrides a disclosure limit.

| Expression | Meaning | Worst-case fuel |
| --- | --- | ---: |
| `OrderStatistic(batch, i)` | Weight at zero-based ascending index i, counting duplicates | 16 × (N + 1) |
| `Sorted(batch)` | Emit all N ranks in ascending order | N rank queries |
| `TopK(batch, k)` | Emit the largest k weights in descending order, including ties | k rank queries |
| `CountAtLeast(batch, k)` | Number of weights greater than or equal to k | N |
| `SumClamped(batch)` | Sum the weights, saturating at 65,535 | N |

Use `Sorted` and `TopK` directly in an `emit` list. Each position becomes
an ordinary output slot. The graph still has limits of 64 nodes and 64
slots. A single rank query works up to width 4,096. The charge models
sixteen full passes with one bit decision each. The Rust and Wasm backends
can share a fixed sorting network across several ranks, or compute an
endpoint rank in a single pass. The [kernel guide](kernels.md) gives the
selection rules. These execution choices preserve the public fuel charge.
A verified graph rewrite that shares identical nodes can also reduce the
charge while preserving output order and multiplicity.

In the disclosure lattice, `Sorted` is the new top. The existing extrema
lattice is intact below it. Each rank, each count threshold and the
saturating sum is a distinct atom. Equal atoms share a ceiling. Distinct
aggregate atoms, or an aggregate and any nonempty extrema observation,
join to `Sorted`. These are exact joins in this conservative policy model.
It makes no assumption that an observer could actually reconstruct all
weights from two counts. The existing yard rule still requires the exact
approved threshold and polarity.

## Named refinements

```pasco
theory Gap(x) from Extrema observe Difference = Diff(x)
theory Review(x) from Extrema observe SpreadFlag(10) = SpreadFlag(Gap(x), 10)
```

Declare theories before the service. Each one derives its result solely
from its parameter, projections and earlier theories. The compiler checks
the exact input observation, the derived disclosure against the declared
ceiling and a 32-step expansion bound, even for unused declarations.
Each call lowers to ordinary nodes. A theory cannot read a fresh batch,
raise fuel or quotas, add a destination, or conceal its actual observation.

## Tagged selection

[Lightest](../examples/flock.pasco) takes a `Flock<16>` of unique
`tag:kg` pairs. Both fields are unsigned 16-bit integers. The owner may
request exactly one tag and has no external release. Tags are normalized
into ascending order before execution. `MinSheepCanonical` chooses the
least tag among tied minima. `MinSheepIndependent` promises a stable
choice independent of heavier sheep. The initial schedule chooses the
least tag in either case. Upgrades preserve that exact choice.

```sh
cargo run -- evolve examples/flock.pasco --logbook flock.logbook
cargo run -- run examples/flock.pasco --logbook flock.logbook --batch 9:41 2:41 3:45 4:50 5:55 6:60 7:62 8:65 1:52 10:49 11:48 12:51 13:62 14:56 15:59 16:66
```

The built-in proposer registers a [checked lemma](../src/proof/replay.rs)
for reassociating the left fold, then applies its local ID. The example
chooses tag 2. Depth falls from 15 to 4. Both schedules use 15 merges and
charge another 16 units for input handling. Registration consumes verification
fuel and a ledger record. Rollback restores the anchor schedule and keeps
the verified lemma table for reuse. `frontend::compile_program` selects
a graph or a flock. Rust callers use `selection::FlockSession` to check
proposals and run tagged inputs.
