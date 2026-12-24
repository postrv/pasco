# Signalbook

Signalbook is Pasco’s standard theory. Each entry specifies what a client
can observe. An implementation can change while that entry stays fixed.
The first entries describe a batch of 1 to 4,096 unsigned 16-bit weights.
The [Rust definitions](../src/contract/projection.rs) are shared by the
source checker, interpreter and graph admission rules.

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
   `SpreadFlag(k)` or `WithinRange(k)`. The checker joins all observations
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
