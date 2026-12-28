# Checked decisions over a batch

A decision service maps a fixed number of unsigned readings to an ordered
set of Boolean outputs. The owner defines the reference computation, what
each recipient may learn and how much work is allowed. A proposal supplies
expressions for the same outputs. Review checks every possible batch of the
declared type without loading private readings.

## Review three decisions

Run these commands from the repository root. The default Rust build has
no external dependencies. The separate [Lean checker](lean.md) is optional
for local use.

```sh
cargo build --locked --bin pasco
pasco=target/debug/pasco
for gate in latency evaluation quality; do
    "$pasco" check "examples/$gate.law.pasco"
    "$pasco" diff --law "examples/$gate.law.pasco" \
        --impl "examples/$gate.impl.pasco" --json
done
```

The [latency law](../examples/latency.law.pasco) defines p95 as the 95th
smallest of 100 readings measured in whole milliseconds. A breach means
this reading is above 200 ms. The [proposal](../examples/latency.impl.pasco) counts
readings of at least 201 ms. Exactly six such readings suffice because
the 95th through 100th readings all clear the threshold.

```sh
awk 'BEGIN { for (i = 1; i <= 100; i++) print (i <= 94 ? 200 : 201) }' |
    "$pasco" run examples/latency.law.pasco --impl examples/latency.impl.pasco --batch -
```

The result is `breach = true`. Change 94 to 95 and the result is false.
Omit `--impl FILE` to run the reference. The CLI accepts whitespace-separated
unsigned integers after `--batch`, or reads up to 96 KiB from stdin with
`--batch -`. Enter values in the declared unit, without suffixes. This
owner preview prints all results locally. To release a decision, bind an
approved sink and a one-use permit in the [window runtime](windows.md).

The [evaluation law](../examples/evaluation.law.pasco) requires at least
95 of 100 scores to reach 80 and every score to reach 40. Only the joint
pass bit is public. The [proposal](../examples/evaluation.impl.pasco)
counts the scores below each cutoff. Five scores of 40 and 95 scores of
80 just pass. A single score of 39 would fail the floor.

```sh
awk 'BEGIN { for (i = 1; i <= 100; i++) print (i <= 5 ? 40 : 80) }' |
    "$pasco" run examples/evaluation.law.pasco --impl examples/evaluation.impl.pasco --batch -
```

The [quality law](../examples/quality.law.pasco) shows how to add two
[local theories](theories.md) and reuse them in a
[proposal](../examples/quality.impl.pasco). It checks tolerances on 64
machined parts and exposes one combined decision.

### Catch an extra disclosure

```sh
work=$(mktemp -d)
printf '%s\n' 'implement pass = enough' > "$work/leak.impl.pasco"
"$pasco" diff --law examples/evaluation.law.pasco --impl "$work/leak.impl.pasco" --json
```

This command deliberately exits **2**. The report supplies two synthetic
batches. One contains five 39s and 95 scores of 80. The other consists
entirely of 39s. Both fail the gate. The proposal returns true on the first
and false on the second. That reveals whether the pass count was reached
even though the recipient may only learn the final result.

## Grammar and authority

Use the following order in an owner-controlled `*.law.pasco` file.
Square brackets indicate an optional clause. A star means zero or more
and a plus means one or more. Keywords and punctuation below are literal.
Line comments start with `//` or `#`. Semicolons can separate declarations.

```text
service Name [<N>] {
    input batch: Batch<Type, N>
    [theory Name { law = Expr implement = Expr }]*
    [law Name = Expr]*
    grant {
        fuel <= Integer
        cost oblivious
        [window disjoint]
        [cadence fixed[(Ticks)]]
        [budget Count]
        [domain Recipient { observe Expr [, Expr]* ; quota Count }]+
    }
    [emit Recipient <- Name [, Name]*]+
    evolve {
        preserves exact_output
        improves Objective
        verify <= Integer
    }
}
```

- `N` is 1 through 4096. An optional width on the service name must
  match. `Type` can be `u16`, `u32`, `u64`, a nominal unit such as
  `Score` (default `u16`), or a unit with an explicit scalar such as
  `Milliseconds:u32`. Reading literals carry the exact unit name, except
  that `Milliseconds`, `Microseconds` and `Seconds` use `ms`, `us` and
  `s`. Bare scalar readings, indices and counts use unsuffixed integers.
  There are no implicit unit conversions.
- Names start with an ASCII letter and can continue with ASCII letters,
  digits or underscores. Definitions may reference earlier predicates.
  [Theories](theories.md) package a derived predicate with a checked rewrite.
- Each domain declares the view allowed to that recipient. Its quota
  bounds the number of emitted bits per window. The special `owner`
  domain has quota zero and is restricted to local inspection. Emission
  order, multiplicity and bindings are part of the interface.
- `window disjoint` requires non-overlapping windows. Fixed cadence uses
  positive host ticks, defaulting to a step of one. A positive `budget`
  caps releases per epoch, including false results. The host supplies
  trusted offsets, time, sink identity and durable state.

An agent's `*.impl.pasco` contains exactly one `implement Name = Expr`
per distinct emitted name. Repeated slots use the same replacement.
All references resolve against the owner file. An implementation file
cannot declare a grant, redefine a helper or add a recipient.

For a pull request, check out the approved law and checker from a trusted
revision and supply only the proposed implementation from the change.
[CODEOWNERS](../.github/CODEOWNERS) identifies owners. Configure branch
rules to require their approval for protected changes. For two complete
services use `pasco diff BASE CANDIDATE`. Changes to grants, input type,
service name, objective, ordered bindings, named laws or theory bodies
require owner review. This includes unused helpers and equivalent
rewrites of owner declarations. Propose a new algorithm in the separate
implementation file to preserve the [contract ID](decision-history.md#three-identities).
See the [JSON format and exit codes](diff.md).

## Expressions and exact checking

`Expr` supports `true`, `false`, names, parentheses and comparisons.
The Boolean operators are `!`, `&&` and `||` in descending precedence.
Compare a query to a literal with `<`, `<=`, `==`, `!=`, `>=` or `>`.

| Query | Meaning | Compared with |
| --- | --- | --- |
| `OrderStatistic(batch, i)` | Ascending rank at zero-based index `i < N`, counting duplicates | Reading |
| `Min(batch)`, `Max(batch)` | First or last rank | Reading |
| `CountAtLeast(batch, t)` | Number of readings at least `t` | Count |
| `CountBelow(batch, t)` | Number strictly below `t` | Count |

The [normalizer](../src/decision/expr.rs) converts comparisons to tests
of the form “at least `k` readings are at least `t`.” It uses a wider
integer for intermediate thresholds, so even a strict comparison against
the maximum `u64` value reduces correctly. A rank at index `i` reaches
`t` exactly when at least `N - i` readings do.

The [checker](../src/decision/checker.rs) can prove a large comparison
directly when the normalized decisions match and each result combines
only constants and whole authorized views for its recipient. Otherwise
it explores truth assignments to the distinct tests. A true test forces
all tests with both a lower or equal
threshold and a lower or equal required count. Assignments respecting
those implications have concrete witnesses. For each true test raise the
largest `k` positions to at least `t`. This accounts for correlations
between predicates on the same batch.

For each feasible assignment the checker compares all ordered outputs
and groups them by each recipient's authorized views. A recipient must
receive identical bits on any two batches in the same group. This claim
is per recipient and per window. Combining recipients or selecting
repeated windows can reveal additional information.

## Execution and verification costs

| Example | Work before → after | Depth before → after |
| --- | ---: | ---: |
| Latency, 100 × u32 | 3,232 → 100 | 3,233 → 101 |
| Evaluation, 100 × u16 | 1,716 → 200 | 1,618 → 103 |
| Quality, 64 × u32 | 8,320 → 256 | 2,083 → 67 |

Each count or extremum costs `N` work. Rank selection costs
`scalar bits × (N + 1)`. Each comparison has depth equal to query work
plus one. Equality and inequality expand to two comparisons. Logical
constants cost zero. Boolean operators add one level above their deepest
operand. Both operands run. Across ordered output slots, work adds and
depth takes the maximum. Execution reserves the whole work charge before
examining readings. Logical cost is input-independent. CPU timing and
microarchitectural channels remain outside this guarantee.

Both the law and candidate must fit the `fuel` cap (up to `u32::MAX`).
An admissible diff may have `improves: false`. A live upgrade must
strictly lower the chosen objective, `work` or `depth`. For
`pareto(work, depth)` one or both must fall and neither may increase.

Each file is bounded to 64 KiB, 4096 tokens and 96 bytes per token.
[Live proposals](decision-history.md) have a tighter 8 KiB limit.
The parser permits 64 named predicates, 16 domains, 64 total authorized
views, 64 emitted slots, 32 parser nesting levels and 128 operations per
expanded or normalized expression.

The `verify` cap is at most 256,000 units. Each proof pays one per
certificate byte. Below eight distinct normalized tests PDC1 charges for
all truth assignments. From eight through sixteen tests PDC2 tries a
direct proof, then explores feasible rows if needed. Above sixteen tests
PDC3 requires identical normalized formulas, with every output built
from its recipient’s whole authorized views, constants and Boolean
operators. A rank rewritten as its exact count can qualify. Even a
reordering of the same clauses may require search and return `unknown`.

See the [exact schedules](lean.md#verification-schedules). The candidate
report shows the comparison cost. Validation of the owner and the combined
theory checks each have their own allowance. Proofs above 64 KiB and
inconclusive checks return `unknown` and block admission.
