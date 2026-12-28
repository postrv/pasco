# Extending Signalbook with decision theories

A `theory` gives a predicate a name, an executable reference law and one
alternative implementation. A service owner can define a new gate entirely
in Pasco, using the existing typed batch operations. The compiler checks
the proposed rewrite for every possible input of the declared type and
derives the cost of both bodies.

## Try the quality gate

The [quality example](../examples/quality.law.pasco) inspects 64 parts.
Up to one may measure below 990 micrometres and up to one above 1010.
Every part must still be between 980 and 1020, inclusive. The release team
may observe only the combined decision.

```pasco
theory InTolerance {
    law = OrderStatistic(batch, 1) >= 990Micrometres
       && OrderStatistic(batch, 62) <= 1010Micrometres
    implement = CountBelow(batch, 990Micrometres) <= 1
             && CountAtLeast(batch, 1011Micrometres) <= 1
}
```

Ranks are zero-based. If the second smallest part is at least 990, at
most one is below 990. The second largest is at most 1010 exactly when
at most one is at least 1011. The unit is an integer number of
micrometres, so these tests include parts exactly on either boundary.

The companion rule `NoOutliers` replaces the first and last ranks with
`Min` and `Max`. The service owner writes
`law pass = InTolerance && NoOutliers`, grants the view `pass` and binds
only `pass` to the release domain. An agent can then select the checked
rewrites in a separate proposal.

```sh
cargo build --locked
pasco=target/debug/pasco
law=examples/quality.law.pasco
work=$(mktemp -d)
proposal=examples/quality.impl.pasco

"$pasco" theories "$law"
"$pasco" diff --law "$law" --impl "$proposal" --json
```

| Expression | Reference work | Proposed work | Reference depth | Proposed depth |
| --- | ---: | ---: | ---: | ---: |
| `InTolerance` | 4,160 | 128 | 2,082 | 66 |
| `NoOutliers` | 4,160 | 128 | 2,082 | 66 |
| `pass` | 8,320 | 256 | 2,083 | 67 |

These are logical costs. A rank costs `bits × (width + 1)` work, a
count or extremum costs `width`, and a comparison adds one level of
depth. Both operands of a Boolean operator always run. Their work adds
and the operator contributes one level above the deeper operand. The
compiler charges each occurrence after expansion.

Try changing `1011Micrometres` to `1010Micrometres` in a scratch copy
of the law. Review will reject the rule with a synthetic batch. Or try
the proposal `implement pass = InTolerance` with the original law.
That drops the outlier check. The two-window witness shows the extra
distinction the release team could learn.

## Scope and admission

- Put theories immediately after `input`, before the service's `law`
  declarations. Theories and laws share a namespace of up to 64 names.
  A theory can use only earlier theories. Expansion must fit the same
  128-operation bound as an ordinary predicate, both before and after
  normalization.
- Within a theory's `law` or a service's reference expressions, theory
  names resolve to their reference bodies. Within a theory's
  `implement` or an agent's proposal, theory names resolve to their
  optimized bodies. A reference to an ordinary service law always keeps
  its reference meaning. For example, `implement pass = pass` selects
  the original service predicate.
- Every theory is checked independently, including unused rules and
  rules hidden by a constant result elsewhere. Proof compares just the two
  predicates, with the reference predicate as the sole authorized view.
  Equal costs are allowed. Under `pareto(work, depth)` neither work nor
  depth may grow. An explicit `improves work` permits more depth only for
  strictly less work. An explicit `improves depth` permits more work only
  for strictly less depth. The expanded service still has to fit its
  fuel ceiling, and live admission independently requires a strict
  improvement over the current plan.
- One `verify` allowance covers all theory proofs together, in name
  order. Checking the service and checking a candidate each have their own
  allowance of the same size. Exhaustion yields `unknown` in
  [diff](diff.md). A successful rewrite never bypasses the final
  service-wide disclosure, grant or equivalence checks.
- The owner file controls the names, reference laws and theory
  implementations. Changing any of these changes the contract ID,
  including edits to unused rules. A separate proposal can
  supply only implementations for emitted names. Keep the owner file
  protected in review. A derived rule cannot add a recipient, acquire a
  window, introduce a foreign function or set its own fuel charges.

## Inspect and replay

`Decision::theory_reviews()` rechecks the rules and returns a
`Vec<TheoryReview>` in name order. Each entry contains `name`,
`reference` and `implementation` costs, `verify_used` for that rule and
`certificate` bytes. Failure returns a single report and discards all
partial results.

The CLI can export one rule and the whole program independently to new
files. Continue in the same shell with the Lean toolchain installed.

```sh
"$pasco" theories "$law" --cert InTolerance --out "$work/tolerance.pdc"
"$pasco" certify --law "$law" --impl "$proposal" --out "$work/pass.pdc"
sh proofs/check.sh "$work/tolerance.pdc" "$work/pass.pdc"
```

Each [PDC1, PDC2 or PDC3 file](lean.md) describes a normalized Boolean problem over a fixed
scalar width and batch size. The rule file covers one predicate. The
service file covers the actual ordered outputs and recipient views.
Lean independently checks agreement and disclosure for those formulas.
For standalone PDC, Rust remains responsible for parsing, normalization, execution, cost
accounting and binding the proof to the reviewed source. Generate the
evidence from the protected law and actual proposal in CI.

For [physical plans](plans.md), Lean also checks the expanded owner rules and their shared budget directly.
