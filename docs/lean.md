# Independent decision checking in Lean

For independent checks of the actual instructions, owner budgets and logical price, use [physical plan review](plans.md). This page covers standalone normalized evidence.

The decision checker consumes the same **PDC1, PDC2 or PDC3 bytes** that the Rust
decision verifier exports. Its job is to check two claims for every
declared recipient, across all fixed-width windows of the declared unsigned
scalar type.

1. The proposed vector of bits equals the ordered vector of laws.
2. Two windows with identical authorized views give that recipient identical
   output vectors. This checks what the complete vector reveals, even when
   the law combines several correlated tests.

## Reproduce the check

With Elan and `leanprover/lean4:v4.10.0` installed, run the following from
the repository root. Use new paths for the certificates.

```sh
cargo build --locked --offline --bin pasco
work=$(mktemp -d)
for gate in latency evaluation quality; do
    target/debug/pasco certify --law "examples/$gate.law.pasco" \
      --impl "examples/$gate.impl.pasco" --out "$work/$gate.pdc"
done
for rule in InTolerance NoOutliers; do
    target/debug/pasco theories examples/quality.law.pasco \
      --cert "$rule" --out "$work/$rule.pdc"
done
sh proofs/check.sh "$work"/*.pdc
```

Running [the script](../proofs/check.sh) with no paths checks the proofs
and built-in tests alone. It builds in a fresh temporary directory and
uses only the pinned Lean distribution. The Rust library needs no Lean
installation.

The replay command stops at the first failure. It exits 0 for a successful
check, 1 for malformed input or tool failure, 2 for a failed equality or
disclosure condition and 4 for an incomplete proof (budget exhaustion or
an unproved PDC3 projection). It has no authority to
change policy or deploy an implementation.

## What the proofs cover

The key observation is that every scalar threshold cuts a sorted batch into
two buckets. Counting the upper bucket replaces a rank query whenever the
only question is whether that rank clears the threshold. Atoms take the
form `(t, k)`, meaning that at least `k` readings are at least `t`. Counts at
different thresholds are suffix sums of the same bucket histogram.

- [RankThreshold.lean](../proofs/RankThreshold.lean) defines a reference
  sort and counter on natural numbers. It proves the rank/count equivalence
  and the necessity of the count cutoff at positive thresholds.
- [Bucket.lean](../proofs/Bucket.lean) models readings with
  `Fin (M + 1)`. It proves the rank, count and count-below rules, including
  strict comparisons. The intermediate successor of a threshold is computed
  in a wider domain. At `M`, the test `x > M` reduces to false. Rank zero
  and rank `N - 1` give the minimum and maximum.
- [Decision.lean](../proofs/Decision.lean) proves that all real windows
  occur among the feasible truth assignments. A true atom forces every
  atom with both a lower or equal threshold and a lower or equal required
  count. The checker groups output vectors by authorized vectors using a
  binary trie. `checkDomain_sound` constructs the factorization through that
  trie, and `partition_refinement` derives the two-window guarantee.
  `compositional_sound` shows why whole-view projection proves the same
  claim without enumerating rows. For PDC3, `compositional_factors` builds
  the full atom list solely in the proof. The PDC3 checker needs no truth
  table. `explore_mem` proves that pruning cannot
  omit a real window from a completed fallback search.
- [Witness.lean](../proofs/Witness.lean) proves that each feasible assignment
  on in-bounds atoms has a concrete machine-integer witness. Place the
  largest required lower bound at each sorted position. The fallback value
  zero is below every nonconstant threshold. Rust may instead use the top of
  the lowest bucket to give a more readable example. `checkDomain_iff`
  proves both directions of the semantic criterion when the atom set covers
  every expression and all atoms are in range.
- [PDC.lean](../proofs/PDC.lean) decodes and checks the bounded binary
  representation. `PDC.replay_sound` proves that whenever replay on a byte
  string succeeds, decoding those bytes produces a certificate whose
  domains satisfy both claims. The statement is relative to the Lean
  decoder's interpretation of the bytes.
- [DecisionTests.lean](../proofs/DecisionTests.lean) pins the allowed axiom
  sets with `#guard_msgs`. The replay soundness proof uses `propext` and
  `Quot.sound`. Other proofs also use `Classical.choice`. The tests exercise
  malformed frames, scalar bounds, verifier exhaustion, compound disclosures,
  changed output order, Boolean identities and threshold correlations.

## Wire format

Integers are unsigned and little endian. All three versions contain public normalized
expressions. No private readings, destination handles or execution keys
occur in the evidence.

| Field in order | Encoding |
| --- | --- |
| Magic | Four ASCII bytes `PDC1`, `PDC2` or `PDC3` |
| Scalar width | u8, one of 16, 32, 64 |
| Batch width | u16, 1 through 4,096 |
| Domain count | u8, 1 through 16 |
| Each domain | u8 positive view count and that many expressions, at most 64 views total |
| Output count | u8, 1 through 64 |
| Each output | u8 zero-based domain index, law expression, implementation expression |

Each expression begins with a u16 instruction count from 1 through 128.
Instructions are postfix. Tags 0 and 1 push false and true. Tag 2 negates
one operand. Tags 3 and 4 consume two operands for AND and OR. Tag 5 pushes
an atom with u64 threshold and u16 required count. Both must be positive
and within the corresponding scalar and batch limits. Fold constants
before encoding. The final stack must contain exactly one result. The
checker rejects trailing bytes.

## Verification schedules

Both readers cap a file at 65,536 bytes. Only schedules with truth
assignment search have a 16-atom ceiling. Each proof has at most
256,000 units. Lean's `checkWithLimit` also accepts a tighter allowance
for a decoded certificate. Here `k` counts distinct atoms across views,
laws and plans. `B` is the encoded byte length, `S` the output count
and `E` the total instructions across all expressions plus the number
of domains.

- **PDC1** pays `B + (1 + k) × 2^k`, plus `E` per feasible row. This
  preserves the original full-table schedule. Rust emits PDC1 for fewer
  than eight atoms and reproduces it exactly on old history records.
- **PDC2** pays `B + k² + S` for decoding and matching expressions,
  implication checks and one projection check per slot. If every
  normalized law equals its corresponding plan and every output is
  constructed from whole authorized views, constants and Boolean
  operators, the proof is complete. For example, observing `A && B`
  authorizes `!(A && B)`. Extracting `A` alone needs a separate argument.
  If the direct proof fails, PDC2 also pays `k + E` per feasible row.
  It explores atoms in descending lexicographic order of threshold and required
  count, visiting false before true and pruning inconsistent prefixes.
  Each path has at most `k` choices. An unfinished search can produce a
  counterexample. Acceptance always requires complete coverage.
- **PDC3** applies only above sixteen distinct atoms. It pays `B + S + E`.
  It requires identical normalized law and plan trees for every slot and
  the same whole-view projection check as PDC2 for each recipient.
  Finding seventeen distinct atoms determines the version. Both checkers
  still validate every instruction, including those in later slots.
  If projection or equality cannot be proved, the result is `unknown`
  without a witness. Increasing the budget cannot enable search here.

Rust selects PDC2 at eight through sixteen atoms. In this range
`k² + S ≤ 2^k`. Even if every assignment is feasible, a successful
PDC2 proof fits the allowance of its PDC1 counterpart. Standalone replay
continues to accept both earlier versions with zero to sixteen atoms.
[PDP1](plans.md) requires the canonical version for the atom count.
The version byte also selects the work accounting used for each
[history record](decision-history.md). Lean clients can inspect
`PDC.Certificate.version` (`.v1`, `.v2` or `.v3`), which replaces `v2`.

The [scale tests](../tests/decision_scale.rs) and
[Lean fixtures](../proofs/DecisionTests.lean) check exact boundaries.
A conjunction of fifteen rank predicates rewritten as equivalent counts
pays 780 units for a direct projection. Fifteen nested thresholds
rewritten to the highest alone pay 1,812 units for all sixteen feasible
rows. A permutation of fifteen independent clauses can still exhaust the
budget. In that case the answer is `unknown`.

For a single authorized conjunction of `n` distinct tests, one domain and
one slot, PDC3 costs `42n + 13` units. At 64 tests that is 2,318 bytes,
381 instructions, one domain and one slot, for a total of 2,701.
Multiple slots can exceed 64 distinct tests in total. The 128-instruction
limit on each expression and the overall byte limit still apply.

## Trust boundary

Run the checker and certificate generator from a trusted revision against
the independently approved law. Regenerate the evidence for the actual
candidate. A certificate supplied in isolation could state a different
law or name different authorized views.

Standalone PDC replay covers the normalized semantic statement. The source parser,
translation into PDC, syntactic policy comparison, tighter owner budgets,
cost model, compiled evaluation, physical sink bindings, deduplication and
window scheduling remain separate responsibilities. Lean does not replay
the surrounding decision history or legacy PGR1 and PLB1 graph archives.
The Rust host checks those histories. Keep the expected head independently
when history freshness matters.
