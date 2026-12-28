# Test an existing decision with Pasco

For an existing Python project, use the [bundled pytest helper](pytest.md).
It checks the entire case stream before pytest collects your tests.

Start with an approved decision law. Keep the existing Rust or Python function responsible for computing its result. Run the function locally on the synthetic windows Pasco derives from that law.

```sh
cargo build --locked --bin pasco
target/debug/pasco cases examples/latency.law.pasco --recipient release --jsonl
cargo run --locked --example cases
python3 -I examples/test_cases.py
# With pytest installed
python3 -m pytest examples/test_cases.py
```

The [Rust test](../examples/cases.rs) uses [Decision::cases](../src/decision/cases.rs) directly. The [Python test](../examples/test_cases.py) needs only Python 3 and the CLI. Set `PASCO` to choose a different binary. In either example, change the legacy cutoff from six to five. A window with 95 readings at 200 ms and five at 201 ms should catch the false alarm.

## Review a counterexample

For a law with a `monitor` or `compose` declaration, select the sensor
explicitly with `pasco cases examples/signalbook/evaluation.law.pasco --sensor --jsonl`.
Pasco validates the full declaration before generating examples. Both
case and mutation records carry `scope: "sensor"` and `monitor_id` (null
for a plain decision). Neither check reviews a controller or an effect.

```sh
work=$(mktemp -d)
echo 'implement breach = CountAtLeast(batch, 201ms) >= 5' > "$work/wrong.pasco"
target/debug/pasco cases examples/latency.law.pasco --jsonl --impl "$work/wrong.pasco"
```

The optional candidate is a split implementation file. Pasco runs its own comparison and puts any counterexample first. Both sides of a disclosure witness come first in order. Equal authorized observations can yield different candidate bits. The expected values always come from the approved law. The command fails before writing records if comparison is invalid, changes policy, exhausts verification, returns a witness for a different domain or cannot fit a pair. A successful export only means fixtures were generated. Use [diff](diff.md) to gate admission.

## Read the stream

One UTF-8 JSON object per line, schema `pasco.case/v1`. Ignore unrecognized fields. Validate the process exit, schema and entire sequence before accepting the suite.

| Field | Meaning |
| --- | --- |
| `id` | Stable hex SHA-256 over the versioned case prefix, contract ID, recipient terminated with a zero byte and each reading as little-endian u64. Independent of the reason and position. |
| `contract_id`, `recipient` | The approved law and the selected logical domain. Specify `--recipient NAME` whenever more than one domain has outputs. |
| `scalar`, `unit`, `input` | Machine type, nominal unit (empty if absent) and ordered integer readings. Use a lossless JSON integer reader for u64. |
| `outputs`, `expected` | Parallel arrays of emitted names and Boolean answers. Preserve order and duplicate names. |
| `reason` | Human-readable reason the generator chose the window. |
| `index`, `case_count` | Zero-based position and total emitted count. Check for missing or repeated records. |
| `truncated` | True on every record if the generator found a distinct window beyond the cap. Also reported on stderr. |

`--limit N` accepts 1 through 256, default 256. The suite is further limited to 131,072 readings. The generator deduplicates windows, tests scalar endpoints, adjacent cutoffs, ties and order reversal, then realizes feasible joint patterns of normalized thresholds in the selected laws. It shares the verifier’s ordered traversal, skipping impossible combinations as soon as a stronger count forces a weaker one. Only one row and its pending choices are stored. Traversal stops at the first distinct window beyond the limit. Pasco evaluates those laws over sorted copies of the synthetic inputs. The generator never reads a production window, delivers a result or spends a release permit.

Even an untruncated suite cannot establish equivalence of arbitrary foreign code. Keep this owner-side diagnostic separate from private delivery. Source files, identifiers, thresholds and examples are assumed public to the reviewer. See [decision proofs](lean.md) for the universal guarantees available inside Pasco.

## Find a masked boundary

Follow the [Python regression walkthrough](evaluation.md) to replay a
failure by ID and save a standalone JSON test.

For each emitted law, the generator looks for two realizable rows where
changing one count predicate changes the result. It holds the other
predicates fixed and moves one reading across the threshold. For example,
one 39 among 99 scores of 80 fails the evaluation floor even though the
pass count succeeds. It tries every position in windows up to eight
readings. Larger windows try the original sorted rank, both ends and
the lower middle. The suite retains the original boundary and joint
examples first, subject to the same limits.

## Inspect mutation coverage

```sh
p=target/debug/pasco
"$p" cases examples/evaluation.law.pasco --recipient release --mutations
"$p" cases examples/evaluation.law.pasco --limit 1 --mutations
```

Use the same law, recipient, proposal and limit with `--jsonl` to export
the corresponding suite. `--mutations` instead emits one JSON object
(`pasco.mutations/v1`). Both modes do the same search. For each recipient
slot and instruction in its normalized postfix law, Pasco changes one
threshold or count by one, swaps AND and OR, drops an operand or negation,
or flips a constant. At a type boundary the edited test becomes a constant.
The search reuses the verifier's exact feasible assignments over the union
of both formulas. If the initial tests miss an edit, a distinguishing
window joins the suite when it fits.

| Variant status | Meaning |
| --- | --- |
| `detected` | The named `case_id` distinguishes this edit. |
| `missed` | A difference exists but the window limit prevented its inclusion. |
| `equivalent` | The edited formula agrees on every feasible row for this output. |
| `unresolved` | Search ran out of work before reaching a conclusion. |

Slot and term indices start at zero. Summary counts cover the first 256
edits in slot and instruction order. `omitted` counts further edits.
`pair_work` and `search_work` each have a separate 1,000,000-unit cap.
Each row costs its distinct atom count plus the lengths of both formulas
evaluated. Materializing a window costs its width times the atom count
plus one more width for a mutation or sixteen more for positioning pairs.
The direct check of already generated examples is bounded separately by
the case, variant and expression size limits. These diagnostics spend no
live execution budget. `pairs_incomplete` signals a search cap or truncated
suite. Check all these fields before relying on coverage. Command success
only confirms report generation. A result about one edited formula gives
no proof about arbitrary application code.

## Regression measurements

```sh
cargo build --locked --offline --release --bin pasco
python3 -I tools/baseline/adoption.py
python3 -I tools/baseline/holdout.py --require-all
```

The [baseline](adoption.md#what-gets-through-today) had 14 cases and
missed the lowered floor and all three skipped positions. M21 generates
25 cases with the law alone and catches all 39 weakened floors, three
skips and both count changes. The weakened floors are one error family.

A second author froze [three other rules](../tools/baseline/holdout.py)
before testing the new generator. The first run caught 14 of 15 mistakes.
The cold-chain gate missed a skipped second reading in a five-item
window. That motivated the sweep of every position in small windows.

| Rule | First run | After sweep | Cases after sweep | CLI time after sweep |
| --- | ---: | ---: | ---: | ---: |
| Cold chain | 4/5 | 5/5 | 31 | 4.43 ms |
| Load shedding | 5/5 | 5/5 | 53 | 4.20 ms |
| Jury | 5/5 | 5/5 | 34 | 3.47 ms |

These are individual local macOS arm64 release runs including CLI startup.
The second run measures regression coverage on known examples. Timing
varies by machine. The independent oracle enumerates every ordered
combination of comparison intervals before timing the CLI.
