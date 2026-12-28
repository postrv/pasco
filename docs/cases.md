# Test an existing decision with Pasco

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
