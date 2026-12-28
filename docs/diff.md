# Reviewing a proposed change

Use `pasco diff` in a pull request to compare two complete services. It
reads public source files only. It does not need a private input, start a
proposer, update a Logbook or publish a result.

```sh
cargo build --locked --bin pasco
target/debug/pasco diff --law examples/latency.law.pasco --impl examples/latency.impl.pasco --json
target/debug/pasco diff examples/farm.pasco examples/farm.pasco
target/debug/pasco diff --against examples/farm.pasco examples/farm.pasco --json
```

For [split decisions](decisions.md), the approved law supplies the reference,
bindings and policy. Only the implementation comes from the proposal.
See the [CI setup](ci.md) for how to keep them separate.

Use `diff --sensor --law LAW --impl FILE --json` to name the scope
explicitly. The split form retains its sensor-only meaning without that
flag. Its CLI report adds `scope`, `contract_id`, `monitor_id` and the
ordered `recipients` of emitted outputs. A plain decision has a null
monitor ID. If a split request fails before validating the owner, the
report retains sensor scope with null IDs and an empty recipient list.
The complete-service form rejects `--sensor`. Use
[`monitor`](monitors.md) for a controller and [`compose`](composition.md)
for the full stage. The [reusable review](review.md) checks that each
required result covers the correct scope and agrees on artifact identities.

For complete services the first file is the approved baseline. The optional `--against` makes
its role explicit. Keep the baseline, checker binary and CI job under
independent owner control. A check comparing two files supplied by an
agent cannot establish that the owner authorized either one. A green
review alone never replaces a live implementation. The host still checks
the current head, evidence, permissions and strict improvement objective.

## Review outcomes

| Exit | JSON status | Meaning |
| ---: | --- | --- |
| 0 | `admissible` | The ordered outputs agree for every valid input and the policy is unchanged. |
| 1 | `invalid` | Bad CLI, unreadable input, parsing error or invalid service. |
| 2 | `disproved` | The supplied synthetic batch distinguishes the outputs. |
| 3 | `policy_change` | Authority, policy or the release interface changed. Requires owner review. |
| 4 | `unknown` | The checker ran out of verification budget or lacks a proof and a witness. |

Treat any unrecognized status, malformed report or nonzero exit as a
blocked change. A candidate must itself be valid to reach policy review.
When multiple problems apply, invalid input takes precedence over a policy
change. The checker prefers a concrete disproof to an unresolved comparison
if the remaining budget permits it.

## Try three changes

Start from [farm.pasco](../examples/farm.pasco) and change the candidate.

1. Replace `Band(gap, 10..20)` with `Band(root, 10..20)` and
   `SpreadFlag(gap, 10)` with `SpreadFlag(root, 10)`. Both pairs derive
   the same observations. Work stays at 46 and depth falls from 17 to 16.
   Reversing this comparison also gives exit 0, with `improves` false.
2. In a fresh baseline, replace the owner's band with `SpreadFlag(gap, 10)`.
   In the candidate use `WithinRange(gap, 10)` instead. The information
   classes match but the polarity differs. Exit 2 identifies zero-based
   slot 3 with a batch of sixteen zeros. To replay the batch against each
   service, pass the expanded values from the JSON `witness` array to
   `pasco run FILE.pasco --batch`.
3. Increase the original verifier cap from 2,000 to 2,001 without editing
   any outputs. Exit 3 identifies the policy change.

## What the graph checker proves

Both sources pass the [same frontend](../src/frontend.rs) as `pasco check`.
After bounded compilation, [review](../src/diff.rs) compares the service
name, family, width, fuel grant, objective, verifier cap, disclosure
ceilings, quotas, slot count and ordered recipients. Private graph and
flock sources require oblivious cost and exact preservation. The parser
rejects unsupported modes and invalid grants. The tagged minimum's tie
policy also requires owner review, even when two initial folds select the
same tags.

For graphs, equality of the checked, parameterized observation at each
slot is the same output criterion as [live admission](../src/graph/admission.rs).
This permits changes to node identities, factoring and scheduling. Local
names and source positions have no effect. Each comparison costs one
review unit from the baseline's verification cap. A flock has one output
and costs one unit. These units measure the static source review. Live
proof frames have their own byte and verifier charges.

On a mismatch the [witness search](../src/diff/witness.rs) tries at most
eight constant-size descriptions of sorted batches per differing slot,
one unit each. It uses constant inputs, binary rank splits and parameter
boundaries. A counterexample requires a disagreement of actual typed
values. Only a disagreement is expanded to a full synthetic batch.
An unsuccessful search cannot establish equivalence. For instance, a
minimum and rank zero can agree on every input while naming different
observations. The graph review returns unknown for this pair.

## Reading counterexamples

The human report groups adjacent equal readings in input order. For
example, the latency gate with a proposed cutoff of five produces
`counterexample batch 95× 200ms, 5× 201ms`. The first 95 readings are
200 milliseconds and the final five are 201 milliseconds. A disclosure
failure also shows the second batch. Both arrays in `--json` retain every
reading as an integer, including repeated values. Rust callers constructing
`Report` literals directly should set `witness_suffix` to the unit suffix
or an empty string for unitless readings. `Report::new` defaults to the latter.

## Machine output

`--json` writes one object on stdout. Check `schema` before decoding and
match `code` to the process exit status. This is the unchanged farm case.

```json
{
  "schema": "pasco.diff/v1",
  "code": 0,
  "status": "admissible",
  "message": "Ordered observations and authority agree.",
  "before": { "work": 46, "depth": 17 },
  "after": { "work": 46, "depth": 17 },
  "improves": false,
  "verify_used": 5,
  "verify_limit": 2000,
  "policy_changes": [],
  "slot": null,
  "candidate_span": null,
  "witness": null,
  "second_witness": null,
  "original": null,
  "proposed": null
}
```

Fields without evidence are `null`. The zero-based `slot` addresses the
ordered tuple. A `candidate_span` has half-open UTF-8 byte offsets `start`
and `end`. A `witness` is an array of unsigned decimal integers and a
`second_witness` supplies the other input of a disclosure counterexample
when available. Decode readings losslessly for wide input types.
`improves` compares costs under the original objective independently of
the verdict. Diagnostic prose, formatted values and policy descriptions
are intended for people. Automate decisions using `code` and `status`.

Rust clients can call [`pasco::diff::compare`](../src/diff.rs) with the
two source strings and inspect the [report](../src/diff/report.rs).
For a law and a proposed implementation use
[`pasco::decision::review`](../src/decision.rs).
