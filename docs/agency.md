# Compare rollout strategies

A controller that always waits for the fifth healthy window can be safe
and still leave a good rollout open. A faster controller can obey the
same law yet promote a bad build. Pasco checks these questions separately.

1. The [monitor](monitors.md) checks each proposed action at every
   reachable handoff. An unsafe proposal gets a shortest witness and
   never receives a score.
2. The owner measures each admitted controller against the same admitted
   incumbent on labeled training histories. Only proposals that satisfy
   every constraint compete on the chosen cost. The first minimum wins.
3. After all proposers exit, the owner evaluates that single finalist on
   a pinned holdout. Any failed rule keeps the incumbent. No runner-up
   gets to try the holdout in this trial.

## Run the canary demo

The [trial](../examples/agency/canary.trial) compares a four-window
proposal and an agent against [Slow](../examples/slow.strategy.pasco),
an admitted five-window controller. Start with the saved strategies if
you only have Rust. This path uses the same rules and data as the agent.

```sh
cargo build --locked --offline --bin pasco
trial=bfcd0026888705f757ae2e0f5274f2148da172f0d462917bccc1a6a6250991eb
target/debug/pasco compete --law examples/canary.law.pasco \
  --baseline examples/slow.strategy.pasco \
  --trial examples/agency/canary.trial --expect-trial "$trial" \
  --train examples/agency/training.tsv --holdout examples/agency/argo.tsv \
  --strategy examples/agency/four.strategy.pasco --strategy examples/fast.strategy.pasco
```

To synthesize the second table from counterexamples, build the import-free
[guest](../tools/search-wasm/src/lib.rs) and the Wasmtime environment.
The setup uses Python 3.10 or newer and downloads tools once. Running the
demo after setup requires no network access.

```sh
python3 -m venv target/sandbox-env
target/sandbox-env/bin/python3 -I -m pip install --only-binary=:all: -r tools/requirements-sandbox.txt
rustup target add wasm32-unknown-unknown
cargo build --locked --offline --bin pasco
cargo build --locked --offline --manifest-path tools/search-wasm/Cargo.toml \
  --target wasm32-unknown-unknown --target-dir target/search-wasm --release
python3 -I tools/agency_demo.py
```

The guest initially favors advance on healthy evidence and hold on
failure. The owner corrects four cells. One witness contains two failed
windows. The guest learns that the second failure requires rollback.
After four repairs the guest independently reaches the [Fast](../examples/fast.strategy.pasco)
table. The checker considers six proposals including Four and visits
140 monitor edges in total. The guest sees none of the examples.

On the [six training runs](../examples/agency/training.tsv), safe delay
is 19 for Slow, 14 for Four and 11 for the guest. Both challengers qualify.
Only the guest proceeds. The [demo](../tools/agency_demo.py) reconstructs
the [held-out signals](../examples/agency/argo.tsv) from the pinned
[Argo exports](argo.md#frozen-comparison) and independently compares the
metrics with both controllers running through the pinned PDP1 plan.
This baseline differs from the illustrative two-window policy in the
original Argo demonstration.

| Ten fixed synthetic runs | Slow | Guest |
| --- | ---: | ---: |
| Safe delay including misses | 21 | 13 |
| Safe advances | 0 | 3 |
| Unsafe advances | 0 | 0 |
| Observed unsafe ticks | 6 | 6 |
| Rollbacks on safe runs | 0 | 0 |
| Pauses | 5 | 4 |
| Still open | 3 | 1 |

Slow leaves two safe runs open and pauses on the third. Each costs
seven units. The guest advances at ticks three, four and six, counting
from one. The eight-unit gain includes the avoided miss penalties.
There are only three safe labels, two unsafe and five unknown. This is
a reproducible public regression fixture. It supplies no estimate of
live traffic effects or generalization.

[AgencyPilot.lean](../proofs/AgencyPilot.lean) checks the three tables,
the selected winner and the totals on an independent transcription.
`sh proofs/check.sh` verifies it. Run
`target/sandbox-env/bin/python3 -I tools/test_agency.py` to check the Rust
results and failed-guest behavior. The Lean model assumes the stated
inputs and tables. It does not parse the TSV files or execute Wasm.

For a machine-readable run use `python3 -I tools/agency_demo.py --json`.
To keep the synthesized strategy, use the first command above with the
last `--strategy examples/fast.strategy.pasco` replaced by
`--sandbox target/search-wasm/wasm32-unknown-unknown/release/pasco_search.wasm --out winner.strategy.pasco`.


## Prepare a trial

Run `pasco monitor --law LAW --strategy BASELINE --json` with the approved
law and incumbent. Review the binding and copy `monitor_id` and
`controller_id` to the first two fields. Hash the exact bytes of each
suite with SHA-256. A trial file contains these fields in order, separated
by ASCII whitespace. Replace the four placeholders with 64 lowercase
hex digits each.

```text
trial v1
monitor MONITOR_ID
baseline CONTROLLER_ID
training TRAINING_SHA256
holdout HOLDOUT_SHA256
objective safe_delay
min_gain 1
min_safe 1
min_unsafe 1
max_unsafe_advances 0
max_unsafe_exposure 6
max_aborts 0
max_pauses 4
max_open 1
attempts 64
edges 4096
```

Pin the reviewed trial file's own SHA-256 in a trusted location.
A digest computed from a proposed revision at review time cannot tell
you whether the owner approved that revision. Keep permissions on the
runner, files and parent directories under owner control.

Each suite contains one case per nonblank line. For example,

```text
stable-1 safe HHHHH
failure-1 unsafe HHFF
gap-1 unknown H?
```

Use a distinct ID of 1–96 ASCII letters, digits, dots, underscores or
hyphens. No duplicate ID within or across suites. IDs help detect reuse
but cannot establish independence. `H` means healthy, `F` failed and
`?` inconclusive, including explicit absence. Each case supplies one
through `holds + 1` signals beginning at a fresh stage. A short prefix
can end open. A terminal action stops the clock for that arm. All
remaining characters must still be valid.

These are fixed owner-supplied observations. Ensure they reflect the
approved sensor and release schedule. Use the [physical plan](plans.md)
and [shadow runner](monitors.md#replay-a-switch) to check the mapping.
An outcome label is independent evidence about the build, separate from
a window's signal. Keep uncertain cases labeled `unknown`.

## Interpret the measures

All costs are sums. The same rules apply independently to both suites.

| Field | Meaning |
| --- | --- |
| `safe_delay` | On each safe build count ticks through advance, starting at 1. Charge `holds + 2` for a rollback, pause or still-open prefix. |
| `unsafe_exposure` | Ticks observed on unsafe builds through the first terminal action or the end of a prefix. This excludes any later traffic. |
| `unsafe_advances` | Advances on unsafe builds. |
| `safe_advances` | Advances on safe builds. |
| `aborts` | Rollbacks on safe builds. |
| `pauses`, `open_runs` | Pauses and still-open prefixes across all labels, including unknown. |

Choose `safe_delay`, `unsafe_exposure` or `pauses` to minimize. The candidate
must save at least `min_gain` units, keep safe advances at least as high
and keep all six other measures at or below the incumbent's values.
Absolute ceilings in the file also apply. `max_open` limits open runs.
`min_safe` and `min_unsafe` require enough labeled cases in each suite.
The three minima must be positive. Thresholds are unsigned 32-bit integers.
The gate compares totals. Review individual traces for offsetting harms.

## Run the competition

```text
pasco compete --law LAW --baseline BASELINE --trial FILE --expect-trial HEX
              --train TRAIN --holdout TEST (--strategy FILE | --sandbox WASM)...
              [--out NEW.strategy.pasco] [--json]
```

Supply one or more entrants in order. A strategy file contributes one
table. Each [sandboxed proposer](strategy-protocol.md) can repair illegal
choices until it supplies its first admitted table or stops. Only the
public monitor identity, dimensions, round and learned action masks go to
the guest. The first request is unconstrained. A reply must honor all
previous corrections. No native commands run on the guest's behalf.

* Every source, trial and suite is limited to 64 KiB. A suite has at most
  4,096 cases. The host charges one attempt and actual monitor edges per
  challenger table, including rejected repairs. The approved ceilings
  range from 1 to 512 attempts and 1 to 25,165,824 edges. Entrant count
  cannot exceed the attempt limit. An empty guest reply contributes no
  table. Incumbent admission uses separate M17 defaults.
* Each Wasmtime exchange and shutdown has a five-second timeout, further
  limited by a shared 30-second deadline for guest I/O. See the
  [execution limits](sandbox.md#limits-and-trust). A malformed input,
  failed guest or incomplete check invalidates the trial.
* `--json` emits one `pasco.compete/v1` object. Completed comparisons
  include the digests, counts, ordered attempts, training metrics or
  safety witnesses, and either a paired holdout result or `null`.
  Indices start at 1. An admitted table with a nonempty `failures` array
  failed the corresponding evidence check.
* Exit 0 recommends a strategy for review. Exit 1 means invalid input or
  execution error, 2 means all submitted tables were unsafe, 3 retains
  the incumbent without a recommendation, and 4 means a search limit
  prevented a complete result. Only a recommendation may create the
  optional new output file. It contains the checked choices in canonical
  order. Recheck it against the monitor and expected controller ID.
  Nothing deploys, spends a live window or contacts a cluster.

In Rust, [Trial::start](../src/decision/temporal/trial.rs) binds the
incumbent and training inputs. Call `submit` per table. `finish` consumes
the trial and accepts the holdout. Starting another trial is possible.
Keep reports private, freeze the enrollment process before evaluation,
and use fresh evidence after tuning. A changed controller or its selection
can disclose information about the workload, so obtain authorization
before sharing either. Replaying measurements after two strategies diverge
cannot establish what would have happened in production.

See the [proofs and assumptions](temporal.md#from-a-permitted-strategy-to-a-measured-improvement).
Run `python3 -I tools/check_agency.py` for the Rust and Lean comparison
over all 3,276 nonempty labeled canary prefixes and 131,040 gate verdicts.
