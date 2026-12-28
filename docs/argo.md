# Replay Argo Rollouts in shadow mode

Would a controller have promoted after two good minutes, just before
latency deteriorated? Try the [late failure](../examples/argo/late-failure.json)
with a verified four-reading sensor and two simulated policies.

## Run locally

Use Python 3.10 or newer. The [adapter](../tools/argo_shadow.py) reads
local files, builds a temporary sensor plan and runs the local Rust CLI.
It has no cluster client, credentials, network requests or delivery code.
The examples are synthetic status extracts. Never submit them to a cluster.

```sh
cargo build --offline --locked --bin pasco
python3 -I tools/argo_shadow.py
python3 -I tools/argo_shadow.py --run examples/argo/late-failure.json
python3 -I tools/argo_shadow.py --strategy examples/slow.strategy.pasco --json
```

The first command after the build runs the frozen holdout. The second
treats a single export as unlabeled, even when it is a fixture. The third
evaluates a controller that waits for five healthy observations. Use
`--pasco PATH` to select another trusted build. Each run rechecks the
published [monitor and PDP1 pins](monitors.md#replay-a-switch), admits the
strategy and verifies the identities and clock in every output record.

For a local export with a compatible metric, run
`python3 -I tools/argo_shadow.py --run /path/to/run.json --metric latency-ms`.
The operator must approve the mapping, the export and its completeness.
Keep the files and output private. Run and metric names, arrival, phases,
signals, ticks and actions are visible in the report. Raw readings travel
to the trusted local executable on stdin and stay out of the report.

## What happened in the late failure

| Relative tick | Signal from PDP1 | Simulated baseline | Pasco Fast |
| ---: | --- | --- | --- |
| 0 s | Healthy | Hold | Hold |
| 60 s | Healthy | Advance | Hold |
| 120 s | Failed | Silent | Hold |
| 180 s | Failed | Silent | Rollback |

The baseline advances after two healthy observations, rolls back on the
first failure and pauses on missing evidence. It is an illustrative
comparison, independent of Argo's recorded status. Only Pasco's proposed
controller must meet the [owner policy](../examples/canary.law.pasco).
The first disagreement is marked `*`. Later rows marked `?` replay fixed
measurements. An actual change to traffic could have changed those
measurements or ended the run. The alternate outcome is unknown.

## What counts as evidence

The [reader](../tools/argo_input.py) accepts one regular UTF-8 JSON file
up to 1 MiB. It checks the [AnalysisRun status and metric fields](https://github.com/argoproj/argo-rollouts/blob/master/pkg/apis/rollouts/v1alpha1/analysis_types.go#L437-L519).
Use `argoproj.io/v1alpha1`, `kind: AnalysisRun`, a name and exactly one
result with the requested name in `status.metricResults`. When present,
`spec.metrics` must include the metric with a one-minute interval and
zero initial delay. The pilot assumes a scheduled series of disjoint
windows. Other providers or sampling policies need their own mapping.

* A measurement is one window. The [Prometheus provider](https://github.com/argoproj/argo-rollouts/blob/master/metricproviders/prometheus/prometheus.go#L138-L173)
  can return vectors as strings. This mapping accepts exactly four
  nonnegative u32 integer milliseconds in a string such as
  `"[190,210,200,211]"`. The approved sensor fails the window if at
  least two readings exceed 200 ms. Neither the AnalysisRun phase nor
  a measurement's Successful or Failed classification decides the bit.
* Tick zero is `status.startedAt` or, if absent, the first measurement's
  `startedAt`. Use RFC 3339 timestamps. Only exact 60-second offsets
  qualify. A missing minute before a later observation, off-grid start,
  duration of at least a minute, invalid value, Error, Inconclusive,
  Pending or Running observation yields no sample. An open stage pauses.
  Strict alignment can exclude real exports with scheduling jitter.
* Ambiguous ordering, overlapping windows, malformed timestamps, duplicate
  JSON keys and inconsistent counts block replay. Argo can
  [retain only recent measurements](https://argo-rollouts.readthedocs.io/en/stable/features/analysis/#measurements-retention).
  The reader checks the non-error count and error total separately against
  the exported measurements. Never infer a fresh streak from a retained
  suffix. These checks cannot detect deliberate rewriting of all totals.
* The stage covers at most six windows. Later records still undergo
  timing and count checks. `beyond_horizon` reports clipping. An empty
  export is rejected. A short prefix stays open if it ends on hold.
  The adapter never invents missing ticks after the last measurement.

## Frozen comparison

The [manifest](../examples/argo/manifest.json) fixes ten exports and
hypothetical labels independent of Argo phases. The adapter pins the
manifest and verifies each file digest over the exact bytes it parses.
Three cases are labeled safe, two unsafe and five unknown. Use separate
data to tune a controller. Treat this public suite as a reproducible
regression example, not an independent estimate of production performance.

| Fixed-stream measure | Baseline | Pasco Fast |
| --- | ---: | ---: |
| Ticks spent observing unsafe builds | 3 | 6 |
| Unsafe advances | 1 | 0 |
| Unnecessary rollbacks on safe builds | 1 | 0 |
| Pauses | 2 | 4 |
| Still open | 0 | 1 |
| Advances on safe builds | 2 | 3 |
| Safe promotion p50, ticks | 2 | 4 |
| Safe promotion p95, ticks | 2 | 6 |

Eight runs diverge, four early promotions are deferred, and three
observations are unavailable. The extra waiting prevented a premature
advance in the late-failure replay, at a cost of more observed exposure
and more pauses. Exposure counts observed ticks through the terminal
decision or the end of a prefix. It cannot measure traffic or harm after
a simulated promotion. Percentiles use nearest rank among safe advances,
counting the first sample as tick one. The trace itself uses zero-based
indices and relative clock offsets. Unknown labels contribute only to
unconditional counts. Empty labeled populations and undefined percentiles
are reported as `null` in `pasco.argo-shadow/v1`.

Repeat the [input checks](../tools/test_argo_input.py) and
[end-to-end regressions](../tools/test_argo_shadow.py) with
`python3 -I tools/test_argo_input.py` and `python3 -I tools/test_argo_shadow.py`.
