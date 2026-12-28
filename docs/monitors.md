# Check a rollout strategy

A service still specifies one exact result per output. A trailing
`monitor` lets the owner name several permitted actions over time.
The [canary law](../examples/canary.law.pasco) binds one bit, the breach
of a latency threshold, to a stage with at most five holds. Any two
consecutive failures require rollback, including across a controller
change. The host stores the history. Only the host chooses when to swap.

For a consecutive-window policy, [Signalbook composition](composition.md)
can generate the states and check the clock, price and receiver grant.
An explicit monitor remains available for other finite policies.

## Try a change

Run from the repository root. Everything here is offline.

```sh
cargo build --locked --offline --bin pasco
p=target/debug/pasco
law=examples/canary.law.pasco
"$p" check "$law"
"$p" monitor --law "$law" --strategy examples/fast.strategy.pasco --json
"$p" monitor --law "$law" --strategy examples/slow.strategy.pasco
```

Both proposals pass all 60 edges from 20 reachable open configurations.
Try an invalid handoff. This command intentionally exits 2.

```sh
"$p" monitor --law "$law" --strategy examples/forgetful.strategy.pasco --json
```

The shortest witness is `["failed","failed"]`. A previous controller
can hold after the first failure. The incoming controller proposes hold
from `red` on the second failure. The only allowed action is rollback.

`pasco.monitor/v1` reports a status, exit code, message, states, edges,
scratch bytes and witness length. Acceptance includes monitor and
controller IDs. An unsafe result includes the ordered signals, final
node, remaining holds, proposed action and allowed actions. Only exit 0
admits. Exit 1 means invalid input, 2 unsafe and 4 unknown. For example,
`--max-edges 59` leaves this check incomplete and returns 4.

## Replay a switch

The example uses a count in place of a rank, reducing sensor work from
160 to 4. The [physical proof](plans.md) covers the sensor. The monitor
and the plan have separate approval pins. These pins match the published
example. Review changes independently before accepting different values.

```sh
work=$(mktemp -d)
"$p" owner "$law" --out "$work/sensor.pdo"
"$p" plan --law "$law" --impl examples/canary.impl.pasco --out "$work/sensor.pdp"
sh proofs/check.sh --plan "$work/sensor.pdo" "$work/sensor.pdp"
plan=811deb0df5f50684138b8353170c0e69c2ee79219f780ec460384ae9adfa7a3a
monitor=6f6b2ac28b783a121a94fe9f312be1f14ac154d56093483578d69571b24b19de
printf '0 200 200 201 201\n60 201 200 201 200\n120 missing\n' |
  "$p" shadow --law "$law" --strategy examples/slow.strategy.pasco \
    --plan "$work/sensor.pdp" --expect-plan "$plan" --expect-monitor "$monitor" \
    --swap 1 examples/fast.strategy.pasco --jsonl
```

The trace is hold, rollback, silence. Input lines begin with a relative
tick, starting at zero in steps of the sensor cadence. Supply exactly one
window or the word `missing`. Swaps use increasing positive **indices**,
starting a replacement before the reading at that index. The CLI verifies
every controller before replay. It accepts a nonempty prefix through the
deadline and at most 4 MiB of UTF-8. A prefix ending with hold remains open.
A missing observation must be explicit.

Each `pasco.shadow/v1` JSON line includes the index, tick, monitor, plan
and controller identities, absence flag, signal and proposed action.
After termination signal and action are null. Later lines are checked for
valid shape without executing a sensor. The command validates the entire
input before printing. It uses a fresh in-memory replay and never posts,
acknowledges or changes a rollout. Protect results like the sensor bit.

For timestamped AnalysisRun files and a frozen comparison, try the
[offline Argo replay](argo.md).

## Language and admission

Use one service with exactly one emitted external bit. Its window policy
must be disjoint, with a fixed cadence and a budget for all `holds + 1`
ticks. Follow it with a monitor. For example, this one allows a single
retry after an initial failure.

```pasco
monitor Retry {
    sensor release breach failed_when true
    holds 1
    initial ready
    state ready {
        healthy require advance
        failed allow hold, rollback goto retry
        inconclusive require pause
    }
    state retry {
        healthy require advance
        failed require rollback
        inconclusive require pause
    }
}
```

A named node encodes a finite counter value or a tuple of such values.
Each node must cover healthy, failed and inconclusive exactly once.
`failed_when` defines bit polarity. Missing evidence is inconclusive and
must pause. Use `require` for a single action or `allow` for two or more
distinct choices. Supply exactly one `goto` iff hold is among them.
Every hold spends one unit. With zero holds left, pause replaces a
permitted hold. All permitted terminal actions remain available.
Advance, rollback and pause end the stage.

A candidate supplies only an action table over the owner's node names.

```pasco
strategy RetryOnce {
    state ready { healthy advance failed hold deadline pause inconclusive pause }
    state retry { healthy advance failed rollback inconclusive pause }
}
```

An omitted `deadline` keeps the ordinary choice even with zero holds left.
An illegal hold is rejected. There are no callbacks, measurements, loops,
private counters or writable transition targets in a strategy.

The [checker](../src/decision/temporal/admission.rs) traverses pairs
of node and remaining holds in breadth-first order, starting at the
owner's initial pair. It checks all three signals and follows every
owner-permitted hold. Even a strategy that always stops immediately must
respect states inherited from others. Parent links reconstruct a shortest
violating signal sequence, breaking ties in healthy, failed, inconclusive
order. The witness assumes permitted holds up to its last signal. It need
not be a trace the candidate would reach alone.

The lexer accepts 64 KiB, 4,096 tokens and 96 bytes per token. There are at
most 64 nodes and 255 holds. Default traversal limits are 16,384 states,
49,152 edges, 1 MiB scratch space and 256 witness ticks. Lower these with
`--max-states`, `--max-edges`, `--max-bytes` or `--max-witness`. Scratch
accounting includes allocated queue capacity, visited marks and witness
storage. It excludes the separately bounded parser, tables and allocator
overhead. Unfinished checks never authorize a controller.

## Durable host protocol

Use [Stage](../src/decision/temporal/stage.rs) for a trusted collector.
[These integration tests](../tests/temporal_ledger.rs) show a complete
handoff and recovery. The first pilot remains shadow-only.
For an owner-authorized local effect, start with [Delivery](delivery.md).
It owns the outbox and requires a durable receiver receipt to finish.
The lower-level protocol below leaves receipt validation to the host.

1. Compile the approved `TemporalMonitor` and admit each table. Prepare
   a `Stage` with a separately approved monitor ID, sensor plan pin,
   deployment and stage IDs, first offset and [WindowGrant](windows.md).
   Reprepare an equivalent plan with the same binding to change code.
2. Provision once with `create` in a private local directory. Reopen the
   same path with `open` on restart. Use one physical sink and a dedicated
   epoch for this stage. Never run a parallel release ledger for the same
   grant, reprovision after an error or restore stale copies. The host
   must prevent overlapping windows between separate stages and epochs.
3. Call `status`. If open, use the next public `window_id` and supply the
   input or explicit absence to `tick`. Host offsets advance by the sensor
   width. Clock skips, stale windows, wrong grants and foreign controllers
   fail closed. The host must supply scheduled ticks even on missing data.
4. A pending intent retains the same key through retries, swaps and
   restarts. Do not evaluate another window. Reconcile ambiguous I/O by
   reopening and checking status before proceeding. A receiver must
   durably deduplicate keys with its effects. Only after independent
   confirmation call `acknowledge` with the matching key. Done is final.

`tick_selected` supplies a fixed trusted selector with prior released bits
and public absence, newest first, before examining the current sample.
Use a bounded, deterministic, isolated selector. It runs under the ledger
lock and may run again on the same prefix after failure. Rust controls
the arguments. The host must exclude private ambient inputs, captured
data, reentrancy and side effects. An externally supplied swap schedule
must itself be public or authorized.

The [PTL1 journal](../src/decision/temporal/journal.rs) stores two
checksummed 1,100-byte records at offsets 0 and 4,096 on one locked
inode. Each contains the version, scope, generation, 1,024-byte payload
and SHA-256 checksum. The payload retains the PWL1 high-water mark,
at most 256 released observations and any terminal intent with its
acknowledgement state. It stores no raw readings. Replay derives the
node and deadline and rechecks the claim, key, action and padding.
The scope binds the monitor, grant, deployment, stage and first offset.
The intent key also binds the absolute tick and action.

Both copies sync before a result escapes. Recovery selects the newest
intact generation, checks adjacency when both differ, re-syncs and
repairs a damaged mirror. Conflicts or loss of both copies block use.
Protect the file and parent directory against replacement and rollback.
Checksums detect damage. Storage integrity, sync semantics, clock,
receiver and actual delivery remain host responsibilities.

See [the proofs and assumptions](temporal.md). Run
`python3 -I tools/check_temporal.py` to compare the Rust example with
Lean over all 46,656 six-tick combinations of two controllers and three
signals. This tests the implementation against the model. It does not
prove the Rust parser, filesystem or native evaluator correct.
