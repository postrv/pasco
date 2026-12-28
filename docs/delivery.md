# Deliver a decision once

A monitor decides whether a rollout should advance, roll back, pause or
hold. An owner can separately authorize a subset of the terminal actions
for a particular destination. For example, the controller may propose
advance while the host has permission only to roll back or freeze the
candidate. That advance stays **withheld**, even after a restart.

Pasco supplies a durable **local rollout register**. Its state is the
candidate share in basis points and a freeze flag. The receiver commits
that change together with the receipt. This is the effect covered by
the [proofs](temporal.md#single-use-authority-and-durable-delivery).
Pasco makes no cluster or network request. Treat every result as
confidential at the same level as the released decision.

With a [composed law](composition.md), the grant must fit the declared
effect ceiling and the physical plan must fit the entire stage budget.
Both checks run again on each reopen.

## Run the demo

From the repository root on a local Unix filesystem with Rust and
Python 3.10 or later, run

```sh
cargo build --locked --offline --bin pasco
python3 -I tools/delivery_demo.py
```

The [demo](../tools/delivery_demo.py) runs the CLI in a fresh process
for each step. It checks the pinned [canary approval](../examples/delivery/canary.effects),
plan, monitor and both controllers before provisioning a private
temporary directory. It uses three independent simulations from the
[synthetic Argo fixtures](argo.md). Each begins with a 5% candidate share.

| Input | Monitor decision | Result after reopening |
| --- | --- | --- |
| Slow sees failure, Fast sees failure | Rollback at tick 660 | 0% candidate. The retry recovers the lost receipt. |
| Fast sees healthy, then a provider error | Pause at 660 | 5% candidate, frozen. |
| Fast sees three healthy windows | Advance at 720 | 5% candidate, unchanged. Advance is outside the grant. |

The rollback worker stops after the receiver sync and discards its reply.
The demo checks that only the receiver file changed. After a restart,
the sender still owes an acknowledgement. The next attempt returns
`replayed` and changes only the sender file. Another attempt exits 3.
The demo checks both files byte for byte, then removes its temporary
data. Add `--json` for the signals, decisions, intent keys and outcomes.
The [Lean pilot](../proofs/DeliveryPilot.lean) starts at the released
signals and checks the same three histories.

### Inspect the rollback one command at a time

Use a fresh shell for this experiment. These pins cover the reviewed
fixture bytes. Each line invoking `canary_delivery` starts a new worker.

```sh
set -eu
work=$(mktemp -d)
pasco=target/debug/pasco
law=examples/canary.law.pasco
"$pasco" plan --law "$law" --impl examples/canary.impl.pasco --out "$work/sensor.pdp"
canary_delivery() {
  operation=$1
  shift
  "$pasco" delivery "$operation" --law "$law" --plan "$work/sensor.pdp" \
    --expect-plan 811deb0df5f50684138b8353170c0e69c2ee79219f780ec460384ae9adfa7a3a \
    --effects examples/delivery/canary.effects \
    --expect-effects f28f027ca82767102ccbc31cb288fef79d411384429f438d84d58c70a278b706 \
    --root "$work" "$@" --json
}
canary_delivery init
echo '3 40 600 200 201 201 200' | canary_delivery tick --strategy examples/slow.strategy.pasco
echo '3 44 660 201 199 200 201' | canary_delivery tick --strategy examples/fast.strategy.pasco
canary_delivery apply >/dev/null
canary_delivery status
canary_delivery deliver
canary_delivery status
```

The two status calls should report `applied` then `done`, with the same
intent key and zero candidate basis points. This manual example leaves
the files in `$work` for inspection.

## Owner approval

Use one trusted, existing private directory on a local filesystem. Name
one physical sink and allocate a unique epoch for the stage. Keep the
same directory and epoch across process restarts, controller changes and
equivalent sensor replacements. The owner decides which epoch is current.

```text
effects v1
monitor MONITOR_ID
deployment 7
stage 2
sink 11
epoch 3
first_start 40
first_tick 600
earliest 600
latest 900
initial_bps 500
allow rollback pause
```

Replace `MONITOR_ID` with the reviewed monitor identity from
[`pasco monitor`](monitors.md). This binds the entire typed service,
its output, grant, signal polarity, states, transitions and hold budget.
Pin the approval's exact bytes and the [physical plan](plans.md)
separately. Use SHA-256 in lowercase hex, from the trusted review.
Do not accept a supplier's replacement pin along with a changed file.

The file is at most 1,024 bytes. Fields are mandatory, in the order
shown, separated by ASCII whitespace. IDs, offsets and clock values are
unsigned 64-bit decimals. Both ends of the inclusive decision interval
must be scheduled ticks of this stage. They bound the **original decision
tick**. A delayed retry uses the same tick. Real-time expiry or revocation
would require an additional trusted protocol. The initial candidate share
is 1–9,999 basis points. List one to three distinct terminal actions.

| Approved decision | Durable state |
| --- | --- |
| `advance` | 10,000 basis points, unfrozen |
| `rollback` | 0 basis points, unfrozen |
| `pause` | Initial share, frozen |

A hold spends a monitor tick and creates no delivery right. Missing
evidence still follows the monitor's mandatory pause rule. An unauthorized
terminal decision ends the stage. It does not create a second chance to
sample or to choose a different action. Escalate it to the owner.

## Host operations

```text
pasco delivery OP --law LAW --plan PLAN --expect-plan HEX
                  --effects FILE --expect-effects HEX --root DIR
                  [--strategy FILE [--expect-controller HEX] [monitor limits]] --json
```

* `init` provisions both files once. Use a private directory such as one
  created by `mktemp -d` for a new experiment. Never run init to recover.
* `status` reconciles the sender and the receiver without consuming a
  sample. Recovery may sync or repair damaged mirrors.
* `tick` alone requires `--strategy FILE`. Supply exactly one line on
  standard input, up to 96 KiB. Use `EPOCH START TICK` followed by one
  full window of unsigned readings or the word `missing`. For the example,
  `3 40 600 200 201 201 200` and `3 44 660 missing` are successive ticks.
  Pasco checks absolute offsets and the clock. The host is responsible
  for supplying authentic non-overlapping windows at each scheduled tick.
  The CLI admits the strategy against the monitor. If the owner also
  requires a [strategy trial](agency.md) winner, use
  `--expect-controller HEX` with the reviewed controller ID. Optional
  `--max-states`, `--max-edges`, `--max-bytes` and `--max-witness` bounds
  follow the strategy and pin. A mismatch or incomplete check stops
  before opening a ledger or reading the sample.
* `deliver` commits or recovers the receiver state and acknowledges the
  exact intent. Use it for normal progress. A successful duplicate
  returns `replayed`. It performs no second rollout transition.
* `apply` stops after the receiver commit. Use this operation to test
  losing a receipt. To recover, run `status` and then `deliver`.
  There is no command to acknowledge an arbitrary key.

A successful command emits one `pasco.delivery/v1` JSON object with
`code` 0 and a snapshot. Only a tick includes a signal and controller ID.
The intent key is informational. An applied or completed intent also
appears in the receiver. The `disposition` of a successful apply or
deliver is `applied` or `replayed`. Other operations report `null`.
A successful tick reports that the **decision** committed. Inspect the
phase before concluding anything about delivery.

| Phase | What to do next |
| --- | --- |
| `open` | Supply the next scheduled tick. |
| `withheld` | Stop and notify the owner. No register update is permitted. |
| `pending` | Run deliver for the committed intent. |
| `applied` | Run deliver to recover the receipt and finish. |
| `done` | Stop. Acknowledgement and the matching effect are durable. |

Exit 1 means invalid input, conflicting state, contention or storage
failure. Exit 2 refuses a withheld delivery. Exit 3 means no pending
delivery exists. An interrupted process, I/O error or missing response
can leave a commit durable. Reopen the same files and read status before
retrying. Do not infer failure to commit from the exit code.

## Embed the Rust protocol

Use [Grant::prepare](../src/decision/temporal/delivery.rs) with reviewed
plan and effect pins. The CLI grants one window per possible tick and
uses the monitor's sensor limits. Rust hosts with their own
[Binding](../src/decision/temporal/stage.rs) can instead prepare a stage
and call `Grant::new` with an independently approved `Stage::scope_id`.
Pass the stage and grant by value to `Delivery::create` or `Delivery::open`.
Never hand either the host session or its storage to a controller.

```rust
use pasco::decision::temporal::delivery::{Delivery, DeliveryError, Phase};

fn resume(host: &mut Delivery<'_>) -> Result<(), DeliveryError> {
    match host.status()?.phase {
        Phase::Open { .. } | Phase::Done(_) => Ok(()),
        Phase::Withheld(_) => Err(DeliveryError::Withheld),
        Phase::Pending(_) | Phase::Applied(_) => {
            let permit = host.permit()?;
            let receipt = permit.apply()?;
            receipt.acknowledge()
        }
    }
}
```

The permit borrows the session exclusively for one attempt. It carries
the deployment, stage, sink, epoch, scheduled tick, terminal action and
intent key. Applying it consumes the permit. The returned receipt
acknowledges only that commit and is also consumed on use. Neither type
is publicly constructible or cloneable. Dropping either leaves the
durable obligation intact. Rust ownership limits a process's use of a
handle. The receiver record prevents a second effect across processes.
For the same sequence in one call, use `host.deliver()`.

## Durable state and trust boundary

The host serializes the decision, spent windows, history and terminal
intent in a [PTL1 outbox](monitors.md#durable-host-protocol). A separate
[PRR1 register](../src/decision/temporal/delivery/register.rs) uses the
same mirrored storage protocol. For sink 11 and epoch 3 the files are
`sink-11-epoch-3.outbox` and `sink-11-epoch-3.rollout`. Both must be absent
at creation. Neither is auto-created on reopen. Treat interrupted
provisioning as an operator incident. Never discard partial state while
a grant could be live.

Storage identities are domain-separated. The effect grant adds the
tick range, action set and initial share to the stage scope. Equivalent
physical plans and controller IDs do not enter the logical key. A manual
shadow stage cannot open this outbox or acknowledge it with a bare key.
An authorized terminal intent reserves the sole effect. No later tick
can change it. Recovery checks all of the following.

* Outbox generation equals the number of committed ticks plus one for
  an acknowledged terminal decision.
* Register generation zero must have the exact unused image. Generation
  one must match the entire expected effect and intent including every
  tuple field, key and padding byte. No greater generation is valid.
* All operations that need both locks acquire the outbox first. The
  receiver stores the rollout state and receipt in one commit. The sender
  reloads and checks that same image before committing its acknowledgement.
  A second worker must reopen and retry after contention.

Use trustworthy synchronization, independent slot writes, reliable
local file locks, stable names and protected storage. Checksums detect
damage. They cannot authenticate a malicious writer, prevent restoring
a previous pair of files or detect a second directory provisioned for
the same physical destination. Coordinate epoch changes outside Pasco.
For an external provider, the receiver must atomically remember the key
with its effect or reconcile uncertain results before retry. Forwarding
every observed register change to an arbitrary API does not inherit this
guarantee.

Run `sh proofs/check.sh` for the Lean theorems and
`python3 -I tools/check_delivery.py` for the disk-backed comparison.
The comparison checks 162 schedules and 810 snapshots, including lost
requests, lost receipts, denied actions and decisions outside the
approved interval. See the [ledger tests](../tests/delivery_ledger.rs)
and [process tests](../tests/delivery_cli.rs) for recovery boundaries.
