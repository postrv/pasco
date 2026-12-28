# Compose decisions, time and effects

The sensor in a composition exposes one bit to an approved recipient. Signalbook
uses that bit to count consecutive healthy and failed windows. A deadline
limits the number of observations, and a separate owner grant narrows
the actions the receiver can apply. One logical stage carries all four
obligations through plan and controller changes.

## Run the demo

From the repository root with Rust, Python 3.10+ and a local Unix
filesystem, run

```sh
cargo build --locked --offline --bin pasco
python3 -I tools/signalbook_demo.py
```

The [host](../tools/signalbook_demo.py) checks both stages before
provisioning either. Every operation uses a fresh CLI process. The
[three-window strategy](../examples/signalbook/three.strategy.pasco)
works with both sensor polarities. During each experiment a public
schedule selects the exact controller before the next observation.
Each row starts a separate simulation at a 5% candidate share.

| Scenario | Evidence and handoff | Local outcome | Sensor work |
| --- | --- | --- | ---: |
| [Canary](../examples/signalbook/canary.law.pasco) | Failure, change threshold from five to three, failure | Rollback to 0% at tick 660. Recover the lost receipt. | 8 / 24 |
| [Agent evaluation](../examples/signalbook/evaluation.law.pasco) | Pass, change threshold from three to two, pass | Advance to 100% at tick 1. | 400 / 800 |
| Evaluation with restricted permission | Fail the floor, then fail the pass count | Rollback withheld at tick 1. Remain at 5%. | 400 / 800 |
| Evaluation at the deadline | Pass, fail, pass, fail | Freeze at 5% on the fourth tick. | 800 / 800 |

The canary reuses the [frozen latency measurements](../examples/argo/rollback.json).
For the evaluation, 95 scores of 80 and five scores of 40 pass both
boundaries. Lowering one 40 to 39 violates the floor. Alternatively,
94 scores of 80 and six of 79 fail the count alone. Both failures give
the controller the same bit. The [grant](../examples/signalbook/evaluation.effects)
permits promotion and pause only. A withheld rollback must be escalated.
The demo confines all effects to temporary local registers. It never
changes a real deployment.

Add `--json` for machine-readable traces or `--lean` with Elan and
`leanprover/lean4:v4.10.0` installed for an independent check. The
[Lean pilot](../proofs/SignalbookPilot.lean) decodes both typed owners
and PDP1 plans, including their clocks, computes the signals from the
synthetic batches and checks the resulting effects against fixed
recipes and approvals. The CLI checks the source and file pins.
For the larger comparison across controller changes, run
`python3 -I tools/check_signalbook.py`.

### Inspect an evaluation proposal

The evaluation law below uses four disjoint 100-score windows. Its
200-unit implementation exactly fits the 800-unit stage budget.
The pins come from the reviewed examples. Use a fresh directory.

```sh
set -eu
work=$(mktemp -d)
p=target/debug/pasco
book=examples/signalbook
law=$book/evaluation.law.pasco
"$p" plan --law "$law" --impl examples/evaluation.impl.pasco --out "$work/gate.pdp"
"$p" compose --law "$law" --strategy "$book/three.strategy.pasco" \
  --plan "$work/gate.pdp" \
  --expect-plan 2d6ec38226a0b9cad4ab5e51022623d859004b5605518e4e40fe445c5c81f120 \
  --effects "$book/evaluation.effects" \
  --expect-effects a9ae0bd7ebdc9c0a58801672b4d05d1c2adaecfea0672bab1a44893977a8f59d --json
```

The result should report nine reachable states and 27 checked edges.
The declared effects contain rollback. The independently granted
actions exclude it. Changing the strategy to `five.strategy.pasco`
fails because five exceeds the evaluation owner's maximum of three.

## Write a composition

Follow an exact-output `service` with a single `compose` declaration.
Here is a complete replacement for the monitor after the
[canary service](../examples/canary.law.pasco).

```pasco
compose Canary {
    sensor release breach failed_when true
    streak healthy 3 to 5 failed 2
    deadline 6 ticks
    work <= 24
    effects release { rollback, pause }
}
```

The service can use [derived decision theories](theories.md) and a
separately approved [PDP1 plan](plans.md). The composition is an
alternative to a handwritten [monitor](monitors.md). The original
service body ends before either declaration. Fields appear in the
order shown. Semicolons after fields are optional.

| Component | Checked boundary | Survives a swap |
| --- | --- | --- |
| Sensor | One named external bit, declared polarity, disjoint windows and fixed cadence | Typed law, recipient, clock, offsets and release history |
| Streak | Consecutive healthy range and a failure threshold | Counts implied by all prior holds |
| Deadline | At most 256 ticks within the service window allowance | Remaining ticks and work ceiling |
| Effects | Same recipient and a nonempty set of distinct terminal actions | Pinned deployment, stage, sink, epoch, grant and any committed intent |

Each present window sends one bit into the streak rule. With
`failed_when false`, a true result counts as healthy. A missing window
is public absence. It forces pause without executing the sensor.
Healthy resets the failure count, and failure resets the healthy count.
At the healthy minimum advance becomes optional. At the maximum it is
mandatory. Reaching the failure threshold requires rollback. On the
last tick a possible hold becomes pause. A mandatory decision still wins.

Counts start at one for the first observation. Require positive thresholds,
minimum at most maximum and `maximum + failures - 1 <= 64` nodes.
The deadline counts **all** ticks including the final decision. A short
deadline can force pause before either threshold is reached. It never
forces promotion. The selector must use only public scheduling information
and prior authorized releases.

### Submit a strategy

```pasco
strategy Prompt { advance after 3 }
```

The shorthand expands to the same bounded format as a submitted table.
The threshold must fall in the declared interval. The checker visits all
states reachable by owner-permitted holds, including those the candidate
would never reach on its own. An explicit table can use the names `fresh`,
`healthy1` through `healthy(maximum - 1)` and `failed1` through
`failed(failures - 1)`. For the example those are `fresh`, `healthy1`,
`healthy2`, `healthy3`, `healthy4` and `failed1`. The table must supply
all three signals at each node. The [strategy search](agency.md) can
propose such tables without seeing any readings.

### Check the entire stage

```text
pasco compose --law LAW --strategy FILE --plan PLAN --expect-plan HEX
              --effects APPROVAL --expect-effects HEX [monitor limits] --json
```

This command checks the composition without reading a sample or opening
a ledger. It verifies both independent pins, checks the approved monitor
identity from the [effect grant](delivery.md#owner-approval), verifies the
actual plan against the service, and admits the strategy. Plan generation
and `verify-plan` alone check only the physical sensor. `monitor` alone
checks only the strategy against the owner. Neither grants delivery.

The returned `pasco.compose/v1` object lists the sensor, monitor, controller,
plan and approval identities, logical stage scope, thresholds, clock, work,
admission usage and destination. `effects` is the composition's maximum
authority. `granted` can be narrower. For example, a controller can
legally propose advance while delivery of that advance remains withheld.
No grant may add an action outside the declared set.

| Exit | Status | Meaning |
| --- | --- | --- |
| 0 | `admitted` | This combination passed review. |
| 1 | `invalid` | Malformed inputs, incompatible authority, cost, pins or artifact checks. |
| 2 | `unsafe` | A proposed table violates the monitor. See the shortest witness. |
| 4 | `unknown` | Incomplete controller check. Raise a host limit only after review. |

Optional checker limits are `--max-states`, `--max-edges`, `--max-bytes`
and `--max-witness`. Only exit 0 with a complete report admits. The
report is a diagnostic for the trusted owner. An external observer must
be authorized for the complete released trace including absence, timing
and consequences. Giving another principal access to the files would
violate the single-recipient assumption.

### Deploy or replace an implementation

Use [delivery](delivery.md#host-operations) for the trusted local
receiver. Each new process verifies the same constraints again.
For a reviewed strategy, pass `--expect-controller HEX` after
`--strategy FILE` on each `delivery tick`. Carry over any stricter
monitor limits after that pin. The trusted selector can change pins
before a tick. Without a pin the host accepts any table that passes
monitor admission. A preflight does not persist a selection.

In Rust, [TemporalMonitor::compose](../src/decision/temporal/signalbook.rs)
returns a `Linked` value. Call `into_parts()` to move the admitted stage,
grant and controller into the delivery host without rereading artifacts.
The [integration tests](../tests/signalbook_composition.rs) show a
handoff after a failure.

Every [Stage::prepare](../src/decision/temporal/stage.rs) checks
`plan.work × ticks <= work_limit` with checked arithmetic. With six ticks
and 24 units, a four-unit count fits exactly. A 160-unit rank is still
equivalent but cannot run under this composition. A cheaper first plan
does not buy a more expensive final tick. The cap covers logical sensor
work per committed history. Price verification, admission, interrupted
attempts, monitor operations, storage and retries have separate costs.

The monitor identity includes the sensor contract, polarity, thresholds,
deadline, work ceiling, canonical effect set and generated transitions.
An implementation or controller change preserves this identity. Editing
any obligation changes it. A handwritten monitor has its own identity
even if it happens to choose the same actions. Never reprovision the
receiver to bypass a rejected upgrade.

## What Lean proves

* [SignalSensor](../proofs/SignalSensor.lean) requires an accepted PDP1
  plan for **each** supplied frame. Replacement plans share the owner,
  ordered bindings, input type, recipient, law and views. They may have
  different implementations and prices. Missing samples cost no sensor
  work. With a total allowance of `B` over `T` ticks, each plan must fit
  `floor(B / T)` work units and the original per-window fuel ceiling.
  The whole history then fits even if the host changes plans every tick.
* [StreakRule](../proofs/Streak.lean) computes the streak from the
  uninterrupted suffix of the history. Its finite closure contains fresh,
  healthy and failed counts paired with the remaining hold budget.
  `checked` constructs a monitor certificate for every promotion threshold
  in the owner's interval. `history_rule` also covers other admitted
  tables. Only an optional hold becomes pause at the deadline.
* [Composition](../proofs/Composition.lean) constructs the actual pending
  prefix of an admitted schedule. The rest of the trace is silent.
  The host commits the first terminal action at its original tick.
  The [delivery protocol](delivery.md) can then recover its receipt.
* [Signalbook](../proofs/Signalbook.lean) checks that the sensor, streak,
  deadline and effects agree on their interfaces. `sound` proves that
  a full horizon yields a terminal decision consistent with the streak
  and the clock. Under any finite sequence of delivery attempts there
  is at most one new effect. It must match that decision, the composition's
  allowed actions and the independently approved scope and time interval.
  An authorized decision completes after one uninterrupted final attempt.
  `noninterference` covers the schedule, actions, silence, receiver record
  and acknowledgement for equal approved views and public absence under
  the same selector and external events.

Run `sh proofs/check.sh` with Lean 4.10.0. These theorems start from
decoded contracts, accepted physical plans, a bound clock and serialized
commits. They assume the host routes observations and effects to the
declared principal, protects durable state, supplies honest ticks and
isolates strategy selection. They do not verify the Rust compiler,
filesystem, real elapsed time or an arbitrary network provider.
