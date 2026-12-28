# What a strategy upgrade must remember

Consider a rollout that has just seen one failed window. Its controller
changes from requiring five healthy windows to requiring three. The next
window fails. Should the new controller hold or roll back?

**It must roll back.** Two failures occurred in the same stage. The
owner's monitor remembers the first one across the change.

[Canary.lean](../proofs/Canary.lean) proves this obligation for one
threshold family. [Temporal.lean](../proofs/Temporal.lean) extends the
model with a deadline, restart rules and a proof about information
disclosed by the full action history. These are Lean models. The Pasco
runtime still implements exact-output decisions.

## One stage on a public clock

The owner permits promotion after three consecutive healthy observations
and requires it on the fifth. Two consecutive failures require rollback.
Missing or inconclusive evidence pauses the stage for human review.
Any number of approved threshold changes can precede each reading.

Define a budget of `H` holds. When it runs out, a proposed hold becomes
a pause. A mandatory rollback or promotion still takes priority. Each
tick has a trace entry, including silence after the stage ends.

| Observation sequence | Initial holds | Required trace for the given signals |
| --- | --- | --- |
| Failure, strategy change before the next failure | 1 | Hold, rollback |
| Healthy, failed, healthy, failed, healthy | 3 | Hold, hold, hold, pause, silence |
| Missing, healthy | 4 | Pause, silence |

The owner checks `accepts` independently of the controller's chosen
threshold. In the original model `Canary.policy_and_handoff_iff` proves
the thresholds 3 through 5 work exactly when the strategy carries its
streak across upgrades. In the clocked extension the following statements
cover arbitrary finite histories.

* **Safety.** `Temporal.safety` proves every trace from the threshold
  controller passes the monitor, including after arbitrary approved swaps.
* **Progress.** `Temporal.bounded_progress` proves that any accepted trace
  with at least `H + 1` ticks contains at most `H` holds, then exactly one
  terminal action followed by silence. This also covers other controllers
  that meet the same monitor. The conclusion depends on the host supplying
  ticks even when the collector has no data.
* **Restart.** After an accepted prefix consisting entirely of holds,
  `Temporal.resume` proves an exact equality of monitor verdicts. Checking
  the full history gives the same answer as checking the suffix from
  the reconstructed streak and remaining allowance. The proof covers
  rejected suffixes too. `Temporal.replace_controller` shows that an
  approved replacement can safely take over from this state. The rule
  excludes completed stages.

## A permitted choice can disclose a secret

Imagine the same three healthy measurements in two runs. Just before
the third measurement, a private bit chooses threshold three or five.
The first choice advances and the second holds. Both histories pass the
monitor. `Temporal.choice_discloses` proves that the different actions
reveal the bit even with identical observations and swap timing.

To rule this out, fix one recipient, an initial state, a bit-to-signal
interpretation and a law. A `Sensor` must agree with the law on every
input and produce equal bits whenever the authorized views agree.
`Temporal.checkedSensor` constructs one from the [decision checker’s
domain proof](../proofs/Decision.lean). The sensor implementation and raw
windows may differ on every tick, independently in the two runs.
[Plan.checkedSensor](../proofs/Plan.lean) also constructs a sensor from
an accepted [physical plan](plans.md). It restricts samples to the
approved width and uses the modeled physical execution as its reading.

* With a **public upgrade schedule**, `Temporal.trace_noninterference`
  proves identical actions and silence at every tick if the selected
  strategies, presence of samples and authorized views coincide.
* For **adaptive upgrades**, `Temporal.schedule` replaces proposed swaps
  with the output of a fixed selector that sees only prior authorized
  observations, most recent first. `Temporal.schedule_noninterference`
  and `Temporal.adaptive_noninterference` derive equality of the schedules
  and action traces from equal authorized histories alone.

These claims treat sample availability as public. A real host must
enforce or explicitly authorize that assumption. The model covers
logical ticks and one observer. It leaves clock reliability, wall-clock
timing, selector resource costs, durable state recovery and external
delivery to future host work.

## Reproduce

Run `sh proofs/check.sh` from the repository root with the
[pinned Lean toolchain](lean.md). The temporal modules check the
theorems and their allowed axiom sets. Regression examples include an
illegal reset, holding past the deadline, an action after termination
and a missing trace entry.
