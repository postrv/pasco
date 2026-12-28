# What a strategy upgrade must remember

Consider a rollout that has just seen one failed window. Its controller
changes from requiring five healthy windows to requiring three. The next
window fails. Should the new controller hold or roll back?

**It must roll back.** Two failures occurred in the same stage. The
owner's monitor remembers the first one across the change. Try the
[checked Rust implementation and CLI](monitors.md).

[Canary.lean](../proofs/Canary.lean) proves this obligation for one
threshold family. [Temporal.lean](../proofs/Temporal.lean) extends the
model with a deadline, restart rules and a proof about information
disclosed by the full action history. [Monitor.lean](../proofs/Monitor.lean)
generalizes that argument to finite owner policies. [Recovery.lean](../proofs/Recovery.lean)
separates committing an action from acknowledging it.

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

## Admission under arbitrary swaps

The owner specifies the signals, permitted actions and a deterministic
successor node for each hold. A configuration pairs the node with the
number of holds left. A controller is a total function of that pair and
the next signal. It has no separate mutable memory.

`Monitor.check` checks a finite list of configurations. The initial
configuration must be present. For each row and each of the three signals
the proposed action must be allowed. **Every hold the owner allows**
must lead to another row, even if this controller would advance instead.
An earlier controller could have chosen that hold.

`Admitted.covers` proves the list covers every reachable open configuration.
`monitor_hot_swap_sound` permits a different checked controller on every
tick. `replace_controller` covers an arbitrary accepted prefix of holds.
`bounded_progress` establishes the terminal deadline even for policies
outside the canary family. `canary_accepts` recovers the original monitor.

## Restart after a terminal decision

A stage moves from running to pending in the same durable commit as the
terminal decision. The intent binds deployment, stage, sink, epoch,
policy, clock, tick and action. Controller and implementation revisions
do not enter its identity. A restart offers that same intent until an
acknowledgement matches its key. The acknowledged state remains silent.

* `Recovery.execute_swaps` realizes a checked schedule with arbitrary
  retries and an eventual acknowledgement. `crash_recovery_preserves_accepts`
  and `canary_recovery` establish logical trace safety.
* `pending_is_irrevocable` rules out a second decision, including after
  an ambiguous response. `acknowledged_is_silent` rules out later offers.
  `at_most_once_terminal_effect` assumes a receiver that commits effects
  and remembers keys atomically. A sender alone cannot guarantee this.
* `interrupted_write` assumes one intact copy and a write that decodes
  as old, invalid or new. Before sync either complete state may survive.
  `synced_pending_survives` proves that once a new pending copy is durable,
  an interrupted mirror write preserves its exact intent.

These are claims about transitions and decoded records. They assume
faithful encoding, protected storage, a functioning clock, and the stated
write and sync model. They provide no guarantee of eventual delivery,
physical execution, or resistance to replacing both copies with old data.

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
logical ticks and one observer. `Monitor.adaptive_noninterference` extends
this to the general controller family, using prior released bits and
public absence. The host remains responsible for clock reliability,
wall-clock timing, selector isolation and the physical delivery protocol.

## Reproduce

Run `sh proofs/check.sh` from the repository root with the
[pinned Lean toolchain](lean.md). The temporal modules check the
theorems and their allowed axiom sets. Regression examples include an
illegal reset, holding past the deadline, an action after termination
and a missing trace entry.

## From a permitted strategy to a measured improvement

[Search.lean](../proofs/Search.lean) models an untrusted proposer supplying
one complete table at a time. On rejection the owner discloses the allowed
actions at one disputed cell. A cell is a node, a signal and a deadline
flag. [Agency.exact_mask](../proofs/Agency.lean) proves this representation
preserves the owner relation for every remaining budget. Given coverage
of the reachable cells, `repaired_safe` applies even if the proposer
ignores every witness. If it respects all previous corrections,
`Search.repair_bound` gives at most one request per listed cell plus one
final request before admission or voluntary stop. The bound assumes
enough resources to complete the checks.

The owner evaluates **admitted** challengers and an admitted incumbent on
identical labeled signal prefixes. `replay_run` connects measured outcomes
to the monitor trace. `population` shows early exits never drop a case from
the denominators. A safe advance costs the number of ticks through that
action. Every other safe result costs the full horizon plus one.
`advance_beats_miss` proves any advance on a bounded prefix costs less.
Unlabeled outcomes contribute to open and pause counts only.

`review_sound` proves a recommended controller was submitted, minimized
the owner's chosen cost among eligible training proposals and strictly
improved by the required margin on both suites, subject to the same
coverage floors, absolute ceilings and non-regression rules. It also
preserves the owner relation at every reachable handoff. Equal training
cost retains the first eligible entry. `no_reranking` proves a changed
holdout can withhold a recommendation but cannot select another finalist
from the same training run.

These are finite replay claims. Label accuracy, dataset separation,
the parser, correspondence to native execution, isolation and whether
tomorrow's workloads resemble today's remain outside the proof. Repeated
experiments against a known holdout can overfit it. No recommendation
authorizes a rollout.

## Single-use authority and durable delivery

The monitor may require a rollback. Changing a destination still needs
independent owner approval. [Delivery.lean](../proofs/Delivery.lean)
models a grant over the exact stage scope, an inclusive interval of
scheduled **decision** ticks and a set of terminal actions. The scope binds
deployment, stage, sink, epoch, policy and cadence. The durable intent
fixes the action and tick. A retry always uses those original values.

* `origin` and `consequences` link every new effect to the last action of
  an accepted monitor trace. Its tick is the initial tick plus the
  number of preceding holds times the cadence. The grant must permit it.
* `single_use` bounds the history of new effects by one, including across
  crashes, repeated attempts, mismatched requests and stale receipts.
  `ack_sound` requires a matching receiver record before completion.
  `withheld` keeps an unauthorized decision inert. It cannot be retried
  under different permissions or reinterpreted as a different decision
  within this model.
* `finish` gives conditional progress. After any finite history, one
  successful authorized offer and matching acknowledgement finish the
  protocol. It makes no assumption that a failing device will recover.

[Register.lean](../proofs/Register.lean) supplies a concrete destination.
An advance assigns the candidate 10,000 basis points, rollback assigns
zero, and pause freezes its original share. A receiver commit stores
the new state and the complete intent together. `commit_refines` and
`commit_complete` relate this operation to the abstract receipt slot.
A retry of the same intent is read-only. A different intent conflicts.
`synced_effect` and `synced_ack` apply the earlier interrupted-write
theorem to both sides of a lost acknowledgement.

These proofs concern decoded records, serialized operations and durable
commit boundaries. The host must protect one authoritative store per
scope against replacement and rollback, supply the approved grant and
clock, and map each destination to its real identity. Arbitrary network
effects outside the receiver's transaction are outside the theorem.

[DeliveryPilot.lean](../proofs/DeliveryPilot.lean) checks the three
signal histories in the [local demo](delivery.md#run-the-demo) against
the admitted Slow and Fast tables. The demo starts from synthetic Argo
measurements and runs the Rust sensor to obtain those signals.
