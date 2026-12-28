# Compose decisions, time and effects

A Sensor can expose exactly one bit to an approved recipient. Signalbook
uses that bit to count consecutive healthy and failed windows. A deadline
limits the number of observations, and a separate owner grant narrows
the actions the receiver can apply. One logical stage carries all four
obligations through plan and controller changes.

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
