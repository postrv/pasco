/-
  Close the gap between a schedule of admitted controllers and the durable
  terminal protocol. A logical schedule includes silence after termination.
  Its committed prefix consumes only the ticks up to the first non-hold.
-/
import Delivery

namespace Composition
open Canary Recovery
open Monitor (Policy Config Reachable Schedule)

variable {α : Type} [DecidableEq α] {m : Policy α} {root q : Config α}

/-- No authority comes from a strategy identity. The scope, public clock
    and first terminal action determine the request, even after swaps. -/
def terminal (c : Scope) (t : Nat) : Temporal.Trace → Option Intent
  | [] | none :: _ => none
  | some a :: rest =>
      if a = .hold then terminal c (t + c.cadence) rest else some ⟨c, t, a⟩

/-- Stop the host at the first decision, before delivery. The unused
    part of the schedule cannot consume another sensor window. -/
theorem committed (c : Scope) (t : Nat) (ticks : Schedule m root)
    (reach : Reachable m root q) (clock : q.2 < ticks.length) :
    ∃ (xs ys : List Signal) (tr : Temporal.Trace) (i : Intent),
      ticks.map Prod.snd = xs ++ ys ∧
      Monitor.run q ticks = tr ++ List.replicate ys.length none ∧
      xs.length ≤ q.2 + 1 ∧ i.tick = t + (xs.length - 1) * c.cadence ∧
      terminal c t (Monitor.run q ticks) = some i ∧
      Run m c (.running t q) xs tr [] (.pending i) := by
  induction ticks generalizing q t with
  | nil => exact False.elim ((Nat.not_lt_zero _) clock)
  | cons head ticks ih =>
    obtain ⟨controller, x⟩ := head
    have ok := controller.safe reach x
    simp only [List.map_cons, Monitor.run]
    by_cases h : controller.choose q x = .hold
    · rw [h] at ok ⊢
      have budget := ok
      simp [Monitor.allowed] at budget
      simp only [List.length_cons] at clock
      obtain ⟨xs, ys, tr, i, inputs, outputs, spent, time, key, dur⟩ :=
        ih (t + c.cadence) (.hold reach ok) (by simp only [Monitor.step]; omega)
      have positive : 0 < xs.length := by
        cases dur <;> simp
      simp only [Monitor.step] at spent
      refine ⟨x :: xs, ys, some .hold :: tr, i, ?_, ?_, ?_, ?_, ?_, .hold ok dur⟩
      · rw [inputs]; rfl
      · simp only [if_true, outputs, List.cons_append]
      · simp only [List.length_cons]; omega
      · rw [time, List.length_cons, Nat.add_sub_cancel,
            show xs.length = xs.length - 1 + 1 by omega, Nat.succ_mul, Nat.add_sub_cancel]
        omega
      · simpa [terminal] using key
    · refine ⟨[x], ticks.map Prod.snd, [some (controller.choose q x)],
        ⟨c, t, controller.choose q x⟩, rfl, ?_, by simp, by simp, ?_, .commit h ok .stop⟩
      · simp [h]
      · simp [h, terminal]

/-- The externally visible result includes the receiver record and the
    sender's acknowledgement, as well as any new effect. -/
def deliver (g : Delivery.Grant) (t : Nat) (tr : Temporal.Trace)
    (events : List Delivery.Event) : Option (Delivery.State × List Intent) :=
  (terminal g.scope t tr).map fun i => Delivery.drive g i Delivery.pending [] events

/-- A sufficient clock yields a unique committed intent. Any successful
    application is within the independently narrowed effect envelope.
    No retry requires a second sample or can forge completion. -/
theorem compose (g : Delivery.Grant) (t : Nat) (ticks : Schedule m root)
    (clock : root.2 < ticks.length) (events : List Delivery.Event) :
    ∃ i : Intent, terminal g.scope t (Monitor.run root ticks) = some i ∧
      i.scope = g.scope ∧ i.action ≠ .hold ∧
      (∃ n ≤ root.2, i.tick = t + n * g.scope.cadence) ∧
      let result := Delivery.drive g i Delivery.pending [] events
      deliver g t (Monitor.run root ticks) events = some result ∧
      (result.2 = [] ∨ (result.2 = [i] ∧ Delivery.authorized g i = true)) ∧
      (result.1.done = true → result.2 = [i] ∧ result.1.seen = some i) ∧
      (Delivery.authorized g i = true →
        Delivery.drive g i Delivery.pending [] (events ++ [.offer i, .ack i]) =
          (Delivery.complete i, [i])) := by
  obtain ⟨xs, ys, tr, i, _, _, spent, time, key, dur⟩ :=
    committed g.scope t ticks .start clock
  obtain ⟨_, scope, _, term, _⟩ := Delivery.origin dur _ _ rfl rfl
  have once := Delivery.single_use g i events
  exact ⟨i, key, scope, term, ⟨xs.length - 1, by omega, time⟩,
    by simp [deliver, key], once.1, once.2, fun ok => Delivery.finish ok events⟩

/-- The decision is legal at the state obtained by replaying every
    earlier hold. No post-decision input participates in the streak. -/
theorem last_rule {c : Scope} {t : Nat} {xs tr i}
    (dur : Run m c (.running t q) xs tr [] (.pending i)) :
    ∃ past x, xs = past ++ [x] ∧
      Monitor.allowed m (Monitor.carried m q past) x i.action = true := by
  induction xs generalizing t q tr with
  | nil => cases dur
  | cons x xs ih =>
    cases dur with
    | hold _ tail =>
      obtain ⟨past, y, h, ok⟩ := ih tail
      exact ⟨x :: past, y, by rw [h]; rfl, ok⟩
    | commit term ok tail =>
      obtain ⟨_, eq, _⟩ := pending_is_irrevocable tail
      rcases eq with same | impossible
      · cases same
        cases tail with
        | stop => exact ⟨[], x, rfl, ok⟩
        | ack _ done => have h := (acknowledged_is_silent done).2.1; contradiction
      · contradiction

/-- info: 'Composition.committed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms committed
/-- info: 'Composition.compose' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms compose
/-- info: 'Composition.last_rule' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms last_rule
end Composition
