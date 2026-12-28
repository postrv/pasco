/-
  One checked interface for the decision, consecutive evidence, deadline
  and independently authorized delivery. The clock binding and routing of
  declared recipients to physical principals remain host responsibilities.
-/
import Composition
import Streak
import SignalSensor

namespace Signalbook
open Canary Recovery
open SignalSensor (Contract Frame)
open StreakRule (policy root)

structure Recipe where
  recipient : String
  output : String
  failedWhen : Bool
  streak : StreakRule.Bounds
  holds : Nat
  budget : Nat
  destination : String
  actions : List Action

structure Window where
  disjoint : Bool
  cadence : Nat
  allowance : Nat

def Recipe.ticks (r : Recipe) := r.holds + 1

/-- The stage scope includes the approved policy and the physical clock.
    The host supplies the reviewed clock and sensor window metadata. -/
def Compatible (r : Recipe) (c : Contract) (w : Window) (g : Delivery.Grant) : Prop :=
  c.bindings = [(r.recipient, r.output)] ∧ c.recipient = r.recipient ∧
  c.laws.length = 1 ∧ r.recipient ≠ "owner" ∧ r.destination = r.recipient ∧
  StreakRule.Valid r.streak ∧ r.streak.maximum + r.streak.failures ≤ 65 ∧
  r.ticks ≤ 256 ∧ w.disjoint = true ∧ w.cadence = g.scope.cadence ∧
  0 < w.cadence ∧ r.ticks ≤ w.allowance ∧ r.ticks * c.fuel ≤ r.budget ∧
  .hold ∉ r.actions ∧ r.actions ≠ [] ∧ r.actions.eraseDups = r.actions ∧
  (g.permits .advance = true → .advance ∈ r.actions) ∧
  (g.permits .rollback = true → .rollback ∈ r.actions) ∧
  (g.permits .pause = true → .pause ∈ r.actions) ∧ g.permits .hold = false

instance (r : Recipe) (c : Contract) (w : Window) (g : Delivery.Grant) :
    Decidable (Compatible r c w g) := by unfold Compatible; infer_instance

def check (r : Recipe) (c : Contract) (w : Window) (g : Delivery.Grant) : Bool :=
  decide (Compatible r c w g)

variable {r : Recipe} {c : Contract} {w : Window} {g : Delivery.Grant}

theorem recipient (ok : check r c w g = true) :
    c.bindings = [(r.recipient, r.output)] ∧ c.recipient = r.destination ∧
    r.destination ≠ "owner" := by
  have h : Compatible r c w g := of_decide_eq_true ok
  obtain ⟨slots, sensor, _, external, dest, _⟩ := h
  exact ⟨slots, sensor.trans dest.symm, fun h => external (dest.symm.trans h)⟩

/-- Exactly one released bit. Invalid arity is excluded by the link. -/
def interpret (r : Recipe) : Bucket.Bits → Signal
  | [bit] => if bit = r.failedWhen then .failed else .healthy
  | _ => .inconclusive

theorem one_bit (ok : check r c w g = true) (f : Frame c) :
    f.released = none ∨ ∃ b, f.released = some [b] := by
  have compatible : Compatible r c w g := of_decide_eq_true ok
  have len := compatible.2.2.1
  rw [SignalSensor.Frame.agrees]
  cases f.sample with
  | none => exact .inl rfl
  | some x =>
    have one : (c.law x).length = 1 := by simp [SignalSensor.Contract.law, len]
    cases h : c.law x with
    | nil => simp [h] at one
    | cons bit rest =>
      simp [h] at one
      exact .inr ⟨bit, by simp [h, one]⟩

abbrev Selector (r : Recipe) := Monitor.Selector (policy r.streak) (root r.holds)

def schedule (r : Recipe) (select : Selector r) (fs : List (Frame c)) :=
  Monitor.schedule select (interpret r) [] (fs.map Frame.released)

private theorem length_schedule (r : Recipe) (select : Selector r) (fs : List (Frame c)) :
    (schedule r select fs).length = fs.length := by
  suffices ∀ prior, (Monitor.schedule select (interpret r) prior
    (fs.map Frame.released)).length = fs.length from this []
  induction fs with
  | nil => exact fun _ => rfl
  | cons _ _ ih => intro prior; simp [Monitor.schedule, ih]

def trace (r : Recipe) (select : Selector r) (fs : List (Frame c)) :=
  Monitor.run (root r.holds) (schedule r select fs)

/-- An adaptive selector may depend on prior releases. With the same
    public delivery attempts, observations agree all the way through the
    terminal action, silence, receiver state and acknowledgement. -/
theorem noninterference (select : Selector r) (fs gs : List (Frame c))
    (same : fs.map Frame.visible = gs.map Frame.visible)
    (grant : Delivery.Grant) (first : Nat) (events : List Delivery.Event) :
    schedule r select fs = schedule r select gs ∧
    trace r select fs = trace r select gs ∧
    Composition.deliver grant first (trace r select fs) events =
      Composition.deliver grant first (trace r select gs) events := by
  unfold trace schedule
  rw [SignalSensor.same_releases fs gs same]
  exact ⟨rfl, rfl, rfl⟩

/-- The rate bound is invariant under replacement. Charging every frame
    is conservative because the host stops at the first terminal action. -/
theorem resources (ok : check r c w g = true) (fs : List (Frame c))
    (within : fs.length ≤ r.ticks) :
    fs.length ≤ w.allowance ∧ SignalSensor.totalWork fs ≤ r.budget := by
  have h : Compatible r c w g := of_decide_eq_true ok
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, limit, cap, _⟩ := h
  exact ⟨Nat.le_trans within limit, SignalSensor.totalWork_budget fs within cap⟩

theorem narrowed (ok : check r c w g = true) {a} (permit : g.permits a = true) :
    a ∈ r.actions := by
  have h : Compatible r c w g := of_decide_eq_true ok
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, adv, back, pause, hold⟩ := h
  cases a with
  | advance => exact adv permit
  | rollback => exact back permit
  | pause => exact pause permit
  | hold => rw [hold] at permit; contradiction

/-- All the way from replaceable physical plans to the uniquely scoped
    effect. This theorem quantifies over histories and interruptions.
    Delivery progress additionally requires an uninterrupted final try. -/
theorem sound (ok : check r c w g = true) (select : Selector r)
    (fs : List (Frame c)) (enough : fs.length = r.ticks)
    (t : Nat) (events : List Delivery.Event) :
    (fs.length ≤ w.allowance ∧ SignalSensor.totalWork fs ≤ r.budget) ∧
    ∃ (past : List Signal) (x : Signal) (unused : List Signal) (i : Intent),
      (schedule r select fs).map Prod.snd = (past ++ [x]) ++ unused ∧
      past.length ≤ r.holds ∧
      StreakRule.legal r.streak (StreakRule.counts (past ++ [x])) (r.holds - past.length)
        x i.action ∧
      Composition.terminal g.scope t (trace r select fs) = some i ∧
      i.scope = g.scope ∧ i.tick = t + past.length * g.scope.cadence ∧
      let result := Delivery.drive g i Delivery.pending [] events
      Composition.deliver g t (trace r select fs) events = some result ∧
      (result.2 = [] ∨ (result.2 = [i] ∧ i.action ∈ r.actions ∧
        Delivery.authorized g i = true)) ∧
      (result.1.done = true → result.2 = [i] ∧ result.1.seen = some i) ∧
      (Delivery.authorized g i = true →
        Delivery.drive g i Delivery.pending [] (events ++ [.offer i, .ack i]) =
          (Delivery.complete i, [i])) := by
  have time : (root r.holds).2 < (schedule r select fs).length := by
    rw [length_schedule, enough]
    exact Nat.lt_succ_self _
  obtain ⟨xs, ys, tr, i, inputs, _, spent, clock, key, dur⟩ :=
    Composition.committed g.scope t (schedule r select fs) .start time
  obtain ⟨_, scope, _, _, _⟩ := Delivery.origin dur _ _ rfl rfl
  obtain ⟨past, x, h, allowed⟩ := Composition.last_rule dur
  subst xs
  simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel] at clock spent
  have once := Delivery.single_use g i events
  refine ⟨resources ok fs (Nat.le_of_eq enough), past, x, ys, i, inputs,
    Nat.le_of_succ_le_succ spent, (StreakRule.history_rule ..).mp allowed,
    key, scope, clock, by simp [Composition.deliver, trace, key], ?_,
    once.2, fun yes => Delivery.finish yes events⟩
  rcases once.1 with none | ⟨one, auth⟩
  · exact .inl none
  · exact .inr ⟨one, narrowed ok (Delivery.exact_scope auth).2.2.2.2, auth⟩

-- Shape checks alone never construct a physical sensor. The separate
-- Plan.admit premise is mandatory for every Frame, even after a swap.
private def testRecipe : Recipe :=
  ⟨"release", "pass", false, ⟨2, 3, 2⟩, 3, 800, "release", [.advance, .pause]⟩
private def testSensor : Contract :=
  ⟨ByteArray.empty, "release", [("release", "pass")], 16, 100,
   [.lit true], [.lit true], 1800, 200⟩
private def testGrant : Delivery.Grant :=
  ⟨⟨7, 2, 11, 3, 5, 1⟩, 0, 3, fun a => decide (a = .pause)⟩
private def testWindow : Window := ⟨true, 1, 4⟩

example : check testRecipe testSensor testWindow testGrant = true := by decide
example : check { testRecipe with destination := "public" }
    testSensor testWindow testGrant = false := by decide
example : check { testRecipe with budget := 799 }
    testSensor testWindow testGrant = false := by decide
example : check testRecipe testSensor { testWindow with allowance := 3 }
    testGrant = false := by decide
example : check testRecipe testSensor testWindow
    { testGrant with permits := fun a => decide (a = .rollback) } = false := by decide

/-- info: 'Signalbook.recipient' depends on axioms: [propext] -/
#guard_msgs in
#print axioms recipient
/-- info: 'Signalbook.one_bit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms one_bit
/-- info: 'Signalbook.noninterference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms noninterference
/-- info: 'Signalbook.resources' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms resources
/-- info: 'Signalbook.narrowed' depends on axioms: [propext] -/
#guard_msgs in
#print axioms narrowed
/-- info: 'Signalbook.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sound
end Signalbook
