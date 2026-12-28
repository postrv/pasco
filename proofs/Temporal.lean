/-
  One canary stage on a public clock. The owner keeps the streak and the
  remaining allowance of holds. A strategy change can replace neither.
  Each tick has a trace position, including silence after termination.
-/
import Canary
import Decision

namespace Temporal
open Canary

abbrev Strategy := {n : Nat // valid n}

structure Tick where
  swaps : List Strategy
  reading : Option Signal

def Tick.signal (t : Tick) := t.reading.getD .inconclusive

abbrev Trace := List (Option Action)

/-- On the last tick an optional hold becomes a pause. A mandatory
    rollback or advance always takes priority over the deadline. -/
def allowed (s : Streak) (holds : Nat) (x : Signal) (a : Action) : Bool :=
  if a = .hold then decide (0 < holds) && permits s x .hold
  else permits s x a || (decide (a = .pause ∧ holds = 0) && permits s x .hold)

/-- Owner-side monitor. Read observations in order, ignoring swaps.
    No missing trace entries, extra entries or post-terminal actions. -/
def accepts (s : Streak) (holds : Nat) : List Tick → Trace → Bool
  | [], [] => true
  | t :: ts, some a :: rest =>
      allowed s holds t.signal a &&
        if a = .hold then accepts (update s t.signal) (holds - 1) ts rest
        else decide (rest = List.replicate ts.length none)
  | _, _ => false

def propose (s : Streak) (holds : Nat) (p : Strategy) (x : Signal) : Action :=
  let a := choose p.val s x
  if a = .hold ∧ holds = 0 then .pause else a

/-- A finite sequence of approved swaps can precede each reading. Only
    the threshold changes. Every tick advances the public clock. -/
def run (s : Streak) (holds : Nat) (p : Strategy) : List Tick → Trace
  | [] => []
  | t :: ts =>
      let next := t.swaps.foldl (fun _ new => new) p
      let a := propose s holds next t.signal
      some a :: if a = .hold then run (update s t.signal) (holds - 1) next ts
                else List.replicate ts.length none

theorem proposal_allowed (s : Streak) (holds : Nat) (p : Strategy) (x : Signal) :
    allowed s holds x (propose s holds p x) = true := by
  have ok := local_rule p.val p.property s x
  cases he : choose p.val s x <;> cases holds <;>
    simp [he, allowed, propose] at ok ⊢ <;> simp [ok]

theorem safety (s : Streak) (holds : Nat) (p : Strategy) (ts : List Tick) :
    accepts s holds ts (run s holds p ts) = true := by
  induction ts generalizing s holds p with
  | nil => rfl
  | cons t ts ih =>
    rw [run]
    simp only [accepts, proposal_allowed, Bool.true_and]
    split <;> simp [ih]

def carried (s : Streak) (past : List Tick) : Streak :=
  past.foldl (fun old t => update old t.signal) s

/-- Exact restart rule for an open stage. The prefix may have been
    produced by any controller. Reconstruct the monitor from public
    signals and subtract every spent hold, including before a code rollback. -/
theorem resume (s : Streak) (holds : Nat) (past future : List Tick) (tr : Trace)
    (openStage : accepts s holds past (List.replicate past.length (some .hold)) = true) :
    accepts s holds (past ++ future) (List.replicate past.length (some .hold) ++ tr) =
      accepts (carried s past) (holds - past.length) future tr := by
  induction past generalizing s holds with
  | nil => rfl
  | cons t past ih =>
    simp only [List.length_cons, List.replicate_succ, accepts, if_true, Bool.and_eq_true]
      at openStage
    simp only [List.cons_append, List.length_cons, List.replicate_succ, accepts,
      openStage.1, Bool.true_and, if_true]
    rw [show holds - (past.length + 1) = holds - 1 - past.length by omega]
    exact ih _ _ openStage.2

theorem replace_controller (s : Streak) (holds : Nat) (past future : List Tick)
    (openStage : accepts s holds past (List.replicate past.length (some .hold)) = true)
    (new : Strategy) :
    accepts s holds (past ++ future)
      (List.replicate past.length (some .hold) ++
        run (carried s past) (holds - past.length) new future) = true := by
  rw [resume _ _ _ _ _ openStage]
  exact safety ..

/-- Every accepted trace with enough clock ticks contains exactly one
    terminal action, preceded by at most the owner's allowance of holds.
    This applies even to strategies outside the threshold family. -/
theorem bounded_progress (s : Streak) (holds : Nat) (ts : List Tick) (tr : Trace)
    (ok : accepts s holds ts tr = true) (time : holds < ts.length) :
    ∃ (n : Nat) (a : Action), n ≤ holds ∧ a ≠ .hold ∧
      tr = List.replicate n (some .hold) ++
            some a :: List.replicate (ts.length - (n + 1)) none := by
  induction ts generalizing s holds tr with
  | nil => exact False.elim ((Nat.not_lt_zero _) time)
  | cons t ts ih =>
    cases tr with
    | nil => contradiction
    | cons entry rest =>
      cases entry with
      | none => contradiction
      | some a =>
        simp only [accepts, Bool.and_eq_true, List.length_cons] at ok time ⊢
        by_cases h : a = .hold
        · subst a
          have authorized := ok.1
          simp [allowed] at authorized
          obtain ⟨n, b, bound, final, tail⟩ := ih (update s t.signal) (holds - 1) rest
            (by simpa using ok.2) (by omega)
          refine ⟨n + 1, b, by omega, final, ?_⟩
          rw [tail, List.replicate_succ, show ts.length + 1 - (n + 1 + 1) =
            ts.length - (n + 1) by omega]
          rfl
        · refine ⟨0, a, Nat.zero_le _, h, ?_⟩
          have tail : rest = List.replicate ts.length none := by simpa [h] using ok.2
          simp [tail]

-- Even on the deadline, swaps between two failures preserve rollback.
theorem two_failures (p : Strategy) (holds : Nat) (before between : List Strategy) :
    run fresh (holds + 1) p [⟨before, some .failed⟩, ⟨between, some .failed⟩] =
      [some .hold, some .rollback] := by
  simp [run, propose, Tick.signal, choose, fresh, update]

theorem missing (s : Streak) (holds : Nat) (p : Strategy) (swaps : List Strategy)
    (ts : List Tick) :
    run s holds p (⟨swaps, none⟩ :: ts) = some .pause :: List.replicate ts.length none := by
  rfl

section Disclosure
open Bucket

abbrev Measurement (Input : Type) := Input → Bits

/-- Two independent conditions for each replacement of the measurement
    algorithm. The owner's law and observation grant stay fixed. -/
structure Sensor {Input : Type} (observe law : Measurement Input) where
  read : Measurement Input
  agrees : ∀ x, read x = law x
  permitted : ∀ x y, observe x = observe y → read x = read y

/-- Instantiate a sensor with an actual checked decision domain. -/
def checkedSensor (M : Nat) (atoms : List Atom) (d : Domain)
    (ok : checkDomain atoms d = true) :
    Sensor (fun x : Window M => (row d (windowCounts x)).view)
           (fun x => (row d (windowCounts x)).law) where
  read := fun x => (row d (windowCounts x)).plan
  agrees := by
    obtain ⟨_, proof⟩ := checkDomain_sound atoms d ok M
    exact fun x => (proof x).1.symm
  permitted := partition_refinement atoms d ok

variable {Input : Type} {observe law : Measurement Input}

structure Frame {Input : Type} (observe law : Measurement Input) where
  swaps : List Strategy
  sensor : Sensor observe law
  sample : Option Input

def visible (f : Frame observe law) : Option Bits := f.sample.map observe

/-- The recipient is allowed to know the swap schedule, whether a
    measurement arrived, and the authorized decision views. -/
def authorized (f : Frame observe law) : List Strategy × Option Bits :=
  (f.swaps, visible f)

def tick (interpret : Bits → Signal) (f : Frame observe law) : Tick :=
  ⟨f.swaps, (f.sample.map f.sensor.read).map interpret⟩

theorem same_tick (interpret : Bits → Signal) (f g : Frame observe law)
    (same : authorized f = authorized g) : tick interpret f = tick interpret g := by
  obtain ⟨swaps, inputs⟩ := Prod.mk.inj same
  unfold visible at inputs
  unfold tick
  rw [swaps]
  cases hf : f.sample <;> cases hg : g.sample <;> simp [hf, hg] at inputs ⊢
  rename_i x y
  rw [f.sensor.permitted x y inputs, f.sensor.agrees y, g.sensor.agrees y]

/-- The raw data and admitted sensor may differ on every tick, even
    independently between runs. Public strategy updates must agree. -/
theorem trace_noninterference (interpret : Bits → Signal)
    (s : Streak) (holds : Nat) (p : Strategy) (fs gs : List (Frame observe law))
    (same : fs.map authorized = gs.map authorized) :
    run s holds p (fs.map (tick interpret)) = run s holds p (gs.map (tick interpret)) := by
  apply congrArg (run s holds p)
  induction fs generalizing gs with
  | nil => cases gs <;> simp_all
  | cons f fs ih =>
    cases gs with
    | nil => contradiction
    | cons g gs =>
      simp only [List.map_cons, List.cons.injEq] at same ⊢
      exact ⟨same_tick interpret f g same.1, ih gs same.2⟩

/-- A second deployment option. Replace all supplied swaps by a fixed
    selector of the previous authorized outcomes, most recent first.
    The selector cannot inspect this tick's sample or sensor identity. -/
abbrev Selector := List (Option Bits) → List Strategy

def schedule (select : Selector) (prior : List (Option Bits)) :
    List (Frame observe law) → List (Frame observe law)
  | [] => []
  | f :: fs => { f with swaps := select prior } :: schedule select (visible f :: prior) fs

theorem schedule_noninterference (select : Selector) (fs gs : List (Frame observe law))
    (same : fs.map visible = gs.map visible) :
    ∀ prior, (schedule select prior fs).map authorized =
      (schedule select prior gs).map authorized := by
  induction fs generalizing gs with
  | nil => cases gs <;> simp_all
  | cons f fs ih =>
    cases gs with
    | nil => contradiction
    | cons g gs =>
      intro prior
      simp only [List.map_cons, List.cons.injEq] at same
      simp only [schedule, List.map_cons, List.cons.injEq]
      constructor
      · exact congrArg (Prod.mk (select prior)) same.1
      · rw [same.1]
        exact ih gs same.2 _

/-- If strategy selection is itself restricted, equal public inputs
    suffice. No separate equality assumption on replacements is needed. -/
theorem adaptive_noninterference (select : Selector) (interpret : Bits → Signal)
    (s : Streak) (holds : Nat) (p : Strategy) (fs gs : List (Frame observe law))
    (same : fs.map visible = gs.map visible) :
    run s holds p ((schedule select [] fs).map (tick interpret)) =
    run s holds p ((schedule select [] gs).map (tick interpret)) :=
  trace_noninterference _ _ _ _ _ _ (schedule_noninterference select fs gs same [])

end Disclosure

def fast : Strategy := ⟨3, by unfold valid; omega⟩
def slow : Strategy := ⟨5, by unfold valid; omega⟩

-- Same observations and swap timing. Only the selected strategy varies.
def secretChoice (secret : Bool) : List Tick :=
  [⟨[], some .healthy⟩, ⟨[], some .healthy⟩, ⟨[if secret then fast else slow], some .healthy⟩]

theorem choice_discloses :
    (secretChoice false).map Tick.reading = (secretChoice true).map Tick.reading ∧
    (∀ b, accepts fresh 4 (secretChoice b) (run fresh 4 slow (secretChoice b)) = true) ∧
    run fresh 4 slow (secretChoice false) ≠ run fresh 4 slow (secretChoice true) :=
  ⟨rfl, fun _ => safety .., by decide⟩

section Regression

private def good : Tick := ⟨[], some .healthy⟩
private def bad : Tick := ⟨[], some .failed⟩

-- Alternating results must eventually pause, even with another sample
-- available. A fifth healthy window instead forces promotion.
example : run fresh 3 fast [good, bad, good, bad, good] =
    [some .hold, some .hold, some .hold, some .pause, none] := by decide
example : run fresh 4 slow (List.replicate 5 good) =
    [some .hold, some .hold, some .hold, some .hold, some .advance] := by decide

-- A reset, an extra hold, and any emission after termination are illegal.
example : accepts fresh 3 [bad, ⟨[fast], some .failed⟩] [some .hold, some .hold] = false :=
  by decide
example : accepts fresh 0 [good] [some .hold] = false := by decide
example : accepts fresh 2 [⟨[], none⟩, good] [some .pause, some .hold] = false := by decide
example : accepts fresh 2 [⟨[], none⟩, good] [some .pause] = false := by decide

end Regression

/-- info: 'Temporal.checkedSensor' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms checkedSensor
/-- info: 'Temporal.trace_noninterference' depends on axioms: [propext] -/
#guard_msgs in
#print axioms trace_noninterference
/-- info: 'Temporal.adaptive_noninterference' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms adaptive_noninterference
/-- info: 'Temporal.choice_discloses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms choice_discloses
/-- info: 'Temporal.safety' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms safety
/-- info: 'Temporal.resume' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms resume
/-- info: 'Temporal.replace_controller' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms replace_controller
/-- info: 'Temporal.bounded_progress' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms bounded_progress
/-- info: 'Temporal.two_failures' depends on axioms: [propext] -/
#guard_msgs in
#print axioms two_failures
/-- info: 'Temporal.missing' does not depend on any axioms -/
#guard_msgs in
#print axioms missing
end Temporal
