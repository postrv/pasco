/-
  A finite certificate for all future controller swaps. Every open row
  belongs to the owner. Closing the rows under the owner's possible holds
  includes states a different strategy could have left behind, even when
  the proposed controller would always have stopped sooner.
-/
import Temporal

namespace Monitor
open Canary

/-- A node may encode a tuple of owner counters. A hold takes exactly one
    deterministic edge. Every other action ends this stage. -/
structure Policy (α : Type) where
  permits : α → Signal → Action → Bool
  update : α → Signal → α

/-- Monitor node and unspent holds. Controllers have no private memory. -/
abbrev Config (α : Type) := α × Nat
abbrev Controller (α : Type) := Config α → Signal → Action

variable {α : Type}

/-- The deadline replaces a permitted hold with a pause. It never
    overrides a mandatory advance or rollback. -/
def allowed (m : Policy α) (q : Config α) (x : Signal) (a : Action) : Bool :=
  if a = .hold then decide (0 < q.2) && m.permits q.1 x .hold
  else m.permits q.1 x a || (decide (a = .pause ∧ q.2 = 0) && m.permits q.1 x .hold)

def step (m : Policy α) (q : Config α) (x : Signal) : Config α :=
  (m.update q.1 x, q.2 - 1)

/-- Owner acceptance, independent of both the controller and its proof. -/
def accepts (m : Policy α) (q : Config α) : List Signal → Temporal.Trace → Bool
  | [], [] => true
  | x :: xs, some a :: rest =>
      allowed m q x a &&
        if a = .hold then accepts m (step m q x) xs rest
        else decide (rest = List.replicate xs.length none)
  | _, _ => false

/-- Open histories include every prefix of permitted holds. -/
inductive Reachable (m : Policy α) (root : Config α) : Config α → Prop
  | start : Reachable m root root
  | hold {q x} : Reachable m root q → allowed m q x .hold = true →
      Reachable m root (step m q x)

def signals : List Signal := [.healthy, .failed, .inconclusive]

private theorem complete (x : Signal) : x ∈ signals := by
  cases x <;> simp [signals]

section Certificates
variable [DecidableEq α]

/-- Check the finite set produced by a traversal. Extra safe rows are
    harmless. Truncation is never evidence of closure. The successor
    obligation is independent of the action selected by the controller. -/
def check (m : Policy α) (root : Config α) (c : Controller α) (rows : List (Config α)) : Bool :=
  decide (root ∈ rows) && rows.all fun q => signals.all fun x =>
    allowed m q x (c q x) &&
      (!allowed m q x .hold || decide (step m q x ∈ rows))

structure Admitted (m : Policy α) (root : Config α) where
  choose : Controller α
  rows : List (Config α)
  checked : check m root choose rows = true

variable {m : Policy α} {root q : Config α}

private theorem Admitted.row (c : Admitted m root) (mem : q ∈ c.rows) (x : Signal) :
    allowed m q x (c.choose q x) = true ∧
      (allowed m q x .hold = true → step m q x ∈ c.rows) := by
  have closed := c.checked
  simp only [check, Bool.and_eq_true] at closed
  have h := List.all_eq_true.mp (List.all_eq_true.mp closed.2 q mem) x (complete x)
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1, fun hold => by simpa [hold] using h.2⟩

theorem Admitted.covers (c : Admitted m root) (reach : Reachable m root q) : q ∈ c.rows := by
  induction reach with
  | start =>
    have closed := c.checked
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at closed
    exact closed.1
  | hold _ hold ih => exact (c.row ih _).2 hold

theorem Admitted.safe (c : Admitted m root) (reach : Reachable m root q) (x : Signal) :
    allowed m q x (c.choose q x) = true :=
  (c.row (c.covers reach) x).1

/-- Only the last controller selected before a tick is relevant. Each
    pair can use a different controller and a different closure proof. -/
abbrev Schedule (m : Policy α) (root : Config α) := List (Admitted m root × Signal)

def run (q : Config α) : Schedule m root → Temporal.Trace
  | [] => []
  | (c, x) :: rest =>
      let a := c.choose q x
      some a :: if a = .hold then run (step m q x) rest
                else List.replicate rest.length none

theorem monitor_hot_swap_sound (reach : Reachable m root q) (ticks : Schedule m root) :
    accepts m q (ticks.map Prod.snd) (run q ticks) = true := by
  induction ticks generalizing q with
  | nil => rfl
  | cons head rest ih =>
    obtain ⟨c, x⟩ := head
    have ok := c.safe reach x
    simp only [List.map_cons, run, accepts, ok, Bool.true_and, List.length_map]
    split
    · rename_i hold
      rw [hold] at ok
      exact ih (.hold reach ok)
    · simp

end Certificates

def carried (m : Policy α) (root : Config α) (past : List Signal) : Config α :=
  past.foldl (step m) root

/-- An open history may predate all currently installed controllers.
    Replaying its holds recovers the exact row, including the deadline. -/
theorem resume (m : Policy α) (root : Config α) (past future : List Signal)
    (tr : Temporal.Trace)
    (openStage : accepts m root past (List.replicate past.length (some .hold)) = true) :
    Reachable m root (carried m root past) ∧
    accepts m root (past ++ future) (List.replicate past.length (some .hold) ++ tr) =
      accepts m (carried m root past) future tr := by
  suffices ∀ q, Reachable m root q →
      accepts m q past (List.replicate past.length (some .hold)) = true →
      Reachable m root (carried m q past) ∧
      accepts m q (past ++ future) (List.replicate past.length (some .hold) ++ tr) =
        accepts m (carried m q past) future tr from this root .start openStage
  clear openStage
  induction past with
  | nil => exact fun _ reach _ => ⟨reach, rfl⟩
  | cons x xs ih =>
    intro q reach holds
    simp only [List.length_cons, List.replicate_succ, accepts, if_true, Bool.and_eq_true] at holds
    simp only [List.length_cons, List.replicate_succ, List.cons_append, accepts, if_true,
      holds.1, Bool.true_and]
    exact ih (step m q x) (.hold reach holds.1) holds.2

theorem replace_controller [DecidableEq α] (m : Policy α) (root : Config α)
    (past : List Signal) (future : Schedule m root)
    (openStage : accepts m root past (List.replicate past.length (some .hold)) = true) :
    accepts m root (past ++ future.map Prod.snd)
      (List.replicate past.length (some .hold) ++ run (carried m root past) future) = true := by
  obtain ⟨reach, eq⟩ := resume m root past (future.map Prod.snd)
    (run (carried m root past) future) openStage
  rw [eq]
  exact monitor_hot_swap_sound reach future

/-- Progress is a consequence of the monitor itself. Each remaining
    hold buys one tick, even when controllers alternate at every tick. -/
theorem bounded_progress (m : Policy α) (q : Config α) (xs : List Signal) (tr : Temporal.Trace)
    (ok : accepts m q xs tr = true) (time : q.2 < xs.length) :
    ∃ (n : Nat) (a : Action), n ≤ q.2 ∧ a ≠ .hold ∧
      tr = List.replicate n (some .hold) ++
            some a :: List.replicate (xs.length - (n + 1)) none := by
  induction xs generalizing q tr with
  | nil => exact False.elim ((Nat.not_lt_zero _) time)
  | cons x xs ih =>
    match tr with
    | [] | none :: _ => contradiction
    | some a :: rest =>
      simp only [accepts, Bool.and_eq_true, List.length_cons] at ok time ⊢
      by_cases h : a = .hold
      · subst a
        have authorized := ok.1
        simp [allowed] at authorized
        obtain ⟨n, b, bound, final, tail⟩ := ih (step m q x) rest
          (by simpa using ok.2) (by simp only [step]; omega)
        simp only [step] at bound
        refine ⟨n + 1, b, by omega, final, ?_⟩
        rw [tail, List.replicate_succ, show xs.length + 1 - (n + 1 + 1) =
          xs.length - (n + 1) by omega]
        rfl
      · refine ⟨0, a, Nat.zero_le _, h, ?_⟩
        have tail : rest = List.replicate xs.length none := by simpa [h] using ok.2
        simp [tail]

section Disclosure
open Bucket

/-- A fixed selector sees only previous released bits and public absence,
    most recent first. The monitor and the sensor belong to one recipient. -/
abbrev Selector [DecidableEq α] (m : Policy α) (root : Config α) :=
  List (Option Bits) → Admitted m root

variable [DecidableEq α] {m : Policy α} {root : Config α}
variable {Input : Type} {observe law : Temporal.Measurement Input}

def released (f : Temporal.Frame observe law) : Option Bits :=
  f.sample.map f.sensor.read

def schedule (select : Selector m root) (interpret : Bits → Signal)
    (prior : List (Option Bits)) : List (Option Bits) → Schedule m root
  | [] => []
  | bits :: rest =>
      (select prior, (bits.map interpret).getD .inconclusive) ::
        schedule select interpret (bits :: prior) rest

private theorem same_releases (fs gs : List (Temporal.Frame observe law))
    (same : fs.map Temporal.visible = gs.map Temporal.visible) :
    fs.map released = gs.map released := by
  induction fs generalizing gs with
  | nil => cases gs <;> simp_all
  | cons f fs ih =>
    cases gs with
    | nil => contradiction
    | cons g gs =>
      simp only [List.map_cons, List.cons.injEq] at same ⊢
      refine ⟨?_, ih gs same.2⟩
      have views := same.1
      unfold Temporal.visible at views
      unfold released
      cases hf : f.sample <;> cases hg : g.sample <;> simp [hf, hg] at views ⊢
      rename_i x y
      rw [f.sensor.permitted x y views, f.sensor.agrees y, g.sensor.agrees y]

/-- Sensor implementations may differ on every tick. With a fixed public
    selector and identical authorized views and arrival history, controller
    choices and the entire action trace including silence coincide. -/
theorem adaptive_noninterference (select : Selector m root) (interpret : Bits → Signal)
    (fs gs : List (Temporal.Frame observe law))
    (same : fs.map Temporal.visible = gs.map Temporal.visible) :
    let left := schedule select interpret [] (fs.map released)
    let right := schedule select interpret [] (gs.map released)
    left = right ∧ run root left = run root right := by
  rw [same_releases fs gs same]
  exact ⟨rfl, rfl⟩

end Disclosure

/-- The original canary is one instance of this owner relation. -/
def canary : Policy Streak := ⟨Canary.permits, Canary.update⟩

theorem canary_allowed (s : Streak) (holds : Nat) (x : Signal) (a : Action) :
    allowed canary (s, holds) x a = Temporal.allowed s holds x a := rfl

theorem canary_accepts (s : Streak) (holds : Nat) (ts : List Temporal.Tick) (tr : Temporal.Trace) :
    accepts canary (s, holds) (ts.map Temporal.Tick.signal) tr = Temporal.accepts s holds ts tr := by
  induction ts generalizing s holds tr with
  | nil => cases tr <;> rfl
  | cons t ts ih =>
    match tr with
    | [] | none :: _ => rfl
    | some a :: rest =>
      simp only [List.map_cons, accepts, Temporal.accepts, canary_allowed, List.length_map]
      split
      · exact congrArg (fun b => Temporal.allowed s holds t.signal a && b)
          (ih (update s t.signal) (holds - 1) rest)
      · rfl

section Regression

-- From the first node either pause immediately or hold once. The next
-- observation then requires rollback, including on the deadline.
private def examplePolicy : Policy Bool :=
  ⟨fun next _ a => if next then decide (a = .rollback)
                    else decide (a = .hold ∨ a = .pause), fun _ _ => true⟩

private def early : Controller Bool := fun q _ => if q.1 then .rollback else .pause
private def late : Controller Bool := fun q _ => if q.1 then .rollback else .hold
private def forgetful : Controller Bool := fun _ _ => .pause
private def start : Config Bool := (false, 1)
private def certificate := [start, (true, 0)]

-- The early strategy never visits the second row when run alone.
-- Omitting the row or failing the inherited rollback both block admission.
example : check examplePolicy start early [start] = false := by decide
example : check examplePolicy start forgetful certificate = false := by decide
example : check examplePolicy start late [(true, 0)] = false := by decide
example : check examplePolicy (false, 0) late [(false, 0)] = false := by decide
example : check examplePolicy (false, 0) early [(false, 0)] = true := by decide

-- A forbidden action on the final signal alone is still a violation.
example : check examplePolicy start
    (fun q x => match x with | .inconclusive => .advance | _ => early q x)
    certificate = false := by decide
example : accepts examplePolicy start [.healthy, .healthy] [some .pause, some .rollback] =
    false := by decide
example : accepts examplePolicy start [.healthy, .healthy] [some .pause] = false := by decide
example : accepts canary (fresh, 1) [.failed, .failed] [some .hold, some .hold] = false :=
  by decide
example : accepts canary (fresh, 1) [.failed, .failed] [some .hold, some .rollback] = true :=
  by decide

private def first : Admitted examplePolicy start := ⟨late, certificate, by decide⟩
private def second : Admitted examplePolicy start := ⟨early, certificate.reverse, by decide⟩

example : run start [(first, .failed), (second, .failed), (first, .healthy)] =
    [some .hold, some .rollback, none] := by decide

end Regression

/-- info: 'Monitor.Admitted.covers' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Admitted.covers
/-- info: 'Monitor.Admitted.safe' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Admitted.safe
/-- info: 'Monitor.monitor_hot_swap_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms monitor_hot_swap_sound
/-- info: 'Monitor.resume' depends on axioms: [propext] -/
#guard_msgs in
#print axioms resume
/-- info: 'Monitor.replace_controller' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms replace_controller
/-- info: 'Monitor.bounded_progress' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms bounded_progress
/-- info: 'Monitor.adaptive_noninterference' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms adaptive_noninterference
/-- info: 'Monitor.canary_accepts' depends on axioms: [propext] -/
#guard_msgs in
#print axioms canary_accepts

end Monitor
