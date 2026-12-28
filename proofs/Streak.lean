/-
  A consecutive-window policy shared by sensors with different thresholds.
  The owner sets the range for advancing, the rollback threshold and a
  separate hold budget. The controller supplies only a promotion threshold.
-/
import Monitor

namespace StreakRule
open Canary (Signal Action)
open Monitor (Config)

structure Bounds where
  minimum : Nat
  maximum : Nat
  failures : Nat
  deriving DecidableEq, Repr

def Valid (b : Bounds) : Prop :=
  0 < b.minimum ∧ b.minimum ≤ b.maximum ∧ 0 < b.failures

instance (b : Bounds) : Decidable (Valid b) := by unfold Valid; infer_instance

structure Counts where
  healthy : Nat
  failed : Nat
  deriving DecidableEq, Repr

def root (holds : Nat) : Config Counts := (⟨0, 0⟩, holds)

def update (s : Counts) : Signal → Counts
  | .healthy => ⟨s.healthy + 1, 0⟩
  | .failed => ⟨0, s.failed + 1⟩
  | .inconclusive => ⟨0, 0⟩

def permits (b : Bounds) (s : Counts) (x : Signal) (a : Action) : Bool :=
  match x with
  | .healthy => decide ((a = .advance ∧ b.minimum ≤ s.healthy + 1) ∨
                         (a = .hold ∧ s.healthy + 1 < b.maximum))
  | .failed => decide (a = if b.failures ≤ s.failed + 1 then .rollback else .hold)
  | .inconclusive => decide (a = .pause)

def policy (b : Bounds) : Monitor.Policy Counts := ⟨permits b, update⟩

/-- At zero remaining holds only the option to wait changes to a pause.
    A threshold reached on that same tick still takes effect. -/
def defer (remaining : Nat) : Action := if remaining = 0 then .pause else .hold

def choose (b : Bounds) (threshold : Nat) : Monitor.Controller Counts :=
  fun q x => match x with
    | .healthy => if threshold ≤ q.1.healthy + 1 then .advance else defer q.2
    | .failed => if b.failures ≤ q.1.failed + 1 then .rollback else defer q.2
    | .inconclusive => .pause

/-- Reference counts computed independently by reading the actual prefix
    backwards until its last uninterrupted run ends. -/
def counts (past : List Signal) : Counts :=
  ⟨(past.reverse.takeWhile fun x => match x with | .healthy => true | _ => false).length,
   (past.reverse.takeWhile fun x => match x with | .failed => true | _ => false).length⟩

theorem counts_append (past : List Signal) (x : Signal) :
    counts (past ++ [x]) = update (counts past) x := by
  cases x <;> simp [counts, update, List.takeWhile_cons]

theorem carried_counts (b : Bounds) (holds : Nat) (past : List Signal) :
    Monitor.carried (policy b) (root holds) past = (counts past, holds - past.length) := by
  suffices ∀ rev : List Signal, Monitor.carried (policy b) (root holds) rev.reverse =
      (counts rev.reverse, holds - rev.reverse.length) by simpa using this past.reverse
  intro rev
  induction rev with
  | nil => rfl
  | cons x xs ih =>
    rw [List.reverse_cons, counts_append]
    unfold Monitor.carried at ih ⊢
    rw [List.foldl_append, ih]
    simp [Monitor.step, policy, Nat.sub_sub]

/-- Exact action set as a function of suffix lengths including the new
    observation. The hold budget is the one before the tick. -/
def legal (b : Bounds) (now : Counts) (remaining : Nat) (x : Signal) (a : Action) : Prop :=
  match x with
  | .healthy => (a = .advance ∧ b.minimum ≤ now.healthy) ∨
                (a = defer remaining ∧ now.healthy < b.maximum)
  | .failed => a = if b.failures ≤ now.failed then .rollback else defer remaining
  | .inconclusive => a = .pause

theorem rule (b : Bounds) (q : Config Counts) (x : Signal) (a : Action) :
    Monitor.allowed (policy b) q x a = true ↔ legal b (update q.1 x) q.2 x a := by
  obtain ⟨s, t⟩ := q
  cases x with
  | failed =>
    by_cases h : b.failures ≤ s.failed + 1 <;> cases t <;> cases a <;>
      simp [Monitor.allowed, policy, permits, update, legal, defer, h]
  | healthy | inconclusive =>
    cases t <;> cases a <;> simp [Monitor.allowed, policy, permits, update, legal, defer]

/-- In particular this applies after any accepted history of holds,
    regardless of which controllers produced that history. -/
theorem history_rule (b : Bounds) (holds : Nat) (past : List Signal) (x : Signal) (a : Action) :
    Monitor.allowed (policy b) (Monitor.carried (policy b) (root holds) past) x a = true ↔
      legal b (counts (past ++ [x])) (holds - past.length) x a := by
  rw [carried_counts, rule, counts_append]

variable {b : Bounds} {threshold : Nat}

theorem choose_safe (range : b.minimum ≤ threshold ∧ threshold ≤ b.maximum)
    (q : Config Counts) (x : Signal) :
    Monitor.allowed (policy b) q x (choose b threshold q x) = true := by
  rw [rule]
  cases x with
  | healthy =>
    simp only [choose, legal, update]
    split
    · rename_i met
      exact .inl ⟨rfl, Nat.le_trans range.1 met⟩
    · rename_i short
      exact .inr ⟨rfl, Nat.lt_of_lt_of_le (Nat.lt_of_not_ge short) range.2⟩
  | failed | inconclusive => rfl

private def below : Nat → List Nat
  | 0 => []
  | n + 1 => n :: below n

private theorem mem_below {n k : Nat} : k ∈ below n ↔ k < n := by
  induction n with
  | zero => simp [below]
  | succ n ih =>
    rw [below, List.mem_cons, ih, Nat.lt_succ_iff]
    exact ⟨fun h => h.elim Nat.le_of_eq Nat.le_of_lt, Nat.eq_or_lt_of_le⟩

/-- The open nodes are fresh, one healthy streak shorter than the maximum,
    or one failed streak shorter than the rollback threshold. Include every
    budget for each node. Extra unreachable rows do not grant extra actions. -/
def rows (b : Bounds) (holds : Nat) : List (Config Counts) :=
  let nodes := (below b.maximum).map (fun n => Counts.mk n 0) ++
               (below (b.failures - 1)).map (fun n => Counts.mk 0 (n + 1))
  (below (holds + 1)).bind fun t => nodes.map (fun s => (s, t))

private theorem length_below (n : Nat) : (below n).length = n := by
  induction n with
  | zero => rfl
  | succ _ ih => simp [below, ih]

/-- Size of the conservative certificate. A search visiting only
    reachable rows can be smaller. -/
theorem rows_length (b : Bounds) (holds : Nat) :
    (rows b holds).length = (holds + 1) * (b.maximum + (b.failures - 1)) := by
  unfold rows
  have size (n : Nat) (nodes : List Counts) :
      ((below n).bind fun t => nodes.map fun s => (s, t)).length = n * nodes.length := by
    induction n with
    | zero => simp [below]
    | succ n ih => simp [below, List.bind_cons, ih, Nat.succ_mul, Nat.add_comm]
  rw [size]
  simp [length_below]

theorem mem_rows (valid : Valid b) (q : Config Counts) (holds : Nat) :
    q ∈ rows b holds ↔ q.2 ≤ holds ∧ q.1.healthy < b.maximum ∧
      q.1.failed < b.failures ∧ (q.1.healthy = 0 ∨ q.1.failed = 0) := by
  obtain ⟨⟨a, f⟩, t⟩ := q
  unfold Valid at valid
  cases f <;> simp [rows, List.mem_bind, List.mem_map, mem_below, and_assoc, and_left_comm, and_comm,
    Nat.lt_succ_iff, valid.2.2]
  intro _
  constructor
  · rintro ⟨rfl, h⟩
    exact ⟨Nat.lt_of_lt_of_le valid.1 valid.2.1, rfl, Nat.add_lt_of_lt_sub h⟩
  · rintro ⟨_, rfl, h⟩
    exact ⟨rfl, Nat.lt_sub_of_add_lt h⟩

private theorem hold_closed (valid : Valid b) (holds : Nat) (q : Config Counts)
    (mem : q ∈ rows b holds) (x : Signal)
    (hold : Monitor.allowed (policy b) q x .hold = true) :
    Monitor.step (policy b) q x ∈ rows b holds := by
  rw [mem_rows valid] at mem ⊢
  have time := Nat.le_trans (Nat.sub_le q.2 1) mem.1
  cases x with
  | healthy =>
    simp [Monitor.allowed, permits, policy] at hold
    simp [Monitor.step, policy, update]
    exact ⟨time, hold.2, valid.2.2⟩
  | failed =>
    by_cases bad : b.failures ≤ q.1.failed + 1
    · simp [Monitor.allowed, permits, policy, bad] at hold
    · simp [Monitor.step, policy, update]
      exact ⟨time, Nat.lt_of_lt_of_le valid.1 valid.2.1, Nat.lt_of_not_ge bad⟩
  | inconclusive => simp [Monitor.allowed, permits, policy] at hold

theorem checked (holds : Nat) (valid : Valid b)
    (range : b.minimum ≤ threshold ∧ threshold ≤ b.maximum) :
    Monitor.check (policy b) (root holds) (choose b threshold) (rows b holds) = true := by
  simp only [Monitor.check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · rw [mem_rows valid]
    exact ⟨Nat.le_refl _, Nat.lt_of_lt_of_le valid.1 valid.2.1, valid.2.2, .inl rfl⟩
  · intro q mem x _
    refine ⟨choose_safe range q x, ?_⟩
    cases h : Monitor.allowed (policy b) q x .hold with
    | false => rfl
    | true => simp [hold_closed valid holds q mem x h]

/-- Use this certificate directly with Monitor.replace_controller.
    Every in-range threshold shares the same closure, including its
    predecessor's optional holds and deadline states. -/
def admitted (b : Bounds) (holds threshold : Nat) (valid : Valid b)
    (range : b.minimum ≤ threshold ∧ threshold ≤ b.maximum) :
    Monitor.Admitted (policy b) (root holds) :=
  ⟨choose b threshold, rows b holds, checked holds valid range⟩

/-- A hold-only prefix cannot have passed either mandatory threshold.
    The host computes its final streak from the observations. -/
theorem open_counts (valid : Valid b) (holds : Nat) (past : List Signal)
    (ok : Monitor.accepts (policy b) (root holds) past
      (List.replicate past.length (some .hold)) = true) :
    (counts past).healthy < b.maximum ∧ (counts past).failed < b.failures ∧
      ((counts past).healthy = 0 ∨ (counts past).failed = 0) := by
  have reach := (Monitor.resume _ _ _ [] [] ok).1
  let c := admitted b holds b.minimum valid ⟨Nat.le_refl _, valid.2.1⟩
  have bound := (mem_rows valid _ holds).mp (c.covers reach)
  rw [carried_counts] at bound
  exact bound.2

private def execute (b : Bounds) (threshold : Nat) (q : Config Counts) :
    List Signal → Temporal.Trace
  | [] => []
  | x :: xs =>
    let a := choose b threshold q x
    some a :: if a = .hold then execute b threshold (Monitor.step (policy b) q x) xs
              else List.replicate xs.length none

/-- Executable oracle for a fixed promotion threshold. Inputs outside the
    well-formed bounds and threshold interval confer no admission. -/
def run (b : Bounds) (threshold holds : Nat) (xs : List Signal) : Temporal.Trace :=
  execute b threshold (root holds) xs

theorem run_eq (valid : Valid b) (range : b.minimum ≤ threshold ∧ threshold ≤ b.maximum)
    (holds : Nat) (xs : List Signal) :
    run b threshold holds xs = Monitor.run (root holds)
      (xs.map fun x => (admitted b holds threshold valid range, x)) := by
  suffices ∀ q, execute b threshold q xs = Monitor.run q
      (xs.map fun x => (admitted b holds threshold valid range, x)) from this _
  induction xs with
  | nil => exact fun _ => rfl
  | cons x xs ih =>
    intro q
    simp only [execute, List.map_cons, Monitor.run, admitted, List.length_map]
    split
    · exact congrArg (List.cons _) (ih _)
    · rfl

theorem run_safe (valid : Valid b) (range : b.minimum ≤ threshold ∧ threshold ≤ b.maximum)
    (holds : Nat) (xs : List Signal) :
    Monitor.accepts (policy b) (root holds) xs (run b threshold holds xs) = true := by
  rw [run_eq valid range]
  have h := Monitor.monitor_hot_swap_sound (.start : Monitor.Reachable (policy b)
    (root holds) (root holds)) (xs.map fun x => (admitted b holds threshold valid range, x))
  simpa [List.map_map, Function.comp_def] using h

section Regression
private def owner : Bounds := ⟨2, 4, 3⟩

example : ¬ Valid ⟨0, 2, 3⟩ := by decide
example : ¬ Valid ⟨3, 2, 3⟩ := by decide
example : ¬ Valid ⟨2, 4, 0⟩ := by decide

-- A tie with the deadline acts immediately. Missing observations pause.
example : run owner 2 1 [.healthy, .healthy, .failed] =
    [some .hold, some .advance, none] := by decide
example : run owner 4 1 [.healthy, .healthy] = [some .hold, some .pause] := by decide
example : run owner 4 2 [.failed, .failed, .failed] =
    [some .hold, some .hold, some .rollback] := by decide
example : run owner 3 4 [.healthy, .inconclusive, .healthy] =
    [some .hold, some .pause, none] := by decide
example : run ⟨1, 1, 1⟩ 1 0 [.healthy] = [some .advance] := by decide
example : run ⟨1, 1, 1⟩ 1 0 [.failed] = [some .rollback] := by decide

-- Both counters reset on opposite evidence.
example : counts [.failed, .failed, .healthy, .failed] = ⟨0, 1⟩ := by decide
example : counts [.healthy, .failed, .healthy] = ⟨1, 0⟩ := by decide
example : Monitor.check (policy owner) (root 4) (choose owner 1) (rows owner 4) = false :=
  by decide
example : Monitor.check (policy owner) (root 4) (choose owner 5) (rows owner 4) = false :=
  by decide
end Regression

/-- info: 'StreakRule.counts_append' depends on axioms: [propext] -/
#guard_msgs in
#print axioms counts_append
/-- info: 'StreakRule.carried_counts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms carried_counts
/-- info: 'StreakRule.rule' depends on axioms: [propext] -/
#guard_msgs in
#print axioms rule
/-- info: 'StreakRule.history_rule' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms history_rule
/-- info: 'StreakRule.choose_safe' depends on axioms: [propext] -/
#guard_msgs in
#print axioms choose_safe
/-- info: 'StreakRule.rows_length' depends on axioms: [propext] -/
#guard_msgs in
#print axioms rows_length
/-- info: 'StreakRule.mem_rows' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms mem_rows
/-- info: 'StreakRule.checked' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms checked
/-- info: 'StreakRule.open_counts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms open_counts
/-- info: 'StreakRule.run_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms run_eq
/-- info: 'StreakRule.run_safe' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms run_safe

end StreakRule
