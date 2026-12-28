/-
  Counterexample-guided action tables and stable selection. Each cell is a
  node, signal and deadline class. The owner fixes one mask per reachable
  cell. The order of first occurrences can be the monitor's BFS order.
-/
import Std

namespace Search

section Repair
variable {Cell Action : Type}

abbrev Table (Cell Action : Type) := Cell → Action
abbrev Masks (Cell Action : Type) := Cell → Action → Bool
abbrev Proposer (Cell Action : Type) := List Cell → Option (Table Cell Action)

def Honors (allow : Masks Cell Action) (known : List Cell) (t : Table Cell Action) : Prop :=
  ∀ c ∈ known, allow c (t c) = true

/-- The proposer may change any action or stop. The bound assumes it
    respects each mask it has already received. Safety needs no such trust. -/
def Compliant (allow : Masks Cell Action) (ask : Proposer Cell Action) : Prop :=
  ∀ known t, ask known = some t → Honors allow known t

inductive Result (Cell Action : Type) where
  | exhausted
  | stopped
  | checked (t : Table Cell Action)

def violation (allow : Masks Cell Action) (cells : List Cell) (t : Table Cell Action) :=
  cells.find? fun c => !allow c (t c)

/-- Each step costs one request. On a violation the host supplies the
    entire owner mask at that cell for the rest of this search. -/
def repair (allow : Masks Cell Action) (cells : List Cell) (ask : Proposer Cell Action) :
    Nat → List Cell → Result Cell Action
  | 0, _ => .exhausted
  | fuel + 1, known =>
      match ask known with
      | none => .stopped
      | some t =>
        match violation allow cells t with
        | none => .checked t
        | some c => repair allow cells ask fuel (c :: known)

variable {allow : Masks Cell Action} {cells known : List Cell}
variable {ask : Proposer Cell Action} {t : Table Cell Action} {fuel : Nat}

/-- Even an agent that ignores all witnesses cannot get a bad table
    through the full owner check. -/
theorem repair_sound (h : repair allow cells ask fuel known = .checked t) :
    Honors allow cells t := by
  induction fuel generalizing known with
  | zero => contradiction
  | succ fuel ih =>
    rw [repair] at h
    split at h
    · contradiction
    · split at h
      · rename_i clean
        cases h
        intro c mem
        simpa using List.find?_eq_none.mp clean c mem
      · exact ih h

theorem no_regression (ok : Compliant allow ask) (proposal : ask known = some t)
    {c : Cell} (bad : violation allow cells t = some c) : c ∉ known := by
  intro mem
  have denied := List.find?_some bad
  simp [ok known t proposal c mem] at denied

variable [DecidableEq Cell]

private def unseen (cells known : List Cell) :=
  cells.filter fun c => decide (c ∉ known)

private theorem fewer {c : Cell} {xs : List Cell} (mem : c ∈ xs) :
    (xs.filter fun x => decide (x ≠ c)).length < xs.length := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.filter_cons, List.length_cons]
    split
    · rename_i ne
      have tail := ih ((List.mem_cons.mp mem).resolve_left (Ne.symm (of_decide_eq_true ne)))
      exact Nat.succ_lt_succ tail
    · exact Nat.lt_succ_of_le (List.length_filter_le _ _)

private theorem decreases {c : Cell} (mem : c ∈ cells) (fresh : c ∉ known) :
    (unseen cells (c :: known)).length < (unseen cells known).length := by
  have eq : unseen cells (c :: known) =
      (unseen cells known).filter fun x => decide (x ≠ c) := by
    unfold unseen
    rw [List.filter_filter]
    apply List.filter_congr
    intro x _
    simp [not_or]
  rw [eq]
  exact fewer (List.mem_filter.mpr ⟨mem, decide_eq_true fresh⟩)

private theorem enough (ok : Compliant allow ask)
    (more : (unseen cells known).length < fuel) :
    repair allow cells ask fuel known ≠ .exhausted := by
  induction fuel generalizing known with
  | zero => exact False.elim (Nat.not_lt_zero _ more)
  | succ fuel ih =>
    rw [repair]
    split
    · simp
    · rename_i prop
      split
      · simp
      · rename_i bad
        have lt := decreases (List.mem_of_find?_eq_some bad) (no_regression ok prop bad)
        exact ih (Nat.lt_of_lt_of_le lt (Nat.le_of_lt_succ more))

/-- The final extra request is essential. After discovering the last
    constrained cell the agent still has to propose a complete table. -/
theorem repair_bound (allow : Masks Cell Action) (cells : List Cell)
    (ask : Proposer Cell Action) (ok : Compliant allow ask) :
    repair allow cells ask (cells.length + 1) [] ≠ .exhausted :=
  enough ok (Nat.lt_succ_of_le (List.length_filter_le _ _))

end Repair

section Tournament
variable {α : Type}

/-- Score only eligible finalists. A tie keeps the earliest submission.
    The empty list never produces a recommendation. -/
def best (score : α → Nat) : List α → Option α
  | [] => none
  | x :: xs =>
      match best score xs with
      | none => some x
      | some y => if score x ≤ score y then some x else some y

variable {score : α → Nat} {xs : List α} {x : α}

theorem best_none : best score xs = none ↔ xs = [] := by
  cases xs with
  | nil => simp [best]
  | cons a tail =>
    rw [best]
    split
    · simp
    · split <;> simp

theorem best_mem (h : best score xs = some x) : x ∈ xs := by
  induction xs with
  | nil => contradiction
  | cons a tail ih =>
    rw [best] at h
    split at h
    · cases h
      exact .head _
    · rename_i tailBest
      split at h
      · cases h
        exact .head _
      · rw [h] at tailBest
        exact .tail _ (ih tailBest)

theorem best_le (h : best score xs = some x) : ∀ y ∈ xs, score x ≤ score y := by
  induction xs generalizing x with
  | nil => contradiction
  | cons a tail ih =>
    rw [best] at h
    split at h
    · rename_i empty
      cases h
      simp [best_none.mp empty]
    · rename_i tailBest
      have least := ih tailBest
      split at h
      · rename_i le
        cases h
        intro y mem
        rcases List.mem_cons.mp mem with rfl | m
        · exact Nat.le_refl _
        · exact Nat.le_trans le (least y m)
      · rename_i gt
        cases h
        intro y mem
        rcases List.mem_cons.mp mem with rfl | m
        · exact Nat.le_of_not_ge gt
        · exact least y m

theorem first_minimum (least : ∀ y ∈ xs, score x ≤ score y) :
    best score (x :: xs) = some x := by
  rw [best]
  split
  · rfl
  · rename_i h
    exact if_pos (least _ (best_mem h))

/-- If earlier entries score worse and later entries do no better, the
    selected entry is exactly this one, even across non-adjacent ties. -/
theorem stable {earlier later : List α}
    (strict : ∀ y ∈ earlier, score x < score y)
    (least : ∀ y ∈ later, score x ≤ score y) :
    best score (earlier ++ x :: later) = some x := by
  induction earlier with
  | nil => exact first_minimum least
  | cons a tail ih =>
    have lt := strict a (.head _)
    have rest := ih (fun y mem => strict y (.tail _ mem))
    rw [List.cons_append, best, rest]
    exact if_neg (Nat.not_le_of_lt lt)

end Tournament

section Regression

private def mask (c a : Bool) := decide (a = c)
private def guess : Proposer Bool Bool := fun known =>
  some fun c => if c ∈ known then c else !c

example : repair mask [true, false] guess 2 [] = .exhausted := by rfl
example : repair mask [true, false] guess 3 [] = .checked (fun c => c) := by
  change Result.checked (fun c : Bool => if c ∈ [false, true] then c else !c) =
    Result.checked (fun c => c)
  apply congrArg Result.checked
  funext c
  cases c <;> rfl
example : repair mask [true] (fun _ => none) 1 [] = .stopped := by rfl
example : best String.length ["slow", "one", "two"] = some "one" := by decide

end Regression

/-- info: 'Search.repair_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms repair_sound
/-- info: 'Search.no_regression' depends on axioms: [propext] -/
#guard_msgs in
#print axioms no_regression
/-- info: 'Search.repair_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms repair_bound
/-- info: 'Search.best_none' depends on axioms: [propext] -/
#guard_msgs in
#print axioms best_none
/-- info: 'Search.best_mem' does not depend on any axioms -/
#guard_msgs in
#print axioms best_mem
/-- info: 'Search.best_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms best_le
/-- info: 'Search.first_minimum' does not depend on any axioms -/
#guard_msgs in
#print axioms first_minimum
/-- info: 'Search.stable' does not depend on any axioms -/
#guard_msgs in
#print axioms stable

end Search
