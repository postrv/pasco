/-
  An untrusted search may supply any finite stream of controller tables.
  The owner checks every table before scoring it. The frozen evaluation
  can veto one finalist. It cannot be used to pick a runner-up.
-/
import Monitor
import Search

namespace Agency
open Canary Monitor

variable {α : Type} {m : Policy α} {root : Config α}

/-- Rust stores two choices per node and signal. All positive remaining
    budgets have exactly the same mask. The deadline has its own mask. -/
abbrev Cell (β : Type) := β × Signal × Bool

def cell (q : Config α) (x : Signal) : Cell α := (q.1, x, decide (q.2 = 0))

def mask (p : Policy α) (k : Cell α) (a : Action) : Bool :=
  allowed p (k.1, if k.2.2 then 0 else 1) k.2.1 a

theorem exact_mask (p : Policy α) (q : Config α) (x : Signal) (a : Action) :
    mask p (cell q x) a = allowed p q x a := by
  obtain ⟨node, n⟩ := q
  cases n <;> simp [mask, cell, allowed]

/-- Given coverage of the BFS cells, even a proposer that ignores every
    counterexample can only return an owner-permitted action on a handoff.
    At runtime the owner checks closure afresh on every proposed table. -/
theorem repaired_safe (p : Policy α) (q : Config α) (cells : List (Cell α))
    (covers : ∀ s, Reachable p q s → ∀ x, cell s x ∈ cells)
    (agent : Search.Proposer (Cell α) Action) (fuel : Nat) (t : Cell α → Action)
    (ok : Search.repair (mask p) cells agent fuel [] = .checked t)
    (s : Config α) (reach : Reachable p q s) (x : Signal) :
    allowed p s x (t (cell s x)) = true := by
  rw [← exact_mask]
  exact Search.repair_sound ok _ (covers s reach x)

inductive Label | safe | risky | unknown
  deriving DecidableEq, Repr

structure Sample where
  label : Label
  signals : List Signal

abbrev Suite := List Sample

structure Ending where
  ticks : Nat
  terminal : Option Action
  deriving DecidableEq, Repr

def Ending.later (e : Ending) : Ending := {e with ticks := e.ticks + 1}

/-- Count the first decision tick. A prefix of holds remains open. -/
def replay (p : Policy α) (c : Controller α) (q : Config α) : List Signal → Ending
  | [] => ⟨0, none⟩
  | x :: xs =>
      if c q x = .hold then (replay p c (step p q x) xs).later
      else ⟨1, some (c q x)⟩

def summarize : Temporal.Trace → Ending
  | [] | none :: _ => ⟨0, none⟩
  | some a :: rest =>
      if a = .hold then (summarize rest).later else ⟨1, some a⟩

/-- Advancing the simulated clock after termination cannot change a score.
    The fast path and the existing trace semantics agree, including silence. -/
theorem replay_run [DecidableEq α] (c : Admitted m root) (q : Config α) (xs : List Signal) :
    replay m c.choose q xs = summarize (run q (xs.map (fun x => (c, x)))) := by
  induction xs generalizing q with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : c.choose q x = .hold <;> simp [replay, run, summarize, h, ih]

theorem replay_ticks (p : Policy α) (c : Controller α) (q : Config α) (xs : List Signal) :
    (replay p c q xs).ticks ≤ xs.length := by
  induction xs generalizing q with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    simp only [replay, List.length_cons]
    split
    · exact Nat.succ_le_succ (ih _)
    · exact Nat.succ_le_succ (Nat.zero_le _)

/-- No incentive to censor a slow safe sample by letting it expire.
    A miss costs one more than the full horizon, even on a short prefix. -/
def delay (horizon : Nat) (e : Ending) : Nat :=
  if e.terminal = some .advance then e.ticks else horizon + 1

theorem advance_beats_miss (p : Policy α) (a b : Controller α) (q : Config α)
    (xs : List Signal) (bounded : xs.length ≤ q.2 + 1)
    (hit : (replay p a q xs).terminal = some .advance)
    (miss : (replay p b q xs).terminal ≠ some .advance) :
    delay (q.2 + 1) (replay p a q xs) < delay (q.2 + 1) (replay p b q xs) := by
  simp only [delay, hit, if_true, if_neg miss]
  exact Nat.lt_succ_of_le (Nat.le_trans (replay_ticks p a q xs) bounded)

structure Metrics where
  safe : Nat := 0
  risky : Nat := 0
  unknown : Nat := 0
  safeAdvances : Nat := 0
  unsafeAdvances : Nat := 0
  unsafeExposure : Nat := 0
  aborts : Nat := 0
  pauses : Nat := 0
  openRuns : Nat := 0
  safeDelay : Nat := 0
  deriving DecidableEq, Repr

def tally (horizon : Nat) (s : Metrics) (label : Label) (e : Ending) : Metrics :=
  let t := {s with
    pauses := s.pauses + if e.terminal = some Action.pause then 1 else 0
    openRuns := s.openRuns + if e.terminal = none then 1 else 0}
  match label with
  | .safe => {t with
      safe := s.safe + 1
      safeAdvances := s.safeAdvances + if e.terminal = some Action.advance then 1 else 0
      aborts := s.aborts + if e.terminal = some Action.rollback then 1 else 0
      safeDelay := s.safeDelay + delay horizon e}
  | .risky => {t with
      risky := s.risky + 1
      unsafeAdvances := s.unsafeAdvances + if e.terminal = some Action.advance then 1 else 0
      unsafeExposure := s.unsafeExposure + e.ticks}
  | .unknown => {t with unknown := s.unknown + 1}

def measure (p : Policy α) (q : Config α) (c : Controller α) (data : Suite) : Metrics :=
  data.foldl (fun s row => tally (q.2 + 1) s row.label (replay p c q row.signals)) {}

theorem population (p : Policy α) (q : Config α) (a b : Controller α) (data : Suite) :
    let x := measure p q a data
    let y := measure p q b data
    x.safe = y.safe ∧ x.risky = y.risky ∧ x.unknown = y.unknown := by
  let count := fun s : Metrics => (s.safe, s.risky, s.unknown)
  let f := fun c s (row : Sample) => tally (q.2 + 1) s row.label (replay p c q row.signals)
  have same : ∀ x y, count x = count y →
      count (data.foldl (f a) x) = count (data.foldl (f b) y) := by
    induction data with
    | nil => exact fun _ _ h => h
    | cons row _ ih =>
      intro x y eq
      apply ih
      cases h : row.label <;> simp [count, f, tally, h] at eq ⊢ <;> simp [eq]
  simpa [count, f, measure] using same {} {} rfl

inductive Objective | safeDelay | unsafeExposure | pauses

def cost (o : Objective) (s : Metrics) : Nat :=
  match o with
  | .safeDelay => s.safeDelay
  | .unsafeExposure => s.unsafeExposure
  | .pauses => s.pauses

structure Rules where
  objective : Objective
  minGain : Nat
  minSafe : Nat
  minRisky : Nat
  maxUnsafeAdvances : Nat
  maxUnsafeExposure : Nat
  maxAborts : Nat
  maxPauses : Nat
  maxOpen : Nat

def constraints (r : Rules) (b c : Metrics) : Prop :=
  0 < r.minSafe ∧ r.minSafe ≤ c.safe ∧ 0 < r.minRisky ∧ r.minRisky ≤ c.risky ∧
  c.unsafeAdvances ≤ r.maxUnsafeAdvances ∧ c.unsafeExposure ≤ r.maxUnsafeExposure ∧
  c.aborts ≤ r.maxAborts ∧ c.pauses ≤ r.maxPauses ∧ c.openRuns ≤ r.maxOpen ∧
  c.unsafeAdvances ≤ b.unsafeAdvances ∧ c.unsafeExposure ≤ b.unsafeExposure ∧
  c.aborts ≤ b.aborts ∧ c.pauses ≤ b.pauses ∧ c.openRuns ≤ b.openRuns ∧
  b.safeAdvances ≤ c.safeAdvances ∧ c.safeDelay ≤ b.safeDelay

instance (r : Rules) (b c : Metrics) : Decidable (constraints r b c) := by
  unfold constraints
  infer_instance

def passes (r : Rules) (b c : Metrics) : Bool :=
  decide (constraints r b c ∧ 0 < r.minGain ∧
    cost r.objective c + r.minGain ≤ cost r.objective b)

theorem improvement (r : Rules) (b c : Metrics) (ok : passes r b c = true) :
    constraints r b c ∧ cost r.objective c < cost r.objective b ∧
    cost r.objective c + r.minGain ≤ cost r.objective b := by
  simp only [passes, decide_eq_true_eq] at ok
  exact ⟨ok.1, Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right ok.2.1) ok.2.2, ok.2.2⟩

section Tournament
variable [DecidableEq α]

/-- Inputs to search are the survivors of independent M17 admission.
    Only the owner provides labels, rules and the admitted incumbent. -/
def evaluate (data : Suite) (c : Admitted m root) := measure m root c.choose data

def qualifies (r : Rules) (b : Admitted m root) (data : Suite) (c : Admitted m root) : Bool :=
  passes r (evaluate data b) (evaluate data c)

def score (r : Rules) (data : Suite) (c : Admitted m root) :=
  cost r.objective (evaluate data c)

def finalist (r : Rules) (b : Admitted m root) (train : Suite)
    (pool : List (Admitted m root)) : Option (Admitted m root) :=
  Search.best (score r train) (pool.filter (qualifies r b train))

def review (r : Rules) (b : Admitted m root) (train : Suite)
    (pool : List (Admitted m root)) (holdout : Suite) : Option (Admitted m root) := do
  let c ← finalist r b train pool
  if qualifies r b holdout c then some c else none

variable {r : Rules} {b c : Admitted m root} {train test : Suite}
  {pool : List (Admitted m root)}

theorem frozen_finalist (ok : review r b train pool test = some c) :
    finalist r b train pool = some c ∧ qualifies r b test c = true := by
  unfold review at ok
  cases h : finalist r b train pool with
  | none => simp [h] at ok
  | some x =>
    cases hx : qualifies r b test x <;> simp [h, hx] at ok
    subst x
    exact ⟨rfl, hx⟩

theorem review_sound (ok : review r b train pool test = some c) :
    c ∈ pool ∧
    (∀ d ∈ pool, qualifies r b train d = true → score r train c ≤ score r train d) ∧
    (∀ data, data = train ∨ data = test →
      constraints r (evaluate data b) (evaluate data c) ∧
      score r data c < score r data b ∧ score r data c + r.minGain ≤ score r data b) ∧
    (∀ q, Reachable m root q → ∀ x, allowed m q x (c.choose q x) = true) := by
  obtain ⟨winner, finalPass⟩ := frozen_finalist ok
  unfold finalist at winner
  obtain ⟨submitted, trainPass⟩ := List.mem_filter.mp (Search.best_mem winner)
  refine ⟨submitted, ?_, ?_, fun _ reach => c.safe reach⟩
  · intro d member passed
    exact Search.best_le winner d (List.mem_filter.mpr ⟨member, passed⟩)
  · intro data which
    rcases which with h | h <;> subst data
    · exact improvement _ _ _ trainPass
    · exact improvement _ _ _ finalPass

/-- A new test set can veto, but cannot choose a different winner. -/
theorem no_reranking {other : Suite} {d : Admitted m root}
    (left : review r b train pool test = some c)
    (right : review r b train pool other = some d) : c = d :=
  Option.some.inj ((frozen_finalist left).1.symm.trans (frozen_finalist right).1)

end Tournament

section Regression
private def rule : Rules := ⟨.safeDelay, 1, 1, 1, 0, 6, 0, 1, 1⟩
private def before : Metrics := {safe := 1, risky := 1, safeDelay := 7, openRuns := 1}
private def after : Metrics := {safe := 1, risky := 1, safeDelay := 3, safeAdvances := 1}

example : passes rule before after = true := by decide
example : passes rule before before = false := by decide
example : passes {rule with minGain := 0} before before = false := by decide
example : passes rule before {after with risky := 0} = false := by decide
example : passes rule before {after with unsafeAdvances := 1} = false := by decide
example : passes rule before {after with pauses := 1} = false := by decide
example : delay 6 ⟨1, none⟩ = 7 := by decide
example : delay 6 ⟨1, some .pause⟩ = 7 := by decide
example : tally 6 {} .unknown ⟨3, some .advance⟩ = {unknown := 1} := by decide
end Regression

/-- info: 'Agency.exact_mask' depends on axioms: [propext] -/
#guard_msgs in
#print axioms exact_mask
/-- info: 'Agency.repaired_safe' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms repaired_safe
/-- info: 'Agency.replay_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms replay_run
/-- info: 'Agency.replay_ticks' does not depend on any axioms -/
#guard_msgs in
#print axioms replay_ticks
/-- info: 'Agency.advance_beats_miss' depends on axioms: [propext] -/
#guard_msgs in
#print axioms advance_beats_miss
/-- info: 'Agency.population' depends on axioms: [propext] -/
#guard_msgs in
#print axioms population
/-- info: 'Agency.improvement' depends on axioms: [propext] -/
#guard_msgs in
#print axioms improvement
/-- info: 'Agency.frozen_finalist' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms frozen_finalist
/-- info: 'Agency.review_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms review_sound
/-- info: 'Agency.no_reranking' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms no_reranking

end Agency
