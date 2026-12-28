/-
  Physical decisions. A typed tree represents the operands consumed by a
  well-formed postfix program. Tests read numbers from an actual window.
  The independent lowering may instead use the threshold-count checker.
  Work and depth are logical charges, independent of a native clock.
-/
import Bucket

namespace Physical
open Bucket RankThreshold

inductive Query
  | rank (index : Nat)
  | min
  | max
  | count (threshold : Nat)
  | below (threshold : Nat)
  deriving DecidableEq, Repr

inductive Cmp
  | ge | gt | lt | le
  deriving DecidableEq, Repr

inductive Program
  | lit (b : Bool)
  | inv (p : Program)
  | conj (p q : Program)
  | disj (p q : Program)
  | test (q : Query) (c : Cmp) (k : Nat)
  deriving DecidableEq, Repr

/-- Measured literals are bounded by the input type. Cardinality tests
    compare with u64 literals, which may legitimately exceed the width. -/
def Query.valid (q : Query) (m n k : Nat) : Bool :=
  match q with
  | .rank i => decide (i < n ∧ k ≤ m)
  | .min | .max => decide (0 < n ∧ k ≤ m)
  | .count t | .below t => decide (t ≤ m ∧ k < 2^64)

def Program.valid (p : Program) (m n : Nat) : Bool :=
  match p with
  | .lit _ => true
  | .inv a => a.valid m n
  | .conj a b | .disj a b => a.valid m n && b.valid m n
  | .test q _ k => q.valid m n k

/-- Reference value. The default is unreachable at checked indices. -/
def rankValue {m : Nat} (xs : Window m) (i : Nat) : Nat :=
  ((sortAsc (xs.map Fin.val))[i]?).getD 0

private theorem rankValue_iff {m : Nat} (xs : Window m) (i t : Nat)
    (hi : i < xs.length) :
    t ≤ rankValue xs i ↔ xs.length - i ≤ hits t (xs.map Fin.val) := by
  have h : i < (xs.map Fin.val).length := by simpa using hi
  unfold rankValue
  rw [List.getElem?_eq_getElem (by rwa [sorted_length] : i < (sortAsc (xs.map Fin.val)).length)]
  simpa only [List.length_map] using rank_iff_count _ t i h

/-- Descending-bit rank selection. The accumulator contains only the bits
    above the current bit. Each iteration tests one trial threshold on the
    complete batch and sets the corresponding bit iff the count suffices. -/
def scanRank (xs : List Nat) (needed : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | bit + 1, acc =>
    let trial := acc ||| (1 <<< bit)
    let keep := if needed ≤ hits trial xs then 1 else 0
    scanRank xs needed bit (acc ||| (keep <<< bit))

private theorem trial_eq {acc bit : Nat} (aligned : 2^(bit + 1) ∣ acc) :
    acc ||| (1 <<< bit) = acc + 2^bit := by
  obtain ⟨a, rfl⟩ := aligned
  rw [Nat.one_shiftLeft]
  exact (Nat.mul_add_lt_is_or (Nat.pow_lt_pow_of_lt (by decide : 1 < 2)
    (Nat.lt_succ_self bit)) a).symm

private theorem scanRank_interval {m : Nat} (xs : Window m) {i : Nat} (hi : i < xs.length)
    (bits acc : Nat) (aligned : 2^bits ∣ acc)
    (lo : acc ≤ rankValue xs i) (hi' : rankValue xs i < acc + 2^bits) :
    scanRank (xs.map Fin.val) (xs.length - i) bits acc = rankValue xs i := by
  induction bits generalizing acc with
  | zero =>
    rw [scanRank]
    rw [Nat.pow_zero] at hi'
    omega
  | succ bit ih =>
    have aligned' : 2^bit ∣ acc :=
      Nat.dvd_trans (by rw [Nat.pow_succ]; exact Nat.dvd_mul_right _ _) aligned
    rw [Nat.pow_succ] at hi'
    rw [scanRank]
    simp only [trial_eq aligned, ← rankValue_iff xs i _ hi]
    split
    · rw [trial_eq aligned]
      exact ih _ (Nat.dvd_add aligned' (Nat.dvd_refl _)) (by omega) (by omega)
    · rw [Nat.shiftLeft_eq, Nat.zero_mul, Nat.or_zero]
      exact ih _ aligned' lo (by omega)

theorem scanRank_eq {m : Nat} (xs : Window m) {i : Nat} (hi : i < xs.length)
    (bits : Nat) (fits : m < 2^bits) :
    scanRank (xs.map Fin.val) (xs.length - i) bits 0 = rankValue xs i := by
  apply scanRank_interval xs hi _ _ (Nat.dvd_zero _) (Nat.zero_le _)
  rw [Nat.zero_add]
  apply Nat.lt_of_not_ge
  change ¬ 2^bits ≤ rankValue xs i
  rw [rankValue_iff _ _ _ hi, hits_above xs fits]
  omega

def Query.run (q : Query) {m : Nat} (xs : Window m) : Nat :=
  match q with
  | .rank i => rankValue xs i
  | .min => rankValue xs 0
  | .max => rankValue xs (xs.length - 1)
  | .count t => hits t (xs.map Fin.val)
  | .below t => xs.length - hits t (xs.map Fin.val)

private theorem min_iff (xs : List Nat) (t m : Nat) :
    t ≤ xs.foldr Min.min m ↔ t ≤ m ∧ xs.length ≤ hits t xs := by
  induction xs with
  | nil => simp [hits]
  | cons x xs ih =>
    have le := hits_bounded t xs
    rw [List.foldr_cons, Nat.le_min, ih, hits, List.length_cons]
    split <;> omega

private theorem max_iff (xs : List Nat) (t : Nat) :
    t ≤ xs.foldr Max.max 0 ↔ t = 0 ∨ 1 ≤ hits t xs := by
  induction xs with
  | nil => simp [hits]
  | cons x xs ih =>
    rw [List.foldr_cons, Nat.max_def, hits]
    split <;> split <;> omega

private theorem eq_of_cuts (a b : Nat) (h : ∀ t, t ≤ a ↔ t ≤ b) : a = b :=
  Nat.le_antisymm ((h a).mp (Nat.le_refl _)) ((h b).mpr (Nat.le_refl _))

/-- Executable model of the physical operations. The endpoint queries
    scan with min/max. Only a rank performs a full scan for every bit. -/
def Query.execute (q : Query) (bits : Nat) {m : Nat} (xs : Window m) : Nat :=
  match q with
  | .rank i => scanRank (xs.map Fin.val) (xs.length - i) bits 0
  | .min => (xs.map Fin.val).foldr Min.min m
  | .max => (xs.map Fin.val).foldr Max.max 0
  | .count t => hits t (xs.map Fin.val)
  | .below t => xs.length - hits t (xs.map Fin.val)

theorem Query.execute_eq (q : Query) (bits : Nat) {m : Nat} (xs : Window m) (k : Nat)
    (ok : q.valid m xs.length k = true) (fits : m < 2^bits) : q.execute bits xs = q.run xs := by
  cases q <;> simp only [Query.valid, decide_eq_true_eq] at ok
  case rank i => exact scanRank_eq xs ok.1 bits fits
  case min =>
    apply eq_of_cuts
    intro t
    rw [execute, run, min_iff, rankValue_iff _ _ _ ok.1, List.length_map, Nat.sub_zero]
    by_cases h : t ≤ m
    · simp [h]
    · rw [hits_above xs (by omega : m < t)]
      omega
  case max =>
    have hi : xs.length - 1 < xs.length := by omega
    apply eq_of_cuts
    intro t
    rw [execute, run, max_iff, rankValue_iff _ _ _ hi]
    by_cases h : t = 0
    · rw [h, hits_zero, List.length_map]
      omega
    · omega
  case count => rfl
  case below => rfl

def Cmp.accepts (c : Cmp) (x k : Nat) : Bool :=
  match c with
  | .ge => decide (x ≥ k)
  | .gt => decide (x > k)
  | .lt => decide (x < k)
  | .le => decide (x ≤ k)

def Program.run (p : Program) {m : Nat} (xs : Window m) : Bool :=
  match p with
  | .lit b => b
  | .inv a => !(a.run xs)
  | .conj a b => a.run xs && b.run xs
  | .disj a b => a.run xs || b.run xs
  | .test q c k => c.accepts (q.run xs) k

/-- A comparison may negate a constant or cancel the internal negation
    in a count-below test. Explicit Boolean instructions stay in place. -/
private def negateTest : Expr → Expr
  | .lit b => .lit (!b)
  | .inv e => e
  | e => .inv e

private theorem negateTest_eq (v : Valuation) (e : Expr) :
    eval v (negateTest e) = !(eval v e) := by
  cases e <;> simp [eval, negateTest]

private def Query.atLeast (q : Query) (m n k : Nat) : Expr :=
  match q with
  | .rank i => threshold m n k (n - i)
  | .min => threshold m n k n
  | .max => threshold m n k 1
  | .count t => threshold m n t k
  | .below t => negateTest (threshold m n t (n + 1 - k))

private theorem Query.atLeast_eq (q : Query) {m : Nat} (xs : Window m) (t k : Nat)
    (ok : q.valid m xs.length t = true) :
    eval (windowCounts xs) (q.atLeast m xs.length k) = true ↔ k ≤ q.run xs := by
  cases q <;> simp only [Query.valid, decide_eq_true_eq] at ok
  case rank i =>
    rw [atLeast, run, threshold_sound, rankValue_iff _ _ _ ok.1]
  case min =>
    rw [atLeast, run, threshold_sound, rankValue_iff _ _ _ ok.1, Nat.sub_zero]
  case max =>
    have hi : xs.length - 1 < xs.length := by omega
    rw [atLeast, run, threshold_sound, rankValue_iff _ _ _ hi,
      show xs.length - (xs.length - 1) = 1 by omega]
  case count => rw [atLeast, run, threshold_sound]
  case below t =>
    have le := hits_bounded t (xs.map Fin.val)
    simp only [List.length_map] at le
    simp [atLeast, run, negateTest_eq, Bool.eq_false_iff, threshold_sound]
    omega

/-- All successors and subtractions operate on natural numbers, so the
    successor of the largest scalar and of the largest u64 do not wrap. -/
private def Query.lower (q : Query) (c : Cmp) (m n k : Nat) : Expr :=
  match c with
  | .ge => q.atLeast m n k
  | .gt => q.atLeast m n (k + 1)
  | .lt => negateTest (q.atLeast m n k)
  | .le => negateTest (q.atLeast m n (k + 1))

private theorem Query.lower_eq (q : Query) (c : Cmp) {m : Nat} (xs : Window m) (k : Nat)
    (ok : q.valid m xs.length k = true) :
    c.accepts (q.run xs) k = eval (windowCounts xs) (q.lower c m xs.length k) := by
  apply Bool.eq_iff_iff.mpr
  cases c <;> simp [Cmp.accepts, lower, negateTest_eq, Bool.eq_false_iff,
    fun t => q.atLeast_eq xs k t ok] <;> omega

def Program.lower (p : Program) (m n : Nat) : Expr :=
  match p with
  | .lit b => .lit b
  | .inv a => .inv (a.lower m n)
  | .conj a b => .conj (a.lower m n) (b.lower m n)
  | .disj a b => .disj (a.lower m n) (b.lower m n)
  | .test q c k => q.lower c m n k

theorem Program.run_eq (p : Program) {m n : Nat} (xs : Window m)
    (len : xs.length = n) (ok : p.valid m n = true) :
    p.run xs = eval (windowCounts xs) (p.lower m n) := by
  subst n
  induction p with
  | lit => rfl
  | inv a ih => simp only [run, lower, eval, ih ok]
  | conj a b ha hb | disj a b ha hb =>
    simp only [valid, Bool.and_eq_true] at ok
    simp only [run, lower, eval, ha ok.1, hb ok.2]
  | test q c k => exact q.lower_eq c xs k ok

def Query.cost (q : Query) (bits width : Nat) : Nat :=
  match q with
  | .rank _ => bits * (width + 1)
  | _ => width

def Program.work (p : Program) (bits width : Nat) : Nat :=
  match p with
  | .lit _ => 0
  | .inv a => a.work bits width
  | .conj a b | .disj a b => a.work bits width + b.work bits width
  | .test q _ _ => q.cost bits width

def Program.depth (p : Program) (bits width : Nat) : Nat :=
  match p with
  | .lit _ => 0
  | .inv a => a.depth bits width + 1
  | .conj a b | .disj a b => max (a.depth bits width) (b.depth bits width) + 1
  | .test q _ _ => q.cost bits width + 1

/-- Both operands contribute to cost, even when one suffices for the answer. -/
def Program.charged (p : Program) (bits : Nat) {m : Nat} (xs : Window m) : Bool × Nat × Nat :=
  match p with
  | .lit b => (b, 0, 0)
  | .inv a =>
    let (x, w, d) := a.charged bits xs
    (!x, w, d + 1)
  | .conj a b =>
    let (x, w, d) := a.charged bits xs
    let (y, u, e) := b.charged bits xs
    (x && y, w + u, max d e + 1)
  | .disj a b =>
    let (x, w, d) := a.charged bits xs
    let (y, u, e) := b.charged bits xs
    (x || y, w + u, max d e + 1)
  | .test q c k =>
    let w := q.cost bits xs.length
    (c.accepts (q.execute bits xs) k, w, w + 1)

theorem Program.charged_eq (p : Program) (bits : Nat) {m n : Nat} (xs : Window m)
    (len : xs.length = n) (ok : p.valid m n = true) (fits : m < 2^bits) :
    p.charged bits xs = (p.run xs, p.work bits n, p.depth bits n) := by
  subst n
  induction p with
  | lit => rfl
  | inv a ih => simp only [charged, ih ok, run, work, depth]
  | conj a b ha hb | disj a b ha hb =>
    simp only [valid, Bool.and_eq_true] at ok
    simp only [charged, ha ok.1, hb ok.2, run, work, depth]
  | test q c k => simp only [charged, q.execute_eq bits xs k ok fits, run, work, depth]

/-- info: 'Physical.scanRank_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms scanRank_eq
/-- info: 'Physical.Program.run_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Program.run_eq
/-- info: 'Physical.Program.charged_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Program.charged_eq

end Physical
