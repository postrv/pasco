/-
  Finite unsigned windows and the decision language used by PDC1, PDC2 and PDC3.
  A count for threshold t is a suffix sum of the bucket histogram.
  Arithmetic on indices and the successor of a threshold is widened.
-/
import RankThreshold

namespace Bucket
open RankThreshold

abbrev Window (M : Nat) := List (Fin (M + 1))

structure Atom where
  threshold : Nat
  needed : Nat
  deriving DecidableEq, Repr

abbrev Valuation := Atom → Bool

def windowCounts {M : Nat} (xs : Window M) (a : Atom) : Bool :=
  decide (a.needed ≤ hits a.threshold (xs.map Fin.val))

inductive Expr
  | lit (value : Bool)
  | atom (a : Atom)
  | inv (arg : Expr)
  | conj (lhs rhs : Expr)
  | disj (lhs rhs : Expr)
  deriving DecidableEq, Repr

def eval (v : Valuation) : Expr → Bool
  | .lit b => b
  | .atom a => v a
  | .inv arg => !(eval v arg)
  | .conj p q => eval v p && eval v q
  | .disj p q => eval v p || eval v q

/-- Reading a number outside the scalar range is impossible. A threshold
    above M is legal during lowering (x > M) but never enters an atom. -/
def threshold (M n t k : Nat) : Expr :=
  if k = 0 then .lit true
  else if n < k ∨ M < t then .lit false
  else if t = 0 then .lit true
  else .atom ⟨t, k⟩

theorem hits_bounded (t : Nat) (xs : List Nat) : hits t xs ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih => rw [hits, List.length_cons]; split <;> omega

theorem hits_zero (xs : List Nat) : hits 0 xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [hits, ih]

theorem hits_above {M t : Nat} (xs : Window M) (h : M < t) :
    hits t (xs.map Fin.val) = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx : ¬ t ≤ x.val := by have := x.isLt; omega
    simp [hits, hx, ih]

theorem threshold_sound {M : Nat} (xs : Window M) (t k : Nat) :
    eval (windowCounts xs) (threshold M xs.length t k) = true ↔
      k ≤ hits t (xs.map Fin.val) := by
  have le := hits_bounded t (xs.map Fin.val)
  simp only [List.length_map] at le
  unfold threshold
  split
  · subst k; simp [eval]
  split
  · rename_i h
    rcases h with hn | ht
    · simp [eval, show ¬ k ≤ hits t (xs.map Fin.val) by omega]
    · rw [hits_above xs ht]; simp [eval]; omega
  split
  · subst t; simp [hits_zero, eval]; omega
  · simp [eval, windowCounts]

inductive Comparison
  | ge | gt | lt | le | eq | ne

def holds (x : Nat) (op : Comparison) (t : Nat) : Prop :=
  match op with
  | .ge => x ≥ t
  | .gt => x > t
  | .lt => x < t
  | .le => x ≤ t
  | .eq => x = t
  | .ne => x ≠ t

/-- Only the widened threshold, never a machine reading, takes a successor. -/
def lower (ge : Nat → Expr) (op : Comparison) (t : Nat) : Expr :=
  match op with
  | .ge => ge t
  | .gt => ge (t + 1)
  | .lt => .inv (ge t)
  | .le => .inv (ge (t + 1))
  | .eq => .conj (ge t) (.inv (ge (t + 1)))
  | .ne => .disj (.inv (ge t)) (ge (t + 1))

private theorem lower_sound (v : Valuation) (ge : Nat → Expr) (x : Nat)
    (h : ∀ t, eval v (ge t) = true ↔ t ≤ x) (op : Comparison) (t : Nat) :
    eval v (lower ge op t) = true ↔ holds x op t := by
  cases op <;> simp [eval, lower, holds, Bool.eq_false_iff, h] <;> omega

theorem sorted_length (xs : List Nat) : (sortAsc xs).length = xs.length := by
  have aux (x : Nat) (ys : List Nat) : (insertAsc x ys).length = ys.length + 1 := by
    induction ys with
    | nil => rfl
    | cons y ys ih => rw [insertAsc]; split <;> simp [ih]
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [sortAsc, aux, ih]

/-- All six comparisons on the ascending rank. Min and max use indices
    zero and n - 1. Repeated values contribute once per occurrence. -/
theorem rank_sound {M : Nat} (xs : Window M) (i : Nat) (hi : i < xs.length)
    (op : Comparison) (t : Fin (M + 1)) :
    eval (windowCounts xs)
      (lower (fun s => threshold M xs.length s (xs.length - i)) op t.val) = true ↔
      holds ((sortAsc (xs.map Fin.val))[i]'(by rwa [sorted_length, List.length_map])) op t.val := by
  apply lower_sound
  intro s
  rw [threshold_sound]
  have hi' : i < (xs.map Fin.val).length := by simpa using hi
  have rank := (rank_iff_count _ s i hi').symm
  simpa only [List.length_map] using rank

theorem count_sound {M : Nat} (xs : Window M) (t : Fin (M + 1))
    (op : Comparison) (k : Nat) :
    eval (windowCounts xs) (lower (threshold M xs.length t.val) op k) = true ↔
      holds (hits t.val (xs.map Fin.val)) op k :=
  lower_sound _ _ _ (threshold_sound xs t.val) op k

theorem count_below_sound {M : Nat} (xs : Window M) (t : Fin (M + 1))
    (op : Comparison) (k : Nat) :
    eval (windowCounts xs) (lower
      (fun c => .inv (threshold M xs.length t.val (xs.length + 1 - c))) op k) = true ↔
      holds (xs.length - hits t.val (xs.map Fin.val)) op k := by
  apply lower_sound
  intro c
  have le := hits_bounded t.val (xs.map Fin.val)
  simp only [List.length_map] at le
  simp [eval, Bool.eq_false_iff, threshold_sound]
  omega

/-- Every real window respects implications between nested suffixes. -/
theorem hits_mono {s t : Nat} (h : s ≤ t) (xs : List Nat) :
    hits t xs ≤ hits s xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih => rw [hits, hits]; split <;> split <;> omega

def Implies (a b : Atom) : Prop :=
  b.threshold ≤ a.threshold ∧ b.needed ≤ a.needed

instance (a b : Atom) : Decidable (Implies a b) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem atom_implication {M : Nat} (xs : Window M) (a b : Atom) (h : Implies a b)
    (ha : windowCounts xs a = true) : windowCounts xs b = true := by
  simp only [windowCounts, decide_eq_true_eq] at ha ⊢
  exact Nat.le_trans h.2 (Nat.le_trans ha (hits_mono h.1 _))

#print axioms rank_sound
#print axioms count_sound
#print axioms count_below_sound
#print axioms atom_implication

end Bucket
