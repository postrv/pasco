/-
  A candidate Signalbook rule for exact integer windows. Check with
    elan run leanprover/lean4:v4.10.0 lean proofs/RankThreshold.lean

  This is a model of the decision. Neither Rust nor Wasm is imported.
  Use an executable reference sort so no sorting oracle is assumed.
-/
import Std

namespace RankThreshold

def hits (t : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => if t ≤ x then hits t xs + 1 else hits t xs

def insertAsc (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertAsc x ys

def sortAsc : List Nat → List Nat
  | [] => []
  | x :: xs => insertAsc x (sortAsc xs)

def Ordered : List Nat → Prop
  | [] => True
  | x :: xs => (∀ y ∈ xs, x ≤ y) ∧ Ordered xs

private theorem insert_lower (a x : Nat) (xs : List Nat)
    (hx : a ≤ x) (hs : ∀ y ∈ xs, a ≤ y) : ∀ z ∈ insertAsc x xs, a ≤ z := by
  induction xs with
  | nil => simpa [insertAsc] using hx
  | cons y ys ih =>
    simp only [List.forall_mem_cons] at hs
    rw [insertAsc]
    split
    · exact List.forall_mem_cons.mpr ⟨hx, List.forall_mem_cons.mpr hs⟩
    · exact List.forall_mem_cons.mpr ⟨hs.1, ih hs.2⟩

private theorem insert_ordered (x : Nat) (xs : List Nat) (h : Ordered xs) :
    Ordered (insertAsc x xs) := by
  induction xs with
  | nil => simp [insertAsc, Ordered]
  | cons y ys ih =>
    rw [insertAsc]
    have hy := h
    rw [Ordered] at hy
    split
    · rename_i hxy
      exact ⟨List.forall_mem_cons.mpr ⟨hxy, fun z hz => Nat.le_trans hxy (hy.1 z hz)⟩, h⟩
    · exact ⟨insert_lower y x ys (by omega) hy.1, ih hy.2⟩

private theorem sort_ordered (xs : List Nat) : Ordered (sortAsc xs) := by
  induction xs with
  | nil => trivial
  | cons x xs ih => exact insert_ordered x _ ih

private theorem insert_length (x : Nat) (xs : List Nat) :
    (insertAsc x xs).length = xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons y ys ih => rw [insertAsc]; split <;> simp [ih]

private theorem sort_length (xs : List Nat) : (sortAsc xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [sortAsc, insert_length, ih]

private theorem insert_hits (t x : Nat) (xs : List Nat) :
    hits t (insertAsc x xs) = hits t (x :: xs) := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    rw [insertAsc]
    split
    · rfl
    · simp only [hits, ih]
      split <;> split <;> rfl

private theorem sort_hits (t : Nat) (xs : List Nat) :
    hits t (sortAsc xs) = hits t xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [sortAsc, insert_hits, hits, ih]

private theorem hits_le (t : Nat) (xs : List Nat) : hits t xs ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih => rw [hits, List.length_cons]; split <;> omega

private theorem hits_all (t : Nat) (xs : List Nat) (h : ∀ x ∈ xs, t ≤ x) :
    hits t xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forall_mem_cons] at h
    simp [hits, h.1, ih h.2]

private theorem ordered_rank (xs : List Nat) (t i : Nat)
    (hs : Ordered xs) (hi : i < xs.length) :
    t ≤ xs[i] ↔ xs.length - i ≤ hits t xs := by
  induction xs generalizing i with
  | nil => exact (Nat.not_lt_zero i hi).elim
  | cons x xs ih =>
    rw [Ordered] at hs
    have below := hits_le t xs
    have above : t ≤ x → hits t xs = xs.length :=
      fun h => hits_all t xs (fun y hy => Nat.le_trans h (hs.1 y hy))
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero, List.length_cons, hits]
      split <;> omega
    | succ i =>
      rw [List.length_cons] at hi
      have h := ih i hs.2 (by omega)
      simp only [List.getElem_cons_succ, List.length_cons, hits]
      split <;> omega

/-- A zero-based rank is at least t exactly when its entire suffix clears t.
    Equal readings count separately. No fixed width or threshold is assumed. -/
theorem rank_iff_count (xs : List Nat) (t i : Nat) (hi : i < xs.length) :
    t ≤ (sortAsc xs)[i]'(by rwa [sort_length]) ↔ xs.length - i ≤ hits t xs := by
  have h := ordered_rank (sortAsc xs) t i (sort_ordered xs) (by rwa [sort_length])
  simpa only [sort_length, sort_hits] using h

/-- Exactly m readings on the threshold, the rest one unit below it. -/
def boundary (n t m : Nat) : List Nat :=
  List.replicate m t ++ List.replicate (n - m) (t - 1)

private theorem boundary_hits (n t m : Nat) (ht : 0 < t) :
    hits t (boundary n t m) = m := by
  have low : ∀ k, hits t (List.replicate k (t - 1)) = 0 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => simp [List.replicate, hits, show ¬ t ≤ t - 1 by omega, ih]
  have fill : ∀ k r, hits t (List.replicate k t ++ List.replicate r (t - 1)) = k := by
    intro k
    induction k with
    | zero => intro r; exact low r
    | succ k ih => intro r; simp [List.replicate, hits, ih]
  exact fill _ _

/-- For positive t, checking the proposed count cutoff is both sound and
    complete within this family. A wrong k fails on min(k, n-i) hits.
    At t = 0 every reading qualifies, so only the forward rule is needed. -/
theorem check_iff (n i t k : Nat) (hi : i < n) (ht : 0 < t) :
    k = n - i ↔ ∀ (xs : List Nat) (h : xs.length = n),
      (t ≤ (sortAsc xs)[i]'(by rwa [sort_length, h]) ↔ k ≤ hits t xs) := by
  constructor
  · rintro rfl xs h
    simpa only [h] using rank_iff_count xs t i (by rwa [h])
  · intro agrees
    let m := min k (n - i)
    have hm : m ≤ n := by simp only [m]; omega
    have len : (boundary n t m).length = n := by
      simp only [boundary, List.length_append, List.length_replicate]
      omega
    have test := (rank_iff_count _ t i (by rwa [len] : i < (boundary n t m).length)).symm.trans
      (agrees _ len)
    rw [len, boundary_hits n t m ht] at test
    simp only [m] at test
    omega

#print axioms rank_iff_count
#print axioms check_iff

end RankThreshold
