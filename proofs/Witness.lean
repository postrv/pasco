/-
  A constructive completeness argument for the bucket feasibility test.
  Position 1 is the largest reading. Each positive atom (t,k) sets a lower
  bound of t on the k largest positions. Maximize these lower bounds at
  each position, using zero where there is no requirement.
-/
import Decision

namespace Bucket
open RankThreshold

def peak (rank : Nat) : List Atom → Nat
  | [] => 0
  | a :: rest =>
    let lower := if rank ≤ a.needed then a.threshold else 0
    max lower (peak rank rest)

def witness (M : Nat) (positives : List Atom) : Nat → Window M
  | 0 => []
  | n + 1 =>
    ⟨min M (peak (n + 1) positives), by omega⟩ :: witness M positives n

theorem witness_length (M n : Nat) (positives : List Atom) :
    (witness M positives n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [witness, ih]

private theorem peak_ge {a : Atom} {rank : Nat} {pos : List Atom}
    (h : a ∈ pos) (k : rank ≤ a.needed) : a.threshold ≤ peak rank pos := by
  induction pos with
  | nil => simp at h
  | cons b rest ih =>
    rw [peak]
    rcases List.mem_cons.mp h with hab | tail
    · subst b; simp [k]; exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih tail) (Nat.le_max_right _ _)

private theorem peak_lt {a : Atom} {rank : Nat} {pos : List Atom}
    (ht : 0 < a.threshold) (k : a.needed ≤ rank)
    (absent : ∀ b ∈ pos, ¬ Implies b a) : peak rank pos < a.threshold := by
  induction pos with
  | nil => exact ht
  | cons b rest ih =>
    rw [List.forall_mem_cons] at absent
    have := ih absent.2
    have bad := absent.1
    unfold Implies at bad
    rw [peak]
    split <;> dsimp <;> omega

private theorem witness_positive {a : Atom} {M : Nat} {pos : List Atom}
    (h : a ∈ pos) (bound : a.threshold ≤ M) (n : Nat) :
    min n a.needed ≤ hits a.threshold ((witness M pos n).map Fin.val) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [witness, List.map_cons, hits]
    split
    · omega
    · by_cases ha : n + 1 ≤ a.needed
      · have := peak_ge h ha; omega
      · omega

private theorem witness_negative {a : Atom} {pos : List Atom}
    (ht : 0 < a.threshold) (hk : 0 < a.needed)
    (absent : ∀ b ∈ pos, ¬ Implies b a) (M n : Nat) :
    hits a.threshold ((witness M pos n).map Fin.val) < a.needed := by
  induction n with
  | zero => exact hk
  | succ n ih =>
    by_cases k : a.needed ≤ n + 1
    · have := peak_lt ht k absent
      simp only [witness, List.map_cons, hits]
      split <;> omega
    · have le := hits_bounded a.threshold ((witness M pos (n + 1)).map Fin.val)
      rw [List.length_map, witness_length] at le
      omega

def InBounds (M n : Nat) (a : Atom) : Prop :=
  0 < a.threshold ∧ a.threshold ≤ M ∧ 0 < a.needed ∧ a.needed ≤ n

/-- Every feasible in-range assignment has an actual finite window. This
    rules out false disagreements caused by treating atoms as independent. -/
theorem witness_correct {M n : Nat} {atoms pos : List Atom}
    (valid : ∀ a ∈ atoms, InBounds M n a) (feas : feasible atoms pos = true)
    (a : Atom) (ha : a ∈ atoms) :
    windowCounts (witness M pos n) a = asValues pos a := by
  obtain ⟨ht, hm, hk, hn⟩ := valid a ha
  apply Bool.eq_iff_iff.mpr
  simp only [windowCounts, asValues, decide_eq_true_eq]
  constructor
  · intro lower
    by_cases present : a ∈ pos
    · exact present
    · have absent : ∀ b ∈ pos, ¬ Implies b a := by
        intro b hb imp
        have test := List.all_eq_true.mp (List.all_eq_true.mp feas b hb) a ha
        simp [imp, present] at test
      exact False.elim ((Nat.not_lt.mpr lower) (witness_negative ht hk absent M n))
  · intro present
    have := witness_positive present hm n
    rwa [Nat.min_eq_right hn] at this

/-- The model includes both equality of ordered bits and the two-window
    disclosure condition on the actual finite domain. -/
def Preserves (M n : Nat) (d : Domain) : Prop :=
  (∀ xs : Window M, xs.length = n → let r := row d (windowCounts xs)
    r.law = r.plan) ∧
  (∀ xs ys : Window M, xs.length = n → ys.length = n →
    (row d (windowCounts xs)).view = (row d (windowCounts ys)).view →
    (row d (windowCounts xs)).plan = (row d (windowCounts ys)).plan)

private theorem checkRows_complete (t : Table) (rows : List Row)
    (consistent : ∀ r ∈ rows, t.lookup r.view = none ∨ t.lookup r.view = some r.plan)
    (agrees : ∀ r ∈ rows, r.law = r.plan)
    (factors : ∀ r ∈ rows, ∀ s ∈ rows, r.view = s.view → r.plan = s.plan) :
    checkRows t rows = true := by
  induction rows generalizing t with
  | nil => rfl
  | cons r rs ih =>
    rw [List.forall_mem_cons] at agrees consistent factors
    rw [checkRows, if_pos (And.intro agrees.1 consistent.1)]
    apply ih _ _ agrees.2
    · intro s hs u hu
      exact factors.2 s hs u (List.mem_cons_of_mem _ hu)
    · intro s hs
      by_cases key : s.view = r.view
      · right
        have eq := factors.1 s (List.mem_cons_of_mem _ hs) key.symm
        rw [key, Table.lookup_put, eq]
      · rw [Table.lookup_other _ _ _ _ key]
        exact consistent.2 _ hs

/-- Up to the explicit byte and work limits at the decoder boundary, the
    decision procedure is exact for the whole normalized Boolean language. -/
theorem checkDomain_iff {M n : Nat} {atoms : List Atom} {d : Domain}
    (valid : ∀ a ∈ atoms, InBounds M n a) (cover : covers atoms d = true) :
    checkDomain atoms d = true ↔ Preserves M n d := by
  constructor
  · intro ok
    obtain ⟨_, holds⟩ := checkDomain_sound _ _ ok M
    exact ⟨fun xs _ => (holds xs).1, fun xs ys _ _ => partition_refinement _ _ ok xs ys⟩
  · intro holds
    let rows := (assignments atoms).map fun pos => row d (asValues pos)
    have realizable (r : Row) (hr : r ∈ rows) :
        ∃ xs : Window M, xs.length = n ∧ row d (windowCounts xs) = r := by
      obtain ⟨pos, mem, rfl⟩ := List.mem_map.mp hr
      refine ⟨witness M pos n, witness_length .., ?_⟩
      exact row_congr _ _ _ _ cover (witness_correct valid (List.mem_filter.mp mem).2)
    rw [checkDomain, cover, Bool.true_and]
    apply checkRows_complete
    · intro r _
      left
      cases r.view with
      | nil => rfl
      | cons b bs =>
        have empty (key : Bits) : Table.lookup .empty key = none := by
          induction key with
          | nil => rfl
          | cons _ _ ih => exact ih
        exact empty _
    · intro r hr
      obtain ⟨xs, len, rfl⟩ := realizable r hr
      exact holds.1 xs len
    · intro r hr s hs
      obtain ⟨xs, xlen, rfl⟩ := realizable r hr
      obtain ⟨ys, ylen, rfl⟩ := realizable s hs
      exact holds.2 xs ys xlen ylen

#print axioms witness_correct
#print axioms checkDomain_iff

end Bucket
