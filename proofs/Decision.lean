/-
  Verified core of the independent decision checker. Every threshold atom
  is a lower bound on a suffix count. Enumerate only assignments consistent
  with the implications between these bounds. A domain can release an
  ordered vector of bits only if its approved vector determines all of them.
-/
import Bucket

namespace Bucket

def atomsOf : Expr → List Atom
  | .lit _ => []
  | .atom a => [a]
  | .inv e => atomsOf e
  | .conj e f | .disj e f => atomsOf e ++ atomsOf f

abbrev Bits := List Bool

structure Domain where
  views : List Expr
  laws : List Expr
  plans : List Expr

structure Row where
  view : Bits
  law : Bits
  plan : Bits

def row (d : Domain) (v : Valuation) : Row :=
  ⟨d.views.map (eval v), d.laws.map (eval v), d.plans.map (eval v)⟩

/-- The parser supplies a small set of atoms. This check prevents omitting
    an atom when generating the possible assignments. -/
def covered (atoms : List Atom) (es : List Expr) : Bool :=
  es.all fun e => (atomsOf e).all fun a => decide (a ∈ atoms)

def covers (atoms : List Atom) (d : Domain) : Bool :=
  covered atoms d.views && covered atoms d.laws && covered atoms d.plans

def subsets : List Atom → List (List Atom)
  | [] => [[]]
  | a :: rest =>
    let tail := subsets rest
    tail ++ tail.map (a :: ·)

def feasible (atoms positives : List Atom) : Bool :=
  positives.all fun a => atoms.all fun b =>
    if Implies a b then decide (b ∈ positives) else true

def assignments (atoms : List Atom) : List (List Atom) :=
  (subsets atoms).filter (feasible atoms)

def asValues (positives : List Atom) : Valuation := fun a => decide (a ∈ positives)

private theorem subset_mem (atoms : List Atom) (v : Valuation) :
    atoms.filter v ∈ subsets atoms := by
  induction atoms with
  | nil => simp [subsets]
  | cons a rest ih =>
    rw [List.filter_cons, subsets, List.mem_append]
    split
    · exact Or.inr (List.mem_map_of_mem _ ih)
    · exact Or.inl ih

theorem assignment_mem {M : Nat} (xs : Window M) (atoms : List Atom) :
    atoms.filter (windowCounts xs) ∈ assignments atoms := by
  apply List.mem_filter.mpr
  refine ⟨subset_mem _ _, List.all_eq_true.mpr ?_⟩
  intro a ha
  apply List.all_eq_true.mpr
  intro b hb
  split
  · rename_i hab
    exact decide_eq_true (List.mem_filter.mpr
      ⟨hb, atom_implication xs a b hab (List.mem_filter.mp ha).2⟩)
  · rfl

private theorem eval_congr (v w : Valuation) (e : Expr)
    (h : ∀ a ∈ atomsOf e, v a = w a) : eval v e = eval w e := by
  induction e with
  | lit b => rfl
  | atom a => exact h a (by simp [atomsOf])
  | inv e ih => simp [eval, ih h]
  | conj e f ihe ihf | disj e f ihe ihf =>
    simp only [atomsOf] at h
    have hl := ihe fun a ha => h a (List.mem_append.mpr (.inl ha))
    have hr := ihf fun a ha => h a (List.mem_append.mpr (.inr ha))
    simp [eval, hl, hr]

private theorem vector_congr (v w : Valuation) (atoms : List Atom) (es : List Expr)
    (h : covered atoms es = true) (same : ∀ a ∈ atoms, v a = w a) :
    es.map (eval v) = es.map (eval w) := by
  apply List.map_congr_left
  intro e he
  apply eval_congr
  intro a ha
  exact same a (of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h e he) a ha))

theorem row_congr (v w : Valuation) (atoms : List Atom) (d : Domain)
    (h : covers atoms d = true) (same : ∀ a ∈ atoms, v a = w a) :
    row d v = row d w := by
  simp only [covers, Bool.and_eq_true] at h
  unfold row
  rw [vector_congr v w _ _ h.1.1 same, vector_congr v w _ _ h.1.2 same,
    vector_congr v w _ _ h.2 same]

theorem row_covered (v : Valuation) (atoms : List Atom) (d : Domain)
    (h : covers atoms d = true) :
    row d (asValues (atoms.filter v)) = row d v := by
  apply row_congr _ _ _ _ h
  intro a ha
  apply Bool.eq_iff_iff.mpr
  simp [asValues, List.mem_filter, ha]

/-- Trie of outputs indexed by authorized bit vectors. Each insert touches
    only one path and must preserve the output of every previous insert. -/
inductive Table
  | empty
  | node (entry : Option Bits) (zero one : Table)

namespace Table

def entry : Table → Option Bits
  | .empty => none
  | .node value _ _ => value

def child (t : Table) (b : Bool) : Table :=
  match t with
  | .empty => .empty
  | .node _ l r => if b then r else l

def lookup (t : Table) : Bits → Option Bits
  | [] => t.entry
  | b :: key => lookup (t.child b) key

def put (t : Table) (value : Bits) : Bits → Table
  | [] => .node (some value) (t.child false) (t.child true)
  | false :: key => .node t.entry (put (t.child false) value key) (t.child true)
  | true :: key => .node t.entry (t.child false) (put (t.child true) value key)

theorem lookup_put (t : Table) (value key : Bits) :
    (t.put value key).lookup key = some value := by
  induction key generalizing t with
  | nil => rfl
  | cons b key ih => cases b <;> exact ih _

theorem lookup_other (t : Table) (value key other : Bits) (hne : other ≠ key) :
    (t.put value key).lookup other = t.lookup other := by
  induction key generalizing other t with
  | nil =>
    cases other with
    | nil => contradiction
    | cons b _ => cases b <;> rfl
  | cons b key ih =>
    cases other with
    | nil => cases b <;> rfl
    | cons c other =>
      cases b <;> cases c <;> first | rfl | exact ih _ _ (by intro h; subst other; contradiction)

def Extends (t t' : Table) : Prop :=
  ∀ key value, t.lookup key = some value → t'.lookup key = some value

theorem put_extends (t : Table) (key value : Bits)
    (h : t.lookup key = none ∨ t.lookup key = some value) :
    Extends t (t.put value key) := by
  intro k v found
  by_cases same : k = key
  · subst k
    rw [lookup_put]
    rcases h with h | h
    · rw [h] at found; contradiction
    · exact h.symm.trans found
  · rw [lookup_other _ _ _ _ same]; exact found

end Table

def checkRows (t : Table) : List Row → Bool
  | [] => true
  | r :: rs =>
    if r.law = r.plan ∧ (t.lookup r.view = none ∨ t.lookup r.view = some r.plan) then
      checkRows (t.put r.plan r.view) rs
    else false

theorem checkRows_sound (rows : List Row) (t : Table) (ok : checkRows t rows = true) :
    ∃ t', Table.Extends t t' ∧
      ∀ r ∈ rows, r.law = r.plan ∧ t'.lookup r.view = some r.plan := by
  induction rows generalizing t with
  | nil => exact ⟨t, fun _ _ h => h, by simp⟩
  | cons r rs ih =>
    rw [checkRows] at ok
    split at ok
    · rename_i valid
      obtain ⟨t', ext, rest⟩ := ih _ ok
      refine ⟨t', ?_, List.forall_mem_cons.mpr ⟨⟨valid.1, ext _ _ (Table.lookup_put ..)⟩, rest⟩⟩
      exact fun k v h => ext k v (Table.put_extends _ _ _ valid.2 k v h)
    · contradiction

def checkDomain (atoms : List Atom) (d : Domain) : Bool :=
  covers atoms d &&
    checkRows .empty ((assignments atoms).map (fun p => row d (asValues p)))

/-- A successfully checked domain simultaneously proves ordered functional
    equality and factorization of the whole output through its authorized
    view. Neither claim relies on realizing synthetic random batches. -/
theorem checkDomain_sound (atoms : List Atom) (d : Domain)
    (ok : checkDomain atoms d = true) (M : Nat) :
    ∃ t : Table, ∀ xs : Window M, let r := row d (windowCounts xs)
      r.law = r.plan ∧ t.lookup r.view = some r.plan := by
  simp only [checkDomain, Bool.and_eq_true] at ok
  obtain ⟨t, _, valid⟩ := checkRows_sound _ _ ok.2
  refine ⟨t, ?_⟩
  intro xs
  have h := valid _ (List.mem_map_of_mem _ (assignment_mem xs atoms))
  rw [row_covered _ _ _ ok.1] at h
  exact h

theorem partition_refinement (atoms : List Atom) (d : Domain)
    (ok : checkDomain atoms d = true) {M : Nat} (xs ys : Window M)
    (same : (row d (windowCounts xs)).view = (row d (windowCounts ys)).view) :
    (row d (windowCounts xs)).plan = (row d (windowCounts ys)).plan := by
  obtain ⟨t, valid⟩ := checkDomain_sound _ _ ok M
  have eq := (valid xs).2
  rw [same] at eq
  exact Option.some.inj (eq.symm.trans (valid ys).2)

#print axioms checkDomain_sound
#print axioms partition_refinement

end Bucket
