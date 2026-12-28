/-
  An independent, bounded decoder for the Rust host's PDC1 and PDC2 certificates.
  There is no dependency on the host, its parser or the search procedure.
  Byte order is little endian. Counts and lengths are validated before use.
-/
import Decision

namespace PDC
open Bucket

def maxBytes := 65536
def maxWork := 256000

structure Certificate where
  maxReading : Nat
  width : Nat
  atoms : List Atom
  domains : List Domain
  bytes : Nat
  instructions : Nat
  v2 : Bool := false
  /-- Retain global binding order for the physical checker. -/
  slotOrder : List Nat := []

private structure Cursor where
  bytes : ByteArray
  pos : Nat := 0
  atoms : List Atom := []
  instructions : Nat := 0

private abbrev Parse := StateT Cursor (Except String)

private def byte : Parse Nat := do
  let s ← get
  if h : s.pos < s.bytes.size then
    set {s with pos := s.pos + 1}
    return (s.bytes.get ⟨s.pos, h⟩).toNat
  else
    throw "truncated certificate"

private def readLE (count : Nat) : Parse Nat := do
  let mut value := 0
  for i in [:count] do
    value := value + (← byte) * 256 ^ i
  return value

private def readAtom (m n : Nat) : Parse Atom := do
  let t ← readLE 8
  let k ← readLE 2
  if t = 0 ∨ t > m ∨ k = 0 ∨ k > n then throw "atom outside the domain"
  let a : Atom := ⟨t, k⟩
  let s ← get
  if a ∉ s.atoms then
    if s.atoms.length ≥ 16 then throw "too many atoms"
    set {s with atoms := a :: s.atoms}
  return a

private def readExpr (m n : Nat) : Parse Expr := do
  let count ← readLE 2
  if count = 0 ∨ count > 128 then throw "invalid instruction count"
  modify fun s => {s with instructions := s.instructions + count}
  let mut stack : List Expr := []
  for _ in [:count] do
    let op ← byte
    match op with
    | 0 => stack := .lit false :: stack
    | 1 => stack := .lit true :: stack
    | 2 =>
      let arg :: tail := stack | throw "missing operand"
      stack := .inv arg :: tail
    | 3 | 4 =>
      let rhs :: lhs :: tail := stack | throw "missing operand"
      stack := (if op = 3 then .conj lhs rhs else .disj lhs rhs) :: tail
    | 5 => stack := .atom (← readAtom m n) :: stack
    | _ => throw "unknown instruction"
  let [e] := stack | throw "invalid final stack"
  return e

-- Match Rust's high-to-low branching order, including when a partial
-- search already contains a counterexample before the budget runs out.
def insertAtom (a : Atom) : List Atom → List Atom
  | [] => [a]
  | b :: rest =>
    if a.threshold > b.threshold ∨ a.threshold = b.threshold ∧ a.needed > b.needed then
      a :: b :: rest
    else b :: insertAtom a rest

private def readCertificate : Parse Certificate := do
  for c in [80, 68, 67] do
    if (← byte) ≠ c then throw "expected PDC"
  let version ← byte
  if version ≠ 49 ∧ version ≠ 50 then throw "unknown PDC version"
  let bits ← byte
  if bits ≠ 16 ∧ bits ≠ 32 ∧ bits ≠ 64 then throw "invalid scalar width"
  let m := 2 ^ bits - 1
  let n ← readLE 2
  if n = 0 ∨ n > 4096 then throw "invalid window width"
  let count ← byte
  if count = 0 ∨ count > 16 then throw "invalid domain count"
  let mut views := 0
  let mut domains : Array Domain := #[]
  for _ in [:count] do
    let k ← byte
    views := views + k
    if k = 0 ∨ views > 64 then throw "invalid view count"
    let mut claims := []
    for _ in [:k] do
      claims := (← readExpr m n) :: claims
    domains := domains.push ⟨claims.reverse, [], []⟩
  let slots ← byte
  if slots = 0 ∨ slots > 64 then throw "invalid slot count"
  let mut order := []
  for _ in [:slots] do
    let index ← byte
    order := index :: order
    if h : index < domains.size then
      let d := domains[index]
      let law ← readExpr m n
      let plan ← readExpr m n
      domains := domains.set ⟨index, h⟩
        {d with laws := d.laws ++ [law], plans := d.plans ++ [plan]}
    else
      throw "undeclared domain"
  let s ← get
  if s.pos ≠ s.bytes.size then throw "trailing data"
  let v2 := version == 50
  let atoms := if v2 then s.atoms.foldr insertAtom [] else s.atoms
  return ⟨m, n, atoms, domains.toList, s.pos, s.instructions, v2, order.reverse⟩

def decode (bytes : ByteArray) : Except String Certificate := do
  if bytes.size > maxBytes then throw "oversized certificate"
  let (c, _) ← readCertificate.run {bytes}
  return c

inductive Verdict
  | accepted
  | rejected
  | exhausted
  | invalid (reason : String)
  deriving DecidableEq, Repr

private def allRows (c : Certificate) (rows : List (List Atom)) : Bool :=
  c.domains.all fun d =>
    covers c.atoms d && checkRows .empty (rows.map fun p => row d (asValues p))

/-- PDC1 charges for every assignment, even impossible ones. -/
private def checkV1 (c : Certificate) (limit : Nat) : Verdict × Nat :=
  let k := c.atoms.length
  let cost := c.bytes + 2 ^ k * (1 + k)
  if cost > limit then (.exhausted, 0) else
  let choices := assignments c.atoms
  let total := cost + choices.length * (c.instructions + c.domains.length)
  if total > limit then (.exhausted, 0)
  else if allRows c choices then (.accepted, limit - total) else (.rejected, 0)

/-- PDC2 charges once for the encoded problem, the implication matrix and
    the per-slot projection checks. The fallback pays for a path per row
    plus instruction and domain evaluation. Never round the allowance up. -/
private def checkV2 (c : Certificate) (limit : Nat) : Verdict × Nat :=
  let k := c.atoms.length
  let slots := c.domains.foldl (fun n d => n + d.plans.length) 0
  let cost := c.bytes + k * k + slots
  if cost > limit then (.exhausted, 0)
  else if c.domains.all fun d => covers c.atoms d && compositional d then
    (.accepted, limit - cost)
  else
    let perRow := k + c.instructions + c.domains.length
    let fuel := (limit - cost) / perRow
    let search := explore [] [] fuel c.atoms
    if allRows c search.rows then
      if search.complete then (.accepted, limit - cost - search.rows.length * perRow)
      else (.exhausted, 0)
    else (.rejected, 0)

/-- Return unspent fuel only on success, for a sequence of obligations
    sharing a single verifier allowance. Every failure ends that sequence. -/
def checkMetered (c : Certificate) (limit : Nat) : Verdict × Nat :=
  if c.atoms.length > 16 then (.invalid "too many atoms", 0)
  else if c.v2 then checkV2 c (min limit maxWork) else checkV1 c (min limit maxWork)

/-- Use this after decode, with a tighter owner budget when available. -/
def checkWithLimit (c : Certificate) (limit : Nat) : Verdict :=
  (checkMetered c limit).1

def check (c : Certificate) : Verdict := checkWithLimit c maxWork

def replay (bytes : ByteArray) : Verdict :=
  match decode bytes with
  | .error e => .invalid e
  | .ok c => check c

private def Factors (c : Certificate) : Prop :=
  ∀ d ∈ c.domains, ∃ t : Table, ∀ xs : Window c.maxReading,
    let r := row d (windowCounts xs)
    r.law = r.plan ∧ t.lookup r.view = some r.plan

private theorem allRows_sound (c : Certificate) (rows : List (List Atom))
    (checked : allRows c rows = true)
    (total : ∀ xs : Window c.maxReading, c.atoms.filter (windowCounts xs) ∈ rows) :
    Factors c := by
  intro d hd
  unfold allRows at checked
  have h := List.all_eq_true.mp checked d hd
  simp only [Bool.and_eq_true] at h
  obtain ⟨t, _, valid⟩ := checkRows_sound _ _ h.2
  refine ⟨t, ?_⟩
  intro xs
  have holds := valid _ (List.mem_map_of_mem _ (total xs))
  rw [row_covered _ _ _ h.1] at holds
  exact holds

private theorem checkV1_sound (c : Certificate) (limit : Nat)
    (ok : (checkV1 c limit).1 = .accepted) : Factors c := by
  unfold checkV1 at ok
  dsimp only at ok
  split at ok
  · contradiction
  split at ok
  · contradiction
  split at ok
  · rename_i valid
    exact allRows_sound c _ valid (fun xs => assignment_mem xs _)
  · contradiction

private theorem checkV2_sound (c : Certificate) (limit : Nat)
    (ok : (checkV2 c limit).1 = .accepted) : Factors c := by
  unfold checkV2 at ok
  dsimp only at ok
  split at ok
  · contradiction
  split at ok
  · rename_i valid
    intro d hd
    have h := List.all_eq_true.mp valid d hd
    simp only [Bool.and_eq_true] at h
    exact checkDomain_sound _ _ (compositional_sound _ _ h.1 h.2) _
  split at ok
  · rename_i valid
    split at ok
    · rename_i done
      apply allRows_sound c _ valid
      intro xs
      exact explore_mem xs c.atoms [] [] _ (by simp) (by simp) done
    · contradiction
  · contradiction

private theorem factors (c : Certificate) (limit : Nat)
    (ok : checkWithLimit c limit = .accepted) : Factors c := by
  unfold checkWithLimit checkMetered at ok
  split at ok
  · contradiction
  split at ok
  · exact checkV2_sound c _ ok
  · exact checkV1_sound c _ ok

theorem checkWithLimit_sound (c : Certificate) (limit : Nat)
    (ok : checkWithLimit c limit = .accepted) :
    ∀ d ∈ c.domains, ∀ xs ys : Window c.maxReading,
      (row d (windowCounts xs)).law = (row d (windowCounts xs)).plan ∧
      ((row d (windowCounts xs)).view = (row d (windowCounts ys)).view →
        (row d (windowCounts xs)).plan = (row d (windowCounts ys)).plan) := by
  intro d hd xs ys
  obtain ⟨_, valid⟩ := factors c limit ok d hd
  refine ⟨(valid xs).1, ?_⟩
  intro same
  have eq := (valid xs).2
  rw [same] at eq
  exact Option.some.inj (eq.symm.trans (valid ys).2)

/-- This claim is about the semantics of exactly the domains decoded from
    the supplied bytes. It does not identify the owner's approved source. -/
theorem replay_sound (bytes : ByteArray) (ok : replay bytes = .accepted) :
    ∃ c, decode bytes = .ok c ∧ ∀ d ∈ c.domains, ∃ t : Table,
      ∀ xs : Window c.maxReading, let r := row d (windowCounts xs)
        r.law = r.plan ∧ t.lookup r.view = some r.plan := by
  unfold replay at ok
  split at ok
  · contradiction
  · rename_i c h
    exact ⟨c, h, factors c maxWork ok⟩

#print axioms checkWithLimit_sound
#print axioms replay_sound

end PDC
