/-
  An independent, bounded decoder for the Rust host's PDC1 certificates.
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

private def readCertificate : Parse Certificate := do
  for c in [80, 68, 67, 49] do
    if (← byte) ≠ c then throw "expected PDC1"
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
  for _ in [:slots] do
    let index ← byte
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
  return ⟨m, n, s.atoms, domains.toList, s.pos, s.instructions⟩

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

/-- Charge all assignments before enumerating them, then charge all the
    expressions on feasible rows before building a single output table. -/
def check (c : Certificate) : Verdict :=
  let k := c.atoms.length
  let cost := c.bytes + 2 ^ k * (1 + k)
  if cost > maxWork then .exhausted else
  let choices := assignments c.atoms
  if cost + choices.length * (c.instructions + c.domains.length) > maxWork then
    .exhausted
  else if c.domains.all fun d =>
      covers c.atoms d && checkRows .empty (choices.map fun p => row d (asValues p)) then
    .accepted
  else .rejected

def replay (bytes : ByteArray) : Verdict :=
  match decode bytes with
  | .error e => .invalid e
  | .ok c => check c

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
    refine ⟨c, h, ?_⟩
    intro d hd
    unfold check at ok
    dsimp only at ok
    split at ok
    · contradiction
    split at ok
    · contradiction
    split at ok
    · rename_i valid
      exact checkDomain_sound c.atoms d (List.all_eq_true.mp valid d hd) c.maxReading
    · contradiction

#print axioms replay_sound

end PDC
