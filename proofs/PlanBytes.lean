/-
  Independent decoder for a PDP1 plan and a separately approved owner.
  The owner bytes are the complete contract preimage. The implementation
  bytes encode a concrete postfix program for each global output slot.
  Decoding checks structure and bindings. Admission still has to check
  the prices, the evidence, and the correspondence to the physical code.
-/
import Physical

namespace Plan
open Physical

def maxOwnerBytes := 393216
def maxPlanBytes := 524288

/-- Each vector preserves its declaration order within the recipient. -/
structure Group where
  name : String
  views : List Program
  laws : List Program
  plans : List Program
  deriving DecidableEq, Repr

/-- Theory declarations pair an expanded named law with its own body. -/
structure Rule where
  name : String
  law : Program
  body : Program

/-- Preserve the owner's clock for composition. Zero means the associated
    cadence or allowance was absent from the source contract. -/
structure WindowPolicy where
  disjoint : Bool
  cadence : Nat
  allowance : Nat

structure Bundle where
  bits : Nat
  width : Nat
  fuel : Nat
  verify : Nat
  objective : Nat
  window : WindowPolicy
  rules : List Rule
  work : Nat
  depth : Nat
  groups : List Group
  /-- Global slot order as (recipient, law name), including repetitions. -/
  bindings : List (String × String)
  evidence : ByteArray

def Bundle.maximum (b : Bundle) : Nat := 2^b.bits - 1

def normalize (b : Bundle) (ps : List Program) :=
  ps.map (fun p => p.lower b.maximum b.width)

private structure Cursor where
  bytes : ByteArray
  pos : Nat := 0

private abbrev Parse := StateT Cursor (Except String)

private def byte : Parse Nat := do
  let s ← get
  if h : s.pos < s.bytes.size then
    set {s with pos := s.pos + 1}
    return s.bytes[s.pos].toNat
  else throw "truncated record"

/-- Fixed-width little-endian integers. Check the end before any access. -/
private def word (n : Nat) : Parse Nat := do
  let s ← get
  if h : s.pos + n ≤ s.bytes.size then
    let mut value := 0
    for hi : i in [:n] do
      have bound : i < n := hi.2
      let j := s.pos + (n - 1 - i)
      have hj : j < s.bytes.size := by omega
      value := 256 * value + s.bytes[j].toNat
    set {s with pos := s.pos + n}
    return value
  else throw "truncated integer"

/-- Compare in place without making a list of the owner bytes or trusting
    a digest embedded in the candidate. -/
private def expect (expected : ByteArray) (reason : String) : Parse Unit := do
  let s ← get
  if h : s.pos + expected.size ≤ s.bytes.size then
    for hi : i in [:expected.size] do
      have bound : i < expected.size := hi.2
      have hj : s.pos + i < s.bytes.size := by omega
      if s.bytes[s.pos + i] ≠ expected[i] then throw reason
    set {s with pos := s.pos + expected.size}
  else throw "truncated record"

private def reserved := ["true", "false", "batch", "law", "theory", "implement",
  "Min", "Max", "CountAtLeast", "CountBelow", "OrderStatistic"]

private def identifier (unit := false) : Parse String := do
  let n ← word 2
  if unit && n == 0 then return ""
  if n = 0 ∨ n > 96 then throw "invalid identifier length"
  let s ← get
  if s.pos + n > s.bytes.size then throw "truncated identifier"
  let some name := String.fromUTF8? (s.bytes.extract s.pos (s.pos + n))
    | throw "invalid identifier encoding"
  if !name.front.isAlpha || !name.all (fun c => c.isAlphanum || c == '_') ||
      reserved.contains name || (unit && ["u16", "u32", "u64"].contains name) then
    throw "invalid identifier"
  set {s with pos := s.pos + n}
  return name

private def query (tag : Nat) : Parse Query := do
  match tag with
  | 5 => return .rank (← word 2)
  | 6 => return .min
  | 7 => return .max
  | 8 => return .count (← word 8)
  | 9 => return .below (← word 8)
  | _ => throw "invalid physical opcode"

private def comparison : Parse Cmp := do
  match ← byte with
  | 0 => return .ge
  | 1 => return .gt
  | 2 => return .lt
  | 3 => return .le
  | _ => throw "invalid comparator"

def instructions : Bucket.Expr → Nat
  | .lit _ | .atom _ => 1
  | .inv e => instructions e + 1
  | .conj p q | .disj p q => instructions p + instructions q + 1

private def program (m n : Nat) : Parse Program := do
  let count ← word 2
  if count = 0 ∨ count > 128 then throw "invalid physical instruction count"
  let mut stack : List Program := []
  for _ in [:count] do
    let op ← byte
    match op with
    | 0 | 1 => stack := .lit (op == 1) :: stack
    | 2 =>
      let arg :: tail := stack | throw "missing physical operand"
      stack := .inv arg :: tail
    | 3 | 4 =>
      let rhs :: lhs :: tail := stack | throw "missing physical operands"
      stack := (if op = 3 then .conj lhs rhs else .disj lhs rhs) :: tail
    | _ =>
      let q ← query op
      let c ← comparison
      let k ← word 8
      stack := .test q c k :: stack
  let [p] := stack | throw "invalid physical stack"
  if !p.valid m n then throw "physical test outside the input type or window"
  if instructions (p.lower m n) > 128 then throw "too many normalized instructions"
  return p

private abbrev Names := List (String × Program)

/-- The serialized maps use strict bytewise ordering of ASCII identifiers. -/
private def named (m n : Nat) : Parse Names := do
  let count ← byte
  if count = 0 ∨ count > 64 then throw "invalid declaration count"
  let mut names : Names := []
  for _ in [:count] do
    let name ← identifier
    if let (prev, _) :: _ := names then
      if name ≤ prev then throw "duplicate or unsorted declaration"
    let p ← program m n
    names := (name, p) :: names
  return names

private structure Recipient where
  name : String
  quota : Nat
  views : List Program

private def recipients (m n : Nat) : Parse (Array Recipient) := do
  let count ← byte
  if count = 0 ∨ count > 16 then throw "invalid recipient count"
  let mut total := 0
  let mut result : Array Recipient := #[]
  for _ in [:count] do
    let name ← identifier
    if result.any (fun d => d.name == name) then throw "duplicate recipient"
    let quota ← byte
    if quota > 64 ∨ (name = "owner" ∧ quota ≠ 0) then throw "invalid recipient quota"
    let k ← byte
    total := total + k
    if k = 0 ∨ total > 64 then throw "invalid view count"
    let mut views := []
    for _ in [:k] do
      views := (← program m n) :: views
    result := result.push ⟨name, quota, views.reverse⟩
  return result

private structure Slot where
  name : String
  domain : Nat
  law : Program

private structure Owner where
  bits : Nat
  width : Nat
  fuel : Nat
  verify : Nat
  objective : Nat
  window : WindowPolicy
  rules : List Rule
  domains : Array Recipient
  slots : List Slot

private def readOwner : Parse Owner := do
  expect "Pasco decision contract v".toUTF8 "expected a typed owner contract"
  let version ← byte
  if version ≠ 49 ∧ version ≠ 50 then throw "unsupported owner version"
  if (← byte) ≠ 0 then throw "invalid owner prefix"
  let _service ← identifier
  let _unit ← identifier true
  let bits ← byte
  if bits ≠ 16 ∧ bits ≠ 32 ∧ bits ≠ 64 then throw "invalid scalar"
  let m := 2^bits - 1
  let n ← word 2
  if n = 0 ∨ n > 4096 then throw "invalid width"
  let fuel ← word 8
  let verify ← word 8
  if fuel ≥ 2^32 ∨ verify > 256000 then throw "invalid grant"
  let objective ← byte
  if objective = 0 ∨ objective > 3 then throw "invalid objective"
  let flag ← byte
  if flag > 1 then throw "invalid window flag"
  let window : WindowPolicy := ⟨flag == 1, ← word 8, ← word 8⟩
  let names ← named m n
  let mut rules : List Rule := []
  if version = 50 then
    let bodies ← named m n
    -- named collects in reverse order. Prepending restores canonical
    -- order for shared verifier accounting across all declarations.
    for (name, body) in bodies do
      let some law := names.lookup name | throw "undeclared theory"
      rules := ⟨name, law, body⟩ :: rules
  let domains ← recipients m n
  let count ← byte
  if count = 0 ∨ count > 64 then throw "invalid output count"
  let mut slots : List Slot := []
  for _ in [:count] do
    let name ← identifier
    let index ← byte
    if index ≥ domains.size then throw "undeclared recipient"
    let law ← program m n
    if names.lookup name ≠ some law then throw "slot differs from declared law"
    slots := ⟨name, index, law⟩ :: slots
  for hi : i in [:domains.size] do
    have bound : i < domains.size := hi.2
    let d := domains[i]
    if d.name ≠ "owner" ∧ (slots.filter (fun s => s.domain == i)).length > d.quota then
      throw "output count exceeds recipient quota"
  let s ← get
  if s.pos ≠ s.bytes.size then throw "trailing owner data"
  return ⟨bits, n, fuel, verify, objective, window, rules, domains, slots.reverse⟩

private def readBundle (owner : ByteArray) : Parse Bundle := do
  expect "PDP1".toUTF8 "expected PDP1"
  if (← word 4) ≠ owner.size then throw "owner size mismatch"
  expect owner "owner mismatch"
  let approved ← match readOwner.run' { bytes := owner } with
    | .error reason => throw reason
    | .ok result => pure result
  let work ← word 8
  let depth ← word 8
  expect "Pasco decision implementation v1\x00".toUTF8 "unsupported implementation"
  if (← byte) ≠ approved.bits then throw "scalar mismatch"
  if (← word 2) ≠ approved.width then throw "width mismatch"
  if (← byte) ≠ approved.slots.length then throw "output count mismatch"
  let mut bindings := []
  let mut groups : Array Group := approved.domains.map fun d => ⟨d.name, d.views, [], []⟩
  let mut implementations : Names := []
  for slot in approved.slots do
    let p ← program (2^approved.bits - 1) approved.width
    if let some prior := implementations.lookup slot.name then
      if prior ≠ p then throw "inconsistent implementation of repeated name"
    else
      implementations := (slot.name, p) :: implementations
    if h : slot.domain < groups.size then
      let g := groups[slot.domain]
      bindings := (g.name, slot.name) :: bindings
      groups := groups.set ⟨slot.domain, h⟩ {g with laws := slot.law :: g.laws, plans := p :: g.plans}
    else throw "undeclared recipient"
  let s ← get
  let size := s.bytes.size - s.pos
  if size = 0 ∨ size > 65536 then throw "invalid evidence length"
  let ordered := groups.toList.map fun g => {g with laws := g.laws.reverse, plans := g.plans.reverse}
  return ⟨approved.bits, approved.width, approved.fuel, approved.verify,
    approved.objective, approved.window, approved.rules, work, depth,
    ordered, bindings.reverse, s.bytes.extract s.pos s.bytes.size⟩

/-- The two files are separate inputs to the checker. The owner contract
    must have been approved independently of the implementation author. -/
def decodeBundle (owner artifact : ByteArray) : Except String Bundle := do
  if owner.size > maxOwnerBytes ∨ artifact.size > maxPlanBytes then throw "oversized input"
  readBundle owner |>.run' { bytes := artifact }

end Plan
