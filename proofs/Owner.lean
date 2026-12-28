/-
  Check the typed owner before considering any replacement. Source parsing,
  expansion of references and approval of these bytes remain owner duties.
  Every declaration here is a closed pair, including unused theories.
-/
import PDC
import PlanBytes

namespace Plan
open Physical Bucket PDC

private structure Size where
  atoms : List Atom
  bytes : Nat
  terms : Nat

/-- Reconstruct PDC accounting directly from the normalized statement.
    Nine fixed bytes include both vector counts. Add a view count per domain,
    an index per slot, a two-byte length per expression and ten payload bytes
    per atom occurrence. Every instruction also contributes its opcode. -/
private def measure (domains : List Domain) : Option Size := do
  let mut bytes := 9 + domains.length
  let mut terms := 0
  let mut atoms := []
  for d in domains do
    bytes := bytes + d.laws.length
    for e in d.views ++ d.laws ++ d.plans do
      let n := instructions e
      let hits := atomsOf e
      terms := terms + n
      bytes := bytes + 2 + n + 10 * hits.length
      guard (bytes ≤ maxBytes)
      for a in hits do
        atoms := trackAtom atoms a
  let ordered := if atoms.length ≤ maxSearchAtoms then atoms.foldr insertAtom [] else atoms
  return ⟨ordered, bytes, terms⟩

/-- Routing is fixed by the typed contract. Only the per-domain ordered
    vectors are needed for checking these locally reconstructed obligations. -/
private def Size.certificate (s : Size) (b : Bundle) (ds : List Domain) : Certificate :=
  { maxReading := b.maximum, width := b.width, atoms := s.atoms, domains := ds,
    bytes := s.bytes, instructions := s.terms, version := canonicalVersion s.atoms.length }

private def verify (b : Bundle) (ds : List Domain) (limit : Nat) : Verdict × Nat :=
  match measure ds with
  | none => (.exhausted, 0)
  | some s => checkMetered (s.certificate b ds) limit

/-- A non-regression is always reusable. Only an explicit work or depth
    objective allows a tradeoff, and requires strict improvement on it. -/
private def reusable (b : Bundle) (r : Rule) : Bool :=
  let w := r.law.work b.bits b.width
  let d := r.law.depth b.bits b.width
  let w' := r.body.work b.bits b.width
  let d' := r.body.depth b.bits b.width
  decide ((w' ≤ w ∧ d' ≤ d) ∨ (b.objective = 1 ∧ w' < w) ∨ (b.objective = 2 ∧ d' < d))

private def obligation (b : Bundle) (r : Rule) : Domain :=
  let law := r.law.lower b.maximum b.width
  ⟨[law], [law], [r.body.lower b.maximum b.width]⟩

private def checkRules (b : Bundle) : List Rule → Nat → Verdict
  | [], _ => .accepted
  | r :: rs, limit =>
    if r.law.valid b.maximum b.width && r.body.valid b.maximum b.width then
      let result := verify b [obligation b r] limit
      if result.1 ≠ .accepted then result.1
      else if reusable b r then checkRules b rs result.2 else .rejected
    else .invalid "ill-typed theory"

private def referenceDomain (b : Bundle) (g : Group) : Domain :=
  let laws := normalize b g.laws
  ⟨normalize b g.views, laws, laws⟩

/-- As in Rust, all theory pairs share one allowance. Reference disclosure
    gets its own allowance, independent of the replacement proof. -/
def checkOwner (b : Bundle) : Verdict :=
  let rules := checkRules b b.rules b.verify
  if rules ≠ .accepted then rules
  else if (b.groups.bind Group.laws).foldl (fun s p => s + p.work b.bits b.width) 0 > b.fuel then
    .rejected
  else (verify b (b.groups.map (referenceDomain b)) b.verify).1

private theorem verify_agrees (b : Bundle) (d : Domain) (limit : Nat)
    (ok : (verify b [d] limit).1 = .accepted) (xs : Window b.maximum) :
    (row d (windowCounts xs)).law = (row d (windowCounts xs)).plan := by
  unfold verify at ok
  split at ok
  · contradiction
  · rename_i s _
    exact (checkWithLimit_sound (s.certificate b [d]) limit ok d (by simp [Size.certificate])
      xs xs).1

private theorem rules_sound (b : Bundle) (rules : List Rule) (limit : Nat)
    (ok : checkRules b rules limit = .accepted) :
    ∀ r ∈ rules, ∀ xs : Window b.maximum, xs.length = b.width → r.law.run xs = r.body.run xs := by
  induction rules generalizing limit with
  | nil => simp
  | cons r rs ih =>
    rw [checkRules] at ok
    split at ok
    · rename_i valid
      dsimp only at ok
      split at ok
      · contradiction
      rename_i accepted
      split at ok
      · rw [List.forall_mem_cons]
        refine ⟨?_, ih _ ok⟩
        intro xs len
        have pair := verify_agrees b (obligation b r) limit
          (Decidable.byContradiction accepted) xs
        simp only [Bool.and_eq_true] at valid
        rw [r.law.run_eq xs len valid.1, r.body.run_eq xs len valid.2]
        simpa [obligation, row] using pair
      · contradiction
    · contradiction

/-- Even an unused theory body equals its declared law on every legal input. -/
theorem checkOwner_rules (b : Bundle) (ok : checkOwner b = .accepted) :
    ∀ r ∈ b.rules, ∀ xs : Window b.maximum, xs.length = b.width → r.law.run xs = r.body.run xs := by
  unfold checkOwner at ok
  dsimp only at ok
  split at ok
  · contradiction
  · rename_i checked
    exact rules_sound b _ _ (Decidable.byContradiction checked)

/-- info: 'Plan.checkOwner_rules' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms checkOwner_rules

end Plan
