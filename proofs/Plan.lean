/-
  Independent checking of a physical PDP1 program against a separate
  typed contract. The evidence is a hint. Reconstruct the entire decision
  statement, check its resource limits and prove the result about running
  the physical queries on actual machine-width windows.
-/
import PDC
import Owner
import Temporal

namespace Plan
open Physical Bucket

def Bundle.programs (b : Bundle) := b.groups.bind Group.plans

def valid (b : Bundle) (ps : List Program) : Bool :=
  ps.all (fun p => p.valid b.maximum b.width)

def Group.validFor (g : Group) (b : Bundle) : Bool :=
  valid b g.views && valid b g.laws && valid b g.plans

def Group.domain (g : Group) (b : Bundle) : Domain :=
  ⟨normalize b g.views, normalize b g.laws, normalize b g.plans⟩

/-- Add the work across all ordered outputs, taking the maximum depth. -/
def total (prices : List (Nat × Nat)) : Nat × Nat :=
  prices.foldl (fun x y => (x.1 + y.1, max x.2 y.2)) (0, 0)

def Bundle.price (b : Bundle) (ps : List Program) : Nat × Nat :=
  total (ps.map fun p => (p.work b.bits b.width, p.depth b.bits b.width))

def Bundle.measured (b : Bundle) (xs : Window b.maximum) : Nat × Nat :=
  total (b.programs.map fun p => (p.charged b.bits xs).2)

def Bundle.reference (b : Bundle) (ps : List Program) (xs : Window b.maximum) : Bits :=
  ps.map (fun p => p.run xs)

def Bundle.execute (b : Bundle) (ps : List Program) (xs : Window b.maximum) : Bits :=
  ps.map (fun p => (p.charged b.bits xs).1)

def matchesEvidence (b : Bundle) (c : PDC.Certificate) : Bool :=
  decide (c.maxReading = b.maximum ∧ c.width = b.width ∧
    c.domains = b.groups.map (fun g => g.domain b) ∧
    c.version = PDC.canonicalVersion c.atoms.length ∧
    c.slotOrder.map (fun i => b.groups[i]?.map Group.name) =
      b.bindings.map (fun binding => some binding.1))

def check (b : Bundle) : PDC.Verdict :=
  if b.groups.all (fun g => g.validFor b) ≠ true then .invalid "invalid physical plan"
  else
  let result := checkOwner b
  if result ≠ .accepted then result
  else if b.price b.programs ≠ (b.work, b.depth) ∨ b.fuel < b.work then .rejected
  else match PDC.decode b.evidence with
    | .error reason => .invalid reason
    | .ok c => if matchesEvidence b c then PDC.checkWithLimit c b.verify else .rejected

def admit (owner artifact : ByteArray) : PDC.Verdict :=
  match decodeBundle owner artifact with
  | .error reason => .invalid reason
  | .ok b => check b

private theorem fits (b : Bundle) : b.maximum < 2^b.bits := by
  have h : 0 < 2^b.bits := Nat.pow_pos (by decide)
  unfold Bundle.maximum
  omega

private theorem reference_eq (b : Bundle) (ps : List Program) (ok : valid b ps = true)
    (xs : Window b.maximum) (len : xs.length = b.width) :
    b.reference ps xs = (normalize b ps).map (eval (windowCounts xs)) := by
  simp only [Bundle.reference, normalize, List.map_map]
  exact List.map_congr_left fun p hp => p.run_eq xs len (List.all_eq_true.mp ok p hp)

private theorem execute_eq (b : Bundle) (ps : List Program) (ok : valid b ps = true)
    (xs : Window b.maximum) (len : xs.length = b.width) :
    b.execute ps xs = (normalize b ps).map (eval (windowCounts xs)) := by
  rw [← reference_eq b ps ok xs len]
  exact List.map_congr_left fun p hp =>
    congrArg Prod.fst (p.charged_eq b.bits xs len (List.all_eq_true.mp ok p hp) (fits b))

private theorem measured_eq (b : Bundle) (ok : b.groups.all (fun g => g.validFor b) = true)
    (xs : Window b.maximum) (len : xs.length = b.width) :
    b.measured xs = b.price b.programs := by
  apply congrArg total
  apply List.map_congr_left
  intro p hp
  obtain ⟨g, hg, member⟩ := List.mem_bind.mp hp
  have h := List.all_eq_true.mp ok g hg
  simp only [Group.validFor, Bool.and_eq_true] at h
  exact congrArg Prod.snd (p.charged_eq b.bits xs len (List.all_eq_true.mp h.2 p member) (fits b))

/-- One logical recipient. Each program vector uses the original order,
    including duplicate output slots. -/
def Agrees (b : Bundle) (g : Group) : Prop :=
  ∀ xs ys : Window b.maximum, xs.length = b.width → ys.length = b.width →
    b.reference g.laws xs = b.execute g.plans xs ∧
    (b.reference g.views xs = b.reference g.views ys →
      b.execute g.plans xs = b.execute g.plans ys)

private theorem agreed (b : Bundle) (g : Group) (ok : g.validFor b = true)
    (c : PDC.Certificate) (e : matchesEvidence b c = true)
    (checked : PDC.checkWithLimit c b.verify = .accepted) (hg : g ∈ b.groups) :
    Agrees b g := by
  simp only [matchesEvidence, decide_eq_true_eq] at e
  have member : g.domain b ∈ c.domains := by
    rw [e.2.2.1]
    exact List.mem_map_of_mem (fun x : Group => x.domain b) hg
  have h := PDC.checkWithLimit_sound c b.verify checked (g.domain b) member
  rw [e.1] at h
  simp only [Group.validFor, Bool.and_eq_true] at ok
  intro xs ys lx ly
  rw [reference_eq b _ ok.1.2 xs lx, execute_eq b _ ok.2 xs lx,
      reference_eq b _ ok.1.1 xs lx, reference_eq b _ ok.1.1 ys ly,
      execute_eq b _ ok.2 ys ly]
  exact h xs ys

/-- Statements refer to the independent Lean interpretation of these exact
    bytes. Work and depth are recomputed from execution on each window.
    The time of a compiled Rust program and delivery to physical sinks are
    outside this theorem. -/
theorem admit_sound (owner artifact : ByteArray) (ok : admit owner artifact = .accepted) :
    ∃ b, decodeBundle owner artifact = .ok b ∧ checkOwner b = .accepted ∧
      (∀ xs : Window b.maximum, xs.length = b.width →
        b.measured xs = (b.work, b.depth) ∧ b.work ≤ b.fuel) ∧
      (∃ c, PDC.decode b.evidence = .ok c ∧ matchesEvidence b c = true ∧
        PDC.checkWithLimit c b.verify = .accepted) ∧
      ∀ g ∈ b.groups, Agrees b g := by
  unfold admit at ok
  split at ok
  · contradiction
  · rename_i b parsed
    refine ⟨b, parsed, ?_⟩
    unfold check at ok
    split at ok
    · contradiction
    rename_i valid
    have validated := Decidable.byContradiction valid
    dsimp only at ok
    split at ok
    · contradiction
    rename_i approved
    refine ⟨Decidable.byContradiction approved, ?_⟩
    split at ok
    · contradiction
    rename_i cost
    split at ok
    · contradiction
    rename_i c decoded
    split at ok
    · rename_i same
      constructor
      · intro xs len
        rw [measured_eq b validated xs len]
        exact ⟨Decidable.byContradiction (fun h => cost (.inl h)),
          Nat.le_of_not_gt (fun h => cost (.inr h))⟩
      · refine ⟨⟨c, decoded, same, ok⟩, ?_⟩
        exact fun g hg => agreed b g (List.all_eq_true.mp validated g hg) c same ok hg
    · contradiction

/-- Turn an admitted program into a sensor for the clocked contract.
    The type fixes the law, grant and input shape while allowing the
    physical implementation to change between ticks. -/
def checkedSensor (owner artifact : ByteArray) (b : Bundle) (g : Group)
    (accepted : admit owner artifact = .accepted)
    (parsed : decodeBundle owner artifact = .ok b) (member : g ∈ b.groups) :
    Temporal.Sensor
      (fun x : {xs : Window b.maximum // xs.length = b.width} => b.reference g.views x.val)
      (fun x => b.reference g.laws x.val) :=
  have h : Agrees b g := by
    obtain ⟨bundle, eq, _, _, _, sound⟩ := admit_sound _ _ accepted
    rw [parsed] at eq
    cases eq
    exact sound g member
  { read := fun x => b.execute g.plans x.val
    agrees := fun x => (h x.val x.val x.property x.property).1.symm
    permitted := fun x y => (h x.val y.val x.property y.property).2 }

/-- info: 'Plan.checkedSensor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms checkedSensor
/-- info: 'Plan.admit_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms admit_sound
end Plan
