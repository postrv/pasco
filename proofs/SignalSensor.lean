/-
  One recipient of an admitted physical plan. Across replacements the
  owner, ordered law and grant, input type and stage allowance stay fixed.
  Each reading pays for the entire admitted bundle, including other slots.
-/
import Plan
import Monitor

namespace SignalSensor
open Bucket

structure Contract where
  owner : ByteArray
  recipient : String
  bindings : List (String × String)
  bits : Nat
  width : Nat
  views : List Physical.Program
  laws : List Physical.Program
  ownerFuel : Nat
  fuel : Nat

def Contract.ofGroup (owner : ByteArray) (b : Plan.Bundle) (g : Plan.Group)
    (fuel : Nat) : Contract :=
  ⟨owner, g.name, b.bindings, b.bits, b.width, g.views, g.laws, b.fuel, fuel⟩

abbrev Contract.Input (c : Contract) := {xs : Window (2^c.bits - 1) // xs.length = c.width}

def Contract.observe (c : Contract) : Temporal.Measurement c.Input :=
  fun x => c.views.map (fun p => p.run x.val)

def Contract.law (c : Contract) : Temporal.Measurement c.Input :=
  fun x => c.laws.map (fun p => p.run x.val)

/-- The index excludes physical programs and prices, allowing independent
    replacements. The composition can impose a tighter cap than the owner.
    Both checks apply to every replacement, including a rollback. -/
inductive Admitted : Contract → Type where
  | checked (owner artifact : ByteArray) (b : Plan.Bundle) (g : Plan.Group) (fuel : Nat)
      (accepted : Plan.admit owner artifact = .accepted)
      (parsed : Plan.decodeBundle owner artifact = .ok b)
      (member : g ∈ b.groups) (fits : b.work ≤ fuel) :
      Admitted (Contract.ofGroup owner b g fuel)

/-- An owner can reserve work for the full horizon by checking each
    proposed price against the same total, including after a swap. -/
def Admitted.ofBudget (owner artifact : ByteArray) (b : Plan.Bundle) (g : Plan.Group)
    (ticks budget : Nat) (positive : 0 < ticks)
    (accepted : Plan.admit owner artifact = .accepted)
    (parsed : Plan.decodeBundle owner artifact = .ok b)
    (member : g ∈ b.groups) (fits : b.work * ticks ≤ budget) :
    Admitted (Contract.ofGroup owner b g (budget / ticks)) :=
  .checked owner artifact b g _ accepted parsed member ((Nat.le_div_iff_mul_le positive).mpr fits)

variable {c : Contract}

def Admitted.sensor (p : Admitted c) : Temporal.Sensor c.observe c.law :=
  match p with
  | .checked owner artifact b g _ accepted parsed member _ =>
      Plan.checkedSensor owner artifact b g accepted parsed member

def Admitted.price (p : Admitted c) : Nat × Nat :=
  match p with
  | .checked _ _ b _ _ _ _ _ _ => (b.work, b.depth)

def Admitted.measured (p : Admitted c) : c.Input → Nat × Nat :=
  match p with
  | .checked _ _ b _ _ _ _ _ _ => fun x => b.measured x.val

/-- Measured work and depth are those of the exact physical bundle that
    supplied the sensor. Only work is subject to the two fuel caps. -/
theorem Admitted.metered (p : Admitted c) (x : c.Input) :
    p.measured x = p.price ∧ p.price.1 ≤ c.ownerFuel ∧ p.price.1 ≤ c.fuel := by
  cases p with
  | checked owner artifact b g fuel accepted parsed member fits =>
    obtain ⟨bundle, eq, _, measured, _, _⟩ := Plan.admit_sound owner artifact accepted
    rw [parsed] at eq
    cases eq
    obtain ⟨charge, ownerBound⟩ := measured x.val x.property
    exact ⟨charge, ownerBound, fits⟩

structure Frame (c : Contract) where
  plan : Admitted c
  sample : Option c.Input

/-- Monitor chooses the controller separately, so no threshold swaps
    are needed in the underlying temporal frame. -/
def Frame.temporal (f : Frame c) : Temporal.Frame c.observe c.law :=
  ⟨[], f.plan.sensor, f.sample⟩

def Frame.visible (f : Frame c) := Temporal.visible f.temporal
def Frame.released (f : Frame c) := Monitor.released f.temporal

theorem Frame.agrees (f : Frame c) : f.released = f.sample.map c.law := by
  change f.sample.map f.plan.sensor.read = _
  cases f.sample with
  | none => rfl
  | some x => exact congrArg some (f.plan.sensor.agrees x)

theorem Frame.same_release (f g : Frame c) (same : f.visible = g.visible) :
    f.released = g.released := by
  change f.sample.map c.observe = g.sample.map c.observe at same
  change f.sample.map f.plan.sensor.read = g.sample.map g.plan.sensor.read
  cases hf : f.sample <;> cases hg : g.sample <;> simp [hf, hg] at same ⊢
  rename_i x y
  rw [f.plan.sensor.permitted x y same, f.plan.sensor.agrees y, g.plan.sensor.agrees y]

/-- Neither the raw windows nor the installed physical plans need be
    equal. Public absence and the recipient's ordered views must agree. -/
theorem same_releases (fs gs : List (Frame c))
    (same : fs.map Frame.visible = gs.map Frame.visible) :
    fs.map Frame.released = gs.map Frame.released := by
  induction fs generalizing gs with
  | nil => cases gs <;> simp_all
  | cons f fs ih =>
    cases gs with
    | nil => contradiction
    | cons g gs =>
      simp only [List.map_cons, List.cons.injEq] at same ⊢
      exact ⟨f.same_release g same.1, ih gs same.2⟩

/-- Missing observations run no physical programs. This accounts for
    sensor work only, excluding monitoring, verification and delivery. -/
def Frame.work (f : Frame c) : Nat :=
  match f.sample with
  | none => 0
  | some x => (f.plan.measured x).1

theorem Frame.work_le (f : Frame c) : f.work ≤ c.fuel := by
  unfold work
  split
  · exact Nat.zero_le _
  · rename_i x _
    obtain ⟨eq, _, fits⟩ := f.plan.metered x
    rw [eq]
    exact fits

def totalWork : List (Frame c) → Nat
  | [] => 0
  | f :: fs => f.work + totalWork fs

theorem totalWork_le (fs : List (Frame c)) : totalWork fs ≤ fs.length * c.fuel := by
  induction fs with
  | nil => simp [totalWork]
  | cons f fs ih =>
    rw [totalWork, List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact Nat.add_le_add ih f.work_le

/-- Reserving the per-window cap for every scheduled tick covers every
    prefix, even if the physical implementation changes at each tick. -/
theorem totalWork_budget (fs : List (Frame c)) {ticks budget : Nat}
    (within : fs.length ≤ ticks) (grant : ticks * c.fuel ≤ budget) :
    totalWork fs ≤ budget :=
  Nat.le_trans (totalWork_le fs) (Nat.le_trans (Nat.mul_le_mul_right c.fuel within) grant)

/-- info: 'SignalSensor.Admitted.ofBudget' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Admitted.ofBudget
/-- info: 'SignalSensor.Admitted.sensor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Admitted.sensor
/-- info: 'SignalSensor.Admitted.metered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Admitted.metered
/-- info: 'SignalSensor.Frame.agrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Frame.agrees
/-- info: 'SignalSensor.Frame.same_release' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Frame.same_release
/-- info: 'SignalSensor.same_releases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms same_releases
/-- info: 'SignalSensor.Frame.work_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Frame.work_le
/-- info: 'SignalSensor.totalWork_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms totalWork_le
/-- info: 'SignalSensor.totalWork_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms totalWork_budget

end SignalSensor
