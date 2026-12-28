/-
  The receiver's effect is a local rollout register. The requested share,
  pause flag and logical receipt occupy the same durable record. A successful
  reply means the host has synchronized the record. Calls serialize at this
  destination, independently of the sender's lock.
-/
import Recovery

namespace Register
open Recovery (Intent Record recover)

variable {i j : Intent}

/-- One slot per receiver scope. True indicates the first application.
    A retry of the same intent can only return the stored result. -/
def receive (i : Intent) (seen : Option Intent) : Option (Option Intent × Bool) :=
  if i.action = .hold then none
  else match seen with
    | none => some (some i, true)
    | some j => if i = j then some (some i, false) else none

theorem first (h : i.action ≠ .hold) : receive i none = some (some i, true) := by
  simp [receive, h]

theorem retry (h : i.action ≠ .hold) : receive i (some i) = some (some i, false) := by
  simp [receive, h]

theorem conflict (bad : i ≠ j) : receive i (some j) = none := by
  simp [receive, bad]

theorem hold (h : i.action = .hold) (seen : Option Intent) : receive i seen = none := by
  simp [receive, h]

theorem received {before after : Option Intent} {fresh : Bool}
    (ok : receive i before = some (after, fresh)) :
    i.action ≠ .hold ∧ after = some i ∧
      ((before = none ∧ fresh = true) ∨ (before = some i ∧ fresh = false)) := by
  by_cases h : i.action = .hold
  · rw [hold h] at ok; contradiction
  cases before with
  | none => rw [first h] at ok; cases ok; exact ⟨h, rfl, .inl ⟨rfl, rfl⟩⟩
  | some j =>
    by_cases e : i = j
    · subst j; rw [retry h] at ok; cases ok; exact ⟨h, rfl, .inr ⟨rfl, rfl⟩⟩
    · rw [conflict e] at ok; contradiction

structure State where
  candidateBps : Nat
  frozen : Bool
  seen : Option Intent
  deriving DecidableEq

/-- Compute the only acceptable payload for a given resident receipt.
    The hold case is unreachable after a successful commit. -/
def image (initial : Nat) : Option Intent → State
  | none => ⟨initial, false, none⟩
  | some i => match i.action with
    | .advance => ⟨10000, false, some i⟩
    | .rollback => ⟨0, false, some i⟩
    | .pause => ⟨initial, true, some i⟩
    | .hold => ⟨initial, false, none⟩

def Valid (initial : Nat) := 0 < initial ∧ initial < 10000
instance (initial : Nat) : Decidable (Valid initial) := by unfold Valid; infer_instance

/-- A spent register can only answer an exact retry. A receipt with a
    different effect, or a changed share without a receipt, blocks use. -/
def commit (initial : Nat) (i : Intent) (s : State) : Option (State × Bool) :=
  if Valid initial ∧ i.action ≠ .hold then
    if s = image initial none then some (image initial (some i), true)
    else if s = image initial (some i) then some (s, false)
    else none
  else none

variable {initial : Nat} {s t : State} {fresh : Bool}

private theorem seen_image (n : Nat) (h : i.action ≠ .hold) :
    (image n (some i)).seen = some i := by
  cases e : i.action <;> simp [image, e] at h ⊢

theorem commit_sound (ok : commit initial i s = some (t, fresh)) :
    Valid initial ∧ i.action ≠ .hold ∧ t = image initial (some i) ∧ t.seen = some i ∧
      ((s = image initial none ∧ fresh = true) ∨ (s = t ∧ fresh = false)) := by
  unfold commit at ok
  split at ok
  · rename_i authorized
    split at ok
    · rename_i empty
      cases ok
      exact ⟨authorized.1, authorized.2, rfl, seen_image _ authorized.2, .inl ⟨empty, rfl⟩⟩
    · split at ok
      · rename_i applied
        cases ok
        subst s
        exact ⟨authorized.1, authorized.2, rfl, seen_image _ authorized.2, .inr ⟨rfl, rfl⟩⟩
      · contradiction
  · contradiction

theorem commit_refines (ok : commit initial i s = some (t, fresh)) :
    receive i s.seen = some (t.seen, fresh) := by
  obtain ⟨_, terminal, _, seen, effect⟩ := commit_sound ok
  rcases effect with ⟨empty, rfl⟩ | ⟨rfl, rfl⟩
  · rw [empty, seen]; exact first terminal
  · rw [seen]; exact retry terminal

theorem commit_retry (v : Valid initial) (terminal : i.action ≠ .hold) :
    let applied := image initial (some i)
    commit initial i applied = some (applied, false) := by
  have ne : image initial (some i) ≠ image initial none := by
    intro eq
    have e := seen_image initial terminal
    rw [eq] at e; contradiction
  simp [commit, v, terminal, ne]

theorem commit_complete (v : Valid initial) {before after : Option Intent}
    (ok : receive i before = some (after, fresh)) :
    commit initial i (image initial before) = some (image initial after, fresh) := by
  obtain ⟨terminal, rfl, effect⟩ := received ok
  rcases effect with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp [commit, v, terminal]
  · exact commit_retry v terminal

/-- A durable success is observable in the local share or freeze flag,
    even if the sender never receives its acknowledgement. -/
theorem effect_visible (ok : commit initial i s = some (t, fresh)) :
    (t.candidateBps ≠ initial ∨ t.frozen = true) ∧ t.candidateBps ≤ 10000 := by
  obtain ⟨⟨lo, hi⟩, terminal, rfl, _⟩ := commit_sound ok
  cases e : i.action <;> simp [image, e] at terminal ⊢ <;> omega

/-- If one copy has synced, a torn mirror cannot restore an unused slot.
    Recovery retains the whole effect and a retry performs no new write. -/
theorem synced_effect (ok : commit initial i s = some (t, true))
    (generation : Nat) (slot : Option (Record State))
    (tear : slot = some ⟨generation, s⟩ ∨ slot = none ∨ slot = some ⟨generation + 1, t⟩) :
    let synced : Record State := ⟨generation + 1, t⟩
    recover (some synced) slot = some synced ∧ recover slot (some synced) = some synced ∧
      commit initial i synced.payload = some (t, false) := by
  obtain ⟨_, _, left, right⟩ := Recovery.interrupted_write ⟨generation, s⟩
    ⟨generation + 1, t⟩ rfl slot tear
  obtain ⟨v, terminal, eq, _⟩ := commit_sound ok
  exact ⟨left, right, by simp only [eq]; exact commit_retry v terminal⟩

section Regression
private def scope : Recovery.Scope := ⟨7, 2, 11, 3, 1, 60⟩
private def rollback : Intent := ⟨scope, 660, .rollback⟩
private def empty : State := ⟨500, false, none⟩
private def applied : State := ⟨0, false, some rollback⟩

example : commit 500 rollback empty = some (applied, true) := by decide
example : commit 500 rollback applied = some (applied, false) := by decide
example : commit 500 {rollback with tick := 720} applied = none := by decide
example : commit 500 {rollback with action := .advance} applied = none := by decide
example : commit 500 {rollback with action := .hold} empty = none := by decide
example : commit 500 rollback {empty with seen := some rollback} = none := by decide
example : commit 500 rollback {applied with seen := none} = none := by decide
example : commit 0 rollback ⟨0, false, none⟩ = none := by decide
example : commit 10000 rollback ⟨10000, false, none⟩ = none := by decide
example : commit 500 {rollback with action := .pause} empty =
    some (⟨500, true, some {rollback with action := .pause}⟩, true) := by decide
end Regression

/-- info: 'Register.first' depends on axioms: [propext] -/
#guard_msgs in
#print axioms first
/-- info: 'Register.retry' depends on axioms: [propext] -/
#guard_msgs in
#print axioms retry
/-- info: 'Register.conflict' depends on axioms: [propext] -/
#guard_msgs in
#print axioms conflict
/-- info: 'Register.hold' depends on axioms: [propext] -/
#guard_msgs in
#print axioms hold
/-- info: 'Register.received' depends on axioms: [propext] -/
#guard_msgs in
#print axioms received
/-- info: 'Register.commit_sound' depends on axioms: [propext] -/
#guard_msgs in
#print axioms commit_sound
/-- info: 'Register.commit_refines' depends on axioms: [propext] -/
#guard_msgs in
#print axioms commit_refines
/-- info: 'Register.commit_retry' depends on axioms: [propext] -/
#guard_msgs in
#print axioms commit_retry
/-- info: 'Register.commit_complete' depends on axioms: [propext] -/
#guard_msgs in
#print axioms commit_complete
/-- info: 'Register.effect_visible' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms effect_visible
/-- info: 'Register.synced_effect' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms synced_effect
end Register
