/-
  Pasco research sketch · one canary stage
  Run with    elan run leanprover/lean4:v4.10.0 lean -DwarningAsError=true Canary.lean

  An owner watches one stage of a rollout. The authority to change traffic
  stays outside the model. The controller proposes an action using only the
  observable window outcomes. A swap changes its threshold, never the real
  history. Compare carrying the strategy's state with forgetting it.

  In this family, promotion is allowed after three straight healthy
  windows, and mandatory at five. Two consecutive failures force rollback.
  Inconclusive evidence pauses for a human. An advance, rollback or pause
  ends this stage. An upgrade is allowed between any observations.

  This proof covers a finite-control policy family on arbitrary finite traces.
  No claim is made about deployment agents, clocks, IO, or production Pasco.
-/
import Std

namespace Canary

inductive Signal | healthy | failed | inconclusive
inductive Action | hold | advance | rollback | pause
  deriving DecidableEq, Repr

structure Streak where
  greens : Nat
  lastFailed : Bool

def fresh : Streak := ⟨0, false⟩

def update (s : Streak) : Signal → Streak
  | .healthy => ⟨s.greens + 1, false⟩
  | .failed => ⟨0, true⟩
  | .inconclusive => fresh

-- The owner's relation is independent of the strategy's threshold.
def permits (s : Streak) (x : Signal) (a : Action) : Bool :=
  match x with
  | .healthy => decide ((a = .advance ∧ 3 ≤ s.greens + 1) ∨
                         (a = .hold ∧ s.greens + 1 < 5))
  | .failed => decide (a = if s.lastFailed then .rollback else .hold)
  | .inconclusive => decide (a = .pause)

def choose (n : Nat) (s : Streak) : Signal → Action
  | .healthy => if n ≤ s.greens + 1 then .advance else .hold
  | .failed => if s.lastFailed then .rollback else .hold
  | .inconclusive => .pause

def valid (n : Nat) := 3 ≤ n ∧ n ≤ 5

inductive Event
  | observe (x : Signal)
  | swap (n : Nat) (approved : valid n)

-- The audit compares the owner's uninterrupted observation history with
-- what the running strategy remembers. Each non-hold ends this stage.
def audit (carry : Bool) (truth memory : Streak) (n : Nat) : List Event → Bool
  | [] => true
  | .swap m _ :: rest =>
      audit carry truth (if carry then memory else fresh) m rest
  | .observe x :: rest =>
      let a := choose n memory x
      permits truth x a &&
        if a = .hold then audit carry (update truth x) (update memory x) n rest
        else true

theorem local_rule (n : Nat) (hn : valid n) (s : Streak) (x : Signal) :
    permits s x (choose n s x) = true := by
  unfold valid at hn
  cases x with
  | healthy =>
    simp only [choose, permits, decide_eq_true_eq]
    split
    · exact Or.inl ⟨rfl, by omega⟩
    · exact Or.inr ⟨rfl, by omega⟩
  | failed => simp [choose, permits]
  | inconclusive => rfl

-- Any finite number of swaps, at any times, between approved strategies.
theorem across_upgrades (events : List Event) (s : Streak) (n : Nat) (hn : valid n) :
    audit true s s n events = true := by
  induction events generalizing s n with
  | nil => rfl
  | cons e rest ih =>
    cases e with
    | swap m hm => exact ih s m hm
    | observe x =>
      simp [audit, local_rule n hn s x, ih (update s x) n hn]

def green := Event.observe .healthy
def red := Event.observe .failed

-- Five green windows suffice to exclude every threshold outside 3..5.
-- The reverse direction is by induction over the complete event stream.
theorem admissible_iff (n : Nat) :
    (∀ events, audit true fresh fresh n events = true) ↔ valid n := by
  constructor
  · intro h
    have t := h [green, green, green, green, green]
    unfold valid
    simp [green, audit, permits, choose, update, fresh] at t
    omega
  · exact fun hn events => across_upgrades events fresh n hn

-- Two rejections of unchanged strategies, for opposite reasons.
theorem too_early : audit true fresh fresh 2 [green, green] = false := by decide
theorem too_late : audit true fresh fresh 6 [green, green, green, green, green] = false := by decide

-- Even two individually valid strategies can violate the contract if an
-- upgrade loses progress. The second failure must trigger rollback.
def incident := [red, Event.swap 3 (by unfold valid; omega), red]

theorem reset_breaks_rollback : audit false fresh fresh 5 incident = false := by decide
theorem carry_protects_rollback : audit true fresh fresh 5 incident = true :=
  across_upgrades incident fresh 5 (by unfold valid; omega)

-- Classify every initial threshold and both handoff conventions. For
-- this family the one incident suffices to exclude resetting on a swap.
theorem policy_and_handoff_iff (carry : Bool) (n : Nat) :
    (∀ events, audit carry fresh fresh n events = true) ↔
    carry = true ∧ valid n := by
  cases carry with
  | false =>
    constructor
    · intro all
      have bad : false = true := all incident
      contradiction
    · intro h
      cases h.left
  | true => simpa using admissible_iff n

/-- info: 'Canary.policy_and_handoff_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms policy_and_handoff_iff
/-- info: 'Canary.across_upgrades' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms across_upgrades
/-- info: 'Canary.admissible_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms admissible_iff
/-- info: 'Canary.reset_breaks_rollback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms reset_breaks_rollback
end Canary
