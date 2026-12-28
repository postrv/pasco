/-
  One stage, one independently approved scope. The log contains logical ticks.
  A retry is an offer of an existing intent, never another logical action.
  Disk writes, external delivery and acknowledgements are separate events.
-/
import Monitor

namespace Recovery
open Canary
open Monitor (Config Policy)

structure Scope where
  deployment : Nat
  stage : Nat
  sink : Nat
  epoch : Nat
  policy : Nat
  cadence : Nat
  deriving DecidableEq

/-- The logical idempotency key. The host encodes the tuple unambiguously.
    No controller identity or revision occurs in it. -/
structure Intent where
  scope : Scope
  tick : Nat
  action : Action
  deriving DecidableEq

inductive Phase (α : Type) where
  | running (tick : Nat) (state : Config α)
  | pending (intent : Intent)
  | done (intent : Intent)
  deriving DecidableEq

variable {α : Type} {m : Policy α} {c : Scope}

def resume : Phase α → Option Intent
  | .pending i => some i
  | _ => none

def acknowledge (key : Intent) : Phase α → Option (Phase α)
  | .pending i => if key = i then some (.done i) else none
  | _ => none

theorem wrong_key (bad : j ≠ i) :
    acknowledge j (.pending i : Phase α) = none := by simp [acknowledge, bad]

/-- A finite execution, indexed by its durable starting state, logical
    observations and decisions, offers to a receiver, and durable end state.
    Any admitted controller may supply the next permitted action. The two
    commit rules are atomic at this level. Interrupted writes are below. -/
inductive Run (m : Policy α) (c : Scope) :
    Phase α → List Signal → Temporal.Trace → List Intent → Phase α → Prop where
  | stop : Run m c p [] [] [] p
  | hold : Monitor.allowed m q x .hold = true →
      Run m c (.running (t + c.cadence) (Monitor.step m q x)) xs tr sent out →
      Run m c (.running t q) (x :: xs) (some .hold :: tr) sent out
  | commit : a ≠ .hold → Monitor.allowed m q x a = true →
      Run m c (.pending ⟨c, t, a⟩) xs tr sent out →
      Run m c (.running t q) (x :: xs) (some a :: tr) sent out
  | offer : Run m c (.pending i) xs tr sent out →
      Run m c (.pending i) xs tr (i :: sent) out
  | ack : acknowledge key (.pending i : Phase α) = some (.done i) → Run m c (.done i) xs tr sent out →
      Run m c (.pending i) xs tr sent out
  | quiet : Run m c (.done i) xs tr sent out →
      Run m c (.done i) (x :: xs) (none :: tr) sent out

/-- A crash cannot undo a committed terminal action, including in the
    interval between the receiver's effect and the sender's acknowledgement. -/
private def Invariant (m : Policy α) (c : Scope) (start : Phase α)
    (xs : List Signal) (tr : Temporal.Trace) (sent : List Intent) (out : Phase α) : Prop :=
  match start with
  | .running t q =>
      Monitor.accepts m q xs tr = true ∧
      (sent = [] ∨ ∃ i : Intent, i.scope = c ∧ t ≤ i.tick ∧ i.action ≠ .hold ∧
        (out = .pending i ∨ out = .done i) ∧ ∀ j ∈ sent, j = i)
  | .pending i => tr = List.replicate xs.length none ∧
      (out = .pending i ∨ out = .done i) ∧ ∀ j ∈ sent, j = i
  | .done i => tr = List.replicate xs.length none ∧ out = .done i ∧ sent = []

private theorem invariant (r : Run m c p xs tr sent out) :
    Invariant m c p xs tr sent out := by
  induction r with
  | @stop p => cases p <;> simp [Invariant, Monitor.accepts]
  | hold ok _ ih =>
    simp only [Invariant] at ih ⊢
    refine ⟨?_, ?_⟩
    · simpa [Monitor.accepts, ok] using ih.1
    · rcases ih.2 with h | ⟨i, scope, time, terminal, last, same⟩
      · exact .inl h
      · exact .inr ⟨i, scope, by omega, terminal, last, same⟩
  | @commit a q x t xs tr sent out terminal ok _ ih =>
    simp only [Invariant] at ih ⊢
    exact ⟨by simp [Monitor.accepts, ok, terminal, ih.1],
      .inr ⟨⟨c, t, a⟩, rfl, Nat.le_refl _, terminal, ih.2⟩⟩
  | offer _ ih =>
    simp only [Invariant] at ih ⊢
    exact ⟨ih.1, ih.2.1, List.forall_mem_cons.mpr ⟨rfl, ih.2.2⟩⟩
  | ack _ _ ih =>
    simp only [Invariant] at ih ⊢
    exact ⟨ih.1, .inr ih.2.1, by simp [ih.2.2]⟩
  | quiet _ ih =>
    simp only [Invariant] at ih ⊢
    exact ⟨by simp [ih.1, List.replicate_succ], ih.2⟩

theorem crash_recovery_preserves_accepts
    (r : Run m c (.running t q) xs tr sent out) :
    Monitor.accepts m q xs tr = true :=
  (invariant r).1

theorem pending_is_irrevocable (r : Run m c (.pending i) xs tr sent out) :
    tr = List.replicate xs.length none ∧
    (out = .pending i ∨ out = .done i) ∧ ∀ j ∈ sent, j = i :=
  invariant r

theorem acknowledged_is_silent (r : Run m c (.done i) xs tr sent out) :
    tr = List.replicate xs.length none ∧ out = .done i ∧ sent = [] :=
  invariant r

private theorem silence (i : Intent) (xs : List Signal) :
    Run m c (.done i) xs (List.replicate xs.length none) [] (.done i) := by
  induction xs with
  | nil => exact .stop
  | cons _ _ ih => simpa [List.replicate_succ] using Run.quiet ih

private theorem retries (i : Intent) (n : Nat) (xs : List Signal) :
    Run m c (.pending i) xs (List.replicate xs.length none)
      (List.replicate n i) (.done i) := by
  induction n with
  | zero => exact .ack (key := i) (by simp [acknowledge]) (silence i xs)
  | succ _ ih => rw [List.replicate_succ]; exact .offer ih

/-- Construct the durable execution of an arbitrary admitted schedule.
    Any positive retry count yields the same logical trace. This is
    realizability given an eventual acknowledgement, not a delivery guarantee. -/
theorem execute_swaps [DecidableEq α] {root q : Config α}
    (reach : Monitor.Reachable m root q) (ticks : Monitor.Schedule m root)
    (c : Scope) (t attempts : Nat) :
    ∃ sent out, Run m c (.running t q) (ticks.map Prod.snd) (Monitor.run q ticks) sent out ∧
      ((sent = [] ∧ ∃ u v, out = .running u v) ∨
       ∃ i, out = .done i ∧ sent = List.replicate (attempts + 1) i) := by
  induction ticks generalizing q t with
  | nil => exact ⟨[], .running t q, .stop, .inl ⟨rfl, t, q, rfl⟩⟩
  | cons hd rest ih =>
    obtain ⟨controller, x⟩ := hd
    have ok := controller.safe reach x
    simp only [List.map_cons, Monitor.run]
    by_cases h : controller.choose q x = .hold
    · rw [h] at ok ⊢
      simp only [if_true]
      obtain ⟨sent, out, tail, post⟩ := ih (.hold reach ok) (t + c.cadence)
      exact ⟨sent, out, .hold ok tail, post⟩
    · rw [if_neg h]
      have tail := retries (m := m) (c := c) ⟨c, t, controller.choose q x⟩
        (attempts + 1) (rest.map Prod.snd)
      rw [List.length_map] at tail
      exact ⟨_, _, .commit h ok tail, .inr ⟨_, rfl, rfl⟩⟩

/-- A receiver durably remembers applied keys, including across restarts.
    Without this assumption a lost acknowledgement can duplicate an effect. -/
def applyOnce (seen : List Intent) : List Intent → List Intent
  | [] => []
  | i :: rest => if i ∈ seen then applyOnce seen rest
                 else i :: applyOnce (i :: seen) rest

theorem already_applied (seen sent : List Intent)
    (known : ∀ j ∈ sent, j ∈ seen) : applyOnce seen sent = [] := by
  induction sent with
  | nil => rfl
  | cons i rest ih =>
    simp only [List.forall_mem_cons] at known
    simp [applyOnce, known.1, ih known.2]

theorem at_most_once_terminal_effect
    (r : Run m c (.running t q) xs tr sent out) (seen : List Intent) :
    applyOnce seen sent = [] ∨ ∃ i : Intent, i.scope = c ∧ t ≤ i.tick ∧ i.action ≠ .hold ∧
      (out = .pending i ∨ out = .done i) ∧ applyOnce seen sent = [i] := by
  rcases (invariant r).2 with h | ⟨i, scope, time, terminal, last, same⟩
  · left; simp [h, applyOnce]
  by_cases prior : i ∈ seen
  · exact .inl (already_applied seen sent (by intro j hj; rw [same j hj]; exact prior))
  cases sent with
  | nil => exact .inl rfl
  | cons j rest =>
    simp only [List.forall_mem_cons] at same
    rw [same.1]
    have none := already_applied (i :: seen) rest (by intro k hk; simp [same.2 k hk])
    exact .inr ⟨i, scope, time, terminal, last, by simp [applyOnce, prior, none]⟩

/- A single-slot write can leave an old, invalid or complete new image.
   The checksum and filesystem model are assumptions. The unchanged slot
   remains readable while the other one is being written and synced. -/
section Disk
structure Record (β : Type) where
  generation : Nat
  payload : β
  deriving DecidableEq

variable {β : Type} [DecidableEq β]

def recover : Option (Record β) → Option (Record β) → Option (Record β)
  | none, r | r, none => r
  | some a, some b =>
    if a = b then some a
    else if a.generation + 1 = b.generation then some b
    else if b.generation + 1 = a.generation then some a
    else none

theorem interrupted_write (old new : Record β)
    (next : new.generation = old.generation + 1) (slot : Option (Record β))
    (tear : slot = some old ∨ slot = none ∨ slot = some new) :
    (recover (some old) slot = some old ∨ recover (some old) slot = some new) ∧
    (recover slot (some old) = some old ∨ recover slot (some old) = some new) ∧
    recover (some new) slot = some new ∧ recover slot (some new) = some new := by
  have ne : old ≠ new := by intro h; rw [h] at next; omega
  have lt : new.generation + 1 ≠ old.generation := by omega
  rcases tear with h | h | h <;> subst slot <;>
    simp [recover, ne, Ne.symm ne, next.symm, lt]

end Disk

theorem synced_pending_survives [DecidableEq α] (old new : Record (Phase α))
    (next : new.generation = old.generation + 1) (intent : new.payload = .pending i)
    (slot : Option (Record (Phase α)))
    (tear : slot = some old ∨ slot = none ∨ slot = some new) :
    (recover (some new) slot).bind (fun r => resume r.payload) = some i ∧
    (recover slot (some new)).bind (fun r => resume r.payload) = some i := by
  obtain ⟨_, _, left, right⟩ := interrupted_write old new next slot tear
  simp [left, right, intent, resume]

theorem canary_recovery (ts : List Temporal.Tick)
    (r : Run Monitor.canary c (.running t (s, holds)) (ts.map Temporal.Tick.signal) tr sent out) :
    Temporal.accepts s holds ts tr = true := by
  rw [← Monitor.canary_accepts]
  exact crash_recovery_preserves_accepts r

section Regression
private def owner : Scope := ⟨1, 2, 3, 4, 5, 10⟩
private def rollback : Intent := ⟨owner, 20, .rollback⟩
example : acknowledge { rollback with action := .advance }
    (.pending rollback : Phase Bool) = none := by decide
example : applyOnce [] [rollback, rollback, rollback] = [rollback] := by decide
example : applyOnce [rollback] [rollback] = [] := by decide
example : recover (some (⟨4, 1⟩ : Record Nat)) (some ⟨4, 2⟩) = none := by decide
example : recover (some (⟨4, 1⟩ : Record Nat)) (some ⟨6, 2⟩) = none := by decide
end Regression

/-- info: 'Recovery.canary_recovery' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms canary_recovery
/-- info: 'Recovery.crash_recovery_preserves_accepts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms crash_recovery_preserves_accepts
/-- info: 'Recovery.pending_is_irrevocable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms pending_is_irrevocable
/-- info: 'Recovery.acknowledged_is_silent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms acknowledged_is_silent
/-- info: 'Recovery.at_most_once_terminal_effect' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms at_most_once_terminal_effect
/-- info: 'Recovery.execute_swaps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms execute_swaps
/-- info: 'Recovery.interrupted_write' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms interrupted_write
/-- info: 'Recovery.synced_pending_survives' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms synced_pending_survives
end Recovery
