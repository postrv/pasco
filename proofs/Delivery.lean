/-
  A stage commits one terminal intent. A separate, immutable host grant
  may authorize its effect. Commands model attempts at the two durable
  commit boundaries. Losing an in-flight message or receipt leaves the
  last durable state in place. Even stale or mismatched messages are inputs.
-/
import Register

namespace Delivery
open Recovery Canary

/-- The scope includes the owner binding. The interval is on the decision
    clock. A delayed retry of an authorized decision uses its original tick. -/
structure Grant where
  scope : Scope
  earliest : Nat
  latest : Nat
  permits : Action → Bool

def authorized (g : Grant) (i : Intent) : Bool :=
  decide (i.scope = g.scope ∧ g.earliest ≤ i.tick ∧ i.tick ≤ g.latest ∧
    i.action ≠ .hold) && g.permits i.action

theorem exact_scope {g : Grant} {i : Intent} (ok : authorized g i = true) :
    i.scope = g.scope ∧ g.earliest ≤ i.tick ∧ i.tick ≤ g.latest ∧
    i.action ≠ .hold ∧ g.permits i.action = true := by
  simp [authorized] at ok
  exact ⟨ok.1.1, ok.1.2.1, ok.1.2.2.1, ok.1.2.2.2, ok.2⟩

structure State where
  seen : Option Intent
  done : Bool
  deriving DecidableEq

def pending : State := ⟨none, false⟩
def applied (i : Intent) : State := ⟨some i, false⟩
def complete (i : Intent) : State := ⟨some i, true⟩

inductive Event where
  | offer (request : Intent)
  | ack (receipt : Intent)
  | crash

/-- The list records new receiver effects only. A successful duplicate
    request returns a receipt but adds nothing to the effect history. -/
def step (g : Grant) (i : Intent) (s : State) (e : Event) : State × List Intent :=
  if s.done || !authorized g i then (s, [])
  else match e with
    | .crash => (s, [])
    | .offer j =>
      if j = i then
        match Register.receive j s.seen with
        | some (after, fresh) =>
          (⟨after, false⟩, if fresh then [j] else [])
        | none => (s, [])
      else (s, [])
    | .ack j =>
      if j = i ∧ s.seen = some j then (⟨s.seen, true⟩, []) else (s, [])

def drive (g : Grant) (i : Intent) (s : State) (effects : List Intent) :
    List Event → State × List Intent
  | [] => (s, effects)
  | e :: es =>
    let next := step g i s e
    drive g i next.1 (effects ++ next.2) es

variable {g : Grant} {i j : Intent} {s : State} {effects : List Intent}

theorem wrong_request (g : Grant) (s : State) (wrong : j ≠ i) :
    step g i s (.offer j) = (s, []) ∧ step g i s (.ack j) = (s, []) := by
  simp [step, wrong]

theorem receipt_required (g : Grant) (i j : Intent) :
    step g i pending (.ack j) = (pending, []) := by
  simp [step, pending]

theorem ack_sound (e : Event) (before : s.done = false)
    (ok : (step g i s e).1.done = true) :
    e = .ack i ∧ s.seen = some i ∧ authorized g i = true := by
  cases e with
  | crash => simp [step, before] at ok
  | offer j =>
    by_cases same : j = i
    · subst j
      cases a : authorized g i with
      | false => simp [step, before, a] at ok
      | true =>
        cases h : Register.receive i s.seen with
        | none => simp [step, before, a, h] at ok
        | some pair => cases pair; simp [step, before, a, h] at ok
    · simp [step, before, same] at ok
  | ack j =>
    by_cases same : j = i
    · subst j
      cases a : authorized g i <;> by_cases h : s.seen = some i <;>
        simp [step, before, a, h] at ok ⊢
    · simp [step, before, same] at ok

def Consistent (g : Grant) (i : Intent) (s : State) (effects : List Intent) : Prop :=
  (s = pending ∧ effects = []) ∨
    (authorized g i = true ∧ (s = applied i ∨ s = complete i) ∧ effects = [i])

private theorem one (e : Event) (ok : Consistent g i s effects) :
    Consistent g i (step g i s e).1 (effects ++ (step g i s e).2) := by
  rcases ok with ⟨rfl, rfl⟩ | ⟨auth, state, rfl⟩
  · cases auth : authorized g i with
    | false => simp [step, auth, Consistent]
    | true =>
      have term := (exact_scope auth).2.2.2.1
      cases e with
      | offer j =>
        by_cases same : j = i
        · subst j
          simp [step, auth, pending, Register.first term, Consistent, applied]
        · simp [step, auth, pending, same, Consistent]
      | ack j => simp [receipt_required, Consistent]
      | crash => simp [step, Consistent]
  · rcases state with rfl | rfl
    · have term := (exact_scope auth).2.2.2.1
      cases e with
      | offer j =>
        by_cases same : j = i
        · subst j
          simp [step, auth, applied, Register.retry term, Consistent]
        · simp [step, auth, applied, same, Consistent]
      | ack j =>
        by_cases same : j = i <;> simp [step, auth, applied, complete, same, Consistent]
      | crash => simp [step, Consistent, auth]
    · simp [step, complete, Consistent, auth]

theorem preserved (es : List Event) (ok : Consistent g i s effects) :
    let out := drive g i s effects es
    Consistent g i out.1 out.2 := by
  induction es generalizing s effects with
  | nil => exact ok
  | cons e _ ih => exact ih (one e ok)

/-- The two durable devices agree on a single authorized effect or none.
    A committed acknowledgement always has a corresponding effect. -/
theorem single_use (g : Grant) (i : Intent) (es : List Event) :
    let out := drive g i pending [] es
    (out.2 = [] ∨ (out.2 = [i] ∧ authorized g i = true)) ∧
    (out.1.done = true → out.2 = [i] ∧ out.1.seen = some i) := by
  have ok := preserved es (show Consistent g i pending [] from .inl ⟨rfl, rfl⟩)
  dsimp only at ok ⊢
  rcases ok with ⟨h, e⟩ | ⟨a, h, e⟩
  · exact ⟨.inl e, by rw [h]; simp [pending]⟩
  · exact ⟨.inr ⟨e, a⟩, by rcases h with h | h <;> simp [h, e, applied, complete]⟩

theorem withheld (denied : authorized g i = false) (es : List Event) :
    drive g i pending [] es = (pending, []) := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [drive, step, denied, ih]

theorem closed (g : Grant) (i : Intent) (es : List Event) :
    drive g i (complete i) [i] es = (complete i, [i]) := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [drive, step, complete] at ih ⊢; exact ih


/-- Conditional liveness. After any finite pattern of dropped messages and
    stale attempts, one uninterrupted offer and matching acknowledgement
    suffice. A completed sender stays quiet on both inputs. -/
theorem finish (ok : authorized g i = true) (es : List Event) :
    drive g i pending [] (es ++ [.offer i, .ack i]) = (complete i, [i]) := by
  have terminal := (exact_scope ok).2.2.2.1
  suffices ∀ s effects, Consistent g i s effects →
      drive g i s effects (es ++ [.offer i, .ack i]) = (complete i, [i])
      from this pending [] (.inl ⟨rfl, rfl⟩)
  induction es with
  | nil =>
    intro s effects h
    rcases h with ⟨rfl, rfl⟩ | ⟨_, state, rfl⟩
    · simp [drive, step, ok, pending, Register.first terminal, complete]
    · rcases state with rfl | rfl
      · simp [drive, step, ok, applied, Register.retry terminal, complete]
      · exact closed g i _
  | cons e _ ih =>
    intro s effects h
    exact ih _ _ (one e h)

private theorem no_more_ticks {α : Type} {m : Monitor.Policy α} {c : Scope}
    {p out : Phase α} {xs tr sent} (r : Run m c p xs tr sent out) :
    ∀ j, p = .pending j → out = .pending i → xs = [] := by
  induction r with
  | stop => exact fun _ _ _ => rfl
  | offer _ ih => intro j eq last; exact ih j eq last
  | ack _ rest _ =>
    intro _ _ last
    have done := (acknowledged_is_silent rest).2.1
    rw [last] at done; contradiction
  | hold | commit | quiet => intro j eq; contradiction

/-- Follow the committed terminal decision back to the exact permitted
    action in the monitor trace, through any number of leading holds. -/
theorem origin {α : Type} {m : Monitor.Policy α} {c : Scope}
    {p out : Phase α} {xs tr sent}
    (r : Run m c p xs tr sent out) :
    ∀ t q, p = .running t q → out = .pending i →
      ∃ n, i.scope = c ∧ i.tick = t + n * c.cadence ∧ i.action ≠ .hold ∧
        tr = List.replicate n (some .hold) ++ [some i.action] := by
  induction r with
  | stop => intro t q a b; rw [a] at b; contradiction
  | hold _ _ ih =>
    intro t q a b
    cases a
    obtain ⟨n, same, tick, term, trace⟩ := ih _ _ rfl b
    refine ⟨n + 1, same, ?_, term, ?_⟩
    · rw [Nat.succ_mul, tick]; omega
    · simp [trace, List.replicate_succ]
  | @commit a q _ t xs tr sent out term _ tail _ =>
    intro u v eq last
    cases eq
    obtain ⟨h, (h' | h'), _⟩ := pending_is_irrevocable tail
    · rw [last] at h'
      cases h'
      refine ⟨0, rfl, by simp, term, ?_⟩
      have empty := no_more_ticks tail _ rfl last
      simp [h, empty]
    · rw [last] at h'; contradiction
  | offer | ack | quiet => intro t q a; contradiction


/-- Joint theorem for a verified stage prefix followed by the two-device
    protocol. New effects are always the single terminal event of that
    prefix, at the exact scheduled tick, within the independent grant. -/
theorem consequences {α : Type} {m : Monitor.Policy α} {t q xs tr}
    (r : Run m g.scope (.running t q) xs tr [] (.pending i)) (es : List Event) :
    Monitor.accepts m q xs tr = true ∧
    (∀ j ∈ (drive g i pending [] es).2, ∃ n,
      tr = List.replicate n (some .hold) ++ [some j.action] ∧
      j.scope = g.scope ∧ j.tick = t + n * g.scope.cadence ∧
      g.earliest ≤ j.tick ∧ j.tick ≤ g.latest ∧ j.action ≠ .hold ∧
      g.permits j.action = true) := by
  refine ⟨crash_recovery_preserves_accepts r, ?_⟩
  intro j member
  rcases (single_use g i es).1 with none | ⟨once, ok⟩
  · simp [none] at member
  · obtain ⟨n, scope, time, term, trace⟩ := origin r _ _ rfl rfl
    obtain ⟨_, lo, hi, _, action⟩ := exact_scope ok
    simp [once] at member
    subst j
    exact ⟨n, trace, scope, time, lo, hi, term, action⟩

/-- A synced local acknowledgement cannot be rolled back by an interrupted
    second copy under the same slot assumptions as the pending write. -/
theorem synced_ack {α : Type} [DecidableEq α] (old new : Record (Phase α))
    (next : new.generation = old.generation + 1) (ack : new.payload = .done i)
    (slot : Option (Record (Phase α)))
    (tear : slot = some old ∨ slot = none ∨ slot = some new) :
    (recover (some new) slot).map Record.payload = some (.done i) ∧
    (recover slot (some new)).map Record.payload = some (.done i) := by
  obtain ⟨_, _, left, right⟩ := interrupted_write old new next slot tear
  simp [left, right, ack]

section Regression
private def owner : Scope := ⟨7, 2, 11, 3, 5, 60⟩
private def grant : Grant := ⟨owner, 600, 660, fun a => decide (a = .rollback)⟩
private def rollback : Intent := ⟨owner, 660, .rollback⟩
private def stale : Intent := {rollback with scope := {owner with epoch := 2}}
example : authorized grant rollback = true := by decide
example : authorized grant stale = false := by decide
example : authorized grant {rollback with tick := 720} = false := by decide
example : authorized grant {rollback with action := .advance} = false := by decide
example : authorized {grant with permits := fun _ => true} {rollback with action := .hold} =
    false := by decide
example : drive grant rollback pending [] [.ack rollback, .crash, .offer stale] =
    (pending, []) := by decide
example : drive grant rollback pending [] [.offer rollback, .crash, .ack stale] =
    (applied rollback, [rollback]) := by decide
example : drive grant rollback pending [] [.offer rollback, .crash, .offer rollback,
    .ack rollback, .offer rollback] = (complete rollback, [rollback]) := by decide
end Regression

/-- info: 'Delivery.exact_scope' depends on axioms: [propext] -/
#guard_msgs in
#print axioms exact_scope
/-- info: 'Delivery.wrong_request' depends on axioms: [propext] -/
#guard_msgs in
#print axioms wrong_request
/-- info: 'Delivery.receipt_required' depends on axioms: [propext] -/
#guard_msgs in
#print axioms receipt_required
/-- info: 'Delivery.ack_sound' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ack_sound
/-- info: 'Delivery.preserved' depends on axioms: [propext] -/
#guard_msgs in
#print axioms preserved
/-- info: 'Delivery.single_use' depends on axioms: [propext] -/
#guard_msgs in
#print axioms single_use
/-- info: 'Delivery.withheld' depends on axioms: [propext] -/
#guard_msgs in
#print axioms withheld
/-- info: 'Delivery.closed' depends on axioms: [propext] -/
#guard_msgs in
#print axioms closed
/-- info: 'Delivery.finish' depends on axioms: [propext] -/
#guard_msgs in
#print axioms finish
/-- info: 'Delivery.origin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms origin
/-- info: 'Delivery.consequences' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms consequences
/-- info: 'Delivery.synced_ack' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms synced_ack

end Delivery
