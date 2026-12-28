/-
  Read-only execution of the two synthetic Signalbook demonstrations.
  The host pins the owner and plan files. Recipes, strategy choices,
  clocks and receiver approvals below are fixed independently of them.
  No source language parser or physical delivery is invoked here.
-/
import Signalbook

open Canary SignalSensor Signalbook

private def canary : Recipe :=
  ⟨"release", "breach", true, ⟨3, 5, 2⟩, 5, 24, "release", [.rollback, .pause]⟩
private def evaluation : Recipe :=
  ⟨"release", "pass", false, ⟨2, 3, 2⟩, 3, 800, "release", [.advance, .rollback, .pause]⟩

-- The logical policy numbers stand for the two fixed owner bindings.
private def rollout : Delivery.Grant :=
  ⟨⟨7, 2, 11, 3, 5, 60⟩, 600, 900, fun a => decide (a = .rollback ∨ a = .pause)⟩
private def promotion : Delivery.Grant :=
  ⟨⟨8, 1, 12, 4, 3, 1⟩, 0, 3, fun a => decide (a = .advance ∨ a = .pause)⟩

private def readBounded (path : String) (limit : Nat) : IO ByteArray :=
  IO.FS.withFile path .read fun h => do
    let mut buf := ByteArray.empty
    for _ in [:limit + 1] do
      let chunk ← h.read (limit + 1 - buf.size).toUSize
      if chunk.size = 0 then break
      buf := buf ++ chunk
      if buf.size > limit then throw (IO.userError "oversized pilot artifact")
    return buf

private def load (r : Recipe) (grant : Delivery.Grant) (law plan : String) :
    IO (Σ c : Contract, Admitted c) := do
  let owner ← readBounded law Plan.maxOwnerBytes
  let artifact ← readBounded plan Plan.maxPlanBytes
  match parsed : Plan.decodeBundle owner artifact with
  | .error reason => throw (IO.userError reason)
  | .ok b =>
    let [g] := b.groups | throw (IO.userError "expected one pilot recipient")
    if h : Plan.admit owner artifact = .accepted ∧ g ∈ b.groups ∧
        b.work * r.ticks = r.budget then
      let p := Admitted.ofBudget owner artifact b g r.ticks r.budget (Nat.succ_pos _)
        h.1 parsed h.2.1 (Nat.le_of_eq h.2.2)
      let c := Contract.ofGroup owner b g (r.budget / r.ticks)
      let clock : Window := ⟨b.window.disjoint, b.window.cadence, b.window.allowance⟩
      unless check r c clock grant && clock.allowance == r.ticks do
        throw (IO.userError "pilot interface or clock mismatch")
      return ⟨c, p⟩
    else throw (IO.userError "pilot plan admission or price mismatch")

private def frame {c : Contract} (p : Admitted c) (raw : List Nat) : IO (Frame c) := do
  let xs : Bucket.Window (2^c.bits - 1) ← raw.mapM fun x => do
    if h : x < 2^c.bits - 1 + 1 then return ⟨x, h⟩
    else throw (IO.userError "pilot reading exceeds scalar type")
  if h : xs.length = c.width then return ⟨p, some ⟨xs, h⟩⟩
  else throw (IO.userError "pilot window width mismatch")

-- A switch is public and follows the first committed observation.
private def selector (r : Recipe) (swap : Bool) : IO (Selector r) := do
  if valid : StreakRule.Valid r.streak then
    let choose := StreakRule.admitted r.streak r.holds
    let slow := choose r.streak.maximum valid ⟨valid.2.1, Nat.le_refl _⟩
    let fast := choose r.streak.minimum valid ⟨Nat.le_refl _, valid.2.1⟩
    return fun past => if swap && !past.isEmpty then fast else slow
  else throw (IO.userError "invalid pilot thresholds")

private def symbol : Signal → Char
  | .healthy => 'H'
  | .failed => 'F'
  | .inconclusive => '?'

/-- Each replay starts with a fresh logical receiver. Check both sides
    of a lost reply and the concrete local register after the retry. -/
private def replay {c : Contract} (r : Recipe) (grant : Delivery.Grant) (p : Admitted c)
    (raw : List (List Nat)) (signals : String) (swap : Bool) (tick : Nat)
    (action : Action) (expected : Option (Nat × Bool)) : IO Unit := do
  let fs ← raw.mapM (frame p)
  let pick ← selector r swap
  let xs := (schedule r pick fs).map Prod.snd
  let tr := trace r pick fs
  let i : Recovery.Intent := ⟨grant.scope, tick, action⟩
  unless decide (fs.length ≤ r.ticks ∧ totalWork fs = fs.length * c.fuel ∧
      String.mk (xs.map symbol) = signals ∧
      tr = List.replicate (fs.length - 1) (some .hold) ++ [some action] ∧
      Composition.terminal grant.scope grant.earliest tr = some i) &&
      Monitor.accepts (StreakRule.policy r.streak) (StreakRule.root r.holds) xs tr do
    throw (IO.userError s!"{signals} signal, work or decision mismatch")
  let deliver := Composition.deliver grant grant.earliest tr
  let lost := [Delivery.Event.offer i, .crash]
  let retry := lost ++ [.offer i, .ack i]
  let some result := deliver retry | throw (IO.userError "missing terminal intent")
  unless decide (deliver [.offer i, .ack i] = some result) do
    throw (IO.userError "retry diverged from uninterrupted delivery")
  let receiver := Register.image 500 result.1.seen
  match expected with
  | none =>
    unless decide (Delivery.authorized grant i = false ∧
        result = (Delivery.pending, []) ∧ receiver = ⟨500, false, none⟩) do
      throw (IO.userError "denied decision changed receiver")
  | some (share, frozen) =>
    let image : Register.State := ⟨share, frozen, some i⟩
    unless decide (deliver lost = some (Delivery.applied i, [i]) ∧
        result = (Delivery.complete i, [i]) ∧ receiver = image ∧
        Register.commit 500 i (Register.image 500 none) = some (image, true) ∧
        Register.commit 500 i image = some (image, false)) do
      throw (IO.userError s!"{signals} delivery or receiver mismatch")

def main (args : List String) : IO Unit := do
  let [law, plan, evalLaw, evalPlan] := args
    | throw (IO.userError "expected CANARY.pdo CANARY.pdp EVAL.pdo EVAL.pdp")
  let ⟨_, sensor⟩ ← load canary rollout law plan
  replay canary rollout sensor [[201,179,190,201], [241,208,199,226]]
    "FF" true 660 .rollback (some (0, false))
  let ⟨_, gate⟩ ← load evaluation promotion evalLaw evalPlan
  let h := List.replicate 95 80 ++ List.replicate 5 40
  let f₁ := List.replicate 95 80 ++ List.replicate 4 40 ++ [39]
  let f₂ := List.replicate 94 80 ++ List.replicate 6 79
  replay evaluation promotion gate [h, h] "HH" true 1 .advance (some (10000, false))
  replay evaluation promotion gate [f₁, f₂] "FF" false 1 .rollback none
  replay evaluation promotion gate [h, f₁, h, f₂] "HFHF" false 3 .pause (some (500, true))
  IO.println "Lean verified both physical plans and clocks, recovered rollback at 660, advance and withheld rollback at 1, and deadline pause at 3."
