/- Differential oracle for examples/delivery_traces.rs. Compare the sender,
   register and number of fresh effects after every event prefix. -/
import Delivery

open Canary Delivery Recovery

private structure Case where
  action : Action
  tick : Nat
  earliest : Nat
  latest : Nat
  permit : Action

-- Three grants include the terminal tick. The other three exclude it
-- via the upper bound, action mask or lower bound respectively.
private def cases : List Case :=
  [⟨.advance, 720, 600, 720, .advance⟩,
   ⟨.rollback, 660, 660, 900, .rollback⟩,
   ⟨.pause, 600, 600, 900, .pause⟩,
   ⟨.advance, 720, 600, 660, .advance⟩,
   ⟨.rollback, 660, 600, 900, .advance⟩,
   ⟨.pause, 600, 660, 900, .pause⟩]

-- Drop a request before apply and restart, lose the reply after apply,
-- or carry out a whole attempt through acknowledgement.
private def events (i : Intent) : Nat → List Delivery.Event
  | 0 => [.crash]
  | 1 => [.offer i, .crash]
  | _ => [.offer i, .ack i]

private def frame (g : Grant) (i : Intent) (s : Delivery.State) (count : Nat)
    (reply : String) : String :=
  let r := Register.image 500 s.seen
  let phase := if !authorized g i then "W" else if s.done then "D"
               else if s.seen.isSome then "A" else "P"
  s!"{phase}:{r.candidateBps}:{r.frozen.toNat}:{count}:{reply}"

private def trace (c : Case) (epoch n : Nat) : String := Id.run do
  let scope : Scope := ⟨7, 2, 11, epoch, 5, 60⟩
  let i : Intent := ⟨scope, c.tick, c.action⟩
  let g : Grant := ⟨scope, c.earliest, c.latest, fun a => decide (a = c.permit)⟩
  let mut s := pending
  let mut effects := []
  let mut line := frame g i s 0 "-"
  -- All three-event schedules followed by one uninterrupted attempt.
  for x in [n / 9, n / 3 % 3, n % 3, 2] do
    let next := drive g i s effects (events i x)
    let reply := if x = 0 ∨ s.done ∨ !authorized g i then "-"
                 else if next.2.length > effects.length then "F" else "R"
    s := next.1
    effects := next.2
    line := line ++ " " ++ frame g i s effects.length reply
  return line

def main : IO Unit := do
  let mut epoch := 0
  for c in cases do
    for n in [:27] do
      epoch := epoch + 1
      IO.println (trace c epoch n)
