/- Differential oracle for examples/signalbook_traces.rs.
   tools/check_signalbook.py feeds both programs identical schedule families. -/
import Signalbook

open Canary StreakRule

-- Each digit selects one of two admitted thresholds and one of three
-- physical inputs (low bit, high bit, absent window).
private def signal (r : Signalbook.Recipe) (digit : Nat) : Signal :=
  match digit % 3 with
  | 0 => Signalbook.interpret r [false]
  | 1 => Signalbook.interpret r [true]
  | _ => .inconclusive

private def frame (x : Signal) : Option Action → String
  | none => "--"
  | some a =>
    let obs := match x with
      | .healthy => 'h'
      | .failed => 'f'
      | .inconclusive => '?'
    let act := match a with
      | .hold => 'H'
      | .advance => 'A'
      | .rollback => 'R'
      | .pause => 'P'
    String.mk [obs, act]

private def family (input : IO.FS.Stream) (header : String) : IO Unit := do
  let some [lo, hi, failures, ticks, polarity, first, second, count] :=
    (header.trim.splitOn " ").mapM String.toNat?
    | throw (IO.userError "bad family header")
  let b : Bounds := ⟨lo, hi, failures⟩
  let r : Signalbook.Recipe := ⟨"release", "breach", polarity == 1, b, ticks - 1,
    ticks * 160, "release", [.advance, .rollback, .pause]⟩
  if h : Valid b ∧ (b.minimum ≤ first ∧ first ≤ b.maximum) ∧
                    (b.minimum ≤ second ∧ second ≤ b.maximum) then
    let one := admitted b r.holds first h.1 h.2.1
    let two := admitted b r.holds second h.1 h.2.2
    for _ in [:count] do
      let digits := (← input.getLine).trim.toList
      unless digits.length == ticks && digits.all (fun d => '0' ≤ d && d ≤ '5') do
        throw (IO.userError "bad schedule")
      let schedule := digits.map fun d =>
        (if d < '3' then one else two, signal r (d.toNat - '0'.toNat))
      let trace := Monitor.run (root r.holds) schedule
      let signals := schedule.map Prod.snd
      unless Monitor.accepts (policy b) (root r.holds) signals trace do
        throw (IO.userError "trace violates owner policy")
      IO.println (String.join (List.zipWith frame signals trace))
  else
    throw (IO.userError "invalid thresholds")

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let header ← input.getLine
    if header.isEmpty then break
    family input header
