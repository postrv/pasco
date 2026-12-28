/- Read-only differential oracle for examples/temporal_traces.rs. Run
   python3 -I tools/check_temporal.py to compare both implementations. -/
import Temporal

open Canary Temporal

-- Six base-six digits, most significant first. Each tick replaces the
-- controller before receiving healthy, failed or absent evidence.
private def input (digit : Nat) : Tick :=
  let strategy := if digit < 3 then fast else slow
  let signal := match digit % 3 with
    | 0 => some Signal.healthy
    | 1 => some Signal.failed
    | _ => none
  ⟨[strategy], signal⟩

private def ticks : Nat → Nat → List Tick
  | 0, _ => []
  | k + 1, n => ticks k (n / 6) ++ [input (n % 6)]

private def symbol : Option Action → Char
  | some .hold => 'H'
  | some .advance => 'A'
  | some .rollback => 'R'
  | some .pause => 'P'
  | none => '-'

def main : IO Unit := do
  for n in [:6^6] do
    let trace := Temporal.run fresh 5 slow (ticks 6 n)
    IO.println (String.mk (trace.map symbol))
