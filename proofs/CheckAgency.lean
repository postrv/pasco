/- Differential oracle for examples/agency_traces.rs.
   Run python3 -I tools/check_agency.py from the repository root. -/
import Agency

open Agency Canary

-- Base three, most significant signal first. The replay includes all
-- suffixes after a terminal action and every open prefix.
private def signals : Nat → Nat → List Signal
  | 0, _ => []
  | k + 1, n =>
    let x := match n % 3 with
      | 0 => Signal.healthy
      | 1 => Signal.failed
      | _ => Signal.inconclusive
    signals k (n / 3) ++ [x]

private def stats (p : Temporal.Strategy) (suite : Suite) : Metrics :=
  measure Monitor.canary (fresh, 5) (fun q => Temporal.propose q.1 q.2 p) suite

private def formatMetrics (m : Metrics) : String :=
  String.intercalate "," ([m.safe, m.risky, m.unknown, m.safeAdvances, m.unsafeAdvances,
    m.unsafeExposure, m.aborts, m.pauses, m.openRuns, m.safeDelay].map toString)

-- Include both timely and missed advances, risk, open runs and pauses.
-- The additional row can cause a regression or cross a numeric threshold.
private def mixed : Suite :=
  [⟨.safe, [.healthy, .healthy, .healthy, .inconclusive]⟩,
   ⟨.risky, List.replicate 5 .healthy⟩,
   ⟨.safe, [.failed, .failed]⟩,
   ⟨.unknown, [.inconclusive]⟩,
   ⟨.unknown, [.healthy]⟩,
   ⟨.safe, List.replicate 5 .healthy⟩,
   ⟨.risky, [.failed, .failed]⟩]

private def rules : List Rules :=
  let r : Rules := ⟨.safeDelay, 1, 1, 1, 8, 48, 8, 8, 8⟩
  let exposure := {r with objective := .unsafeExposure}
  let pauses := {r with objective := .pauses}
  [r, {r with minGain := 6}, {r with minGain := 7}, {r with minGain := 10},
   exposure, {exposure with minGain := 3}, {exposure with minGain := 4},
   pauses, {pauses with minGain := 2},
   {r with minSafe := 4}, {r with minRisky := 3},
   {r with maxUnsafeAdvances := 1}, {r with maxUnsafeExposure := 6},
   {r with maxAborts := 1}, {r with maxPauses := 1}, {r with maxOpen := 1},
   {r with minGain := 0}, {r with minSafe := 0}, {r with minRisky := 0},
   {r with minGain := 4294967295}]

private def decisions (b c : Metrics) : String :=
  String.mk (rules.map fun r => if passes r b c then '1' else '0')

def main : IO Unit := do
  for width in [1:7] do
    for n in [:3^width] do
      for label in [Label.safe, Label.risky, Label.unknown] do
        let single := [Sample.mk label (signals width n)]
        let baseline := stats Temporal.slow (mixed ++ single)
        let candidate := stats Temporal.fast (mixed ++ single)
        let fields := [stats Temporal.slow single, stats Temporal.fast single, baseline, candidate]
        IO.println (String.intercalate " " (fields.map formatMetrics ++
          [decisions baseline candidate, decisions candidate baseline]))
