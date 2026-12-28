/-
  A second representation of the pinned synthetic rollout trial. Check
  the example in the kernel, independent of the Wasm search and Rust scorer.
-/
import Agency

namespace AgencyPilot
open Agency Monitor Canary

deriving instance DecidableEq for Canary.Streak

def root : Config Streak := (fresh, 5)

def rows : List (Config Streak) :=
  root :: [4, 3, 2, 1, 0].bind fun n =>
    (⟨0, true⟩, n) :: (List.range (min 4 (5-n))).map (fun k => (⟨k+1, false⟩, n))

def table (threshold : Temporal.Strategy) : Controller Streak :=
  fun q => Temporal.propose q.1 q.2 threshold

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

def slow : Admitted canary root := ⟨table ⟨5, by unfold valid; decide⟩, rows, by decide⟩
def four : Admitted canary root :=
  ⟨table ⟨4, by unfold valid; decide⟩, rows, by decide⟩
def fast : Admitted canary root := ⟨table ⟨3, by unfold valid; decide⟩, rows, by decide⟩

def rules : Rules := ⟨.safeDelay, 3, 3, 2, 0, 8, 0, 4, 1⟩

private abbrev H := Signal.healthy
private abbrev F := Signal.failed
private abbrev X := Signal.inconclusive

def training : Suite :=
  [⟨.safe, [H,H,H,H,H]⟩, ⟨.safe, [H,F,H,H,H,H]⟩, ⟨.safe, [H,H,H,H,F]⟩,
   ⟨.risky, [F,H,H,F,F]⟩, ⟨.risky, [H,F,F]⟩, ⟨.unknown, [F,X]⟩]

def holdout : Suite :=
  [⟨.safe, [H,H,H]⟩, ⟨.safe, [F,H,H,H]⟩, ⟨.risky, [F,F]⟩,
   ⟨.risky, [H,H,F,F]⟩, ⟨.unknown, [H,X]⟩, ⟨.unknown, [H,H,X,H]⟩,
   ⟨.unknown, [F,H,F,H,F,H]⟩, ⟨.unknown, [H,X]⟩, ⟨.unknown, [H,F]⟩,
   ⟨.safe, [H,H,F,H,H,H]⟩]

theorem pilot :
    review rules slow training [four, fast] holdout = some fast ∧
    [slow, four, fast].map (score rules training) = [19, 14, 11] ∧
    evaluate holdout slow =
      {safe := 3, risky := 2, unknown := 5, unsafeExposure := 6, pauses := 5,
       openRuns := 3, safeDelay := 21} ∧
    evaluate holdout fast =
      {safe := 3, risky := 2, unknown := 5, safeAdvances := 3,
       unsafeExposure := 6, pauses := 4, openRuns := 1, safeDelay := 13} := by
  exact ⟨rfl, by decide, by decide, by decide⟩

/-- info: 'AgencyPilot.pilot' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms pilot

end AgencyPilot
