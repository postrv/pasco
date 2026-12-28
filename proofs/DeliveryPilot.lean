/- The three synthetic incidents in the local rollout demo. The inputs
   here are the sensor signals. Each incident starts a separate stage. -/
import AgencyPilot
import Delivery

namespace DeliveryPilot
open AgencyPilot (root slow fast)
open Recovery Delivery

-- The policy field stands for the approved binding. The five-hold
-- budget comes from AgencyPilot.root.
private def owner : Scope := ⟨7, 2, 11, 3, 5, 60⟩
private def grant : Grant :=
  ⟨owner, 600, 900, fun a => decide (a = .rollback ∨ a = .pause)⟩

/-- Follow the admitted schedule through its exact terminal tick. -/
private def commits (ticks : Monitor.Schedule Monitor.canary root) (i : Intent) : Prop :=
  Run Monitor.canary owner (.running 600 root) (ticks.map Prod.snd)
    (Monitor.run root ticks) [] (.pending i)

private def rollback : Intent := ⟨owner, 660, .rollback⟩
private def pause : Intent := ⟨owner, 660, .pause⟩
private def advance : Intent := ⟨owner, 720, .advance⟩

theorem lost_receipt :
    commits [(slow, .failed), (fast, .failed)] rollback ∧
    drive grant rollback pending [] [.offer rollback, .crash] =
      (applied rollback, [rollback]) ∧
    drive grant rollback pending [] [.offer rollback, .crash, .offer rollback, .ack rollback] =
      (complete rollback, [rollback]) ∧
    Register.image 500 (some rollback) = ⟨0, false, some rollback⟩ := by
  refine ⟨?_, by decide, finish (by decide) [.offer rollback, .crash], by decide⟩
  exact .hold (by decide) (.commit (by decide) (by decide) .stop)

theorem missing :
    commits [(fast, .healthy), (fast, .inconclusive)] pause ∧
    drive grant pause pending [] [.offer pause, .ack pause] = (complete pause, [pause]) ∧
    Register.image 500 (some pause) = ⟨500, true, some pause⟩ := by
  refine ⟨?_, finish (by decide) [], by decide⟩
  exact .hold (by decide) (.commit (by decide) (by decide) .stop)

theorem denied :
    commits [(fast, .healthy), (fast, .healthy), (fast, .healthy)] advance ∧
    authorized grant advance = false ∧
    (∀ attempts, drive grant advance pending [] attempts = (pending, [])) ∧
    Register.image 500 none = ⟨500, false, none⟩ := by
  refine ⟨?_, by decide, withheld (by decide), rfl⟩
  exact .hold (by decide) (.hold (by decide) (.commit (by decide) (by decide) .stop))

/-- info: 'DeliveryPilot.lost_receipt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms lost_receipt
/-- info: 'DeliveryPilot.missing' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms missing
/-- info: 'DeliveryPilot.denied' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms denied

end DeliveryPilot
