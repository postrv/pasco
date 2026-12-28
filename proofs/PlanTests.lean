/- Test entry point for tools/test_plans.py only. This driver checks the
   expected verdicts of both successful and intentionally broken fixtures.
   It is separate from the fail-closed admission command. -/
import Plan

private def status : PDC.Verdict → String
  | .accepted => "0"
  | .invalid _ => "1"
  | .rejected => "2"
  | .exhausted => "4"

def main (args : List String) : IO Unit := do
  let [manifest] := args | throw (IO.userError "expected one test manifest")
  let mut count := 0
  for line in (← IO.FS.readFile manifest).splitOn "\n" do
    if line.isEmpty then continue
    let [want, owner, artifact] := line.splitOn "\t"
      | throw (IO.userError "expected status, owner, plan")
    let result := Plan.admit (← IO.FS.readBinFile owner) (← IO.FS.readBinFile artifact)
    unless want == status result || (want == "reject" && status result != "0") do
      throw (IO.userError s!"{artifact} expected {want}, got {repr result}")
    count := count + 1
  if count = 0 then throw (IO.userError "empty plan test manifest")
  IO.println s!"Checked {count} test expectations (includes deliberate rejections)."
