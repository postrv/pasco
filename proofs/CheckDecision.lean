/- Entry point for sh proofs/check.sh [FILE.pdc | --plan OWNER.pdo PLAN.pdp]... -/
import Plan

open PDC

private def readBounded (path : System.FilePath) (limit : Nat) : IO ByteArray :=
  IO.FS.withFile path .read fun h => do
    let mut buf := ByteArray.empty
    -- Read one byte beyond the cap even on a short-read stream.
    for _ in [:limit + 1] do
      let chunk ← h.read (limit + 1 - buf.size).toUSize
      if chunk.size = 0 then break
      buf := buf ++ chunk
      if buf.size > limit then break
    return buf

private def report (path success : String) (result : Verdict) : IO UInt32 := do
  match result with
  | .accepted => IO.println s!"{path}   {success}"; return 0
  | .invalid reason => IO.eprintln s!"{path}   invalid input ({reason})"; return 1
  | .rejected => IO.eprintln s!"{path}   agreement, disclosure, binding or cost failed"; return 2
  | .exhausted => IO.eprintln s!"{path}   verification incomplete (budget exhausted or projection unproved)"; return 4

private def checkFiles : List String → IO UInt32
  | [] => return 0
  | "--plan" :: owner :: artifact :: rest => do
    let law ← readBounded owner Plan.maxOwnerBytes
    let code ← readBounded artifact Plan.maxPlanBytes
    let status ← report artifact "physical plan, disclosure and cost verified" (Plan.admit law code)
    if status ≠ 0 then return status
    checkFiles rest
  | "--plan" :: _ => do
    IO.eprintln "expected --plan OWNER.pdo PLAN.pdp"
    return 1
  | path :: rest => do
    let status ← report path "agreement and disclosure verified" (replay (← readBounded path maxBytes))
    if status ≠ 0 then return status
    checkFiles rest

def main (args : List String) : IO UInt32 := checkFiles args
