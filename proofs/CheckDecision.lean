/- Entry point for `sh proofs/check.sh [file.pdc ...]`. -/
import PDC

open PDC

private def readBounded (path : System.FilePath) : IO ByteArray :=
  IO.FS.withFile path .read fun h => do
    let mut buf := ByteArray.empty
    -- Read one byte beyond the cap even on a short-read stream.
    for _ in [:maxBytes + 1] do
      let chunk ← h.read (maxBytes + 1 - buf.size).toUSize
      if chunk.size = 0 then break
      buf := buf ++ chunk
      if buf.size > maxBytes then break
    return buf

private def replayFile (path : String) : IO UInt32 := do
  match replay (← readBounded path) with
  | .accepted => IO.println s!"{path}   agreement and disclosure verified"; return 0
  | .invalid reason => IO.eprintln s!"{path}   invalid PDC1 ({reason})"; return 1
  | .rejected => IO.eprintln s!"{path}   decision mismatch or excess disclosure"; return 2
  | .exhausted => IO.eprintln s!"{path}   verification budget exceeded"; return 4

def main (args : List String) : IO UInt32 := do
  for path in args do
    let status ← replayFile path
    if status ≠ 0 then return status
  return 0
