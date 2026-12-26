/- Pin the proof obligations as well as the permitted kernel dependencies. -/
import PDC
import Witness

/-- info: 'RankThreshold.rank_iff_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RankThreshold.rank_iff_count
/-- info: 'RankThreshold.check_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RankThreshold.check_iff
/-- info: 'Bucket.rank_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bucket.rank_sound
/-- info: 'Bucket.count_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bucket.count_sound
/-- info: 'Bucket.count_below_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bucket.count_below_sound
/-- info: 'Bucket.partition_refinement' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Bucket.partition_refinement
/-- info: 'Bucket.checkDomain_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bucket.checkDomain_iff
/-- info: 'PDC.replay_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms PDC.replay_sound

namespace Tests

open PDC

private abbrev Bytes := List UInt8

private def le (n w : Nat) : Bytes :=
  (List.range w).map fun i => (n / 256 ^ i).toUInt8

private def atom (t k : Nat) : Bytes := 5 :: le t 8 ++ le k 2

private def frame (tokens : List Bytes) : Bytes :=
  le tokens.length 2 ++ tokens.join

private def header : Bytes := [80, 68, 67, 49, 32, 100, 0, 1]

private def encode (views : List Bytes) (outputs : List (Bytes × Bytes)) : ByteArray :=
  let slots := outputs.bind fun (a, b) => [0] ++ a ++ b
  ByteArray.mk (header ++ [views.length.toUInt8] ++ views.join ++
    [outputs.length.toUInt8] ++ slots).toArray

private def expect (name : String) (bytes : ByteArray) (expected : Verdict) : IO Unit := do
  let actual := replay bytes
  unless actual = expected do
    throw (IO.userError s!"{name} expected {repr expected}, got {repr actual}")

private def malformed (name : String) (bytes : ByteArray) : IO Unit := do
  let .invalid _ := replay bytes | throw (IO.userError s!"accepted malformed {name}")

private def one (expr : Bytes) := encode [expr] [(expr, expr)]

def run : IO Unit := do
  let a := atom 201 6
  let b := atom 101 2
  let other := atom 400 1
  let p := frame [a]
  let q := frame [other]
  let pq := frame [a, other, [3]]
  let same := one p
  expect "identical p95" same .accepted
  expect "threshold subsumption" (encode [p] [(p, frame [a, b, [3]])]) .accepted
  expect "De Morgan" (encode [pq] [(pq, frame [a, [2], other, [2], [4], [2]])]) .accepted
  expect "compound disclosure" (encode [p, q] [(p,p), (q,q), (pq,pq)]) .accepted
  expect "unrelated output" (encode [p] [(p,p), (q,q)]) .rejected
  expect "hidden constituent" (encode [pq] [(p,p), (q,q)]) .rejected
  expect "changed polarity" (encode [p] [(p, frame [a, [2]])]) .rejected
  expect "off by one" (encode [p] [(p, frame [atom 201 5])]) .rejected
  expect "reordered slots" (encode [p,q] [(p,q), (q,p)]) .rejected
  let pair := header.dropLast ++ [2, 1] ++ p ++ [1] ++ q ++ [2, 1] ++ q ++ q ++ [0] ++ p ++ p
  expect "two domains" (ByteArray.mk pair.toArray) .accepted
  expect "wrong recipient" (ByteArray.mk (pair.set (pair.length - 2 * p.length - 1) 1).toArray)
    .rejected
  expect "constant release" (encode [p] [(frame [[0]], frame [[0]])]) .accepted
  let max64 := one (frame [atom (2 ^ 64 - 1) 100])
  expect "u64 MAX" (max64.set! 4 64) .accepted
  malformed "u32 MAX + 1" (one (frame [atom (2 ^ 32) 1]))
  malformed "u16 MAX + 1" ((one (frame [atom 65536 1])).set! 4 16)
  malformed "threshold zero" (one (frame [atom 0 1]))
  malformed "cutoff zero" (one (frame [atom 1 0]))
  malformed "cutoff above width" (one (frame [atom 1 101]))
  malformed "missing unary operand" (one (frame [[2]]))
  malformed "missing binary operand" (one (frame [a, [3]]))
  malformed "extra operand" (one (frame [a, b]))
  malformed "unknown opcode" (one (frame [[6]]))
  malformed "empty expression" (one (frame []))
  malformed "expression cap" (one (frame (a :: List.replicate 128 [2])))
  malformed "domain cap" (same.set! 7 17)
  malformed "undeclared domain" (same.set! (header.length + p.length + 2) 1)
  malformed "view cap" (encode (List.replicate 65 p) [(p,p)])
  malformed "slot cap" (encode [p] (List.replicate 65 (p,p)))
  malformed "invalid bits" (same.set! 4 24)
  malformed "empty batch" (same.set! 5 0)
  malformed "batch cap" (same.set! 6 16)
  malformed "wrong magic" (same.set! 3 50)
  malformed "trailing data" (same.push 0)
  malformed "oversize" (ByteArray.mk (Array.mkArray (maxBytes + 1) 0))
  for i in [:same.size] do malformed s!"prefix {i}" (same.extract 0 i)
  let views := (List.range 17).map fun i => frame [atom (i + 1) (17 - i)]
  malformed "atom cap" (encode views [(p,p)])
  expect "assignment cap" (encode (views.take 16) [(views.head!, views.head!)]) .exhausted
  expect "evaluation cap" (encode (views.take 14) [(views.head!, views.head!)]) .exhausted
  IO.println "PDC1 mutation, budget, semantic and disclosure checks passed."

end Tests

def main : IO Unit := Tests.run
