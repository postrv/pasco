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
/-- info: 'Bucket.compositional_factors' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Bucket.compositional_factors
/-- info: 'Bucket.checkDomain_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bucket.checkDomain_iff
/-- info: 'PDC.replay_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms PDC.replay_sound

/-- info: 'PDC.checkWithLimit_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms PDC.checkWithLimit_sound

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

private def v2 (bytes : ByteArray) : ByteArray := bytes.set! 3 50
private def v3 (bytes : ByteArray) : ByteArray := bytes.set! 3 51

private def exactBudget (name : String) (bytes : ByteArray) (limit : Nat) : IO Unit := do
  let .ok c := decode bytes | throw (IO.userError s!"{name} failed to decode")
  unless checkWithLimit c limit = .accepted ∧ checkWithLimit c (limit - 1) = .exhausted do
    throw (IO.userError s!"{name} budget differs from {limit}")

private def conjunction (atoms : List Bytes) : Bytes :=
  frame (atoms.take 1 ++ (atoms.drop 1).bind (fun a => [a, [3]]))

private def testV2 : IO Unit := do
  let independent := (List.range 15).map fun i => atom (100 + 10*i) (20-i)
  let allTests := conjunction independent
  let projected := v2 (one allTests)
  expect "independent projection" projected .accepted
  exactBudget "projection" projected 780
  expect "same formula, legacy schedule" (one allTests) .exhausted
  expect "composed projections"
    (v2 (encode (independent.map fun a => frame [a]) [(allTests, allTests)])) .accepted
  let first := frame [atom 100 20]
  -- All-false followed by only the first atom true reveals the excess
  -- disclosure, even though a complete independent table would not fit.
  expect "equal outputs with hidden bit"
    (v2 (encode [allTests] [(first, first)])) .rejected
  expect "different output on approved inputs"
    (v2 (encode [allTests] [(allTests, first)])) .rejected
  expect "equivalent permutation but insufficient work"
    (v2 (encode [allTests] [(allTests, conjunction independent.reverse)])) .exhausted
  let nested := conjunction ((List.range 15).map fun i => atom (100 + 10*i) 6)
  let high := frame [atom 240 6]
  let pruned := v2 (encode [nested] [(nested, high)])
  expect "nested implication" pruned .accepted
  -- 386 bytes, 225 implications, 1 slot, 16 rows of 75 units.
  exactBudget "pruned" pruned 1812
  expect "nested wrong cutoff"
    (v2 (encode [nested] [(nested, frame [atom 230 6])])) .rejected
  let n := (List.range 17).map fun i => atom (i+1) (17-i)
  malformed "v2 atom cap" (v2 (one (conjunction n)))
  malformed "v2 trailing byte" (projected.push 0)
  for i in [:projected.size] do malformed s!"v2 prefix {i}" (projected.extract 0 i)
  let terms := [atom 100 20, atom 110 19, [4], [2], [1], [3]]
  let gate := frame terms
  let views := [frame [atom 100 20, atom 110 19, [4]]]
  let composed := v2 (encode views [(gate, gate)])
  exactBudget "compound view" composed (composed.size + 5)

private def testV3 : IO Unit := do
  let atoms := (List.range 64).map fun i => atom (100 + i) (64 - i)
  for n in [17, 32, 64] do
    let terms := atoms.take n
    let gate := conjunction terms
    let whole := v3 (one gate)
    malformed "legacy large projection" (one gate)
    malformed "v2 large projection" (v2 (one gate))
    expect s!"{n} independent atoms" whole .accepted
    -- B = 36n + 14, S = 1, E = 6n - 2 (including one domain).
    exactBudget s!"{n} projection" whole (42*n + 13)
    let composed := v3 (encode (terms.map fun a => frame [a]) [(gate, gate)])
    expect s!"{n} separate grants" composed .accepted
    let hidden := frame [atom 100 64]
    expect "a hidden constituent" (v3 (encode [gate] [(hidden, hidden)])) .exhausted
    expect "a different plan" (v3 (encode [gate] [(gate, hidden)])) .exhausted
    expect "equivalent permutation requires search"
      (v3 (encode [gate] [(gate, conjunction terms.reverse)])) .exhausted
  -- No new aggregate cap across slots. The checker stops tracking new
  -- atoms after selecting v3 but must validate and compare every one.
  let a := conjunction atoms
  let b := conjunction ((List.range 64).map fun i => atom (200 + i) (64 - i))
  let pair := v3 (encode [a,b] [(a,a), (b,b)])
  expect "128 distinct atoms across two slots" pair .accepted
  exactBudget "two slots" pair (pair.size + 2 + 6*127 + 1)
  expect "changed final slot" (v3 (encode [a,b] [(a,a), (b,a)])) .exhausted
  expect "missing final grant" (v3 (encode [a] [(a,a), (b,b)])) .exhausted
  malformed "late invalid count" (v3 (encode [a] [(a, frame [atom 301 101])]))
  malformed "late invalid instruction" (v3 (encode [a] [(a, frame [[7]])]))
  malformed "trailing data in v3" (pair.push 0)
  malformed "v3 with 16 unique atoms" (v3 (one (conjunction (atoms.take 16))))
  malformed "v3 with repeated atom" (v3 (one (conjunction (List.replicate 64 (atom 1 2)))))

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
  malformed "wrong magic" (same.set! 3 52)
  malformed "trailing data" (same.push 0)
  malformed "oversize" (ByteArray.mk (Array.mkArray (maxBytes + 1) 0))
  for i in [:same.size] do malformed s!"prefix {i}" (same.extract 0 i)
  let views := (List.range 17).map fun i => frame [atom (i + 1) (17 - i)]
  malformed "atom cap" (encode views [(p,p)])
  expect "assignment cap" (encode (views.take 16) [(views.head!, views.head!)]) .exhausted
  expect "evaluation cap" (encode (views.take 14) [(views.head!, views.head!)]) .exhausted
  testV2
  testV3
  IO.println "PDC1/PDC2/PDC3 mutation, budget, semantic and disclosure checks passed."

end Tests

def main : IO Unit := Tests.run
