# Milestone 7 — Proof-carrying graph rewrites

**7A is implemented.** The [graph service](../src/evolution/graph.rs)
accepts [PGR1 frames](../src/graph/wire.rs), checks the [output contract](../src/graph/admission.rs)
and shares its [ledger](../src/evolution/ledger.rs) with the selection
service. [The private wrapper](../src/farm/service.rs) keeps the batch and
board on the host. The endpoint network in 7B remains proposed.
[The source example](../examples/farm.pasco) is a design fixture for
the next milestone. There is no `.pasco` parser yet.

## The decision an optimizer has to make

A farm weighs 16 sheep. The owner wants the lightest weight, the heaviest,
their difference and whether that difference lies in the interval
`[10, 20)`. The yard may receive one answer to “is the difference at least
10 kg?” The same limit of 46 fuel covers all five answers.

The optimizer knows a way to compute the yard flag for 38 fuel. Should it
use it? Only if the other clients can do without the shared scan. Keeping
the scan for the owner and adding the faster flag costs **84**. Dropping the
scan loses four results.

Instead, take the last two tests in [farm.pasco](../examples/farm.pasco)
and change their parent. Both projections already accept either endpoints
or a difference.

```text
                        as written                    proposed rewrite
slot 0   owner          Min(root)                     Min(root)
slot 1   owner          Max(root)                     Max(root)
slot 2   owner          gap = Diff(root)              gap = Diff(root)
slot 3   owner          Band(gap, 10..20)             Band(root, 10..20)
slot 4   yard           SpreadFlag(gap, 10)           SpreadFlag(root, 10)
```

Now the difference, band and yard flag can all start when the endpoints
are ready. Under the [cost model below](#cost-model), this changes
**(work, depth) from (46, 17) to (46, 16)**.
Changing just one parent leaves the other path at 17. The service should
accept the two edits together and decline either one on its own.

## What the source file means

The source describes a service, a permitted starting graph and the rules
for replacing it. The host supplies the batch and all authority. For the
first frontend, the names `owner` and `yard` denote the two existing
[private farm roles](../src/farm.rs).

| Source | Proposed lowering and check |
| --- | --- |
| `YardWeighIn<16>` | One input named `batch`, exactly 16 unsigned 16-bit weights. The width must fit `1..=MAX_WIDTH`. |
| `fuel <= 46`, `cost oblivious` | Validate the initial graph and every replacement against these limits. The host must also authorize them. Reserve the full execution charge before reading private weights. |
| `domain owner` | An `Extrema` disclosure ceiling. Each owner view consumes zero posts and requires the batch’s `OwnerKey` to read. |
| `domain yard` | The exact predicate `SpreadFlag(10)` and a quota of one. The host must bind the real approved board. A private-only batch cannot satisfy this declaration. |
| `root`, `gap` | Single assignments in dependency order. Every reference to a name shares one node. Reject unknown names, shadowing, forward references and cycles. |
| `emit` | Append output slots in source order, left to right. Each yard slot reserves one post. Execution produces a sealed review. Only a host permit can post it. |
| `preserves exact_output` | Freeze the ordered output contract for this epoch. |
| `improves pareto(work, depth)` | Neither measure may increase and at least one must decrease relative to the live graph. |
| `verify <= 2000` | At most 2,000 verifier units per proposal, drawn from a separate host balance shared across attempts. |

`Extrema(batch)` lowers to `add_extrema`. The other five nodes lower to
`Projection::{Diff, Min, Max, And, Threshold}`. The half-open range becomes
`And { at_least: 10, below: 20 }`. The alternative `WithinRange(x, k)`
means `Not(SpreadFlag(x, k))`. Reject empty or reversed bands and out-of-range
literals. Use [Projection::output](../src/contract/projection.rs)
to check each parent. Reuse the graph builder for fuel, mode, disclosure
joins and quotas. A future `pasco check` can validate the symbolic roles
and the cost of this explicit starting graph without any readings.
Deployment must repeat the checks with the host’s actual bindings.

Expected results for the readings in [the Rust example](../examples/graph.rs)
are `(48, 63, 15, true)` for the owner and `true` for the yard. Both possible
yard answers spend the same release when posted.

| Gap in kg | 0 | 9 | 10 | 19 | 20 | 65535 |
| --- | --- | --- | --- | --- | --- | --- |
| Owner band | false | false | true | true | false | false |
| Yard flag | false | false | true | true | true | true |

## What a graph proof must establish

A checked graph begins an **epoch**. The host freezes the input binding,
the grant and one entry per output slot. Each entry records the exact
`Observation` including its parameters, the trust domain, the recipient
and the quota. Keep the private role and board identity on the host.
A proposer can supply a new producer node for each slot. It has no
instruction for editing a destination, posting a result or changing a grant.

For every input on which both graphs have sufficient execution resources,
the ordered values must agree. This permits an improved graph to succeed
on a smaller fuel balance. The remaining balance and wall-clock duration
can differ.

**Why the checker can establish this.** Every primitive in this graph
language denotes a single function of the same batch. A scan computes its
endpoints. A verified direct flag computes its threshold predicate. For a
projection, the parent has its promised meaning by induction, and the
closed projection rule derives the child’s meaning. Thus the checker can
derive an exact observation for each node and compare each output with
its frozen slot. A reference to the same node twice simply shares work.

Two weaker checks would give the wrong answer.

- Swapping `Min` and `Max` preserves both Rust result types and the owner’s
  total disclosure. It changes the contract of two slots.
- Replacing `SpreadFlag(10)` with `WithinRange(10)` preserves the
  [information class](../src/graph.rs) and reverses every answer.

This argument depends on the closed set of deterministic observations.
A future selector that can return any tied sheep would need a stronger
equivalence proof. Keep the [selection rewrite checker](../src/proof/replay.rs)
for those contracts.

## Cost model

Use the existing [Pareto rule](../src/evolution.rs). Version the following
graph metrics so later changes require an explicit policy decision.

- **Work** is worst-case execution fuel. Sum every executed compute node
  once, including any unused nodes still present. Fan-out adds no scan fuel.
  An endpoint scan costs `N + 2(N − 1)`. A direct network pays `N` plus its
  maximum number of executed steps.
- **Depth** measures dependencies in the graph and its kernels. Input wires
  start at level zero. An endpoint scan has level `N − 1` because its two
  accumulators are independent. A compare sets both wires to one plus the
  larger input level. A final flag test adds one level to the higher of
  the two endpoint levels. For a network with
  probes, conservatively count the longest executed prefix serially plus
  the final test. Each projection adds one level to its parent. Take the
  maximum over all executed nodes, or zero for an empty graph.

Depth is a proposed scheduling metric. One projection counts as one stage
even when it performs several machine operations. The current interpreter
executes sequentially. A smaller depth does not establish a speedup.

| Proposed change for 16 inputs | Work before → after | Decision |
| --- | ---: | --- |
| Fuse a lone flag with the [existing 22-comparison program](../examples/graph.rs) | 46 → 38 | Accept a valid proof. Depth falls from 16 to 9. |
| Share ten independent scans across ten clients | 460 → 46 | Accept under a grant that admitted the 460-fuel starting graph. |
| Replace two such direct flags with a shared scan | 76 → 46 | Depth rises from 9 to 16. A work-only objective accepts. Pareto declines. |
| Remove an unreachable second scan | 92 → 46 | Accept if all ordered outputs survive. |
| Add a direct flag alongside the required owner scan | 46 → 84 | Decline under the example’s grant. |
| Bypass `gap` for both tests in the example | 46 → 46 | Accept because depth falls by one. |

A 46-fuel grant cannot deploy a 460-fuel fallback and hope an optimizer
will repair it. Start the sharing test with a sufficiently large grant.

## 7A — Admit a replacement graph

Introduce `GraphService<N>` with a checked `ContractGraph<N>` as its initial
anchor. Keep a private wrapper bound to the original `WeighIn`. Reuse
`Deployment` for the anchor and current replacement. Share ledger preparation
and validation with `ProofService` while keeping the two proof languages
separate.

### A proposal is a construction proof

Send a complete candidate DAG in topological order, followed by one node
reference per frozen output slot. Each constructor gives the checker a
rule for deriving an observation. A network also carries one checked claim
per step. This is enough evidence to verify a rewrite without trusting an
edit script, accepting arbitrary Rust or sampling private inputs.

For example, the first rewrite has the following decoded body. Node
numbers are local to this candidate. Only the host knows what the five
output slots authorize.

```text
0  Scan
1  Project 0 Diff
2  Project 0 Min
3  Project 0 Max
4  Project 0 Band(10,20)
5  Project 0 Threshold(10)
outputs  2 3 1 4 5
```

Sharing uses repeated references. Dead-node elimination omits unused nodes.
Fusion replaces a scan and a projection with a certified network. The
verifier rebuilds exactly what it receives, so an unused node still pays
its full cost and must satisfy the mode policy.

### Proposed frame and limits

Use a distinct `PGR1` frame with fixed-width little-endian integers and
no padding. The 52-byte header consists of the four magic bytes,
`width:u16`, `revision:u64`, the 32-byte current head digest,
`nodes:u8`, `outputs:u8` and `body_bytes:u32`. The digest identifies
the expected history. Possession of it grants no authority.

| Constructor | Payload after the one-byte tag | Evidence |
| --- | --- | --- |
| 0 · Scan | Empty | Trusted endpoint fold |
| 1 · Project | Earlier node index `u8`, closed projection and its operands | Derive the observation from the parent |
| 2 · Flag | Length `u32` and one existing [spread frame](../src/proof/wire.rs) | Check width, threshold, steps, claims and the host-selected cost mode |
| 3 · Endpoints (7B) | Count `u16` then four `u16` fields per comparison (`i, j, min, max`) | Require both endpoint invariants below |

Use consecutive one-byte tags from zero for `Identity, Min, Max, Diff,
Threshold, Bucket, Not, And, Pair, First, Second`. Threshold and bucket
take one `u16`. A band uses `And` with two `u16` bounds, lower first.
`Pair` takes two one-byte scalar tags (`Min = 0, Max = 1, Diff = 2`).
End the body with exactly `outputs` one-byte node indices. Freeze these
encodings with byte fixtures. Never serialize Rust layouts or pointers.

Share the existing spread verifier’s logic for runtime thresholds while
retaining the typed Rust API. A threshold in a frame is a claim to check.

Admission runs in this order.

1. Charge one unit per funded attempt. Reject frames above the host byte
   cap or `MAX_FRAME`. Charge the available header bytes, then check the
   version, width, live revision and digest, length, node count (at most
   64) and exact output count (at most 64) before allocating a candidate.
2. Charge the entire body length before walking it. Validate tag and
   operand widths, indices and nested lengths with checked arithmetic.
   Reject trailing bytes, unknown tags, forward references and overlong
   networks. Use the existing `MAX_STEPS` limit per network.
3. Charge one unit per node and slot before reserving graph scratch.
   A nested spread frame pays the full existing `verify_spread` fee,
   including its own ingress and byte charges and any pair coverage.
   This accounts for the second decode. Draw every charge from
   both the attempt allowance and the remaining host balance. Declined
   attempts retain their charges. The host separately caps attempts.
4. Rebuild through the checked graph operations under the original grant.
   Match every observation against its epoch slot and rebind through the
   original host roles. Recompute all domain joins, quota sums, graph mode
   and work. An automatic upgrade cannot switch an oblivious graph to
   adaptive, even under a looser grant. Check the objective against the
   active graph.
5. Prepare the complete ledger record and reserve rollback space. Only
   then install the checked graph and append its record in one exclusive,
   infallible update. A refusal leaves the graph, epoch, head and release
   state unchanged. Keep bounded diagnostics for the owner. Return only
   success or `Declined` through the proposer handle.

The six-node rewrite above has a 27-byte body. Its verifier cost is
`1 + 52 + 27 + 6 + 5 = 91`. At 90 units the attempt stops before graph
construction. At 91 it can complete. The proposed 22-comparison endpoint
rewrite costs `1 + 52 + 205 + 6 + 5 + 38 = 307`. Both fit the example’s
2,000-unit allowance. These are accounting units for bounded checker
operations. They do not measure total host CPU time.

### Authority and history

| Capability | Allowed operation |
| --- | --- |
| Host-held `GraphService` | Run the current graph, inspect costs and history, delegate a narrowly scoped handle. |
| `GraphAutoUpgrade` | Submit framed proposals using the verifier balance lent by the host. |
| `GraphRollbackHandle` | Consume once to restore the checked anchor, including its cost mode, and append a fresh revision. Decline if no replacement is active. |
| `GraphMigrationPermit` | Commit one freshly admitted owner-selected graph as a new epoch and anchor. Dropping it cancels the change. |

A private migration requires the matching owner key. It may change which
owner views are requested within the existing grant. Keep the same batch,
board, disclosure ceilings and release bit. Recheck the exact yard predicate.
Changing a grant requires a new host authorization. Scope service output
handles to the service and epoch so an old index cannot silently acquire
a new meaning. Automatic upgrades and rollback keep slots stable.

Keep the existing 134-byte compact record, chain verification, byte and
record caps, and one reserved rollback entry after an upgrade. Deployment
and migration commit to a canonical graph snapshot, ordered slot contract,
policy and cost-model version. Represent domains by service-local ordinals
and roles. Keep actual keys and bindings on the host. An upgrade commits
to its accepted frame. A rollback commits to the target anchor revision
and digest. Revisions increase even on rollback. Recovery never refunds
fuel or recreates a spent noticeboard slot.

A compact chain commits to accepted bytes. Replaying the decisions later
requires the corresponding frames and snapshots in a separate host archive.
The live service retains the checked anchor for immediate rollback.

## 7B — Demonstrate the choice on a live service

Start with a deterministic Rust proposer that sees only public graph data.
Try sharing scans, removing unused nodes, bypassing intermediate differences
and fusing isolated flags. Submit each candidate through the same byte
interface. After an acceptance, refresh the public revision and head digest
before proposing again. A parser and external agent process can use this
interface later.

**Can all five outputs fit in 38 fuel?** Yes, with an additional endpoint
rule. The existing [spread checker](../src/proof/spread.rs) promises a
Boolean. Its pair-coverage proof can succeed without putting either
endpoint on a designated wire. A zero threshold also makes a flag trivial.
Neither is sufficient evidence for an endpoint result.

For `Endpoints`, admit comparisons only. Replay the existing coverage
claims from one minimum and one maximum token per input. Require wire 0 to
cover all `N` minima and wire `N − 1` to cover all `N` maxima. Return those
two values as `Extrema`. Reject probes and incomplete coverage. Charge
`N + comparisons` to certify the network after decoding and the same
amount of execution fuel to copy the input and run it.

For 16 inputs, compare adjacent pairs. Then combine blocks in three rounds.
For each half-width `h` in `2, 4, 8`, visit block starts `b = 0, 2h, 4h, …`
below 16. Compare `(b, b+h)` for the minimum and `(b+h−1, b+2h−1)` for
the maximum. The four layers contain `8 + 8 + 4 + 2 = 22` comparisons.
Reusing the five direct projections gives a concrete acceptance trace.

| Revision | Action | Work | Depth | Epoch |
| ---: | --- | ---: | ---: | ---: |
| 1 | Deploy the example as written | 46 | 17 | 0 |
| 2 | Bypass the intermediate gap for both tests | 46 | 16 | 0 |
| 3 | Replace the fold with the certified endpoint network | 38 | 5 | 0 |
| 4 | Restore the original anchor | 46 | 17 | 0 |

### What we checked during design

For each gap `d` from 0 through 65,535, a Rust probe built both projection
graphs above using one reading of `65535 − d` and fifteen readings of
`65535`. Both graphs returned all five expected values, spent exactly 46
fuel and refused 45 without debiting it.

A separate comparison loop checked the four-layer network’s two endpoint
wires on all 65,536 binary inputs. The existing verifier accepted its
10 kg flag certificate. The endpoint constructor, graph admission and
revision trace remain proposed work.

### Acceptance tests

- Compare both projection shapes with the owner and yard oracles at every
  `u16` gap. For the 16-wire network, check all 65,536 binary inputs against
  a reference fold and independently validate the coverage certificate.
- Run the trace through a reusable arena. At every revision, one unit short
  must fail before debiting execution fuel. Post once, then upgrade, roll
  back and migrate. A second release of that batch must still fail.
- Decline a dropped or reordered output, an inverted flag and an altered
  threshold. Reject a wrong-owner migration. Dropping a valid permit must
  leave history untouched. Committing it must invalidate old slot handles.
- Check malformed lengths, bad claims, stale heads, exact budget boundaries,
  ledger exhaustion and the reserved rollback entry. A failed submission
  must leave the next valid submission possible if enough budget remains.
- Keep [the existing graph example](../examples/graph.rs) and selection
  service tests passing. Add compile-fail tests for a proposer attempting
  migration, rollback or private execution.

### Handoff to the surface language

Use [farm.pasco](../examples/farm.pasco) as the first positive compiler
fixture. Require the six-node, five-slot graph above with nodes 4 and 5
initially reading node 1. Carry source spans through lowering. The following
are proposed diagnostics for edited copies of the fixture.

| Edit | Where the checker should point and what it should explain |
| --- | --- |
| Lower fuel to 45 | The scan on line 10 needs 46. Point back to the grant on line 3. |
| Change the band to `20..10` | The lower endpoint on line 12 must be below the upper endpoint. |
| Add another identical yard flag | The second emission needs a second post. The yard quota is one. |
| Add a 20 kg yard flag | Show both flags and their join, `Difference`, above the 10 kg ceiling. Also report the quota conflict. |
| Substitute `WithinRange(gap, 10)` for the yard flag | The polarity conflicts with the approved review even though the disclosure class matches. |

The first frontend should report these errors before opening a batch.
Process isolation, long-running proposer I/O and native code generation
are separate milestones.
