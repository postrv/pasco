# Contracts, upgrades and the cost of a private decision

The first experiment asks whether a farm can replace the code that selects
a sheep while preserving what the caller can learn and which animal it will
act on. The second asks what else the caller can learn from execution cost.
The third asks how an agent can justify a change when exhaustive checking
becomes impractical. The final experiment asks which new observations
an agent may derive from an existing grant.

## What does a winning ear tag promise?

Run `cargo run --example tags` or read the [tests](tests/tags.rs).

Four public tags, in order, are 10, 20, 30 and 40. The two batches weigh
`[55, 41, 41, 60]` and `[60, 41, 41, 55]` kg. Tags 20 and 30 tie for the
minimum in both. Only the heavier sheep change.

| Selector | Batch A | Batch B | Always a minimum? | Independent of other weights? | Always lowest tied tag? |
| --- | ---: | ---: | --- | --- | --- |
| Scan `01 02 03` | 20 | 20 | Yes | Yes | Yes |
| Tournament `02 13 01` | 30 | 30 | Yes | Yes | No |
| Choose between them with `03` | 20 | 30 | Yes | No | No |

The last three columns are universal checks for this language. The first
two are examples. In particular, replacing the scan with the tournament
preserves independence but changes which animal goes through the gate.

## Four contracts

Let `M(x)` be the set of tags attaining the minimum weight in batch `x`.
All selectors move whole records, so a result always comes from the input.
The [checker](src/tags.rs) establishes that its weight is minimal before
applying any additional rule.

| Client asks for | Rust result | Additional promise |
| --- | --- | --- |
| `MinWeight` | `u16` | Only the minimum weight is returned. |
| `MinSheepAny` | `Tag` | Any member of `M(x)` may win. |
| `MinSheepIndependent` | `Tag` | For fixed tags, equal minimum sets give equal winners across runs. |
| `MinSheepCanonical` | `Tag` | The lowest tag in `M(x)` wins. |

For a fixed selector `p`, the relational law is

```text
M(x) = M(y)  ⇒  winner(p, x) = winner(p, y)
```

This deliberately permits the winner to depend on *which sheep are tied*.
It forbids any additional dependence on the weight values, even a change to
the minimum weight itself while the same identities remain tied. The checker
uses the set internally. The caller receives one tag. A caller authorised to
learn only a weight must use the weight projection.

This is a small instance of the [refinement paradox](https://cgi.cse.unsw.edu.au/~carrollm/probs/Papers/Morgan-06.pdf).
Choosing among permitted answers can reveal information. Rejecting the
choice may require comparing two runs, an example of a
[hyperproperty](https://www.cs.cornell.edu/info/people/fbs/publications/HyperpropertiesCSFW.pdf).

## Why add one choice?

The original `Plan` can only compare two weights and swap whole records
when the left is strictly heavier. Imagine replacing every nonminimum record
with the same marker. A minimum always beats a marker, tied minima stay put,
and a comparison between two markers leaves two markers. By induction, a
fixed network's winning minimum depends only on the initial positions of
the minima. Two networks can still favour different tied sheep.

The new `Selector` accepts a single network or a bounded choice such as

```text
03 ? 01 02 03 : 02 13 01
```

The host rejects duplicate tags and orders the four records by increasing
tag. Both networks run on the same original batch and propose the record on
wire zero. The selector takes the first result if original wire 0 weighs less
than wire 3, and the second otherwise. No parity test, arithmetic, nested
choices or arbitrary Rust callbacks are available to the guest.

## Why the verifier changes

**Sixteen binary cases are insufficient.** On binary inputs to
`03 ? 01 : 01 02 03`, the first network is selected only when wire 0 is
already minimal. On `[1, 1, 0, 2]` it misses wire 2. Also, binary inputs
cannot vary the ordering of two heavier sheep while keeping the same set of
minima.

**Seventy-five orderings suffice.** Replace the smallest distinct weight
with 0, the next with 1, and so on. This preserves every strict comparison
and tie, including the choice between networks. Since records only move,
the selected input position and minimum set are preserved too. Public tag
order is fixed by the host, and the guest cannot inspect numeric tags.
The checker enumerates all length-four rank vectors without gaps, starting
at rank zero. There are 75, including all ties. Weight arithmetic or a new
way to inspect tags would require revisiting this proof.

The checker groups these runs by the 15 possible nonempty minimum sets.
Comparing each winner to one representative of its group suffices by
transitivity. A failure returns two synthetic rank witnesses, independent
of any real farm records.

## What can change across deployments?

A **theory** describes one implementation. An **evolution rule** compares two
checked implementations. Even the original strict reduction in work is an
evolution rule. The [service](src/evolution.rs) evaluates those rules after
verifying the proposed selector and checking its work ceiling.

The cost of checking exact agreement depends on the evidence already held.
The numbers below count additional pairs of runs after initial verification.

| Contract | Up to | Why |
| --- | ---: | --- |
| `MinWeight`, `MinSheepCanonical` | 0 | The contract fixes one observable answer for each input. |
| `MinSheepIndependent` | 15 | One representative per nonempty set of minima suffices. |
| `MinSheepAny` | 75 | Even the order of the heavier records can affect the winner. |

Consuming `From` conversions reuse the checked selector along the chain
`Canonical → Independent → Any → Weight`. The last step changes which field
the caller observes. It does not grant permission to publish that field.

### The cost of keeping the first winner

Run `cargo run --example census`. Of the 216 three-comparison networks, 18
always select a minimum. They implement six distinct tie policies. Only
three policies admit a two-layer implementation with that work budget.
Deploying `01 03 02` under exact continuity would lock the farm into one
of the other three. Its original contract alone allows a shallower plan.

Each comparator finishes one layer after the later of its two inputs.
The two branches of a selector and its guard may run in parallel, followed
by a selection layer. Depth models a circuit with free input fanout. Work
counts comparisons and pays for execution. The original enumerator still
claims optimality only for work, which it visits in increasing order.

### Owner policy and epochs

Run `cargo run --example evolution`. An owner picks the contract, hard work
ceiling, step rule and optional anchor rule. `AnyVerified` allows ties to
change. `And(ExactObservational, CostImprovement::Depth)` preserves the
winner and requires strictly less depth. Depth alone can increase work
within the ceiling. `Pareto` requires a strict gain and no regression.

Every automatic change compares the proposed program to the live program
under the step rule, and to the epoch's initial program under the anchor
rule. A step rule need only be transitive if we want to infer an end-to-end
guarantee from consecutive checks. For instance, `MaxWorkGrowth(1)` permits
3 → 4 → 5 stepwise. The same rule on the epoch anchor stops at 4.

The optimizer can borrow an `AutoUpgrade` handle. The owner retains the
service itself. Only the owner can authorize a `MigrationPermit` bound to a
single verified candidate and service. Committing consumes that permit and
starts a new epoch with the candidate as its anchor. Dropping it does
nothing. Migration skips transition rules but retains the contract, work
ceiling and policies for future upgrades. All checks precede mutation.
The service is in-process and uses exclusive Rust borrows for updates.

## When is an early exit allowed?

Run `cargo run --example fuel`. The [spread language](src/spread.rs) has
one fixed purpose, deciding whether the maximum and minimum differ by at
least 10 kg. A program contains up to eight instructions. Each costs one
unit. `ij` orders two current wires, and `?ij` returns true immediately if
their absolute gap reaches 10. Otherwise execution continues. At the end
the host checks the gap between wires 0 and 3, just as it would for an
extrema result. This final check is outside guest fuel accounting.

The optimizer accepts a `PublicWorkload`. Its creator declares both readings
and frequencies public. Sealed batches have no conversion to this type.
The example workload has seven batches of type A and one of type B. The
search ranks seven verified programs by total work on this workload.
The winner is `?01 01 23 02 13`.

| Input | Flag | Steps | Fuel left from 5 | With a budget of 1 |
| --- | --- | ---: | ---: | --- |
| A · `[50, 60, 55, 55]` | true | 1 | 4 | Success |
| B · `[55, 55, 50, 60]` | true | 5 | 0 | Refused after the first step |

The value contract holds in both cases. The remaining balance and even the
fact of success distinguish the two batches. The 1.5-step mean is specific
to this workload. Reverse the frequencies and the best probe changes to
`?23`. If all four readings are equal the fixed four-step baseline wins.

### Why 27,741 inputs suffice

A rank vector alone discards the difference between gaps of 9 and 10.
Sort the distinct weight values, shift the minimum to zero, and shorten
each gap between consecutive distinct values to at most 10. Reconstruct
the four readings in their original positions.

Every positive gap remains positive, so all comparisons and ties survive.
Any pairwise distance is a sum of consecutive gaps. If a gap was shortened
in that sum, the sum still reaches 10. Otherwise the sum is unchanged.
Every threshold test therefore gives the same answer. Since instructions
only permute readings or stop, the entire path, result and work survive.

There are 1, 14, 36 and 24 weak orders with one, two, three and four
distinct levels respectively. A vector with k levels needs k−1 gaps in
the range 1 through 10. This yields 1 + 14×10 + 36×100 + 24×1,000 = 27,741
representatives. The proof must be revisited if the guest can compute
with raw weights, use other thresholds, or inspect more than these tests.

### Two cost policies

The verifier checks every representative against the true minimum and
maximum and records the cheapest and most expensive complete runs.

- `Checked<Adaptive>` permits variable cost for public inputs. Each step
  pays as it runs. An interrupted run spends its executed prefix.
- `Checked<Oblivious>` requires equal minimum and maximum work. This checks
  the two-run law `work(p, x) = work(p, y)` for all inputs. The caller's
  fuel is reserved once before execution, with no refunds. A refusal spends
  nothing. A final probe can be admissible because it changes no path length.

For sealed batches, [WeighIn::review](src/farm.rs) requires
`Checked<Oblivious>`, even for `ReviewFlag`. The public execution API takes raw
values. Native callers supplying those values remain responsible for their
classification. Neither mode promises constant CPU time.

### Who may read or publish?

`WeighIn::owned` issues an opaque `OwnerKey` tied to one batch allocation.
The key reads that batch's endpoints from a `Finding` or Boolean from a
`Review`. Another batch with identical readings has a different key.
`WeighIn::new` issues no read key. The host can still attempt to post an
approved flag using a board permit. The batch owner names one destination
with `board.disclosure()`. The board and policy retain the same identity.
Findings and reviews from every evaluation share one release allowance.
A wrong board or occupied slot consumes no allowance. A successful
compare-and-exchange consumes the batch allowance before the permit
fills the exclusively borrowed board's only slot. A new permit grants neither another release nor read access.

`PrivateFlock::owned` moves a normalized flock behind an opaque handle.
Selection returns a sealed result readable only with the matching batch
key. A board accepts no tagged selection. Host code that owns raw input
can still make copies before sealing it and is responsible for classifying
any public telemetry.

## Proof-carrying upgrades

Run `cargo run --example proofs`. The host chooses the observation, width,
threshold and budgets. The proposer supplies a program and evidence the
host can check without enumerating inputs. Both new languages are closed
sets of instructions. Neither accepts native code as evidence.

To see why this matters, let `R(n,j)` count assignments of n readings to
exactly j ordered levels, using each level at least once. The last reading
either joins an existing level or creates one in any of j positions. Thus
`R(n,j) = j × (R(n−1,j) + R(n−1,j−1))`, starting at `R(0,0) = 1` with
impossible cases zero. Sum over j for weak orders. Multiply each term by
`K^(j−1)` before summing for the clipped-gap construction above. All those
gaps fit in `u16` for the examples here.

| Sheep | Threshold | Weak orders | Clipped-gap representatives |
| ---: | ---: | ---: | ---: |
| 4 | 10 | 75 | 27,741 |
| 4 | 100 | 75 | 24,361,401 |
| 8 | 10 | 545,835 | 564,773,406,141 |
| 16 | 100 | 5,315,654,681,981,355 | ≈ 2.25 × 10⁴³ |

### One operation, two observations

The [reduction language](src/proof.rs) has one instruction. `Merge(a,b)`
takes the lighter record, preferring the **left operand** on ties. It
writes the winner on the lower numbered wire and retires the other wire.
A self-merge leaves the wire live. This distinction between operand order
and storage lets the checker reason about tie priorities explicitly.

For first deployment and migration, start each live wire with one leaf
from the flock in tag order. A merge of distinct live wires concatenates
two disjoint lists of leaves. Its winner is the first minimum in that
concatenation. Induction gives a fixed priority order, independent of the
weights of heavier sheep. One surviving wire proves full coverage. For
`MinSheepCanonical`, the host additionally requires every rank on the
left to precede every rank on the right. The smallest rank is already
the live wire index, so storing the greatest rank suffices. The host
caps all variable-width proofs at 4,096 sheep with distinct `u16` tags.

For an upgrade the proposer specifies local edits to the live schedule.
Write `a ⊓ b` for the left-biased minimum.

| Rewrite | Check and justification |
| --- | --- |
| `AssocRight`, `AssocLeft` | Rotate `(a ⊓ b) ⊓ c` and `a ⊓ (b ⊓ c)` in either direction. Two adjacent instructions must compose on the correct wire with three distinct inputs. Both sides select the first minimum in the same list and leave the same wire live. |
| `Idempotent` | Delete `a ⊓ a`. The live record and wire are unchanged. |
| `CommuteDisjoint` | Exchange adjacent instructions whose wire sets do not intersect. Neither can read or overwrite the other's result. |
| `Commute` | Reverse the operands of one merge, retaining the same destination. Only `MinWeight` permits this. When the weights tie the tags can differ, even under `MinSheepAny`. |

For example, the scan `01 02 03` becomes `01 23 02` by rotating at slot
1. To get `02 13 01`, first rotate at slot 0, commute the exposed pair
`12` to `21`, and rotate back. That exchanges the priorities of sheep 1
and 2. The [16-sheep example](examples/proofs.rs) makes exactly this change
before balancing and submits the resulting proof under both observations.

The checker replays edits against a copy of the current schedule. Every
slot keeps its original number. Links to the previous and next live slots
let an edit skip deleted instructions in constant time. For example,
deleting `00` from `01 02 00 03` makes slots 1 and 3 adjacent. Rotating
at slot 1 now yields `01 23 02`. Naming the deleted slot is invalid.
The resulting sequence must match the proposed program instruction
for instruction. The checker validates its structure again, computes
depth and stores an owned copy. Equivalence applies to the returned value
with sufficient execution fuel. Work and depth may change.

[ProofService](src/evolution/certified.rs) always requires this equivalence
and a strict gain under the owner's cost objective. Exact equality carries
through all accepted changes to the epoch anchor by transitivity. The
delegated handle borrows the host's verification budget across attempts.
The owner alone can commit a freshly checked migration, which keeps the
contract and work ceiling. A correct proof by itself installs nothing.

### Reusable rewrite proofs

A [lemma declaration](src/proof/replay.rs) contains a source reduction,
a target reduction and a primitive proof over W wires. The host checks
the source from first principles, replays the derivation with an empty
library and validates the target. Nested calls are rejected during
decoding. Only this path constructs a `CertifiedLemma<C>`. Both the
encoded observation and the Rust type must agree. In particular,
`CertifiedLemma<MinWeight>` cannot be registered on a tagged service.

The owner registers up to 32 distinct declarations per service.
Canonical declaration bytes are the identity. An identical registration
returns the existing ID. A new registration appends a ledger revision and
assigns the next local ID. Bindings never change, including on rollback or
migration, because the observation and primitive rules stay fixed.

`ApplyLemma { id, slot, offset }` compares the entire source pattern
with consecutive live instructions starting at the specified slot. It
adds the same offset to every wire on both sides, after checking that
the whole interval fits. Uniform translation preserves wire equality,
ordering and the lower-index destination. Both reductions use all W
inputs and leave the same sole survivor. Their result agrees under C
for arbitrary incoming records, including the winners of earlier
subtrees. Replacing the matching segment therefore preserves the
surrounding computation. A shorter target removes the unused slots.
As usual the final candidate must match exactly and satisfy the cost rule.

The [example](examples/lemmas.rs) uses four groups of eight sheep.

| Step | Ingress | Proof work | Total |
| --- | ---: | ---: | ---: |
| Replay 64 primitive edits on 32 sheep | 338 | 32 + 31 + 31 + 64 | 496 |
| Certify the local rule once | 128 | (8 + 7) + (8 + 7 + 7 + 16) | 181 |
| Replay four calls on 32 sheep | 174 | 32 + 31 + 31 + 4 + 4×7 | 300 |

Each use pays one edit plus the number of matched merges before any
pattern traversal. The replacement cannot grow. Owner registration,
including the bounded byte comparison for duplicates, is host work.
The example measures these particular proofs and makes no optimality
claim. A short primitive derivation can cost less than a call.

This extension adds trusted pattern matching and substitution once.
Further derived rules need only data. New primitive operations, new
observations and the spread rule below still require trusted reasoning.

### A symbolic proof of spread

The [spread checker](src/proof/spread.rs) supports positive width and any
`u16` threshold. A comparison sends the lower value to wire i and the
higher value to j, with i < j. Every instruction preserves the multiset
until return. Thus a successful probe on any pair proves that the whole
spread reaches K.

Imagine each initial wire has a token for the possible global minimum
and one for the possible global maximum. On a comparison move **all**
minimum tokens from both inputs to i and **all** maximum tokens to j.
If a source was a global minimum, the wire carrying its minimum token
still holds a global minimum, including on ties. The dual holds for maxima.
No tokens are copied. Counts suffice because each family always totals N.

The proposer supplies one pair of counts per comparison and two zeros
per probe. The checker recomputes each transition. If all N minimum
tokens finish on wire 0 and all N maximum tokens on the last wire,
their gap decides the flag at fallthrough. Producing this trace and
checking it take comparable work. K = 0 is always true, even without
endpoint coverage. Syntax and claims are still checked.

### Covering extreme pairs

If endpoint coverage is incomplete and K is positive, consider each
possible source of the minimum in turn. For that source, keep one
current minimum position and a Boolean per wire for the **still
untested** possible maximum positions. Initially any different source
can be the maximum.

- Comparing i and j routes a minimum on either wire to i. A possible
  maximum on either moves to j. Merge the two maximum bits with OR and
  clear the bit at i.
- Probing a pair containing the tracked minimum clears the maximum bit
  at its partner. If that partner held the maximum and the input gap
  reached K, execution would have returned true.
- Treat the final endpoint test as another probe. Every row must finish
  empty. Reusing a row keeps scratch space linear in N.

For example, after `01 23` there are four possible extreme pairs. The
probes `?01 ?23 ?12` cover three and the implicit final test covers 03.
The program takes 3 to 5 steps. Its proof costs 9 units for the original
check plus 56 for pair coverage. The row method also follows values
through comparisons *after* probes. With ties it suffices to follow
any one extremal value through each comparison.

For K ≥ 2, a surviving pair yields a counterexample. Put 0 and K at
the two corresponding source positions and 1 everywhere else. The
two extremes are unique and no other pair can meet the threshold.
At K = 1 the rule is sufficient but incomplete. On three wires a probe
of 01 followed by the final test of 02 suffices because missing both
implies all three inputs are equal. The pair rule still reports the
untested pair 12.

### Exact path bounds

The shortest path ends at the first probe, or at program end without a
probe. For a first probe of i and j, sorted input with zeros before j and
K from j onward reaches that bound since all comparisons leave it alone.
For positive K an all-equal input executes every instruction. For K = 0
the first probe always succeeds. These witnesses make both bounds exact.
Only equal bounds qualify for `Oblivious`. The farm's
`WeighIn<N>::review_certified` also fixes K at 10 in its type. A proof at
K = 100 conveys no right to ask that question of a private batch.

### What verification costs

`VerifyFuel` is separate from execution `Fuel`. The checker adds lengths
with checked arithmetic and reserves each stage before its allocation
or traversal. A failed reservation leaves earlier charges in place.
An invalid proof after reservation spends the charge. Service work
ceilings can reject a decoded proposal by length alone.

| Request | Verification units | 16-sheep example |
| --- | --- | ---: |
| Receive one bounded frame | 1 + byte length | 1 + 132 = 133 for the balanced tree |
| Deploy or migrate a reduction | N + merges | 31 |
| Replay an upgrade | N + incumbent merges + candidate merges + edits | 16 + 15 + 15 + 17 = 63 |
| Check spread | N + instructions, one claim per instruction | 38 fixed, 39 adaptive |
| Additional pair coverage if needed | N × (2N + instructions + 1) | 0 for both endpoint networks |

The 17 rotations shorten the longest dependency chain from 15 to 4.
The interpreter executes all 15 merges sequentially. Depth models
available parallelism. These units bound checker work up to constant
factors. Proposal generation, transport and tag normalization are
separate host costs.

### Host boundary and revision history

Only [framed bytes](src/proof/wire.rs) enter a delegated proof upgrade.
The slice-based APIs remain available to trusted Rust for local checking.
Each funded submission spends one unit before any size check. The decoder
caps frame length and reserves one unit per available header byte up to
21. The service checks kind, width, observation, parent revision, work
limit and encoded proof size before charging for or decoding the body.
A stale proposal therefore costs 22 units regardless of its body size.
Only after admission does the decoder reserve one unit per remaining
byte and validate the complete layout before allocating vectors. It
rejects unknown opcodes, versions and trailing data. The owner fixes observation, width
and cost policy separately. Spread frames use the same decoder and the
host supplies both K and the required execution mode.

All integers are little endian. A 21-byte header holds `NLG1`, a one-byte
kind, 16-bit width and parameter, a 64-bit expected parent revision and
two 16-bit counts. For selection the parameter identifies the observation,
each merge uses two 16-bit indices and each rewrite uses an opcode byte
and a 16-bit slot. A lemma call adds a 16-bit ID and 16-bit wire offset.
A declaration uses revision zero and prefixes the target and proof with
a 16-bit source count and source merges. For spread the parameter is K,
the revision is zero and each step carries an opcode, two indices and
two coverage counts. The limits are 4,096 wires, 16,384 instructions per
schedule, 65,535 rewrites and 524,302 bytes per frame.

A proposer receives only success or `Declined`. The owner retains the
latest 32 structured refusals. This bounds diagnostic storage. The
decision itself is observable, and an empty balance cannot pay for calls.
Transport size, rate limiting and scheduling remain host responsibilities.

The [proof service](src/evolution/certified.rs) records each deployment,
new lemma, automatic upgrade, committed migration and rollback. Record identity is
the exact canonical byte sequence. `NLR3`, action and cost objective
precede eight 64-bit fields (parent revision, epoch, anchor revision,
work limit, proof byte cap, ledger byte cap, work, depth), two 32-byte
SHA-256 digests (`prev_digest`, `frame_digest`) and, in full-frame mode,
the canonical frame. Indexes refer to previous
records in the same immutable prefix. The initial revision is 1. A
migration starts a new epoch. Owner rollback restores only the current
epoch's verified anchor and appends a fresh revision, so an earlier
frame stays stale even if the same program returns. All fallible work
finishes before installation. An owner may lend a single-use
`RollbackHandle` that can only restore the current epoch anchor.
The default ceilings are 8 KiB of encoded rewrites per upgrade or
registered lemma and 1 MiB of canonical record bytes per service.
`deploy_with_limits` can tighten both. The service reserves both a
record slot and the exact byte length of a rollback after an upgrade,
including across subsequent lemma registrations. The 128-entry cap
also remains in force. The ledger byte cap measures serialized records.
Decoded schedules, lemma tables and scratch have separate count bounds.

These bytes support exact comparison within the in-memory service.
For recovery across processes, the CLI stores accepted proofs in a
[Logbook](docs/logbook.md) and reconstructs the service. It supplies
no authentication or trusted freshness counter.

### Bounded execution

Proof interpreters borrow inputs. The execution price for variable-width
programs is N plus the number of guest instructions. The N-unit charge
covers input handling, including a bounded copy and cleanup when the
interpreter needs mutable wires. Read-only reductions pay the same input
charge. Fixed schedules reserve the whole amount before reading inputs. Adaptive
schedules reserve N first and pay for each executed step. Use
`execution_fuel()` on a selection or service and `min_fuel()` and
`max_fuel()` on certified spread. The work and depth objectives still
count guest operations. Earlier four-wire languages use inline arrays
and keep their original step budgets.

The production library and CLI deny Clippy diagnostics for potentially
panicking indexing, unwrap, expect and explicit panic. The four-wire
parser and interpreter share a six-variant gate type. These checks
alone cannot prove absence of every runtime failure. The general fixed-work
spread interpreters write both comparison outputs and accumulate probe
results with bitwise OR.
The certified interpreter visits a public prefix fixed at verification
time, including for K = 0. Only adaptive execution can stop based on
the readings, which the host must first classify as public.
[Scratch buffers](src/memory.rs), owned weigh-ins and normalized flocks
overwrite their wire storage on drop. Compiler barriers are best effort.
[Rust's black_box documentation](https://doc.rust-lang.org/std/hint/fn.black_box.html)
expressly disclaims security guarantees. Caller copies, registers, crash
recovery, physical erasure and constant hardware timing remain outside
this model.

### Checking the checker

The original four-wire oracles remain independent of the new checkers.
[Selection tests](src/proof/differential.rs) exercise every rewrite on
all 24 priority permutations and all 75 weak orders.
[Spread tests](src/proof/spread_tests.rs) compare flags, fuel use and
mode admission for 22 programs over all 27,741 representatives each.
[Three-wire tests](tests/proof_spread.rs) compare all 1,555 programs of
length zero through four against a direct interpreter at K = 2.
These tests can falsify a rule or catch an interpreter mismatch. The
inductive arguments above justify using the rules at other widths.

## Deriving a client contract

Run `cargo run --example contracts`. An owner authorizes an endpoint
contract for one private batch of 16 sheep. Its two outputs are the
minimum and maximum. A separate grant allows a single 10 kg review flag
to reach the yard. These permissions have different audiences.

The [contract module](src/contract.rs) holds four pieces of policy in
`ContractSpec`. Width is a const generic. In this closed language the
observation also names the functional specification, including its units
and parameters. For example, `SpreadFlag(10)` means exactly that the
maximum minus the minimum is at least 10. Two results having the Rust
type `bool` says nothing about which question each one answers.

| Field | Check at derivation |
| --- | --- |
| `obs` | The projection must compute exactly the requested observation from the parent. |
| `cost_mode` | An oblivious parent requires an oblivious child. An adaptive parent may admit either mode if the inherited program qualifies. |
| `work_limit` | The ceiling can only decrease or stay fixed. It must still cover the actual worst-case fuel of the inherited program. |
| `effects` | A child may discard posting rights. Keeping them requires the same board and one shared release, with identical posting behavior for true and false. |

A spec alone is an inert description. The free `derive` function checks
that two descriptions are compatible. `Contract::derive` additionally
checks the current executable and builds a child. The private constructor
`WeighIn::extrema_contract` verifies the owner key and binds the root
to the original batch. A public root accepts raw values and starts with
no posting authority.

### Factorization by construction

For any input x, a child must return `f(parent(x))`. The only permitted
functions are [closed projections](src/contract/projection.rs) with
fixed input and output meanings. Each step receives the previous value.
There is no way for a projection to inspect the original readings.

| Parent | Projection | Result |
| --- | --- | --- |
| Extrema | Min, Max or Diff | Minimum weight, maximum weight or difference |
| Extrema or difference | Threshold(K) | Gap ≥ K |
| Extrema or difference | Bucket(w) | Integer quotient of gap by positive w |
| Extrema or difference | And with bounds a and b | a ≤ gap < b, with a < b |
| SpreadFlag(K) or WithinRange(K) | Not | The complementary predicate at the same K |
| Extrema | Pair of two scalar projections | A joint value from the same authorized endpoints |
| Pair | First or Second | The named component, preserving its meaning |

Two gaps of 10 and 100 both produce true at threshold 10. Only one
produces true at threshold 100. A function receiving the first bit
cannot recover the second. The owner may derive both flags separately
from the endpoints. Only the original 10 kg predicate can retain a
board grant. Removing the effect is irreversible along a derivation.

Combining two independent permissions could reveal more than either
authorized view. This version accepts a pair only within a single
endpoint grant. It provides no operation to join separate parent
handles, infer joint consent or add their quotas. Likewise the
tag-only result of the earlier selection language contains no weight.

### Enforcement and replacement

A derived contract shares its parent's immutable executor and appends
a projection to a fixed array. At most eight nonidentity steps are
permitted. These bounded observations are host work like the final
endpoint test in a spread program. They cannot change the guest fuel
trace. A narrower budget or stricter cost mode is accepted only when
the inherited program already meets it.

The owner-authorized scan charges N input visits and two comparisons
per additional reading. A direct certified spread network may replace
the entire scan and projection chain on a flag child. Installation
checks width through the Rust type, K through the observation, and
mode and worst-case fuel through the verified implementation. The
replacement must strictly reduce worst-case fuel. Failed proposals
leave the child unchanged. Existing siblings keep their own executor.

| Implementation for 16 sheep | Input units | Comparisons | Total execution fuel |
| --- | ---: | ---: | ---: |
| Scan endpoints, then apply the threshold | 16 | 30 | 46 |
| Pair the inputs, reduce eight lows and eight highs, test the final gap | 16 | 22 | 38 |

A private result stays sealed to its owner. `PrivateContract::review`
checks the approved predicate, destination and quota before running,
then attaches the same batch state used by legacy findings and reviews.
The original board permit still controls the actual post. A child
cannot request a conditional post. An authorized host can still elect
to withhold a result, so host scheduling and delivery are trusted.

Tests compare direct and factored projections over every `u16` gap,
and the scan and fused four-wire network over all 27,741 gap classes.
The [private tests](tests/private_contract.rs) exercise both flag values
and share a single release across siblings, replacements and old APIs.
This module models local derivation and checked installation. Its
contract handles do not use the tagged selection service's revision
ledger or accept arbitrary user-defined theories.

## Zero-allocation execution and hash-chained compact ledgers

Two memory tradeoffs from the earlier hardening pass are revisited in
[memory.rs](src/memory.rs), [digest.rs](src/digest.rs) and
[certified.rs](src/evolution/certified.rs):

- **Stack fast-path and reusable `Arena`**: `Scratch` keeps widths up to
  `INLINE_WIRES` (64) inline on the stack with zero heap allocations,
  falling back to fallible heap storage above 64. For arbitrary widths up
  to `MAX_WIDTH` (4,096), `Arena::try_new(capacity)` pre-allocates reusable
  scratch once and lends RAII guards (`run_in` / `select_in` /
  `review_certified_in` / `execute_in`) that clear active wire slices on
  drop without touching the global allocator. An undersized arena fails
  before spending execution fuel. Read-only reductions keep this check and
  the same `N` input charge.
- **SHA-256 revision chains and compact hot ledgers**: A dependency-free,
  `#![forbid(unsafe_code)]` FIPS 180-4 SHA-256 implementation commits every
  revision (`NLR3`) to `prev_digest` and `frame_digest = sha256(frame)`,
  and every `CertifiedLemma<C>` carries its 32-byte `digest()`.
  `ProofService::deploy_compact` retains only the fixed 134-byte
  hash-chained header per revision in hot RAM, decoupling proof sizes
  (up to `MAX_FRAME`) from hot ledger memory while producing the exact
  same `head_digest()` as a full-frame ledger under identical policies.
  `ProofService::verify_chain()` independently re-hashes the chain from
  genesis.

## Compositional contract graphs

Run `cargo run --example graph`. When ten individually admissible child
contracts derive from one parent grant, checking each child in isolation
is insufficient: ten independent copies can multiply execution fuel by ten,
exhaust a shared external quota, or collude across outputs to reconstruct
forbidden information (for example, `SpreadFlag(10)` and `SpreadFlag(20)`
sent to the same yard, or `MinWeight` and `Difference` sent to two boards
in the same trust domain).

[ContractGraph](src/graph.rs) and `PrivateGraph` enforce three distinct
compositional algebras across an entire DAG of derived nodes under one
root `GraphGrant`:

| Limit | Algebra | Enforcement rule |
| --- | --- | --- |
| Compute fuel & external quotas | **Linear conservation** (`+`) | $\sum \text{max\_fuel}(\text{compute nodes}) \le \text{grant.max\_fuel}$ and $\sum_{e \to d} \text{quota}(e) \le \text{grant.max\_quota}(d)$. Shared ancestor nodes (`Project`) reuse their parent's value at zero extra scan fuel. |
| Information disclosure | **Bounded join-semilattice** (`⊔`) | For each trust domain (collusion group) `d`, $\bigsqcup_{e \to d} \text{InfoClass}(e) \sqsubseteq \text{grant.max\_disclosure}(d)$. |
| Execution cost channel | **Mode join** (`⊔`) | `Oblivious ⊑ Adaptive`. An oblivious grant rejects any adaptive node anywhere in the DAG and reserves total graph fuel up front. |

The [Signalbook extensions](docs/signalbook.md#more-observations) add
`Sorted` above the extrema subtree and separate atoms for bounded aggregates
and order statistics. Within the extrema subtree, `InfoClass` orders `Nothing < DiffAtom(a) < Difference < Extrema`,
with `MinWeight` and `MaxWeight` incomparable to `Difference` and joining
with each other (or with any difference observation) to `Extrema`.
Complementary flags (`SpreadFlag(k)` and `WithinRange(k)`) share the same
`DiffAtom(Threshold(k))` (idempotent join), while distinct atoms such as
`Threshold(10)` and `Threshold(20)` join to `Difference`. An exhaustive
unit test checks idempotence, commutativity, associativity and the exact
least-upper-bound law across the lattice.

This makes the tradeoff between **fusion** and **sharing** mechanical:
for 16 sheep under a 46-fuel oblivious grant, ten derived children sharing
one `Extrema(16)` root execute in **46 fuel** (vs. 460 unshared) with zero
heap allocations; a single fused `SpreadFlag(10)` graph drops to **38 fuel**;
and two separately fused spread roots (`38 + 38 = 76`) are rejected by the
46-fuel grant, showing when sharing beats fusion.

## Proof-carrying graph upgrades

[Milestone 7](docs/milestone-7.md) explains how the [graph service](src/evolution/graph.rs)
checks every slot of a proposed replacement. The [public tests](tests/graph_service.rs)
exercise the graph behind [farm.pasco](examples/farm.pasco). The
[private tests](tests/private_graph_service.rs) follow a spent release
through an upgrade, rollback and owner migration.

Run `cargo run --example live_graph` to see the [proposer](src/graph/proposer.rs)
and [endpoint verifier](src/proof/spread.rs) working together. All five
answers share the same four-layer network. The [rewrite tests](tests/graph_rewrites.rs)
also show why a work-only policy can accept sharing when a Pareto policy
declines it.

## From a service declaration to a running graph

The [frontend](src/frontend.rs) resolves [Signalbook](docs/signalbook.md)
observations and checks every domain’s combined disclosure, quota, cost
mode and fuel before reading a batch. Deployment binds the checked graph
to the host’s approved budgets, batch owner and board. A source file alone
cannot supply those capabilities.

During [external optimization](docs/proposer.md) the host sends the public
graph, head, cost objective and verification limits over dedicated pipes.
The host bounds exchanges and charges verification even for declined
candidates. It verifies each replacement against the original output slots
and compares its cost with the current implementation. The proposer
receives the decision and a fresh snapshot while the session has budget.
Only the host can execute the result or spend the yard release.

The SHA-256 head commits to public policy and revision history. Two batches
with the same public history can have identical heads. The host checks
authority locally and scopes output handles to a service and epoch. The
CLI can export the compact chain for audit. The [Logbook](docs/logbook.md) keeps the accepted proofs for replay
under fresh host bindings.

## Optimizing the execution of checked plans

The Logbook records the admitted plan, its logical cost and the evidence
for each change. The backends may specialize that plan using public
structure. No execution path chooses a specialization from a private
reading. The [timings](docs/kernels.md#release-comparison) measure the
backends separately from graph admission.

- A graph with exactly one extrema producer derives every output from the
  same pair. In Rust, each checked observation determines its value directly,
  including the polarity of flags and the components of pairs. Any second
  compute node disables this path, even if no output reads it.
- The [tournament](src/proof/spread/tournament.rs) recognizer compares
  the full checked schedule with the public generator. Each complete block
  hands only its minimum and maximum to the next level. In a singleton
  tail the high comparison consumes the preceding low comparison’s other
  result. Adaptive and probe schedules retain the step interpreter.
- The [tagged selector](src/proof.rs) recognizes a left fold and a balanced
  tree of adjacent, ascending tag intervals. For each such merge the left
  tag is always smaller, so minimizing the unsigned pair (weight, tag)
  preserves left bias on ties. Other trees use explicit wire priorities.
- [Rank kernels](src/graph/rank.rs) can share one odd-even sorting network.
  Every comparator puts the smaller weight on the lower wire, so padding
  the high end with maximum weights leaves every requested rank unchanged.
  Adaptive graphs still charge and execute one node at a time.

## Trust boundary and open decisions

- The parser, interpreters, tag normalization, rank reduction, rewrite
  rules, symbolic transitions, contract definitions, fuel accounting
  and Rust host are trusted. Programs are bounded data.
  The original `Plan` grammar and 16-case verifier stay
  separate from `Selector` and its 75-case verifier.
- A choice pays one comparison plus the costs of both arms, up front.
  Refusal leaves the balance unchanged. Tag normalization is host work.
  Fixed comparison counts do not promise constant wall-clock time.
- Agreement concerns returned tags when both runs succeed. It does not
  guarantee equal resource cost, admission under a particular budget or
  permission to publish. The tagged service has no noticeboard access.
- Guest programs have no publication instructions. Owner keys and migration
  permits are local Rust capabilities. Native proposers run with the local
  account’s privileges. The protocol limits messages and waiting time.
  The optional [Wasmtime runner](docs/sandbox.md) gives an import-free
  guest a bounded public buffer, execution fuel and memory. The runner
  and engine are trusted. Remote authentication, process-wide resource
  limits and distributed updates remain outside the model.
