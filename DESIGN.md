# Contracts, upgrades and the cost of a private decision

The first experiment asks whether a farm can replace the code that selects
a sheep while preserving what the caller can learn and which animal it will
act on. The second asks what else the caller can learn from execution cost.
The third asks how an agent can justify a change when exhaustive checking
becomes impractical.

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
A wrong board or occupied slot consumes no allowance. The successful post
takes the batch's allowance and the board's only slot under an exclusive
board borrow. A new permit grants neither another release nor read access.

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

The checker replays edits against a copy of the current schedule. Deleted
slots stay empty until a single final pass, keeping every edit constant
cost. The resulting sequence must match the proposed program instruction
for instruction. The checker validates its structure again, computes
depth and stores an owned copy. Equivalence applies to the returned value
with sufficient execution fuel. Work and depth may change.

[ProofService](src/evolution/certified.rs) always requires this equivalence
and a strict gain under the owner's cost objective. Exact equality carries
through all accepted changes to the epoch anchor by transitivity. The
delegated handle borrows the host's verification budget across attempts.
The owner alone can commit a freshly checked migration, which keeps the
contract and work ceiling. A correct proof by itself installs nothing.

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
per probe. The checker recomputes each transition. At fallthrough it
requires all N minimum tokens on wire 0 and all N maximum tokens on the
last wire. Their gap decides the flag. The gain comes from the invariant.
Producing the trace and checking it take comparable work.

This rule is sufficient and deliberately incomplete. On four wires
`01 23 ?01 ?23 ?12` checks every possible low/high pair when combined
with the final test of 03. The exhaustive checker accepts it. The
symbolic rule returns `MissingExtrema` because the endpoints alone
lack full coverage.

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
with checked arithmetic and reserves the full charge before allocation
or traversal. A failed reservation leaves earlier charges in place.
An invalid proof after reservation spends the charge. Service work
ceilings can reject a decoded proposal by length alone.

| Request | Verification units | 16-sheep example |
| --- | --- | ---: |
| Receive one bounded frame | 1 + byte length | 1 + 132 = 133 for the balanced tree |
| Deploy or migrate a reduction | N + merges | 31 |
| Replay an upgrade | N + incumbent merges + candidate merges + edits | 16 + 15 + 15 + 17 = 63 |
| Check spread | N + instructions, one claim per instruction | 38 fixed, 39 adaptive |

The 17 rotations shorten the longest dependency chain from 15 to 4.
The interpreter executes all 15 merges sequentially. Depth models
available parallelism. These units bound checker work up to constant
factors. Proposal generation, transport and tag normalization are
separate host costs.

### Host boundary and revision history

Only [framed bytes](src/proof/wire.rs) enter a delegated proof upgrade.
The slice-based APIs remain available to trusted Rust for local checking.
Each funded submission spends one unit before any size check. The decoder
caps frame length, reserves one unit per byte, checks header counts and
requires an exact payload length before allocating. It rejects unknown
opcodes, versions and trailing data. The owner fixes observation, width
and cost policy separately. Spread frames use the same decoder and the
host supplies both K and the required execution mode.

All integers are little endian. A 21-byte header holds `NLG1`, a one-byte
kind, 16-bit width and parameter, a 64-bit expected parent revision and
two 16-bit counts. For selection the parameter identifies the observation,
each merge uses two 16-bit indices and each rewrite uses an opcode byte
and a 16-bit slot. For spread the parameter is K, the revision is zero
and each step carries an opcode, two indices and two coverage counts.
The limits are 4,096 wires, 16,384 instructions and 65,535 rewrites.

A proposer receives only success or `Declined`. The owner retains the
latest 32 structured refusals. This bounds diagnostic storage. The
decision itself is observable, and an empty balance cannot pay for calls.
Transport size, rate limiting and scheduling remain host responsibilities.

The [proof service](src/evolution/certified.rs) records each deployment,
automatic upgrade, committed migration and rollback. Record identity is
the exact canonical byte sequence. `NLR1`, action and cost objective
precede six 64-bit fields (parent revision, epoch, anchor revision, work
limit, work, depth) and the canonical frame. Indexes refer to previous
records in the same immutable prefix. The initial revision is 1. A
migration starts a new epoch. Owner rollback restores only the current
epoch's verified anchor and appends a fresh revision, so an earlier
frame stays stale even if the same program returns. All fallible work
finishes before installation. The 128-entry ledger reserves room for
rollback after an automatic change and refuses changes at capacity.

These bytes support exact comparison within this in-memory experiment.
The design supplies no authentication, durable storage, cross-service
replay protection or recovery after process loss.

### Bounded execution

Proof interpreters borrow inputs and use fallible, width-bounded heap
scratch. Execution fuel measures guest instructions. Scratch is bounded
separately. The proof path uses checked wire access and rejects invalid
widths, and Clippy checks production proof modules for indexing, unwrap,
expect and explicit panic. The two fixed-work spread interpreters write
both comparison outputs and accumulate probe results with bitwise OR.
The certified interpreter visits a public prefix fixed at verification
time, including for K = 0. Only adaptive execution can stop based on
private-looking raw values, which the host must first classify as public.
These are source and guest-trace properties. Compiler output, CPU timing,
allocator behavior and other system activity remain outside this model.

### Checking the checker

The original four-wire oracles remain independent of the new checkers.
[Selection tests](src/proof/differential.rs) exercise every rewrite on
all 24 priority permutations and all 75 weak orders.
[Spread tests](src/proof/spread_tests.rs) compare flags, fuel use and
mode admission for 19 programs over all 27,741 representatives each.
These tests can falsify a rule or catch an interpreter mismatch. The
inductive arguments above justify using the rules at other widths.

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
  permits are local Rust capabilities. No persistence, authenticated remote
  principals, distributed updates or operating-system isolation are modeled.
