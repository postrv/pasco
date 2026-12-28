# Pasco roadmap

## Milestones 21–27 · review the rule that ships a release

**Start with a failing test in someone else's repository.** A team already
scores its agent and has a Python function that decides whether to ship.
Can a change let a build through that the owner meant to stop? Give the
reviewer a small, synthetic example they can run in their existing CI.
Let them adopt proof, replay and automation independently.

Version 0.2.0 implements the first two milestones. Try the
[Python regression](docs/evaluation.md), inspect the
[measurements](docs/cases.md#regression-measurements), then
[install the CLI](docs/install.md) and [review your own repository](docs/review.md).
The [adoption pilot](docs/adoption.md#the-first-90-days) is the next
step. Milestones 23–27 depend on what teams actually keep using.

| Milestone | What a team can do |
| --- | --- |
| [21 · Regression tests](docs/adoption.md#21-regression-tests) | Catch a boundary mistake in an existing gate and keep the failing input as a test. |
| [22 · Installation and CI](docs/adoption.md#22-installation-and-ci) | Install a pinned release and review a change in an unrelated repository. |
| [23 · Evaluation results](docs/adoption.md#23-evaluation-results) | Check one real suite export locally and explain missing evidence. |
| [24 · Release behaviour](docs/adoption.md#24-release-behaviour) | See the first sequence where two permitted controllers act differently. |
| [25 · Independent replay](docs/adoption.md#25-independent-replay) | Recheck an unfamiliar composition offline, with the owner's own approvals. |
| [26 · Language growth](docs/adoption.md#26-language-growth) | Express the most common rule pilots could not encode. |
| [27 · Shadow trial](docs/adoption.md#27-shadow-trial) | Evaluate an agent's proposed change against the team's actual release process. |

**First adoption target** · Three of five independent teams catch a
held-back regression their CI missed within 30 minutes of starting.
Two keep Pasco enabled through their next two relevant changes. These
are proposed tests of demand. The engineering results below do not
establish that demand.

## Completed milestones 14–20 · fixed intent across upgrades

A research proposal, with a checked model and a reproducible baseline. The [case generator](docs/cases.md) implements milestone 14. Milestone 15 adds [bounded compositional verification](docs/lean.md). Milestone 16 adds [physical plan admission](docs/plans.md). Milestone 17 adds [temporal monitors and recovery](docs/monitors.md) and an [offline Argo Rollouts pilot](docs/argo.md). Milestone 18 adds [bounded strategy search and measured adoption](docs/agency.md) with an [executable Lean pilot](proofs/AgencyPilot.lean). The measurements from 7002daf and the original proposed work order below are historical.

| Milestone | Outcome |
| --- | --- |
| 14 · Adoption | Generate bounded test cases from a law for Rust and Python. |
| 15 · Scale | Check larger decisions compositionally with versioned, bounded proofs. |
| 16 · Assurance | Independently check the physical plan and its resource charge. |
| 17 · Time | Carry obligations across upgrades and prove progress against deadlines. |
| 18 · Agency | Admit strategies under explicit owner constraints and measure improvements. |
| 19 · Consequences | [Bind actions to single-use authority and durable delivery](docs/delivery.md). |
| 20 · Signalbook | [Compose verified theories of decisions, time and effects](docs/composition.md). |

Milestone 19 connects the [temporal theory](docs/temporal.md) to a durable local rollout register. A [Lean pilot](proofs/DeliveryPilot.lean) and [working demo](docs/delivery.md#run-the-demo) cover a lost rollback receipt, a pause on missing data and a withheld advance. Live rollout control remains in shadow mode until the actual provider meets the delivery obligations.

Milestone 20 implements the [Signalbook composition rules](proofs/Signalbook.lean).
The [pilot](docs/composition.md#run-the-demo) uses the same host and
strategy language for a canary rollout and an agent evaluation gate.
Both enforce a shared work ceiling across upgrades and require a
separate approval for the destination.

## What someone would install it for

A release engineer wants a clear answer on an agent's pull request. Can the change promote a build the owner would have stopped, expose a private measurement, or forget a failure when the controller is upgraded? Give the reviewer the smallest sequence that explains the difference. Let them use the same sequence against their existing service before adopting a Pasco runtime.

Make this useful in three stages. A team can stop after any stage.

1. **Check my code.** Generate boundary examples from a law for ordinary Rust or Python tests. A failing test is useful today. Passing a sample establishes only agreement on those cases.
2. **Check my replacement.** Move the decision into Pasco. Prove every allowed input preserves the answer and the disclosure contract. Independently check the physical plan and its resource charge.
3. **Let my agent choose.** The owner explicitly permits a set of actions at each point in a process. Agents compete to pick a better allowed strategy. Hold measured outcomes to a separate adoption standard. Keep all effect credentials in the host.

## What we learned from the current release

From this checkout run `python3 -I tools/baseline/reproduce.py /path/to/checkout-at-7002daf` with Rust, Python 3 and Elan's Lean 4.10.0 installed. Baseline [7002daf](https://github.com/postrv/pasco/tree/7002daf) uses Cargo's default target directory. The script builds the release CLI, compares the latency plans, runs the project's proof suite on their certificates, checks [Canary.lean](proofs/Canary.lean), then repeats the 22 [scale experiments](tools/baseline/scale.py) in a temporary directory. [Observed results](tools/baseline/scale.json) are deterministic verifier units. They do not measure time.

### Where verification spends its budget

Each fixture uses 100 u32 millisecond values. The law conjoins rank thresholds. The implementation uses the corresponding counts. The grant authorizes exactly the flag. Test i has threshold 100 + 10i, with zero-based rank 80 + i for independent tests or rank 94 throughout for nested tests. These are intentionally easy equalities after normalization.

| Clauses | Independent | Nested |
| --- | --- | --- |
| 11 | admitted, 156,058 | admitted, 25,754 |
| 12 | unknown, 255,933 | admitted, 54,604 |
| 14 | unknown, 255,934 | admitted, 247,508 |
| 15 | unknown, 255,994 | unknown, 255,994 |

The [checker](https://github.com/postrv/pasco/blob/7002daf/src/decision/checker.rs#L127) charges for assignments before excluding impossible ones. With 15 nested tests only 16 of 32,768 rows can occur. Exhausting the 256,000 budget correctly leaves the answer open. That revision also capped all proofs at sixteen atoms.

### Recheck with milestone 15 and PDC3

Both 15-clause fixtures now use 780 verifier units. The 16-clause fixtures use 847. [PDC3](docs/lean.md#verification-schedules) admits both independent and nested 17-, 32- and 64-clause fixtures at 727, 1,357 and 2,701 units respectively. Above 16 atoms it checks equality and disclosure by projection alone. The 32- and 64-clause independent fixtures start at rank `100 − clauses` to keep every rank in range. Both families raise the execution fuel grant to fit the larger reference plan while keeping the verification ceiling unchanged. The scale check also forces the fallback by reducing the entire nested gate to its strongest clause, and checks that emitting a hidden constituent still fails.

```sh
cargo build --locked --offline --bin pasco
work=$(mktemp -d)
python3 -I tools/baseline/scale.py target/debug/pasco --check "$work/scale"
sh proofs/check.sh "$work"/scale/*.pdc
```

### Where the original normalized proof ends

Rank and count implementations use 3,232 and 100 logical work units. Both export the same 50 bytes and pass [Lean replay](https://github.com/postrv/pasco/blob/7002daf/proofs/PDC.lean#L145). This is desirable sharing of a mathematical result. It also means those bytes alone do not identify which computation will execute. The current Rust layer handles that distinction. See the [existing trust boundary](https://github.com/postrv/pasco/blob/7002daf/docs/lean.md#trust-boundary).

## Historical 90-day proposal for milestones 14–20

### Days 1–30 · give an existing repository a useful failing test

Ship a proposed `pasco cases LAW --recipient release --jsonl`. Emit stable case IDs, synthetic inputs, recipient-scoped expected values and reasons. Bound output size and report incomplete coverage. Start with exact thresholds, duplicate values, adjacent cutoffs and scalar endpoints. Include correlated conditions and paired disclosure witnesses where a comparison provides them. Use only the public law and synthetic inputs.

The first fixture is 95 readings at 200 ms and five at 201 ms. A five-count implementation raises the alarm. The 95th reading is still 200 ms. Pair it with six high readings to expose the opposite error. Show a tiny Rust test and a pytest test. No production data, hosted service or new deployment permissions required.

Pilot target · three of five independent teams can catch a planted boundary error in their own CI within 30 minutes without the author's help. Ask which laws they could not express and prioritize those. If integrations are painful, fix diagnostics and adapters before adding syntax.

In parallel, add a proof path for identical normalized expressions in Rust and Lean. Check disclosure separately for every recipient by proving each ordered output is a function of approved views, starting with direct projections. Equality alone cannot grant a new view. Charge every step. Retain the bounded fallback for harder cases, with exact witnesses and an honest unknown. Then prune implications before exploring partial assignments. Keep old certificate replay and historical cost accounting stable through explicit versioning.

Exit test · both 15-clause fixtures pass under the existing cap, equivalent-but-unauthorized companion cases still fail, and differential tests compare the new path to exhaustive enumeration on small instances. Follow [Cedar's use of executable Lean models and differential tests](https://github.com/cedar-policy/cedar-spec/blob/main/README.md).

### Days 31–60 · bind the proof to the plan

Start with one physical rank operation and one count operation. Pin an independently approved typed law, ordered destinations, grants and cost version. Reuse the [implementation encoding](https://github.com/postrv/pasco/blob/7002daf/src/decision.rs#L245) where practical. Give the checker the actual plan bytes as well as the approved contract and shared proof. Independently decode and normalize both sides in Lean. Recompute the resource charge. The host must prepare exactly the admitted bytes.

Target theorem · if admission accepts, the modeled plan terminates on every valid batch, agrees with each ordered law, factors through authorized observations, and stays within logical fuel. Keep the source-to-approved-law review, correspondence of the Rust interpreter, routing, native compilation, scheduling and physical effects explicit in the trusted base. Gate release on negative tests for a substituted plan under an old approval, forged cost, wrong recipient, stale contract and altered cutoff. Preserve the ability to reuse the mathematical evidence after a fresh plan check.

### Days 61–90 · prove one stateful policy, then observe it in shadow mode

Keep exact output as the default. Add one opt-in form of strategy refinement. The owner defines a finite monitor state, approved inputs, permitted actions and transition rules. The candidate defines a bounded deterministic strategy. Check every reachable state and observation. Return a shortest violating history by breadth-first search. Charge states, edges, memory and witness size. A capped search cannot prove safety unless it closes the reachable set.

[Canary.lean](proofs/Canary.lean) models one stage. After three consecutive healthy windows the strategy can advance. At five it must advance. Two consecutive failures require rollback. Inconclusive evidence pauses for a human. Any non-hold action ends the stage. Strategies vary only in their promotion threshold. The final theorem classifies every natural threshold and both choices of state handling over all finite histories, allowing arbitrarily many approved swaps. Thresholds three through five work exactly when the streak is carried across swaps.

The shortest interesting failure is a failed window, an approved switch from five to three, and another failed window. Resetting at the swap produces hold when rollback is required. **The host owns outstanding obligations.** Start with shared monitor state, no private strategy memory. Rollback changes code while the live obligations and spent budgets move forward. Later migrations need a proof relating old to new state. Test recovery at every write boundary.

Two additional properties are essential before control is enabled.

- **Information flow.** Two allowed choices can reveal a private bit. Even a strategy selector choosing between three and five could leak one. Make the strategy, selection feedback and update schedule depend only on appropriately authorized observations and public history. For each recipient prove that equal authorized histories under the same public inputs produce equal visible traces, including silence and release ticks. Keep the first pilot to one recipient.
- **Progress and effects.** Alternating good and bad windows can hold forever. Require an owner deadline and a trusted clock with explicit behavior on missing data. Model crash recovery separately. Bind each consumed Rust permit to the deployment, epoch, tick, action and sink. Persist the monitor update and delivery intent together. Use receiver deduplication or reconcile ambiguous outcomes before retrying. The Lean sketch proves none of these host properties.

Replay historical measurements from [Argo Rollouts](https://argo-rollouts.readthedocs.io/en/stable/features/analysis/) in read-only mode. Define the mapping from raw measurements to windows with the owner. A measurement is distinct from a completed AnalysisRun. Log proposed actions, disagreements, and missing data. Include a baseline, a frozen holdout, exposure to failing builds, unnecessary aborts, pauses and median and tail time to safe promotion. Historical observations after actions diverge may be unavailable or biased. Report that as missing evidence. A later controlled trial needs explicit authorization.

## What would make this a language with staying power?

Build the Signalbook around reusable contracts and machine-checkable rules for composing them. A threshold feeds a streak, a streak feeds a deadline, and a deadline limits a narrowly scoped external action. Each component declares what observers see, what resource it spends and which obligations survive upgrades. A second application, such as an agent's evaluation gate, should reuse those same rules without extending the kernel.

Borrow [Rust ownership](https://doc.rust-lang.org/book/ch04-01-what-is-ownership.html) for single-use authority, [Lean's kernel boundary](https://lean-lang.org/doc/reference/latest/Elaboration-and-Compilation/) for independent checking, and [Bend 2's law and proof examples](https://github.com/bendlang/bend) for writing intent over histories. Keep synthesis open to many agents and search algorithms. The standard for admission stays deterministic. The standard for calling one strategy better is evidence on workloads the owner cares about.
