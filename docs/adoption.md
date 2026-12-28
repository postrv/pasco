# Get Pasco into a release review

Proposal after [milestone 20](../ROADMAP.md) at [8d75d4c](https://github.com/postrv/pasco/tree/8d75d4c).
The experiments below ran on synthetic data. Version 0.2.0 implements
the [regression tools](cases.md) and [repository review](review.md)
proposed in milestones 21–22. The external pilot and later milestones
remain proposed work.

**Could this pull request ship a build we meant to stop?** Start with the
maintainer of a Python function that turns a batch of evaluation scores into
a release decision. They should be able to try Pasco without moving their
scorer, sharing a dataset, installing Lean or granting deployment access.

## Why start here?

[Promptfoo already documents a 95% CI threshold](https://www.promptfoo.dev/docs/integrations/ci-cd/).
A simple pass rate is easy to implement. The interesting review starts when
an owner adds a hard minimum, keeps individual scores private and requires
two passing runs before promotion. Pasco can carry one approved rule from a
regression test to a proof to a decision over time. Each step should be
useful on its own. Demand for that combination is still a hypothesis.

| Existing investment | Where it earns its keep |
| --- | --- |
| [Decision laws](decisions.md), [cases](cases.md) and [derived theories](theories.md) | Write a rule once. Generate synthetic examples and test an existing function locally. |
| [Decision proofs](lean.md), [plans](plans.md) and [windows](windows.md) | For a gate expressed in Pasco, check all valid inputs, permitted observations and logical work. The host remains responsible for routing and delivery. |
| [Signalbook](composition.md), [monitors](monitors.md) and [delivery](delivery.md) | Explain the difference between the score, the controller's proposed action and what a receiver may apply. |
| [Agents](agency.md), [graphs and tags](signalbook.md#farm-observations), [kernels](kernels.md) and [history](logbook.md) | Preserve the research and regression suites. Invest further when users bring a measured bottleneck or a selection problem. |

Keep [Argo Rollouts](argo.md) as the second application. The existing
playbacks are synthetic, and live control would add provider-specific
recovery obligations before we knew whether teams valued the review.
If teams mostly need a single threshold and their current tools suffice,
try the same review with rollout owners before extending the language.

## What gets through today?

The [evaluation law](../examples/evaluation.law.pasco) needs 95 of 100
scores to reach 80 and every score to reach 40. Change the Python floor to
39. One 39 and ninety-nine 80s now pass. All 14 default fixtures agree with
the broken function. Every default window containing a 39 already fails
the count, so changing the floor has no visible effect there.

These results are the pre-M21 baseline at `84a9c35`. Run the
[measurement](../tools/baseline/adoption.py) from the repository root to
measure your checkout. See [M21 results](cases.md#regression-measurements)
for the improved generator and the independent trial.

```sh
cargo build --locked --offline --release --bin pasco
python3 -I tools/baseline/adoption.py
```

Each cell counts planted variants caught. The 39 floor settings test **one**
family of errors. The index variants skip only the floor check at position
1, 50 or 100. The count variants require 94 or 96 passing scores.

| Synthetic suite | Windows | Floors 1–39 | Skipped positions | Count changes |
| --- | ---: | ---: | ---: | ---: |
| Default | 14 | 0/39 | 0/3 | 2/2 |
| With a Pasco implementation using 39 | 16 | 39/39 | 0/3 | 2/2 |
| Six hand-written windows alone | 6 | 39/39 | 3/3 | 0/2 |
| Default plus those six | 20 | 39/39 | 3/3 | 2/2 |

The second row uses `diff` and `cases --impl` with a deliberately weakened
copy of the [Pasco proposal](../examples/evaluation.impl.pasco). The verifier finds
two windows the approved gate rejects. The proposal passes five 39s and
95 scores of 80, but rejects 100 scores of 38. This also reveals a
distinction the recipient should never learn. The Python function only
ran on samples. Most new users won't have a Pasco proposal to seed them.

The hand tests put one 39 or 40 among 99 scores of 80 at each chosen
position. They were designed **after** seeing the misses. The next
comparison needs unseen mistakes and the team's own tests as a baseline.

## 21. Regression tests

**First pull request.** Add the missed floor change as a regression in the
[case generator](../src/decision/cases.rs). Generate a pair that crosses
one cutoff while keeping the other clauses satisfied where feasible.
Try one decisive outlier in different positions. Keep both windows of
disclosure witnesses together and preserve stable case IDs. Run this
without a candidate implementation.

Then generate bounded changes to comparisons, counts and Boolean terms,
using the verifier to find distinguishing inputs. Report detected,
missed, proved equivalent and unresolved variants separately. Meter work
and output. Preserve truncation and never call a passing sample a proof.
Offer a pytest example with one command to rerun a failure by ID, plus
a plain fixture users can commit, following [Hypothesis replay](https://hypothesis.readthedocs.io/en/latest/tutorial/replaying-failures.html).
Keep the same records usable from Rust.

The goal for the first pytest failure is a message a reviewer can act on.

```text
release.pass failed on synthetic input [39, 80 × 99]
Expected false from evaluation.law.pasco. Python returned true.
99 scores reached 80. One score fell below the required 40.
```

Keep that explanation in the owner's test environment. On private
production data the release recipient is entitled to the pass bit alone.

**Exit.** Catch all three planted families above with the law alone and
within 32 cases for this fixture. On small domains compare against exhaustive
enumeration. Have a second author hold back mistakes on unfamiliar rules.
Publish misses, case counts and run time alongside successes.

## 22. Installation and CI

Ship versioned binaries for the pilot platforms, checksums, `--version`,
per-command help and a compatibility policy. Put the [license](../LICENSE)
beside installation instructions. Lead the README with one five-minute
failure and fix. Keep a source build and the dependency-free Rust core.

Turn [Pasco's repository-specific CI](ci.md) into a reusable check. An
owner-controlled manifest names the law, recipient, candidate paths and
required checks. Use the trusted base checker for proposed Pasco data.
Run a team's own Python in its ordinary isolated test job. Keep private
inputs, credentials and untrusted executable code out of the base check.

Label each result with its scope. Today `diff --law … --impl …` can check
the sensor in a composed file while `cases` rejects the trailing composition.
Add explicit sensor selection. A sensor result cannot satisfy a required
controller review. Block incomplete streams, unknown results and changed
permissions pending the appropriate review.

**Exit.** Install on clean Linux and macOS runners without a Rust toolchain.
Run a passing change, a failing test and a policy change in an unrelated
repository. A proposed edit to the manifest cannot waive a required check.
Apply the [pilot criteria](#the-first-90-days) before funding more integrations.

## 23. Evaluation results

Pick **one** export used by returning teams. Candidates are
[Promptfoo JSON](https://www.promptfoo.dev/docs/configuration/outputs/) and
[Inspect logs](https://inspect.aisi.org.uk/reference/inspect_ai.log.html).
Work locally after scoring. Bind an expected set of sample IDs, scorer,
version, epochs, retry rules, units and exact conversion to integers.
Reject unsupported precision. Treat duplicate, missing, errored or unexpected
samples as incomplete unless the owner explicitly defines their handling.

For example, 94 passes, four failures and two absent results could look like
a pass at 94/98. The owner expected 100. Surface the discrepancy before
evaluating the gate. Checking the mapping cannot establish judge quality
or the authenticity of the source records.

**Exit.** Replay ten historical runs across two teams with their permission
on their machines. Reconcile every decision or record why it is unresolved.
Inject incomplete exports and rounding errors. No raw scores in PR reports.
If the teams cannot provide a stable denominator, pause the adapter work.

## 24. Release behaviour

For the [composed evaluation](../examples/signalbook/evaluation.law.pasco),
both [Two](../examples/signalbook/two.strategy.pasco) and
[Three](../examples/signalbook/three.strategy.pasco) passed
[`compose`](composition.md#inspect-an-evaluation-proposal) with the same
[grant](../examples/signalbook/evaluation.effects).
Replaying two windows of 100 scores of 80 through `shadow` gave this result.

| Window | Signal | Three | Two |
| --- | --- | --- | --- |
| 1 | Healthy | Hold | Hold |
| 2 | Healthy | Hold | Advance |

Show that difference directly in a PR. Separate permission to run, change
in observable behaviour, new authority and measured benefit. Both strategies
are legal. The owner decides whether earlier promotion is desirable.
[Cedar's symbolic compiler](https://github.com/cedar-policy/cedar/blob/main/cedar-policy-symcc/README.md)
offers a useful precedent for equivalence checks with concrete counterexamples.

Start with a shared sensor, clock and monitor. Search pairs of reachable
states breadth first, including inherited obligations, missing data and
terminal silence. Return the shortest distinguishing signal history.
Label a raw-input witness only after replaying actual synthetic windows.
Report changes to budgets and grants even when actions match. Incompatible
interfaces need owner review. Exhaustion means unknown.

**Exit.** Reproduce the two-window difference, a failure across a swap,
a grant change with identical actions and an equivalent rewrite. Check
minimality against exhaustive short histories. A reviewer can replay each
difference from the report without production data.

## 25. Independent replay

Generalize the [Lean pilot](../proofs/SignalbookPilot.lean) beyond the
two fixed recipes. Export versioned evidence for the typed sensor, exact
plan, polarity, monitor, strategy, clock, resource accounting and effect
grant. Supply trusted owner approvals separately. Recompute reachability,
permitted actions and costs in the checker. State which source translation,
host scheduling, observation mapping and receiver assumptions remain trusted.

**Exit.** A second maintainer checks a third team's previously unseen
composition offline without editing Lean or running Pasco. Reject changed
plans, tables, timing, grant scope, costs and missing reachable transitions.
Retain old certificate replay and Rust–Lean differential checks.

## 26. Language growth

Require the same missing rule from at least two independent teams. A
candidate is a fixed suite with named groups, where a strong overall score
can hide a regression in one group. Prove membership and denominator
conditions, expose only the approved combined bit and produce a witness
when a group is accidentally omitted. Try a [derived theory](theories.md)
before adding a primitive. If teams need comparisons with a previous build
more often, prioritize that rule instead.

**Exit.** Both teams express their rule without custom checker code.
Extend proof replay and negative tests to the new rule. If there is no
repeated need, skip this milestone.

## 27. Shadow trial

Choose one returning team's incumbent and one admitted alternative.
Predeclare the metric and acceptable regressions, freeze a holdout and
keep [agent search](agency.md) separate from evaluation. Compare decisions,
premature advances, unnecessary stops, pauses and time to release. Report
unknown outcomes when a different action could change later evidence.
Keep the trial read-only.

**Exit.** The owner can reproduce the comparison and decide to retain,
reject or investigate the proposal. A live integration needs separate
authorization and evidence of receiver deduplication or reconciliation,
crash recovery and a tested stop procedure. [Local delivery](delivery.md)
does not establish those properties for a remote provider.

## The first 90 days

| When | Experiment | Decision |
| --- | --- | --- |
| Days 1–30 | Recruit five independent teams with existing gates. Ask one maintainer per team to record current tests and prepare a past mistake or realistic change that stays hidden from the developer trying Pasco. | Record how the existing tests perform. Count unsupported rules and license objections. |
| Days 31–60 | Try milestones 21 and 22 on disposable branches. Start the clock at the install instructions. Time installation, rule translation and diagnosis separately. | Within 30 minutes, at least three of five catch a held-back error their current CI missed without help from Pasco's authors. Record false alarms and fixes needed. |
| Days 61–90 | Check back after two relevant changes per team. Ask what they kept, removed or replaced with a plain test. | At least two teams keep the check enabled through both changes. Record teams still waiting for changes separately. |

These are small pilot thresholds for deciding what to build. Collect results
by consent without background telemetry. Publish only approved, anonymized
findings, including abandonment. If users keep just the generated tests,
make fixture generation the product and revisit recurring CI. If reviews
stick but data import is unnecessary, move milestone 24 ahead of 23.
Defer a hosted service, more optimizer work and live deployment control
until a team can explain why it needs them.

For each team, record the outcome of [license](../LICENSE) review as
accepted, pending, declined or unassessed. Record any automatic scanner
flag separately from the team's decision. Track time waiting for approval
separately from hands-on setup time, and keep teams blocked by approval in
the pilot count. A scanner flag alone tells us little about adoption.
