# Reviewing decision proposals in CI

For another repository, start with the [reusable review](review.md).
It uses an owner manifest, the versioned binary and an isolated Git
snapshot. The rest of this page describes Pasco's own development CI,
which also replays Lean proofs and runs the research fixtures.

An agent proposing a faster implementation should change only the
[latency](../examples/latency.impl.pasco),
[evaluation](../examples/evaluation.impl.pasco) or
[quality](../examples/quality.impl.pasco) implementation.
The corresponding `*.law.pasco` file belongs to the owner. It fixes the
reference computation, recipients, observations, window policy and
resource limits. Changes to those files require separate human review.

## What runs

The [Decisions workflow](../.github/workflows/decisions.yml) uses a
read-only token. It runs two checks on pull requests.

| Check | Rust, Lean and laws come from | Implementations come from |
| --- | --- | --- |
| Decision review (candidate) | Proposed merge | Proposed merge |
| Decision review (base) | PR event's exact `base.sha` | Proposed merge |

The candidate check also runs on pushes to `main`. Each check verifies
the latency, evaluation and quality services and the two theory rewrites
`InTolerance` and `NoOutliers` in [the quality law](../examples/quality.law.pasco).
The candidate also [compares](../proofs/check_rank.py) the latency
law, counting implementation and original Rust and Wasm graph kernels
with the Lean model on 404 synthetic windows.

Checkers with [temporal monitors](monitors.md) also check the proposed
canary implementation against the fourth sensor and admit the proposed
fast and slow strategies against their own copy of the monitor. These
three files remain owner-controlled. The candidate compares 46,656
six-tick controller and observation histories against Lean.
For [durable delivery](delivery.md), the candidate also runs
`python3 -I tools/check_delivery.py`. It compares 810 snapshots across
162 disk-backed schedules against the Lean receiver and sender.
The CI workflow also runs `python3 -I tools/test_delivery_demo.py -v`
to check the [three pilot cases](delivery.md#run-the-demo) through the CLI
and reject drift in the approved grant or controllers.

For [Signalbook composition](composition.md), the candidate runs
`python3 -I tools/check_signalbook.py`. It compares the Rust compiler
and stage with Lean on 48,188 schedules across eight policies. These
include both bit polarities, controller changes, one-tick deadlines
and selected histories at the 64-node and 256-tick limits.
The CI job runs the [composition demo](composition.md#run-the-demo)
through the debug CLI. Decisions replays the same four cases in release
mode with Lean checking both physical plans and their declared clocks.

With [strategy trials](agency.md) each checker keeps its own Slow
incumbent, owner pin, training suite and holdout. It reads the proposed
Four and Fast tables as regular blobs. Both must qualify on training.
Fast must win and pass the holdout. The candidate compares 3,276 labeled
histories and 131,040 gate outcomes with Lean. The separate CI workflow
also runs the import-free Wasm search and checks both arms through PDP1
on ten synthetic Argo runs. No proposed guest executes in the base job.

The base check runs on a fresh runner. It reads only the fixed
implementation and strategy paths from the proposed Git tree, rejecting symlinks,
executables and blobs over 64 KiB. It builds and runs the approved checker
from the base checkout. Neither check accepts prebuilt certificates.

For each split pair the workflow requires a successful
[`pasco diff`](diff.md), exactly one `pasco.diff/v1` JSON report with code
0, status `admissible`, no policy changes and `improves: true`. This last
requirement is specific to the example optimizations. It compares them
with the law's reference implementation. An improvement over an already
deployed revision needs a separate live admission check. The logs retain
the JSON report, including any synthetic counterexample. A failed command
or malformed report stops review.

Each checker that supports [physical plans](plans.md) also exports the
typed owners and PDP1 artifacts. Rust reloads each artifact against an
independently computed SHA-256 pin. Lean checks the same artifact against
the separate typed law. A base revision predating PDP1 runs its original
normalized checks. The candidate additionally runs the standalone
[plan conformance tests](../tools/test_plans.py).

With canary support both checks verify six fresh PDC1 certificates with [Lean](lean.md).
The candidate also runs the [scale fixtures](../tools/baseline/scale.py)
and replays all 27 successful proofs, including a 16-clause implication
with different normalized formulas. Independent and nested gates with 17,
32 and 64 clauses must pass at their exact PDC3 costs. Changing their
last clause must return `unknown` without a witness.
A hidden constituent in each 15-clause family must produce a pair of
synthetic windows. To repeat the candidate checks locally, follow the
[split review](decisions.md), [certificate replay](lean.md) and
[quality theory](theories.md) commands. Export each quality theory with
`--cert` and pass both files to the replay script alongside the
service certificates.
For a base comparison, run those commands in a clean checkout of the
approved SHA. Supply only the proposed `*.impl.pasco` file to `--impl`
on both `diff` and `certify`. Keep `--law`, the executables and
`proofs/check.sh` in the approved checkout.

## Enforce the owner boundary

1. Put [CODEOWNERS](../.github/CODEOWNERS) on the protected branch.
   In a fork, replace `@postrv` with a trusted maintainer or team with
   write access. The first rule assigns every path, including new files,
   to the owner. The only exceptions are the three implementation files
   checked above. Each has a later rule with no owner, following GitHub's
   [CODEOWNERS syntax](https://docs.github.com/en/repositories/managing-your-repositorys-settings-and-features/customizing-your-repository/about-code-owners#example-of-a-codeowners-file).
   A new implementation file stays owner-controlled until its review
   job and explicit exception have both been approved.
2. Configure a branch rule requiring pull requests, [code owner
   approval](https://docs.github.com/en/repositories/managing-your-repositorys-settings-and-features/customizing-your-repository/about-code-owners#codeowners-and-branch-protection)
   for owned files, dismissal of stale approvals, up-to-date branches,
   and both status checks above. Restrict bypasses. Committing the
   workflow alone does not configure these repository settings.
3. Bootstrap the first approved revision manually. When the base predates
   both the checker and workflow, the base check prints a warning and
   skips comparison. An older base with decisions but without the quality
   law or workflow still checks latency and evaluation. Only the candidate
   check supplies evidence for new services during bootstrap. Require the
   base check once the approved revision is on the protected branch.
4. For an incompatible new law, add a separately named example and
   approve its law and workflow coverage first. Keep existing pairs
   passing against the old base during the transition. The workflow
   checks only the named examples. Add every production pair explicitly.

An edited PR workflow can change its own checks. Review such edits and
keep a required workflow in an independently controlled repository or
external CI for unattended admission. Never run proposed code with
deployment credentials. Neither job comments on PRs, merges code,
deploys a service or releases a private result.
