# Pasco

[![CI](https://github.com/postrv/pasco/actions/workflows/ci.yml/badge.svg)](https://github.com/postrv/pasco/actions/workflows/ci.yml) [![License: MITNC-1.0](https://img.shields.io/badge/license-MITNC--1.0-blue.svg)](LICENSE)

**Fixed intent. Freedom of execution.**

Could a pull request let a build through that you meant to stop? Pasco
generates boundary tests from the release rule you approved. Start with
your existing Python or Rust code and synthetic inputs.

## Catch a regression in five minutes

[Install v0.2.1](docs/install.md) for Linux x86-64 or Apple Silicon macOS
under the [MIT + NO CLAUDE license](LICENSE). The archive includes this
example. Run it from the extracted directory with Python 3.10+. From a
source checkout, first run `cargo build --locked --offline --bin pasco`.

The [owner's rule](examples/evaluation.law.pasco) requires at least 95 of
100 scores to reach 80 and **every** score to reach 40. Try weakening the
floor in [Python](examples/test_evaluation.py) by one point.

```sh
work=$(mktemp -d)
python3 -I examples/test_evaluation.py --floor 39 --save "$work/failure.json"
```

The test exits 1 and shows exactly what got through.

```text
release.pass failed on synthetic input [39, 80 × 99]
Expected false from evaluation.law.pasco. Python returned True.
99/100 reached 80 (need 95). Minimum score 39 (need 40).
```

Remove the override to restore the correct threshold. Check the saved
regression offline and run the full suite.

```sh
python3 -I examples/test_evaluation.py --fixture "$work/failure.json"
python3 -I examples/test_evaluation.py
```

[Use the bundled pytest helper](docs/pytest.md) to test your own Python
function without transcribing the law into Python. You can also
[keep the example as a regression](docs/evaluation.md) or [review changes
in your own CI](docs/review.md). Passing examples establish agreement on
those inputs. For a proof over every valid input, express the decision in Pasco.

## How Pasco works

Pasco is a small language for reviewing and improving decisions over
private data. An owner specifies the result, who may see it and the
resource budget. An agent proposes an implementation. Pasco checks
whether every permitted input gives the same result and whether each
recipient can learn only what the owner approved.

The project grew out of Geoff Huntley’s (`@GeoffreyHuntley`) questions
about shipping a standard theory and letting agents improve algorithms
without gaining authority. The Rust crate has zero third-party dependencies
and forbids unsafe code.

An owner can also permit several actions at a rollout stage. Pasco
checks that a new controller honors every obligation inherited from a
previous one. Agents can [learn strategies from counterexamples](docs/agency.md)
and compete on the owner's workloads. See the [temporal model](docs/temporal.md) and [roadmap](ROADMAP.md).

## Review an agent's change

Suppose a release bot may learn whether p95 exceeded 200 ms. The
[owner’s law](examples/latency.law.pasco) selects reading 95 in ascending
order. An [agent's proposal](examples/latency.impl.pasco) counts the slow
readings instead. For a window of 100 whole-millisecond readings, which
count makes those decisions equivalent?

```sh
cargo build --locked --bin pasco
pasco=target/debug/pasco
"$pasco" diff --law examples/latency.law.pasco --impl examples/latency.impl.pasco --json
```

**Six**. If the 95th reading is at least 201 ms, readings 95 through 100
all clear the threshold. The reverse holds too. Pasco admits this change
with exit 0 and reduces logical work from **3,232 to 100**. Review needs
no private input. Try an incorrect cutoff in a temporary file.

```sh
work=$(mktemp -d)
echo 'implement breach = CountAtLeast(batch, 201ms) >= 5' > "$work/wrong.impl.pasco"
"$pasco" diff --law examples/latency.law.pasco --impl "$work/wrong.impl.pasco" --json
```

This diff exits **2** with a synthetic window containing 95
readings at 200 ms and five at 201 ms. The original law reports no
breach. The proposed change would raise a false alarm.

| What to try next | Guide |
| --- | --- |
| Test existing Rust and Python code against a law | [Generate synthetic cases](docs/cases.md) |
| Block an agent change that reveals which clause of a private evaluation failed | [Two-window counterexamples and the decision language](docs/decisions.md) |
| Check a proposal against the protected base revision | [Review outcomes](docs/diff.md) and [CI setup](docs/ci.md) |
| Run the old Rust predicate in parallel, then release one bit per scheduled window | [Prepared services and ledgers](docs/windows.md) |
| Let a proposer learn the cutoff from failed attempts, replay and roll back | [Decision histories and the agent protocol](docs/decision-history.md) |
| Verify and load the approved executable expressions and price | [Physical plan review](docs/plans.md) |
| Check normalized evidence independently, including larger gates | [Lean proofs and their scope](docs/lean.md) |
| Replay a canary and check whether a strategy can inherit a failure | [Temporal contracts](docs/monitors.md) |
| Compare admitted strategies against an incumbent and a frozen holdout | [Strategy trials](docs/agency.md) |
| Give a controller permission to roll back once and recover a lost receipt | [Durable delivery](docs/delivery.md) |
| Use one streak and deadline rule for both latency and an agent evaluation | [Signalbook composition](docs/composition.md) |
| Define a quality gate without a compiler change | [Derived theories](docs/theories.md) |
| Evolve a farm graph, replay its proofs and compare native and Wasm kernels | [Farm walkthrough and benchmarks](docs/farm.md) |

## From one decision to a rollout

The [composed evaluation](examples/signalbook/evaluation.law.pasco) uses
the same pass bit as the Python example. A strategy may advance after two
consecutive passes and must advance after three. Two consecutive failures
require rollback. The receiver needs separate permission to act.

```pasco
compose EvaluationGate {
    sensor release pass failed_when false
    streak healthy 2 to 3 failed 2
    deadline 4 ticks
    work <= 800
    effects release { advance, rollback, pause }
}
```

Run `python3 -I tools/signalbook_demo.py` from the checkout after a debug
build. The [same controller](examples/signalbook/three.strategy.pasco)
handles both an evaluation pass and a latency breach, with opposite bit
meanings. The demo carries evidence across strategy changes, withholds an
unapproved rollback and freezes at the deadline. Add `--lean` to
[replay the plans and four scenarios](docs/composition.md#run-the-demo).
All effects stay in temporary local registers.

- [Replay an Argo rollout](docs/argo.md). Two good minutes precede two
  failures. The baseline promotes early while Pasco waits and proposes
  rollback.
- [Train a controller](docs/agency.md#run-the-canary-demo). A Wasm agent
  learns a three-window strategy from four counterexamples. On ten frozen
  synthetic runs it advances three additional safe builds. Neither
  controller advances either unsafe build. Only one finalist gets a
  holdout comparison.
- [Recover a lost receipt](docs/delivery.md#run-the-demo). A fresh process
  confirms a rollback from 5% to 0% without repeating the effect. A separate
  run shows a withheld advance.

## Why "Pasco"?

At Trafalgar in 1805, Admiral Nelson wanted to signal *"England confides
that every man will do his duty."* As [Lieutenant John Pasco recalled](https://www.rnars.org.uk/documents/Communicator/The%20Communicator%20Summer%201953.pdf#page=23),
*confides* had to be spelled out letter by letter. *Expects* already had
a code in the fleet's signal book. Pasco suggested the faster word and
Nelson approved the change in meaning. In Pasco, an optimizer can propose
a faster implementation. The checker requires proof of equivalence.
Changing what a contract promises remains an owner decision.

## Trust Boundary & Limitations

- **Evidence.** Lean checks normalized PDC1, PDC2 and PDC3 statements. For
  [PDP1 plans](docs/plans.md), it also proves agreement, disclosure and
  logical costs for the modeled instructions under a separate typed law.
  Rust translates source, runs the native evaluator, binds physical sinks
  and replays history. The graph and tagged-selection checkers run in Rust. See the [verification
  guide](docs/verification.md) for the exact checks and their bounds.
- **Resource limits.** Proof search is bounded. A review can return
  `unknown` and block admission. Oblivious work means input-independent
  logical charges. Processor timing, caches and physical erasure remain
  outside the model.
- **Releases.** The trusted host controls input selection, clocks, sink
  identities, epochs and actual delivery. The file ledger supports at-most-once
  claims on a trusted local filesystem. The [local rollout register](docs/delivery.md)
  commits an effect and its receipt together. External receivers still
  need their own deduplication or reconciliation protocol.
- **History.** PLB1 and PLB2 detect inconsistent records. A valid old
  archive can still replay. Preserve an independent trusted head and
  protect the release ledger against rollback.
- **Processes.** Native proposers run with the local account's OS privileges.
  Use implementation files for untrusted decision proposals. The optional
  [Wasmtime sandbox](docs/sandbox.md) supports weight graph proposers
  with `evolve --sandbox` and rollout strategy synthesis with
  `compete --sandbox`. Both require a source checkout and the trusted
  Python environment described in the sandbox guide.

## License

Pasco is source-available under the [MIT + NO CLAUDE License (MITNC-1.0)](LICENSE). Section 2 excludes Anthropic, PBC, its affiliates, and parties acting on their behalf. Independent third-party licensees may use the work with their own chosen tools for their own non-Anthropic purposes (Section 2(c)). Any redistribution or derivative work must preserve Section 2.
