//! Keep terminal help separate from the command protocols. Match only complete
//! help invocations so paths and forwarded proposer arguments stay opaque.
use std::io::{self, Write};
use std::process::ExitCode;

const VERSION: &str = concat!("pasco ", env!("CARGO_PKG_VERSION"));

// The first two fields supply the index, the last is the command's manual.
type Topic = (&'static str, &'static str, &'static str);

const REVIEW: &[Topic] = &[
    (
        "check",
        "Validate a .pasco file and show its resource bounds.",
        "Usage: pasco check FILE.pasco
       pasco check PLAN

For a service, inspect the law, grants and outputs before supplying any data.
For a comparator plan such as '01 12 23', print Sort4 and Extrema4 verdicts.
The demo plan form can print a rejection and still exit 0.

  pasco check examples/evaluation.law.pasco",
    ),
    (
        "cases",
        "Generate synthetic regression tests from an approved law.",
        "Usage: pasco cases LAW [--sensor] [--recipient NAME] [--impl FILE]
                       [--limit N] (--jsonl | --mutations)

  --jsonl           Write one pasco.case/v1 record per synthetic input.
  --mutations       Report which changes those inputs detect in one JSON object.
  --recipient NAME  Select one domain. Required for multiple recipients.
  --sensor          Extract the sensor from a monitor or composition.
                    Required for these files. Excludes controller behaviour.
  --impl FILE       Prioritize counterexamples to this Pasco implementation.
  --limit N         Generate up to N windows (1–256, default 256). The suite
                    also has a ceiling of 131072 readings.

Exit 0 means generation succeeded. Check the full record sequence and reject
truncated suites in CI. Agreement on samples cannot prove foreign code correct.

  pasco cases examples/evaluation.law.pasco --recipient release --jsonl
  pasco cases examples/evaluation.law.pasco --mutations

From a source checkout with a composition
  pasco cases examples/signalbook/evaluation.law.pasco --sensor --jsonl",
    ),
    (
        "diff",
        "Review a replacement and explain any disagreement.",
        "Usage: pasco diff [--against] BASE.pasco CANDIDATE.pasco [--json]
       pasco diff --law LAW --impl FILE [--sensor] [--json]

Use a trusted base file or pair an owner law with a proposed implementation.
For a temporal law the split form checks only its sensor, even if --sensor is
omitted. Use monitor to review a controller or compose for a complete stage.
Use --json for a structured verdict, including any counterexample.

Exit codes
  0  admissible        Same outputs and policy within the checked scope.
  1  invalid           Check the inputs and arguments.
  2  disproved         Inspect the synthetic witness or disclosure pair.
  3  policy_change     Owner review required.
  4  unknown           Insufficient evidence or verification budget.

From a source checkout
  pasco diff --law examples/latency.law.pasco --impl examples/latency.impl.pasco",
    ),
    (
        "run",
        "Preview one batch as its owner.",
        "Usage: pasco run LAW [--impl FILE | --logbook FILE [--expect-head HEX]]
                     --batch READINGS...
       pasco run LAW --plan PLAN.pdp --expect-plan HEX --batch READINGS...
       pasco run FILE.pasco [--logbook FILE] --batch WEIGHTS...

Use --batch - to read from stdin. Supply one complete window of unsigned
integers in the declared unit. A flock takes one tag:kg pair per sheep.
Keep owner previews private. A decision preview can print every output.",
    ),
];

const TEMPORAL: &[Topic] = &[
    (
        "monitor",
        "Check a controller against inherited obligations.",
        "Usage: pasco monitor --law LAW --strategy FILE [LIMITS] [--json]

Check every reachable state, including those left by previous controllers.
LIMITS accepts --max-states N, --max-edges N, --max-bytes N and --max-witness N.
The last two bound scratch bytes and witness ticks.

Exit codes   0 admitted   1 invalid   2 unsafe   4 unknown

From a source checkout
  pasco monitor --law examples/canary.law.pasco --strategy examples/fast.strategy.pasco",
    ),
    (
        "compose",
        "Check a Signalbook controller, plan and effect grant together.",
        "Usage: pasco compose --law LAW --strategy FILE --plan PLAN --expect-plan HEX
                     --effects FILE --expect-effects HEX [LIMITS] --json

Use separately approved plan and effect digests. This read-only review checks
the controller, sensor, clock, work ceiling and permitted effects together.
LIMITS accepts --max-states N, --max-edges N, --max-bytes N and --max-witness N.

Exit codes   0 admitted   1 invalid   2 unsafe   4 unknown",
    ),
    (
        "shadow",
        "Replay scheduled windows offline without applying effects.",
        "Usage: pasco shadow --law LAW --strategy FILE --plan PLAN --expect-plan HEX
                    --expect-monitor HEX [--swap INDEX FILE]... --jsonl

Read one line per window from stdin, up to 4 MiB in total. Supply a tick
followed by unsigned readings or the word 'missing'. Start at tick zero.
Swaps take effect before the specified window. Use increasing positive
indices. The first window is index zero.",
    ),
    (
        "compete",
        "Compare admitted strategies on training and holdout data.",
        "Usage: pasco compete --law LAW --baseline FILE --trial FILE --expect-trial HEX
                     --train FILE --holdout FILE (--strategy FILE | --sandbox WASM)...
                     [--out NEW.strategy.pasco] [--json]

Submit one or more entrants. Only the training finalist reaches the holdout.
The optional output saves a recommendation for review. No rollout changes.

Exit codes   0 recommended   1 invalid   2 unsafe   3 retained   4 unknown",
    ),
    (
        "delivery",
        "Operate a durable local rollout register.",
        "Usage: pasco delivery OP --law LAW --plan PLAN --expect-plan HEX
                      --effects FILE --expect-effects HEX --root DIR
                      [--strategy FILE [--expect-controller HEX] [LIMITS]] --json

  init     Provision the files once in a private directory.
  tick     Commit one decision. Inspect the phase to check delivery.
  status   Reconcile the sender and receiver. Recovery may repair files.
  apply    Commit at the receiver and leave the receipt unacknowledged.
  deliver  Apply or recover the intent and acknowledge the receipt.

Only tick takes --strategy and requires it. On stdin supply EPOCH START TICK
followed by one full window of readings or 'missing'. Use --expect-controller
to pin a reviewed strategy. LIMITS accepts --max-states N, --max-edges N,
--max-bytes N and --max-witness N. All operations use local state.

Exit codes   0 success   1 error   2 withheld   3 no pending intent",
    ),
];

const EVIDENCE: &[Topic] = &[
    (
        "theories",
        "Review derived theories or export one proof.",
        "Usage: pasco theories LAW [--cert NAME --out NEW.pdc]

Compare the reference and implementation costs for each theory. Supply
--cert and --out together to write the named theory's certificate.",
    ),
    (
        "certify",
        "Export normalized evidence for a decision.",
        "Usage: pasco certify --law LAW --impl FILE --out NEW.pdc

Write a fresh certificate for independent replay. Use plan to bind the
physical implementation and its work charge. For a temporal law this
certificate covers the sensor alone.",
    ),
    (
        "owner",
        "Export the typed decision for independent checking.",
        "Usage: pasco owner LAW --out NEW.pdo

Start from an independently approved source. For a temporal law this
exports the sensor. Supply the resulting owner bytes separately from
the physical plan during replay.",
    ),
    (
        "plan",
        "Prepare an admitted physical decision plan.",
        "Usage: pasco plan --law LAW --impl FILE --out NEW.pdp

Write a new PDP1 plan and print its digest. Review the plan before using
the digest as an approval. For a temporal law the plan covers its sensor.",
    ),
    (
        "verify-plan",
        "Recheck a physical plan against a trusted law and digest.",
        "Usage: pasco verify-plan --law LAW --plan PLAN.pdp --expect-plan HEX

Obtain the expected digest from the owner. Recheck the plan, contract
and work charge before use. Controller approval is separate.",
    ),
];

const HISTORY: &[Topic] = &[
    (
        "evolve",
        "Try bounded improvements and optionally save the history.",
        "Usage: pasco evolve LAW [--logbook FILE [--expect-head HEX]] [LIMITS]
                    [--impl FILE | --proposer COMMAND [ARGS...]]
       pasco evolve FILE.pasco [--logbook FILE] [--ledger FILE] [LIMITS]
                    [--batch -] [--sandbox WASM | --proposer builtin|COMMAND [ARGS...]]

LIMITS accepts --attempts N, --verify-total N and --timeout-ms N. Put the
proposer last. External commands run with the invoking user's permissions.
For weight graphs --sandbox selects a Wasm guest. For decisions --expect-head
pins the revision to improve. Use --logbook to persist accepted revisions.",
    ),
    (
        "verify",
        "Replay a logbook and check its history.",
        "Usage: pasco verify LAW --logbook FILE [--expect-head HEX] [--out NEW.pdc]
       pasco verify FILE.pasco --logbook FILE

For decisions supply the trusted head digest to check freshness. Optionally
export the active decision's normalized evidence to a new file.",
    ),
    (
        "rollback",
        "Append a rollback to a verified logbook.",
        "Usage: pasco rollback LAW --logbook FILE [--expect-head HEX]
       pasco rollback FILE.pasco --logbook FILE

This changes the logbook. For decisions use --expect-head to require the
owner's trusted revision before rolling back.",
    ),
    (
        "emit",
        "Write a Wasm kernel for a weight graph.",
        "Usage: pasco emit FILE.pasco [--logbook FILE] --wasm NEW.wasm [--scalar]

Use the logbook to select the active revision. Use --scalar to disable SIMD.
The destination must be a new file.",
    ),
    (
        "bench",
        "Measure graph or flock performance on synthetic data.",
        "Usage: pasco bench FILE.pasco --logbook FILE [--iterations N] [--wasm [--scalar]]

Compare the anchor and active revisions. Choose 1 to 10000000 iterations.
For a weight graph use --wasm to benchmark with Node.js and optionally
--scalar to disable SIMD.",
    ),
];

const DEMOS: &[Topic] = &[
    (
        "search",
        "Run the four-input comparator search demo.",
        "Usage: pasco search MAX_CHECKS

Try bounded search on Sort4 and Extrema4. Use a nonnegative number of
checks. Running pasco without arguments runs this demo with 10000 checks.",
    ),
    (
        "propose",
        "Try a comparator plan against the Extrema4 baseline.",
        "Usage: pasco propose PLAN

Pass comparator pairs separated by spaces. Inspect the printed verdict.
The demo can reject a plan and still exit 0.

  pasco propose 01 12 23 01 12 01",
    ),
    (
        "proposer",
        "Serve the graph proposal protocol on stdin and stdout.",
        "Usage: pasco proposer

Protocol endpoint for evolve. Use pasco evolve FILE.pasco to start the
built-in proposer automatically.",
    ),
    (
        "selection-proposer",
        "Serve the tagged selection protocol on stdin and stdout.",
        "Usage: pasco selection-proposer

Protocol endpoint for flock selection. Use pasco evolve FILE.pasco with
a Flock service to start the built-in proposer automatically.",
    ),
    (
        "help",
        "Show this index or a command's manual.",
        "Usage: pasco help [COMMAND]

Use pasco COMMAND --help or pasco help COMMAND for the same information.
Use pasco --version or pasco -V to print the installed version.",
    ),
];

const SECTIONS: &[(&str, &[Topic])] = &[
    ("Review a change", REVIEW),
    ("Controllers and effects", TEMPORAL),
    ("Evidence", EVIDENCE),
    ("Evolution and kernels", HISTORY),
    ("Demos and utilities", DEMOS),
];

fn index(mut out: impl Write) -> io::Result<()> {
    writeln!(out, "{VERSION}   Fixed intent. Freedom of execution.\n")?;
    writeln!(out, "Usage: pasco COMMAND [OPTIONS]")?;
    writeln!(out, "       pasco help [COMMAND]")?;
    writeln!(out, "       pasco -h | --help | -V | --version")?;
    for (section, topics) in SECTIONS {
        writeln!(out, "\n{section}")?;
        for (name, summary, _) in *topics {
            writeln!(out, "  {name:19} {summary}")?;
        }
    }
    writeln!(
        out,
        "
Try these from the extracted release or source directory
  pasco check examples/evaluation.law.pasco
  pasco cases examples/evaluation.law.pasco --recipient release --jsonl

Use pasco help COMMAND for details and exit codes. For diff, only exit 0
admits the change. Block invalid (1), disproved (2), policy changes (3) and
unknown (4). Running pasco alone starts the comparator demo."
    )
}

fn manual(mut out: impl Write, command: &str) -> io::Result<()> {
    let (_, summary, text) = SECTIONS
        .iter()
        .flat_map(|(_, topics)| *topics)
        .find(|(name, _, _)| *name == command)
        .ok_or_else(|| io::Error::other("Unknown command. Run `pasco --help` for the list."))?;
    writeln!(out, "{summary}\n\n{text}")
}

fn is_help(flag: &str) -> bool {
    matches!(flag, "--help" | "-h")
}

fn operation(name: &str) -> bool {
    matches!(name, "init" | "tick" | "status" | "apply" | "deliver")
}

pub fn dispatch(command: &str, args: &[String]) -> Option<ExitCode> {
    let mut out = io::stdout().lock();
    let result = match (command, args) {
        ("--version" | "-V", []) => writeln!(out, "{VERSION}"),
        ("help" | "--help" | "-h", []) => index(out),
        ("help", [name]) if !is_help(name) => manual(out, name),
        (name, [flag]) if is_help(flag) => manual(out, name),
        ("help", [name, op]) if name == "delivery" && operation(op) => manual(out, name),
        ("delivery", [op, flag]) if operation(op) && is_help(flag) => manual(out, command),
        _ => return None,
    };
    Some(match result {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("{e}");
            ExitCode::FAILURE
        }
    })
}
