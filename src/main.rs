#![cfg_attr(
    not(test),
    deny(
        clippy::indexing_slicing,
        clippy::unwrap_used,
        clippy::expect_used,
        clippy::panic
    )
)]

mod cli;

use std::{env, process::ExitCode};

use pasco::farm::{Disclosure, Noticeboard, WeighIn};
use pasco::{Extrema4, Fuel, Plan, Sort4, Theory, Verified, optimize, verify};

const BASELINE: &str = "01 12 23 01 12 01";
const USAGE: &str = "Usage: pasco [search MAX_CHECKS | check PLAN | propose PLAN]
       pasco diff [--against] BASE.pasco CANDIDATE.pasco [--json]
       pasco diff --law LAW --impl IMPL [--json]
       pasco monitor --law LAW --strategy FILE [--max-states N] [--max-edges N]
                     [--max-bytes N] [--max-witness N] [--json]
       pasco compose --law LAW --strategy FILE --plan FILE --expect-plan HEX
                     --effects FILE --expect-effects HEX [monitor limits] --json
       pasco compete --law LAW --baseline FILE --trial FILE --expect-trial HEX
                     --train FILE --holdout FILE (--strategy FILE | --sandbox WASM)...
                     [--out NEW.strategy.pasco] [--json]
       pasco delivery init|tick|status|apply|deliver --law LAW --plan PLAN --expect-plan HEX
                      --effects FILE --expect-effects HEX --root DIR
                      [--strategy FILE [--expect-controller HEX] [monitor limits]] --json
       pasco shadow --law LAW --strategy FILE --plan PLAN --expect-plan HEX
                    --expect-monitor HEX [--swap INDEX FILE]... --jsonl
       pasco cases LAW [--recipient NAME] [--impl FILE] [--limit N] (--jsonl | --mutations)
       pasco theories LAW [--cert NAME --out NEW.pdc]
       pasco certify --law LAW --impl IMPL --out NEW.pdc
       pasco owner LAW --out NEW.pdo
       pasco plan --law LAW --impl IMPL --out NEW.pdp
       pasco verify-plan --law LAW --plan PLAN.pdp --expect-plan HEX
       pasco run LAW --plan PLAN.pdp --expect-plan HEX --batch READINGS...
       pasco evolve LAW [--logbook FILE [--expect-head HEX]] [--attempts N]
                    [--verify-total N] [--timeout-ms N] [--impl IMPL | --proposer COMMAND [ARGS...]]
       pasco rollback LAW --logbook FILE [--expect-head HEX]
       pasco verify LAW --logbook FILE [--expect-head HEX] [--out NEW.pdc]
       pasco run LAW [--impl IMPL | --logbook FILE [--expect-head HEX]] --batch READINGS...
       pasco check FILE.pasco
       pasco run FILE.pasco [--logbook FILE] --batch WEIGHTS...  (or --batch - for stdin)
       pasco evolve FILE.pasco [--attempts N] [--verify-total N] [--timeout-ms N]
                    [--batch -] [--ledger FILE] [--logbook FILE]
                    [--sandbox MODULE.wasm | --proposer builtin|COMMAND [ARGS...]]
       pasco emit FILE.pasco [--logbook FILE] --wasm FILE [--scalar]
       pasco bench FILE.pasco --logbook FILE [--iterations N] [--wasm [--scalar]]
       pasco verify FILE.pasco --logbook FILE
       pasco rollback FILE.pasco --logbook FILE
       pasco proposer | selection-proposer";

fn baseline() -> Result<Verified<Sort4>, &'static str> {
    verify(&BASELINE.parse()?).map_err(|_| "The built-in baseline failed verification.")
}

fn inspect<T: Theory>(name: &str, plan: &Plan) {
    match verify::<T>(plan) {
        Ok(_) => println!("  {name:<9} verified on all 16 binary inputs"),
        Err(witness) => println!(
            "  {name:<9} rejected on {:?} → {:?}",
            witness.input, witness.output
        ),
    }
}

fn improve<T: Theory>(name: &str, start: Verified<T>, limit: usize) -> Verified<T> {
    let search = optimize(start, limit);
    let plan = search.best.plan();
    let status = if search.optimal {
        "minimum reached"
    } else {
        "check limit reached, kept baseline"
    };
    println!(
        "  {name:<9} {plan}  ({} steps, {} checked, {status})",
        plan.cost(),
        search.checked
    );
    search.best
}

fn demo(limit: usize) -> Result<(), &'static str> {
    println!("Starting from {BASELINE}  (6 steps)");
    let sorted = improve("Sort4", baseline()?, limit);
    let endpoints = improve("Extrema4", sorted.into(), limit);

    println!("\nChecking the selected Extrema4 plan against both contracts");
    inspect::<Sort4>("Sort4", endpoints.plan());
    inspect::<Extrema4>("Extrema4", endpoints.plan());
    weigh_in(&endpoints)
}

fn propose(plan: &Plan) -> Result<(), &'static str> {
    let mut endpoints: Verified<Extrema4> = baseline()?.into();
    println!("One proposal for Extrema4");
    match endpoints.try_improve(plan) {
        Ok(true) => println!("  Verified and cheaper. Replaced the baseline."),
        Ok(false) => println!("  Verified with no cost improvement. Kept the baseline."),
        Err(witness) => println!(
            "  Rejected on {:?} → {:?}. Kept the baseline.",
            witness.input, witness.output
        ),
    }
    println!(
        "  Selected {}  ({} steps)",
        endpoints.plan(),
        endpoints.plan().cost()
    );
    weigh_in(&endpoints)
}

fn weigh_in(endpoints: &Verified<Extrema4>) -> Result<(), &'static str> {
    println!("\nPrivate weigh-in, four comparisons per batch");
    let mut board = Noticeboard::default();
    let sample = WeighIn::new([42, 65, 48, 57], board.disclosure());
    let mut fuel = Fuel::new(4);
    if let Err(e) = sample.assess(&baseline()?.into(), &mut fuel) {
        println!(
            "  Baseline denied. Needs {} units, {} remain.",
            e.needed, e.available
        );
    }
    let Ok(finding) = sample.assess(endpoints, &mut fuel) else {
        println!("  Selected plan also exceeds the budget. Nothing posted.");
        return Ok(());
    };
    println!("  Selected plan ran. {} fuel left.", fuel.remaining());

    let private = WeighIn::new([54, 52, 63, 51], Disclosure::Private);
    let sealed = private
        .assess(endpoints, &mut Fuel::new(4))
        .map_err(|_| "The private batch exceeded the execution budget.")?;
    println!(
        "  Post a private result    {:?}",
        board.permit().post(&sealed)
    );
    board
        .permit()
        .post(&finding)
        .map_err(|_| "The board refused the approved flag.")?;
    let flag = board.posted().ok_or("The board did not record the flag.")?;
    println!("  Post the ≥10 kg flag     {flag}");
    println!(
        "  Post a second time       {:?}",
        board.permit().post(&finding)
    );
    Ok(())
}

fn legacy(args: &[String]) -> Result<(), &'static str> {
    match args {
        [] => demo(10_000)?,
        [cmd] if cmd == "--help" || cmd == "-h" => println!("{USAGE}"),
        [cmd, limit] if cmd == "search" => demo(
            limit
                .parse()
                .map_err(|_| "Expected a nonnegative number of checks.")?,
        )?,
        [cmd, gates @ ..] if cmd == "check" => {
            let plan = gates.join(" ").parse::<Plan>()?;
            println!("Proposal costs {} comparisons", plan.cost());
            inspect::<Sort4>("Sort4", &plan);
            inspect::<Extrema4>("Extrema4", &plan);
        }
        [cmd, gates @ ..] if cmd == "propose" => propose(&gates.join(" ").parse()?)?,
        _ => return Err(USAGE),
    }
    Ok(())
}

fn cli(args: &[String]) -> Result<(), String> {
    match args {
        [cmd, tail @ ..] if cmd == "shadow" => cli::decisions::shadow(tail),
        [cmd, tail @ ..] if cmd == "cases" => cli::cases(tail),
        [cmd, tail @ ..] if cmd == "theories" => cli::decisions::theories(tail),
        [cmd, tail @ ..] if cmd == "owner" => cli::decisions::owner(tail),
        [cmd, tail @ ..] if cmd == "plan" => cli::decisions::plan(tail),
        [cmd, tail @ ..] if cmd == "verify-plan" => cli::decisions::verify_plan(tail),
        [cmd, tail @ ..] if cmd == "certify" => cli::decisions::certify(tail),
        [cmd, path] if cmd == "check" && path.ends_with(".pasco") => cli::check(path),
        [cmd, path, tail @ ..] if cmd == "run" => cli::run(path, tail),
        [cmd, path, flag, book, rest @ ..]
            if matches!(cmd.as_str(), "verify" | "rollback") && flag == "--logbook" =>
        {
            cli::audit(path, book, cmd == "rollback", rest)
        }
        [cmd, path, args @ ..] if matches!(cmd.as_str(), "emit" | "bench") => {
            cli::kernels(cmd, path, args)
        }
        [cmd, path, tail @ ..] if cmd == "evolve" => cli::evolve(path, tail),
        [cmd] if cmd == "selection-proposer" => {
            pasco::selection_protocol::serve(std::io::stdin().lock(), std::io::stdout().lock())
                .map_err(|e| format!("Selection protocol error: {e}"))
        }
        [cmd] if cmd == "proposer" => {
            pasco::protocol::serve(std::io::stdin().lock(), std::io::stdout().lock())
                .map_err(|e| format!("Proposer protocol error: {e}"))
        }
        _ => legacy(args).map_err(String::from),
    }
}

fn main() -> ExitCode {
    let args = env::args_os()
        .skip(1)
        .map(|arg| arg.into_string().map_err(|_| "Expected UTF-8 arguments."))
        .collect::<Result<Vec<_>, _>>();
    if let Ok(args) = &args
        && let [cmd, tail @ ..] = args.as_slice()
    {
        match cmd.as_str() {
            "diff" => return cli::review(tail),
            "delivery" => return cli::decisions::delivery(tail),
            "compose" => return cli::decisions::compose(tail),
            "compete" => return cli::decisions::compete(tail),
            "monitor" => return cli::decisions::monitor(tail),
            _ => (),
        }
    }
    match args.map_err(String::from).and_then(|args| cli(&args)) {
        Ok(()) => ExitCode::SUCCESS,
        Err(message) => {
            eprintln!("{message}");
            ExitCode::FAILURE
        }
    }
}
