use std::{env, process::ExitCode};

use newlang::farm::{Disclosure, Noticeboard, WeighIn};
use newlang::{Extrema4, Fuel, Plan, Sort4, Theory, Verified, optimize, verify};

const BASELINE: &str = "01 12 23 01 12 01";
const USAGE: &str = "Usage: newlang [search MAX_CHECKS | check PLAN | propose PLAN]";

fn baseline() -> Verified<Sort4> {
    verify(&BASELINE.parse().unwrap()).expect("the baseline sorts four values")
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

fn demo(limit: usize) {
    println!("Starting from {BASELINE}  (6 steps)");
    let sorted = improve("Sort4", baseline(), limit);
    let endpoints = improve("Extrema4", sorted.into(), limit);

    println!("\nChecking the selected Extrema4 plan against both contracts");
    inspect::<Sort4>("Sort4", endpoints.plan());
    inspect::<Extrema4>("Extrema4", endpoints.plan());
    weigh_in(&endpoints);
}

fn propose(plan: &Plan) {
    let mut endpoints: Verified<Extrema4> = baseline().into();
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
    weigh_in(&endpoints);
}

fn weigh_in(endpoints: &Verified<Extrema4>) {
    println!("\nPrivate weigh-in, four comparisons per batch");
    let sample = WeighIn::new([42, 65, 48, 57], Disclosure::ReviewFlag);
    let mut fuel = Fuel::new(4);
    if let Err(e) = sample.assess(&baseline().into(), &mut fuel) {
        println!(
            "  Baseline denied. Needs {} units, {} remain.",
            e.needed, e.available
        );
    }
    let Ok(finding) = sample.assess(endpoints, &mut fuel) else {
        println!("  Selected plan also exceeds the budget. Nothing posted.");
        return;
    };
    println!("  Selected plan ran. {} fuel left.", fuel.remaining());

    let mut board = Noticeboard::default();
    let private = WeighIn::new([54, 52, 63, 51], Disclosure::Private);
    let sealed = private.assess(endpoints, &mut Fuel::new(4)).unwrap();
    println!(
        "  Post a private result    {:?}",
        board.permit().post(&sealed)
    );
    board.permit().post(&finding).unwrap();
    println!("  Post the ≥10 kg flag     {}", board.posted().unwrap());
    println!(
        "  Post a second time       {:?}",
        board.permit().post(&finding)
    );
}

fn cli(args: &[String]) -> Result<(), &'static str> {
    match args {
        [] => demo(10_000),
        [cmd] if cmd == "--help" || cmd == "-h" => println!("{USAGE}"),
        [cmd, limit] if cmd == "search" => demo(
            limit
                .parse()
                .map_err(|_| "Expected a nonnegative number of checks.")?,
        ),
        [cmd, gates @ ..] if cmd == "check" => {
            let plan = gates.join(" ").parse::<Plan>()?;
            println!("Proposal costs {} comparisons", plan.cost());
            inspect::<Sort4>("Sort4", &plan);
            inspect::<Extrema4>("Extrema4", &plan);
        }
        [cmd, gates @ ..] if cmd == "propose" => propose(&gates.join(" ").parse()?),
        _ => return Err(USAGE),
    }
    Ok(())
}

fn main() -> ExitCode {
    match cli(&env::args().skip(1).collect::<Vec<_>>()) {
        Ok(()) => ExitCode::SUCCESS,
        Err(message) => {
            eprintln!("{message}");
            ExitCode::FAILURE
        }
    }
}
