//! Run with `cargo run --example tags` or append `-- 'your selector'`.

use newlang::Fuel;
use newlang::tags::{
    Flock, MinSheepAny, MinSheepCanonical, MinSheepIndependent, MinWeight, Selector, Sheep, Tag,
    Violation, verify,
};

const SCAN: &str = "01 02 03";
const TREE: &str = "02 13 01";
const CHOICE: &str = "03 ? 01 02 03 : 02 13 01";

fn flock(weights: [u16; 4]) -> Flock {
    Flock::try_from(std::array::from_fn(|i| Sheep {
        tag: Tag(10 * (i as u16 + 1)),
        kg: weights[i],
    }))
    .unwrap()
}

fn inspect(source: &str) -> Result<(), &'static str> {
    let selector = source.parse::<Selector>()?;
    let cost = selector.cost();
    println!("\n{source}  ({cost} comparisons per run)");
    let weight = match verify::<MinWeight>(&selector) {
        Ok(weight) => weight,
        Err(Violation::NotMinimum(case)) => {
            println!(
                "  Rejected. Weight ranks {:?} select wire {}, above the minimum.",
                case.weights, case.winner
            );
            return Ok(());
        }
        Err(_) => unreachable!("MinWeight checks only the weight"),
    };
    let any = verify::<MinSheepAny>(&selector).expect("the winner is an input record");
    for input in [[55, 41, 41, 60], [60, 41, 41, 55]] {
        let batch = flock(input);
        let kg = weight.run(&batch, &mut Fuel::new(cost)).unwrap();
        let Tag(tag) = any.run(&batch, &mut Fuel::new(cost)).unwrap();
        println!("  {input:?} → {kg} kg, tag {tag}");
    }
    let independent = verify::<MinSheepIndependent>(&selector);
    match independent {
        Ok(program) => {
            let scan = verify::<MinSheepIndependent>(&SCAN.parse()?).unwrap();
            println!("  Independent of other weights    yes");
            println!(
                "  Same winners as the scan        {}",
                yes(scan.check_replacement(&program).is_ok())
            );
        }
        Err(Violation::DifferentWinners { first, second }) => {
            println!("  Independent of other weights    no");
            println!(
                "  Rank witnesses                  {:?} → {}, {:?} → {}",
                first.weights, first.winner, second.weights, second.winner
            );
        }
        Err(_) => unreachable!("a minimum was already established"),
    }
    println!(
        "  Always chooses the lowest tag   {}",
        yes(verify::<MinSheepCanonical>(&selector).is_ok())
    );
    Ok(())
}

fn yes(value: bool) -> &'static str {
    if value { "yes" } else { "no" }
}

fn main() -> Result<(), &'static str> {
    println!("Weights in tag order [10, 20, 30, 40]. Only the heavier sheep change.");
    let custom = std::env::args().skip(1).collect::<Vec<_>>().join(" ");
    if custom.is_empty() {
        for plan in [SCAN, TREE, CHOICE] {
            inspect(plan)?;
        }
    } else {
        inspect(&custom)?;
    }
    Ok(())
}
