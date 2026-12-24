//! Search a small public workload, then apply a different admission rule to
//! private batches. Run with `cargo run --example fuel`.
use newlang::farm::{Disclosure, Noticeboard, WeighIn};
use newlang::spread::{Adaptive, Checked, Oblivious, Program, PublicWorkload, Violation, verify};
use newlang::{Fuel, Values};

const FIXED: &str = "01 23 02 13";
const A: Values = [50, 60, 55, 55];
const B: Values = [55, 55, 50, 60];

// Compare the incumbent with each possible first probe. The verifier checks
// all inputs. Only the performance ranking uses these public frequencies.
fn search(workload: PublicWorkload<'_>) -> (String, Checked<Adaptive>, usize) {
    ["", "?01", "?02", "?03", "?12", "?13", "?23"]
        .into_iter()
        .map(|probe| {
            let source = format!("{probe} {FIXED}").trim().to_owned();
            let program = verify::<Adaptive>(&source.parse().unwrap()).unwrap();
            let total = workload
                .frequencies()
                .iter()
                .map(|&(input, count)| {
                    let mut fuel = Fuel::new(program.max_work());
                    program.run(input, &mut fuel).unwrap();
                    count * (program.max_work() - fuel.remaining())
                })
                .sum();
            (source, program, total)
        })
        .min_by_key(|(_, _, total)| *total)
        .unwrap()
}

fn main() {
    let workload = PublicWorkload::new(&[(A, 7), (B, 1)]);
    let (source, best, total) = search(workload);
    let fixed = verify::<Oblivious>(&FIXED.parse().unwrap()).unwrap();
    let count = workload.frequencies().iter().map(|(_, n)| n).sum::<usize>();
    println!("Public workload of {count} batches (7 A, 1 B)");
    println!(
        "  Fixed     {FIXED}      mean {}, worst {}",
        fixed.max_work(),
        fixed.max_work()
    );
    println!(
        "  Selected  {source}  mean {:.1}, worst {}",
        total as f64 / count as f64,
        best.max_work()
    );

    println!("\nSame flag, different public execution costs");
    for (label, input) in [("A", A), ("B", B)] {
        let mut fuel = Fuel::new(5);
        let flag = best.run(input, &mut fuel).unwrap();
        let short = match best.run(input, &mut Fuel::new(1)) {
            Ok(_) => "success",
            Err(_) => "out of fuel",
        };
        println!(
            "  {label} {input:?}  flag {flag}  left {}/5  with one unit {short}",
            fuel.remaining()
        );
    }

    let proposal: Program = source.parse().unwrap();
    let Err(Violation::VariableWork { shortest, longest }) = verify::<Oblivious>(&proposal) else {
        panic!("the selected adaptive plan should fail private admission");
    };
    println!(
        "\nPrivate admission rejected the proposal ({} to {} steps).",
        shortest.work, longest.work
    );
    let (batch, owner) = WeighIn::owned(B, Disclosure::Private);
    let review = batch.review(&fixed, &mut Fuel::new(4)).unwrap();
    let mut board = Noticeboard::default();
    println!(
        "  Fixed plan, matching owner reads {:?}",
        owner.read_review(&review)
    );
    println!("  Yard post {:?}", board.permit().post_review(&review));
}

#[test]
fn the_best_probe_depends_on_the_public_workload() {
    let (source, _, work) = search(PublicWorkload::new(&[(A, 7), (B, 1)]));
    assert_eq!((source.as_str(), work), ("?01 01 23 02 13", 12));
    assert_eq!(
        search(PublicWorkload::new(&[(A, 1), (B, 7)])).0,
        "?23 01 23 02 13"
    );
    assert_eq!(search(PublicWorkload::new(&[([55; 4], 1)])).0, FIXED);
}
