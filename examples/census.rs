//! At exactly three comparisons, which tie policies permit a two-layer network?
use newlang::tags::{Checked, MinSheepIndependent, Selector, verify};

const GATES: [&str; 6] = ["01", "02", "03", "12", "13", "23"];
const N: usize = GATES.len();
const TOTAL: usize = N * N * N;

struct Group {
    representative: Checked<MinSheepIndependent>,
    members: usize,
    best: (usize, String),
}

fn census() -> Vec<Group> {
    let mut groups: Vec<Group> = Vec::new();
    for n in 0..TOTAL {
        let source = [n / N / N, n / N % N, n % N].map(|i| GATES[i]).join(" ");
        let selector: Selector = source.parse().unwrap();
        let Ok(candidate) = verify::<MinSheepIndependent>(&selector) else {
            continue;
        };
        let best = (selector.depth(), source);
        if let Some(group) = groups
            .iter_mut()
            .find(|g| g.representative.check_replacement(&candidate).is_ok())
        {
            group.members += 1;
            if best < group.best {
                group.best = best;
            }
        } else {
            groups.push(Group {
                representative: candidate,
                members: 1,
                best,
            });
        }
    }
    groups
}

fn totals(groups: &[Group]) -> (usize, usize, usize) {
    let valid = groups.iter().map(|g| g.members).sum();
    let parallel = groups.iter().filter(|g| g.best.0 == 2).count();
    (valid, groups.len(), parallel)
}

fn main() {
    let groups = census();
    let (valid, policies, parallel) = totals(&groups);
    println!(
        "{valid} of {TOTAL} networks verified. {parallel} of {policies} policies fit two layers."
    );
    println!("Best plan  Depth  Members");
    for group in groups {
        let (depth, source) = group.best;
        println!("{source}   {depth:>5}  {:>7}", group.members);
    }
}

#[test]
fn three_comparison_policy_counts() {
    assert_eq!(totals(&census()), (18, 6, 3));
}
