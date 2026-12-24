use super::spread::{
    Step,
    Step::{Compare, Probe},
    propose, verify,
};
use super::{ProofError, VerifyFuel};
use crate::Fuel;
use crate::spread::{self, Adaptive, Oblivious, Violation};

fn compare_with_oracle(steps: &[Step]) {
    let tokens: Vec<_> = steps
        .iter()
        .map(|step| match step {
            Compare(i, j) => format!("{i}{j}"),
            Probe(i, j) => format!("?{i}{j}"),
        })
        .collect();
    let program = tokens.join(" ").parse().unwrap();
    let oracle = spread::verify::<Adaptive>(&program).unwrap();
    let claims = propose::<4>(steps).unwrap();
    let mut budget = VerifyFuel::new(2 * (4 + steps.len()));
    let checked = verify::<4, 10, Adaptive>(steps, &claims, &mut budget).unwrap();
    assert_eq!(checked.min_work(), oracle.min_work());
    assert_eq!(checked.max_work(), oracle.max_work());

    let fixed = verify::<4, 10, Oblivious>(steps, &claims, &mut budget);
    match spread::verify::<Oblivious>(&program) {
        Ok(_) => assert!(fixed.is_ok()),
        Err(Violation::VariableWork { .. }) => {
            assert_eq!(fixed.as_ref().unwrap_err(), &ProofError::VariableWork)
        }
        Err(other) => panic!("{other:?}"),
    }
    let mut cases = 0;
    for input in spread::representatives() {
        let mut old = Fuel::new(steps.len());
        let mut new = Fuel::new(steps.len());
        let expected = oracle.run(input, &mut old).unwrap();
        assert_eq!(
            checked.run(&input, &mut new),
            Ok(expected),
            "{steps:?} on {input:?}"
        );
        assert_eq!(new.remaining(), old.remaining(), "{steps:?} on {input:?}");
        if let Ok(fixed) = &fixed {
            let mut fuel = Fuel::new(steps.len());
            assert_eq!(fixed.run(&input, &mut fuel), Ok(expected));
            assert_eq!(fuel.remaining(), old.remaining());
        }
        cases += 1;
    }
    assert_eq!(cases, 27_741);
}

#[test]
fn all_probe_pairs_before_between_and_after_the_two_layers() {
    let base = [Compare(0, 1), Compare(2, 3), Compare(0, 2), Compare(1, 3)];
    compare_with_oracle(&base);
    for position in [0, 2, 4] {
        for i in 0..4 {
            for j in i + 1..4 {
                let mut steps = base.to_vec();
                steps.insert(position, Probe(i, j));
                compare_with_oracle(&steps);
            }
        }
    }
}

#[test]
fn probes_can_cover_the_spread_without_placing_both_extrema() {
    let program = "01 23 ?01 ?23 ?12".parse().unwrap();
    spread::verify::<Adaptive>(&program).unwrap();
    let steps = [
        Compare(0, 1),
        Compare(2, 3),
        Probe(0, 1),
        Probe(2, 3),
        Probe(1, 2),
    ];
    let claims = propose::<4>(&steps).unwrap();
    let proof = verify::<4, 10, Adaptive>(&steps, &claims, &mut VerifyFuel::new(9));
    assert_eq!(proof.unwrap_err(), ProofError::MissingExtrema);
}
