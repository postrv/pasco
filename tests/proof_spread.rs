use newlang::proof::spread::{
    Claim,
    Step::{Compare, Probe},
    propose, verify,
};
use newlang::proof::{MAX_STEPS, MAX_WIDTH, ProofError, RunError, VerifyFuel};
use newlang::spread::{Adaptive, Oblivious};
use newlang::{Fuel, OutOfFuel};

#[test]
fn local_claims_and_final_coverage_are_both_required() {
    let mut budget = VerifyFuel::new(100);
    let steps = [Compare(0, 1), Probe(0, 1)];
    let claims = [Claim { min: 2, max: 2 }, Claim { min: 0, max: 0 }];
    assert_eq!(propose::<2>(&steps).unwrap(), claims);
    for bad in [
        &claims[..1],
        &[
            Claim {
                min: usize::MAX,
                max: 2,
            },
            claims[1],
        ],
        &[claims[0]; 2],
    ] {
        assert_eq!(
            verify::<2, 10, Oblivious>(&steps, bad, &mut budget).unwrap_err(),
            ProofError::BadCertificate
        );
    }
    assert_eq!(
        verify::<3, 10, Adaptive>(&steps, &claims, &mut budget).unwrap_err(),
        ProofError::MissingExtrema
    );
    for step in [Compare(1, 1), Probe(1, 0), Probe(0, usize::MAX)] {
        assert_eq!(propose::<2>(&[step]), Err(ProofError::InvalidWire));
        assert_eq!(
            verify::<2, 10, Adaptive>(&[step], &claims[..1], &mut budget).unwrap_err(),
            ProofError::InvalidWire
        );
    }
}

#[test]
fn width_and_cost_are_checked_before_allocation() {
    let mut budget = VerifyFuel::new(1);
    assert_eq!(
        verify::<0, 1, Oblivious>(&[], &[], &mut budget).unwrap_err(),
        ProofError::InvalidWidth
    );
    assert_eq!(
        verify::<{ usize::MAX }, 1, Adaptive>(&[Compare(0, 1)], &[], &mut budget).unwrap_err(),
        ProofError::InvalidWidth
    );
    assert_eq!(
        propose::<{ MAX_WIDTH + 1 }>(&[]),
        Err(ProofError::InvalidWidth)
    );
    let long = vec![Compare(0, 1); MAX_STEPS + 1];
    assert_eq!(propose::<2>(&long), Err(ProofError::TooLarge));
    assert_eq!(
        verify::<2, 10, Adaptive>(&long, &[], &mut budget).unwrap_err(),
        ProofError::TooLarge
    );
    let claims = vec![Claim { min: 0, max: 0 }; MAX_STEPS + 1];
    assert_eq!(
        verify::<2, 10, Adaptive>(&[], &claims, &mut budget).unwrap_err(),
        ProofError::TooLarge
    );
    let one = verify::<1, 1, Oblivious>(&[], &[], &mut budget).unwrap();
    assert_eq!(one.run(&[65535], &mut Fuel::new(1)), Ok(false));
}

#[test]
fn zero_steps_still_require_fuel_to_copy_the_largest_input() {
    let fixed =
        verify::<MAX_WIDTH, 0, Oblivious>(&[], &[], &mut VerifyFuel::new(MAX_WIDTH)).unwrap();
    assert_eq!((fixed.min_work(), fixed.max_work()), (0, 0));
    assert_eq!((fixed.min_fuel(), fixed.max_fuel()), (MAX_WIDTH, MAX_WIDTH));
    let input = [0; MAX_WIDTH];
    for available in [0, MAX_WIDTH - 1] {
        let mut short = Fuel::new(available);
        assert_eq!(
            fixed.run(&input, &mut short),
            Err(RunError::Fuel(OutOfFuel {
                needed: MAX_WIDTH,
                available
            }))
        );
        assert_eq!(short.remaining(), available);
    }
    let mut exact = Fuel::new(MAX_WIDTH);
    assert_eq!(fixed.run(&input, &mut exact), Ok(true));
    assert_eq!(exact.remaining(), 0);
}

#[test]
fn the_largest_admitted_network_handles_both_extremes() {
    let last = MAX_WIDTH - 1;
    let mut steps: Vec<_> = (1..MAX_WIDTH)
        .map(|i| Compare(0, i))
        .chain((1..last).map(|i| Compare(i, last)))
        .collect();
    steps.resize(MAX_STEPS, Compare(0, last));
    let claims = propose::<MAX_WIDTH>(&steps).unwrap();
    let mut budget = VerifyFuel::new(MAX_WIDTH + MAX_STEPS);
    let fixed = verify::<MAX_WIDTH, 65535, Oblivious>(&steps, &claims, &mut budget).unwrap();
    let mut input = [1; MAX_WIDTH];
    input[0] = u16::MAX;
    input[last] = 0;
    let mut fuel = Fuel::new(MAX_WIDTH + MAX_STEPS);
    assert_eq!(fixed.run(&input, &mut fuel), Ok(true));
    assert_eq!(fuel.remaining(), 0);
}

#[test]
fn a_zero_threshold_always_exits_at_the_first_probe() {
    let steps = [Probe(0, 1), Compare(0, 1)];
    let claims = propose::<2>(&steps).unwrap();
    let mut budget = VerifyFuel::new(12);
    let zero = verify::<2, 0, Oblivious>(&steps, &claims, &mut budget).unwrap();
    assert_eq!((zero.min_work(), zero.max_work()), (1, 1));
    let mut exact = Fuel::new(3);
    assert_eq!(zero.run(&[3, 3], &mut exact), Ok(true));
    assert_eq!(exact.remaining(), 0);
    assert_eq!(
        verify::<2, 1, Oblivious>(&steps, &claims, &mut budget).unwrap_err(),
        ProofError::VariableWork
    );
    let public = verify::<2, 65535, Adaptive>(&steps, &claims, &mut budget).unwrap();
    assert_eq!((public.min_work(), public.max_work()), (1, 2));
    assert_eq!((public.min_fuel(), public.max_fuel()), (3, 4));
    let mut short = Fuel::new(1);
    assert_eq!(
        public.run(&[65535, 0], &mut short),
        Err(RunError::Fuel(OutOfFuel {
            needed: 2,
            available: 1
        }))
    );
    assert_eq!(short.remaining(), 1);
    let mut exact = Fuel::new(public.min_fuel());
    assert_eq!(public.run(&[65535, 0], &mut exact), Ok(true));
    assert_eq!(exact.remaining(), 0);
    let mut short = Fuel::new(public.min_fuel());
    assert_eq!(
        public.run(&[65535, 1], &mut short),
        Err(RunError::Fuel(OutOfFuel {
            needed: 1,
            available: 0
        }))
    );
    assert_eq!(short.remaining(), 0);
}

#[test]
fn zero_threshold_still_checks_the_claims_but_needs_no_extrema() {
    let steps = [Probe(0, 1)];
    let mut budget = VerifyFuel::new(10);
    let claims = propose::<4>(&steps).unwrap();
    let fixed = verify::<4, 0, Oblivious>(&steps, &claims, &mut budget).unwrap();
    assert_eq!(fixed.run(&[0; 4], &mut Fuel::new(5)), Ok(true));
    let forged = [Claim { min: 1, max: 1 }];
    assert_eq!(
        verify::<4, 0, Oblivious>(&steps, &forged, &mut budget).unwrap_err(),
        ProofError::BadCertificate
    );
    assert_eq!(budget.remaining(), 0);
}

#[test]
fn the_final_test_covers_both_orders_even_without_a_comparator() {
    let mut budget = VerifyFuel::new(2 + 2 * 5);
    let fixed = verify::<2, 10, Oblivious>(&[], &[], &mut budget).unwrap();
    for input in [[10, 0], [0, 10]] {
        assert_eq!(fixed.run(&input, &mut Fuel::new(2)), Ok(true));
    }
    assert_eq!(budget.remaining(), 0);
}

#[test]
fn extrema_in_separate_halves_need_a_cross_probe_and_a_second_charge() {
    let steps = [
        Compare(0, 1),
        Compare(2, 3),
        Compare(0, 2),
        Compare(1, 3),
        Probe(0, 3),
        Compare(4, 5),
        Compare(6, 7),
        Compare(4, 6),
        Compare(5, 7),
        Probe(4, 7),
        Probe(3, 4),
    ];
    let claims = propose::<8>(&steps).unwrap();
    let check = |fuel: &mut VerifyFuel| verify::<8, 10, Adaptive>(&steps, &claims, fuel);
    // The 19-unit scalar check succeeds but cannot prove the endpoints.
    // The eight pair rows need 8 × (16 + 11 + 1) = 224 further units.
    let mut short = VerifyFuel::new(242);
    assert_eq!(check(&mut short).unwrap_err(), ProofError::Exhausted);
    assert_eq!(short.remaining(), 223);
    let mut budget = VerifyFuel::new(243);
    let checked = check(&mut budget).unwrap();
    assert_eq!(budget.remaining(), 0);
    assert_eq!((checked.min_work(), checked.max_work()), (5, 11));
    for (input, flag, work) in [
        ([10, 6, 5, 6, 5, 1, 0, 5], true, 11), // only the cross probe fires
        ([9, 6, 5, 6, 5, 1, 0, 5], false, 11),
        ([0, 10, 5, 5, 5, 5, 5, 5], true, 5),
    ] {
        let mut fuel = Fuel::new(8 + 11);
        assert_eq!(checked.run(&input, &mut fuel), Ok(flag));
        assert_eq!(fuel.remaining(), 11 - work);
    }
    let mut budget = VerifyFuel::new(18 + 8 * 27);
    let missing = verify::<8, 10, Adaptive>(&steps[..10], &claims[..10], &mut budget);
    assert_eq!(missing.unwrap_err(), ProofError::MissingExtrema);
    assert_eq!(budget.remaining(), 0);
}

fn extrema16() -> Vec<newlang::proof::spread::Step> {
    (1..16)
        .map(|i| Compare(0, i))
        .chain((1..15).map(|i| Compare(i, 15)))
        .collect()
}

#[test]
fn sixteen_wires_charge_independent_checker_and_execution_budgets() {
    let steps = extrema16();
    let claims = propose::<16>(&steps).unwrap();
    let check = |budget: &mut VerifyFuel| verify::<16, 100, Oblivious>(&steps, &claims, budget);
    let mut short = VerifyFuel::new(44);
    assert_eq!(check(&mut short).unwrap_err(), ProofError::Exhausted);
    assert_eq!(short.remaining(), 44);
    let mut budget = VerifyFuel::new(45);
    let fixed = check(&mut budget).unwrap();
    assert_eq!(budget.remaining(), 0);
    let mut input = [100; 16];
    input[8] = 40;
    for (high, expected) in [(139, false), (140, true)] {
        input[2] = high;
        let mut short = Fuel::new(44);
        assert!(matches!(
            fixed.run(&input, &mut short),
            Err(RunError::Fuel(_))
        ));
        assert_eq!(short.remaining(), 44);
        assert_eq!(fixed.run(&input, &mut Fuel::new(45)), Ok(expected));
    }
}

#[test]
fn a_symbolic_proof_grants_no_read_or_publication_authority() {
    use newlang::farm::{Denied, Disclosure, Noticeboard, WeighIn};

    let steps = extrema16();
    let claims = propose::<16>(&steps).unwrap();
    let fixed = verify::<16, 10, Oblivious>(&steps, &claims, &mut VerifyFuel::new(45)).unwrap();
    let mut readings = [5; 16];
    readings[3] = 0;
    readings[11] = 10;
    let mut board = Noticeboard::default();
    let (private, owner) = WeighIn::try_owned(&readings, Disclosure::Private).unwrap();
    let (approved, stranger) = WeighIn::try_owned(&readings, board.disclosure()).unwrap();
    let mut short = Fuel::new(44);
    assert!(private.review_certified(&fixed, &mut short).is_err());
    assert_eq!(short.remaining(), 44);
    let review = private
        .review_certified(&fixed, &mut Fuel::new(45))
        .unwrap();
    assert_eq!(owner.read_review(&review), Some(true));
    assert_eq!(stranger.read_review(&review), None);
    assert_eq!(board.permit().post_review(&review), Err(Denied::Private));
    let review = approved
        .review_certified(&fixed, &mut Fuel::new(45))
        .unwrap();
    board.permit().post_review(&review).unwrap();
    assert_eq!(board.posted(), Some(true));
    assert_eq!(
        board.permit().post_review(&review),
        Err(Denied::AlreadyReleased)
    );
}

#[test]
fn unit_threshold_may_be_provable_by_equality_alone() {
    // Missing both 01 and 02 at K=1 implies all three values are equal.
    // The pair rule deliberately does not infer transitive equality.
    let steps = [Probe(0, 1)];
    let claims = propose::<3>(&steps).unwrap();
    assert_eq!(
        verify::<3, 1, Adaptive>(&steps, &claims, &mut VerifyFuel::new(28)).unwrap_err(),
        ProofError::MissingExtrema
    );
}

#[test]
fn every_short_three_wire_program_agrees_with_the_pair_criterion_at_two() {
    // A surviving pair at K=2 has a concrete representative with weights
    // 0 and 2 on its sources, and 1 on the other wire.
    let ops = [
        Compare(0, 1),
        Compare(0, 2),
        Compare(1, 2),
        Probe(0, 1),
        Probe(0, 2),
        Probe(1, 2),
    ];
    for len in 0..=4 {
        for mut code in 0..6usize.pow(len) {
            let program: Vec<_> = (0..len)
                .map(|_| {
                    let step = ops[code % 6];
                    code /= 6;
                    step
                })
                .collect();
            let correct = (0..27u16).all(|n| {
                let mut wires = [n % 3, (n / 3) % 3, n / 9];
                let expected = wires.contains(&0) && wires.contains(&2);
                for &step in &program {
                    match step {
                        Compare(i, j) if wires[i] > wires[j] => wires.swap(i, j),
                        Probe(i, j) if wires[i].abs_diff(wires[j]) >= 2 => return expected,
                        _ => {}
                    }
                }
                (wires[0].abs_diff(wires[2]) >= 2) == expected
            });
            let claims = propose::<3>(&program).unwrap();
            let result = verify::<3, 2, Adaptive>(&program, &claims, &mut VerifyFuel::new(100));
            assert_eq!(result.is_ok(), correct, "{program:?}");
        }
    }
}
