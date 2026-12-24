use newlang::Fuel;
use newlang::proof::spread::{
    Claim,
    Step::{Compare, Probe},
    propose, verify,
};
use newlang::proof::{ProofError, VerifyFuel};
use newlang::spread::{Adaptive, Oblivious};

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
        ProofError::SizeOverflow
    );
    let one = verify::<1, 1, Oblivious>(&[], &[], &mut budget).unwrap();
    assert_eq!(one.run([65535], &mut Fuel::new(0)), Ok(false));
}

#[test]
fn a_zero_threshold_always_exits_at_the_first_probe() {
    let steps = [Probe(0, 1), Compare(0, 1)];
    let claims = propose::<2>(&steps).unwrap();
    let mut budget = VerifyFuel::new(12);
    let zero = verify::<2, 0, Oblivious>(&steps, &claims, &mut budget).unwrap();
    assert_eq!((zero.min_work(), zero.max_work()), (1, 1));
    assert_eq!(zero.run([3, 3], &mut Fuel::new(1)), Ok(true));
    assert_eq!(
        verify::<2, 1, Oblivious>(&steps, &claims, &mut budget).unwrap_err(),
        ProofError::VariableWork
    );
    let public = verify::<2, 65535, Adaptive>(&steps, &claims, &mut budget).unwrap();
    assert_eq!((public.min_work(), public.max_work()), (1, 2));
    assert_eq!(public.run([65535, 0], &mut Fuel::new(1)), Ok(true));
    let mut short = Fuel::new(1);
    assert!(public.run([65535, 1], &mut short).is_err());
    assert_eq!(short.remaining(), 0);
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
        let mut short = Fuel::new(28);
        assert!(fixed.run(input, &mut short).is_err());
        assert_eq!(short.remaining(), 28);
        assert_eq!(fixed.run(input, &mut Fuel::new(29)), Ok(expected));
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
    let (private, owner) = WeighIn::owned(readings, Disclosure::Private);
    let (approved, stranger) = WeighIn::owned(readings, Disclosure::ReviewFlag);
    let mut short = Fuel::new(28);
    assert!(private.review_certified(&fixed, &mut short).is_err());
    assert_eq!(short.remaining(), 28);
    let mut board = Noticeboard::default();
    let review = private
        .review_certified(&fixed, &mut Fuel::new(29))
        .unwrap();
    assert_eq!(owner.read_review(&review), Some(true));
    assert_eq!(stranger.read_review(&review), None);
    assert_eq!(board.permit().post_review(&review), Err(Denied::Private));
    let review = approved
        .review_certified(&fixed, &mut Fuel::new(29))
        .unwrap();
    board.permit().post_review(&review).unwrap();
    assert_eq!(board.posted(), Some(true));
    assert_eq!(
        board.permit().post_review(&review),
        Err(Denied::AlreadyPosted)
    );
}
