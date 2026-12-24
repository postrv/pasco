use newlang::farm::{Denied, Disclosure, Noticeboard, WeighIn};
use newlang::spread::{Adaptive, Checked, Oblivious, Program, verify};
use newlang::{Extrema4, Fuel, Values};

const EARLY: Values = [50, 60, 55, 55];
const LATE: Values = [55, 55, 50, 60];
const EXTREMA: &str = "01 23 02 13";

#[test]
fn the_same_flag_can_have_different_costs_and_admission() {
    let program = "?01 01 23 02 13".parse().unwrap();
    let adaptive = verify::<Adaptive>(&program).unwrap();
    assert_eq!((adaptive.min_work(), adaptive.max_work()), (1, 5));
    assert!(verify::<Oblivious>(&program).is_err());

    for (batch, spent) in [(EARLY, 1), (LATE, 5)] {
        let mut fuel = Fuel::new(5);
        assert_eq!(adaptive.run(batch, &mut fuel), Ok(true));
        assert_eq!(fuel.remaining(), 5 - spent);
    }
    assert_eq!(adaptive.run(EARLY, &mut Fuel::new(1)), Ok(true));
    let mut short = Fuel::new(1);
    assert!(adaptive.run(LATE, &mut short).is_err());
    assert_eq!(short.remaining(), 0);
}

#[test]
fn probes_read_current_wires_and_can_replace_part_of_the_network() {
    // After sorting each pair, the four possible low/high pairs are 01, 23,
    // 12 and the implicit final 03. Only the new 12 has a gap of ten here.
    let pairs = verify::<Adaptive>(&"01 23 ?01 ?23 ?12".parse().unwrap()).unwrap();
    assert_eq!((pairs.min_work(), pairs.max_work()), (3, 5));
    assert_eq!(pairs.run([10, 5, 5, 0], &mut Fuel::new(5)), Ok(true));
}

#[test]
fn a_final_probe_has_constant_work_and_reserves_it_up_front() {
    let program = "01 23 02 13 ?03".parse().unwrap();
    let fixed = verify::<Oblivious>(&program).unwrap();
    assert_eq!((fixed.min_work(), fixed.max_work()), (5, 5));
    let max = u16::MAX;
    for (batch, flag) in [
        ([max; 4], false),
        ([max, max - 9, max, max], false),
        ([max, max - 10, max, max], true),
        ([max, 0, 0, max], true),
    ] {
        let mut short = Fuel::new(4);
        assert!(fixed.run(batch, &mut short).is_err());
        assert_eq!(short.remaining(), 4);
        let mut fuel = Fuel::new(5);
        assert_eq!(fixed.run(batch, &mut fuel), Ok(flag));
        assert_eq!(fuel.remaining(), 0);
    }
}

#[test]
fn syntax_and_correctness_are_distinct_checks() {
    for source in ["?04", "?11", "01 post", "01 01 01 01 01 01 01 01 01"] {
        assert!(source.parse::<Program>().is_err(), "{source}");
    }
    // On [5, 10, 0, 0] the probe misses and the maximum stays on wire 1.
    let incomplete = "?01 01 23 02".parse().unwrap();
    assert!(verify::<Adaptive>(&incomplete).is_err());
    assert!(verify::<Oblivious>(&incomplete).is_err());
}

fn fixed_review() -> Checked<Oblivious> {
    verify(&EXTREMA.parse().unwrap()).unwrap()
}

#[test]
fn only_the_matching_owner_can_read_a_private_result() {
    let extrema = newlang::verify::<Extrema4>(&EXTREMA.parse().unwrap()).unwrap();
    let (batch, owner) = WeighIn::owned(EARLY, Disclosure::Private);
    let (_, stranger) = WeighIn::owned(EARLY, Disclosure::Private);
    let mut fuel = Fuel::new(8);
    let finding = batch.assess(&extrema, &mut fuel).unwrap();
    let review = batch.review(&fixed_review(), &mut fuel).unwrap();
    assert_eq!(owner.read(&finding), Some((50, 60)));
    assert_eq!(owner.read_review(&review), Some(true));
    assert_eq!(stranger.read(&finding), None);
    assert_eq!(stranger.read_review(&review), None);
    let mut board = Noticeboard::default();
    assert_eq!(board.permit().post_review(&review), Err(Denied::Private));
    assert_eq!(board.permit().post(&finding), Err(Denied::Private));
    assert_eq!(board.posted(), None);
}

#[test]
fn one_batch_shares_one_release_across_all_results_even_for_false() {
    use newlang::proof::{
        VerifyFuel,
        spread::{self, Step::Compare},
    };
    let steps = [Compare(0, 1), Compare(2, 3), Compare(0, 2), Compare(1, 3)];
    let claims = spread::propose::<4>(&steps).unwrap();
    let certified =
        spread::verify::<4, 10, Oblivious>(&steps, &claims, &mut VerifyFuel::new(8)).unwrap();
    let extrema = newlang::verify::<Extrema4>(&EXTREMA.parse().unwrap()).unwrap();
    let fixed = fixed_review();
    for (values, expected) in [(EARLY, true), ([50, 59, 55, 55], false)] {
        for review_first in [true, false] {
            let mut board = Noticeboard::default();
            let mut other = Noticeboard::default();
            let (batch, owner) = WeighIn::owned(values, board.disclosure());
            let mut fuel = Fuel::new(12);
            let review = batch.review(&fixed, &mut fuel).unwrap();
            let finding = batch.assess(&extrema, &mut fuel).unwrap();
            assert_eq!(other.permit().post_review(&review), Err(Denied::WrongBoard));
            if review_first {
                assert_eq!(board.permit().post_review(&review), Ok(()));
                assert_eq!(board.permit().post(&finding), Err(Denied::AlreadyReleased));
            } else {
                assert_eq!(board.permit().post(&finding), Ok(()));
                assert_eq!(
                    board.permit().post_review(&review),
                    Err(Denied::AlreadyReleased)
                );
            }
            // A new result from a different checker still belongs to this batch.
            let fresh = batch.review_certified(&certified, &mut fuel).unwrap();
            assert_eq!(
                board.permit().post_review(&fresh),
                Err(Denied::AlreadyReleased)
            );
            assert_eq!(other.permit().post_review(&fresh), Err(Denied::WrongBoard));
            assert_eq!(other.posted(), None);
            assert_eq!(board.posted(), Some(expected));
            assert_eq!(owner.read_review(&fresh), Some(expected));
        }
    }
}
