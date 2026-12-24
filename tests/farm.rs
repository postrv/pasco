use newlang::evolution::{CostImprovement, ProofService};
use newlang::farm::{Denied, Disclosure, Noticeboard, PrivateFlock, WeighIn};
use newlang::proof::{MAX_WIDTH, Merge, ProofError, VerifyFuel};
use newlang::tags::{Flock, MinSheepIndependent, Sheep, Tag};
use newlang::{Extrema4, Fuel, OutOfFuel, Verified, verify};

fn extrema(gates: &str) -> Verified<Extrema4> {
    verify(&gates.parse().unwrap()).unwrap()
}

#[test]
fn both_plans_publish_the_same_inclusive_threshold_and_fill_the_slot() {
    for program in [extrema("01 23 02 13"), extrema("01 23 02 13 12")] {
        for (first, second, expected) in [(59, 60, false), (60, 59, true)] {
            let mut board = Noticeboard::default();
            let mut fuel = Fuel::new(10);
            let disclosure = board.disclosure();
            let mut assess = |high| {
                let sample = WeighIn::new([54, 50, high, 51], disclosure.clone());
                sample.assess(&program, &mut fuel).unwrap()
            };
            assert_eq!(board.permit().post(&assess(first)), Ok(()));
            assert_eq!(board.posted(), Some(expected));
            let blocked = assess(second);
            // Refusing a different batch must leave its release unused.
            for _ in 0..2 {
                assert_eq!(board.permit().post(&blocked), Err(Denied::AlreadyPosted));
            }
            assert_eq!(board.posted(), Some(expected));
        }
    }
}

#[test]
fn private_findings_stay_private_even_with_a_fresh_permit() {
    let program = extrema("01 23 02 13");
    let mut board = Noticeboard::default();
    let mut fuel = Fuel::new(8);
    for high in [50, 65] {
        let sample = WeighIn::new([50, 50, 50, high], Disclosure::Private);
        let finding = sample.assess(&program, &mut fuel).unwrap();
        assert_eq!(board.permit().post(&finding), Err(Denied::Private));
        assert_eq!(board.posted(), None);
    }
    assert_eq!(fuel.remaining(), 0);
}

#[test]
fn an_unaffordable_plan_leaves_the_budget_for_a_cheaper_replacement() {
    let sample = WeighIn::new([51, 47, 48, 59], Disclosure::Private);
    let mut fuel = Fuel::new(4);
    assert_eq!(
        sample.assess(&extrema("01 23 02 13 12"), &mut fuel).err(),
        Some(OutOfFuel {
            needed: 5,
            available: 4,
        })
    );
    assert_eq!(fuel.remaining(), 4);
    sample.assess(&extrema("01 23 02 13"), &mut fuel).unwrap();
    assert_eq!(fuel.remaining(), 0);
}

#[test]
fn the_destination_is_the_board_itself_and_survives_a_move() {
    let board = Noticeboard::default();
    let batch = WeighIn::new([50, 61, 51, 49], board.disclosure());
    let mut destination = board;
    let mut other = Noticeboard::default();
    let finding = batch
        .assess(&extrema("01 23 02 13"), &mut Fuel::new(4))
        .unwrap();
    assert_eq!(other.permit().post(&finding), Err(Denied::WrongBoard));
    assert_eq!(other.posted(), None);
    assert_eq!(destination.permit().post(&finding), Ok(()));
    assert_eq!(destination.posted(), Some(true));
    assert_eq!(other.permit().post(&finding), Err(Denied::WrongBoard));
    assert_eq!(other.posted(), None);
}

#[test]
fn generic_batches_require_a_supported_width() {
    assert!(matches!(
        WeighIn::try_new(&[], Disclosure::Private),
        Err(ProofError::InvalidWidth)
    ));
    assert!(matches!(
        WeighIn::try_owned(&[0; MAX_WIDTH + 1], Disclosure::Private),
        Err(ProofError::InvalidWidth)
    ));
    assert!(WeighIn::try_new(&[0; MAX_WIDTH], Disclosure::Private).is_ok());
}

#[test]
fn only_the_key_for_this_flock_can_read_its_selected_tag() {
    let service = ProofService::<MinSheepIndependent, 4>::deploy(
        &[Merge(0, 1), Merge(2, 3), Merge(0, 2)],
        3,
        CostImprovement::Pareto,
        &mut VerifyFuel::new(7),
    )
    .unwrap();
    let sheep =
        [(30, 41), (20, 41), (10, 55), (40, 60)].map(|(tag, kg)| Sheep { tag: Tag(tag), kg });
    let (private, owner) = PrivateFlock::owned(Flock::try_from(&sheep).unwrap());
    let (_, stranger) = PrivateFlock::owned(Flock::try_from(&sheep).unwrap());
    let mut short = Fuel::new(2);
    assert!(private.select(&service, &mut short).is_err());
    assert_eq!(short.remaining(), 2);
    let selected = private.select(&service, &mut Fuel::new(3)).unwrap();
    assert_eq!(owner.read_selection(&selected), Some(Tag(20)));
    assert_eq!(stranger.read_selection(&selected), None);
}
