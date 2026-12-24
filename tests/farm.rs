use newlang::farm::{Denied, Disclosure, Noticeboard, WeighIn};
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
            let mut assess = |high| {
                let sample = WeighIn::new([54, 50, high, 51], Disclosure::ReviewFlag);
                sample.assess(&program, &mut fuel).unwrap()
            };
            assert_eq!(board.permit().post(&assess(first)), Ok(()));
            assert_eq!(board.posted(), Some(expected));
            assert_eq!(
                board.permit().post(&assess(second)),
                Err(Denied::AlreadyPosted)
            );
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
    let sample = WeighIn::new([51, 47, 48, 59], Disclosure::ReviewFlag);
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
