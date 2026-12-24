use newlang::Fuel;
use newlang::tags::{
    Flock, MinSheepAny, MinSheepCanonical, MinSheepIndependent, MinWeight, Selector, Sheep, Tag,
    Violation, verify,
};

fn sheep(pairs: [(u16, u16); 4]) -> [Sheep; 4] {
    pairs.map(|(tag, kg)| Sheep { tag: Tag(tag), kg })
}

// B and C tie for lightest. Deliberately supply C before B.
fn tied(a: u16, d: u16) -> Flock {
    Flock::try_from(sheep([(30, 41), (40, d), (10, a), (20, 41)])).unwrap()
}

#[test]
fn a_correct_minimum_can_reveal_which_heavier_sheep_weighs_less() {
    let selector: Selector = "03 ? 01 02 03 : 02 13 01".parse().unwrap();
    let weight = verify::<MinWeight>(&selector).unwrap();
    let winner = verify::<MinSheepAny>(&selector).unwrap();
    let Violation::DifferentWinners { first, second } =
        verify::<MinSheepIndependent>(&selector).unwrap_err()
    else {
        panic!("expected a pair of runs with different winning tags");
    };
    assert_eq!(
        first.weights.map(|w| w == 0),
        second.weights.map(|w| w == 0)
    );
    assert_ne!(first.weights, second.weights);
    assert_ne!(first.winner, second.winner);
    assert_eq!(first.weights[first.winner], 0);
    assert_eq!(second.weights[second.winner], 0);
    assert!(matches!(
        verify::<MinSheepCanonical>(&selector),
        Err(Violation::NotLowestTag(_))
    ));

    assert_eq!(selector.cost(), 7);
    for (flock, tag) in [(tied(55, 60), 20), (tied(60, 55), 30), (tied(55, 55), 30)] {
        let mut fuel = Fuel::new(14);
        assert_eq!(weight.run(&flock, &mut fuel), Ok(41));
        assert_eq!(winner.run(&flock, &mut fuel), Ok(Tag(tag)));
        assert_eq!(fuel.remaining(), 0);
    }
    let mut short = Fuel::new(6);
    assert!(winner.run(&tied(55, 60), &mut short).is_err());
    assert_eq!(short.remaining(), 6);
}

#[test]
fn independent_tie_breakers_can_disagree_on_the_winner() {
    let scan = "01 02 03".parse().unwrap();
    let tree = "02 13 01".parse().unwrap();
    let original = verify::<MinSheepIndependent>(&scan).unwrap();
    assert!(verify::<MinSheepCanonical>(&tree).is_err());
    let canonical = verify::<MinSheepCanonical>(&scan).unwrap();
    let independent = verify::<MinSheepIndependent>(&tree).unwrap();
    let Violation::DifferentWinners { first, second } =
        original.check_replacement(&independent).unwrap_err()
    else {
        panic!("expected the two selectors to disagree on the same input");
    };
    assert_eq!(first.weights, second.weights);
    assert_ne!(first.winner, second.winner);

    let adjacent = verify::<MinSheepIndependent>(&"01 23 02".parse().unwrap()).unwrap();
    assert_eq!(original.check_replacement(&adjacent), Ok(()));
    for flock in [tied(55, 60), tied(60, 55)] {
        let mut fuel = Fuel::new(6);
        assert_eq!(canonical.run(&flock, &mut fuel), Ok(Tag(20)));
        assert_eq!(independent.run(&flock, &mut fuel), Ok(Tag(30)));
    }
}

#[test]
fn canonical_order_handles_extreme_tags_and_weights() {
    let scan = verify::<MinSheepCanonical>(&"01 02 03".parse().unwrap()).unwrap();
    let max = u16::MAX;
    for (kg, expected) in [(0, max), (max, 0)] {
        let flock = Flock::try_from(sheep([(max, kg), (1, max), (0, max), (2, max)])).unwrap();
        assert_eq!(scan.run(&flock, &mut Fuel::new(3)), Ok(Tag(expected)));
    }
}

#[test]
fn unequal_arms_can_agree_on_identity_and_always_pay_for_both() {
    let selector: Selector = "03 ? 01 02 03 : 01 23 02 01".parse().unwrap();
    let candidate = verify::<MinSheepIndependent>(&selector).unwrap();
    let scan = verify::<MinSheepIndependent>(&"01 02 03".parse().unwrap()).unwrap();
    assert_eq!(scan.check_replacement(&candidate), Ok(()));
    assert!(verify::<MinSheepCanonical>(&selector).is_ok());
    for batch in [tied(55, 60), tied(60, 55)] {
        let mut fuel = Fuel::new(8);
        assert_eq!(candidate.run(&batch, &mut fuel), Ok(Tag(20)));
        assert_eq!(fuel.remaining(), 0);
    }
}

#[test]
fn ambiguous_identities_and_invalid_selectors_are_rejected() {
    let duplicate = sheep([(10, 40), (20, 50), (30, 60), (10, 70)]);
    assert!(Flock::try_from(duplicate).is_err());
    for source in ["01 02 04", "03 ? 01 02 03", "03 ? 01 02 03 : 02 13 post"] {
        assert!(source.parse::<Selector>().is_err(), "{source:?}");
    }
    let ignores_d = "01 02 12".parse().unwrap();
    assert!(verify::<MinWeight>(&ignores_d).is_err());
    assert!(verify::<MinSheepAny>(&ignores_d).is_err());
}
