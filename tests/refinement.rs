use newlang::tags::{
    Checked, Flock, MinSheepAny, MinSheepCanonical, MinSheepIndependent, MinWeight, Selector,
    Sheep, Tag, Violation, verify,
};
use newlang::{Fuel, Values};

fn flock(weights: Values) -> Flock {
    Flock::try_from(std::array::from_fn(|i| Sheep {
        tag: Tag(i as u16),
        kg: weights[i],
    }))
    .unwrap()
}

#[test]
fn refinement_preserves_the_selector_and_can_project_the_weight() {
    let scan = verify::<MinSheepCanonical>(&"01 02 03".parse().unwrap()).unwrap();
    let adjacent = verify::<MinSheepCanonical>(&"01 23 02".parse().unwrap()).unwrap();
    assert_eq!(scan.check_replacement(&adjacent), Ok(()));
    assert_eq!(scan.selector().depth(), 3);
    assert_eq!(adjacent.selector().depth(), 2);

    let independent: Checked<MinSheepIndependent> = scan.into();
    assert_eq!(independent.check_replacement(&adjacent.into()), Ok(()));
    let any: Checked<MinSheepAny> = independent.into();
    let batch = flock([55, 41, 41, 60]);
    let mut fuel = Fuel::new(6);
    assert_eq!(any.run(&batch, &mut fuel), Ok(Tag(1)));
    let weight: Checked<MinWeight> = any.into();
    assert_eq!(weight.run(&batch, &mut fuel), Ok(41));
    assert_eq!(weight.selector().depth(), 3);
    assert_eq!(fuel.remaining(), 0);
}

#[test]
fn arbitrary_ties_can_agree_on_every_binary_input_but_disagree_on_three_levels() {
    // On binary weights, the first arm wins only if wire zero is a minimum.
    // In that case both arms choose it.
    let choice = verify::<MinSheepAny>(&"03 ? 01 02 03 : 02 13 01".parse().unwrap()).unwrap();
    let tree = verify::<MinSheepAny>(&"02 13 01".parse().unwrap()).unwrap();
    let equivalent = verify::<MinSheepAny>(&"03 ? 01 23 02 : 13 02 01".parse().unwrap()).unwrap();
    assert_eq!(choice.check_replacement(&equivalent), Ok(()));
    for mask in 0..16u16 {
        let batch = flock(std::array::from_fn(|i| (mask >> i) & 1));
        let mut fuel = Fuel::new(10);
        let expected = tree.run(&batch, &mut fuel).unwrap();
        assert_eq!(choice.run(&batch, &mut fuel), Ok(expected));
    }
    let Err(Violation::DifferentWinners { first, second }) = choice.check_replacement(&tree) else {
        panic!("expected different tags on the same input");
    };
    assert_eq!(first.weights, second.weights);
    assert!(first.weights.contains(&2));
    assert_ne!(first.winner, second.winner);
    let weight: Checked<MinWeight> = choice.into();
    assert_eq!(weight.check_replacement(&tree.into()), Ok(()));
}

#[test]
fn choice_depth_counts_the_longest_path_and_a_selection() {
    for (source, expected) in [
        ("03 ? 01 02 03 : 02 13 01", 4),
        ("03 ? 02 13 01 : 01 02 03", 4),
        ("03 ? : ", 2),
    ] {
        let selector: Selector = source.parse().unwrap();
        assert_eq!(selector.depth(), expected);
    }
}
