use newlang::{Counterexample, Extrema4, Fuel, Plan, Sort4, Theory, Verified, optimize, verify};

fn baseline() -> Verified<Sort4> {
    verify(&"01 12 23 01 12 01".parse().unwrap()).unwrap()
}

#[test]
fn proposals_are_bounded_and_cannot_name_host_operations() {
    for source in [
        "41",
        "00",
        "10",
        "1",
        "01 post",
        "01 01 01 01 01 01 01",
        &" ".repeat(65),
    ] {
        assert!(source.parse::<Plan>().is_err(), "{source:?}");
    }
    let plan = "01 02 03 12 13 23".parse::<Plan>().unwrap();
    assert_eq!(plan.to_string().parse::<Plan>(), Ok(plan));
    assert!(verify::<Extrema4>(&"".parse().unwrap()).is_err());
}

#[test]
fn the_laws_rule_out_constant_outputs_and_lost_duplicates() {
    assert!(!Sort4::holds([0, 1, 1, 2], [0, 0, 1, 2]));
    assert!(!Extrema4::holds([1, 1, 1, 2], [0, 1, 1, 3]));
}

#[test]
fn the_middle_pair_only_matters_to_a_sort_client() {
    let plan = "01 23 02 13".parse().unwrap();
    assert!(verify::<Extrema4>(&plan).is_ok());
    assert_eq!(
        verify::<Sort4>(&plan).unwrap_err(),
        Counterexample {
            input: [0, 1, 0, 1],
            output: [0, 1, 0, 1],
        }
    );
}

#[test]
fn repeated_proposals_can_only_reduce_cost_under_the_same_contract() {
    let mut current: Verified<Extrema4> = baseline().into();
    let sort: Plan = "01 23 02 13 12".parse().unwrap();
    let endpoints: Plan = "01 23 02 13".parse().unwrap();
    assert_eq!(current.try_improve(&sort), Ok(true));
    assert_eq!(current.try_improve(&endpoints), Ok(true));
    assert!(current.try_improve(&"01".parse().unwrap()).is_err());
    assert_eq!(current.try_improve(&sort), Ok(false));
    assert_eq!(current.try_improve(&endpoints), Ok(false));
    assert_eq!(current.plan(), &endpoints);
}

#[test]
fn search_is_bounded_and_keeps_the_checked_fallback() {
    for limit in [0, 1, 449] {
        let partial = optimize::<Extrema4>(baseline().into(), limit);
        assert!(!partial.optimal);
        assert_eq!(partial.checked, limit);
        assert_eq!(partial.best.plan(), baseline().plan());
    }
    let found = optimize::<Extrema4>(baseline().into(), 450);
    assert!(found.optimal);
    assert_eq!(found.checked, 450);
    assert_eq!(found.best.plan().cost(), 4);

    // All plans of length 0 to 3 have been ruled out after 1 + 6 + 36 + 216 checks.
    let rechecked = optimize(found.best, 259);
    assert!(rechecked.optimal);
    assert_eq!(rechecked.checked, 259);
    assert_eq!(rechecked.best.plan().cost(), 4);
}

#[test]
fn optimized_programs_agree_with_the_standard_library_on_every_order_and_tie() {
    let sorted = optimize(baseline(), 10_000);
    assert!(sorted.optimal);
    assert_eq!(sorted.best.plan().cost(), 5);
    let endpoints = optimize::<Extrema4>(baseline().into(), 10_000).best;
    let original: Verified<Extrema4> = baseline().into();

    // Four distinct levels suffice to exercise every weak order on four wires.
    let levels = [0, 1, 42, u16::MAX];
    for n in 0..256usize {
        let input = std::array::from_fn(|i| levels[(n >> (2 * i)) & 3]);
        let mut expected = input;
        expected.sort();
        let mut fuel = Fuel::new(5 + 6 + 4);
        assert_eq!(sorted.best.run(input, &mut fuel), Ok(expected));
        for program in [&original, &endpoints] {
            assert_eq!(
                program.run(input, &mut fuel),
                Ok((expected[0], expected[3]))
            );
        }
        assert_eq!(fuel.remaining(), 0);
    }
}
