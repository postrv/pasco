use newlang::Fuel;
use newlang::evolution::{
    And, AnyVerified, CostImprovement, ExactObservational, MaxWorkGrowth, Rejected, Service,
};
use newlang::tags::{Flock, MinSheepIndependent, Selector, Sheep, Tag};

fn selector(source: &str) -> Selector {
    source.parse().unwrap()
}

fn tie() -> Flock {
    Flock::try_from(
        [(10, 55), (20, 41), (30, 41), (40, 60)].map(|(tag, kg)| Sheep { tag: Tag(tag), kg }),
    )
    .unwrap()
}

#[test]
fn a_shallower_tree_can_still_change_the_winner() {
    let scan = selector("01 02 03");
    let crossed = selector("02 13 01");
    let mut open = Service::<MinSheepIndependent, _>::deploy(&scan, 3, AnyVerified).unwrap();
    open.try_upgrade(&crossed).unwrap();
    assert_eq!(open.run(&tie(), &mut Fuel::new(3)), Ok(Tag(30)));

    let rule = And(ExactObservational, CostImprovement::Depth);
    let mut strict = Service::<MinSheepIndependent, _>::deploy(&scan, 3, rule).unwrap();
    for proposal in [&crossed, &scan] {
        assert!(matches!(
            strict.auto_upgrade().try_upgrade(proposal),
            Err(Rejected::Step(_))
        ));
    }
    assert_eq!(strict.cost().depth, 3);
    strict
        .auto_upgrade()
        .try_upgrade(&selector("01 23 02"))
        .unwrap();
    assert_eq!(strict.cost().depth, 2);
    assert_eq!(strict.epoch(), 0);
    assert_eq!(strict.run(&tie(), &mut Fuel::new(3)), Ok(Tag(20)));
}

#[test]
fn neither_upgrade_nor_migration_can_bypass_admission() {
    let scan = selector("01 02 03");
    let mut service = Service::<MinSheepIndependent, _>::deploy(&scan, 3, AnyVerified).unwrap();
    let mut attempts = |proposal: &Selector| {
        [
            service.try_upgrade(proposal),
            service.auto_upgrade().try_upgrade(proposal),
            service.authorize_migration(proposal).map(|_| ()),
        ]
    };
    for result in attempts(&selector("01")) {
        assert!(matches!(result, Err(Rejected::Invalid(_))));
    }
    for result in attempts(&selector("02 13 01 01")) {
        assert!(matches!(result, Err(Rejected::WorkLimit { .. })));
    }
    assert_eq!(service.epoch(), 0);
    assert_eq!(service.cost().work, 3);
    assert_eq!(service.run(&tie(), &mut Fuel::new(3)), Ok(Tag(20)));
}

#[test]
fn only_committing_a_migration_changes_the_anchor() {
    let scan = selector("01 02 03");
    let crossed = selector("02 13 01");
    let mut service = Service::<MinSheepIndependent, _, _>::with_anchor(
        &scan,
        3,
        AnyVerified,
        ExactObservational,
    )
    .unwrap();
    {
        let _unused = service.authorize_migration(&crossed).unwrap();
    }
    assert_eq!(service.epoch(), 0);
    assert_eq!(service.run(&tie(), &mut Fuel::new(3)), Ok(Tag(20)));
    assert!(matches!(
        service.try_upgrade(&crossed),
        Err(Rejected::Anchor(_))
    ));

    service.authorize_migration(&crossed).unwrap().commit();
    assert_eq!(service.epoch(), 1);
    assert_eq!(service.run(&tie(), &mut Fuel::new(3)), Ok(Tag(30)));
    service.try_upgrade(&selector("13 02 01")).unwrap();
    assert!(matches!(
        service.try_upgrade(&scan),
        Err(Rejected::Anchor(_))
    ));
    assert_eq!(service.epoch(), 1);
}

#[test]
fn a_per_step_allowance_can_accumulate_beyond_the_anchor_limit() {
    let three = selector("01 02 03");
    let four = selector("01 02 03 01");
    let five = selector("01 02 03 01 01");
    let mut local = Service::<MinSheepIndependent, _>::deploy(&three, 5, MaxWorkGrowth(1)).unwrap();
    let mut anchored = Service::<MinSheepIndependent, _, _>::with_anchor(
        &three,
        5,
        MaxWorkGrowth(1),
        MaxWorkGrowth(1),
    )
    .unwrap();
    assert!(matches!(local.try_upgrade(&five), Err(Rejected::Step(_))));
    local.try_upgrade(&four).unwrap();
    local.try_upgrade(&five).unwrap();
    assert_eq!(local.cost().work, 5);
    anchored.try_upgrade(&four).unwrap();
    assert!(matches!(
        anchored.try_upgrade(&five),
        Err(Rejected::Anchor(_))
    ));
    assert_eq!(anchored.cost().work, 4);
    assert_eq!(anchored.epoch(), 0);
}

#[test]
fn pareto_requires_a_strict_gain_and_no_regression() {
    use newlang::evolution::Cost;
    let old = Cost { work: 4, depth: 3 };
    let shallower = Cost { work: 4, depth: 2 };
    let cheaper = Cost { work: 3, depth: 3 };
    let tradeoff = Cost { work: 5, depth: 2 };
    let pareto = CostImprovement::Pareto;
    assert!(pareto.accepts(old, shallower));
    assert!(pareto.accepts(old, cheaper));
    assert!(!pareto.accepts(old, old));
    assert!(!pareto.accepts(old, tradeoff));
    assert!(CostImprovement::Depth.accepts(old, tradeoff));
    assert!(!CostImprovement::Work.accepts(old, tradeoff));
}
