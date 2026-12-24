//! Run `cargo run --example live_graph` to follow one private batch through
//! two verified upgrades, a rollback and an owner-authorized migration.

use pasco::contract::Projection::{And, Diff, Max, Min, Threshold};
use pasco::contract::Value::{Difference, Flag, Weight};
use pasco::evolution::{Cost, GraphPolicy};
use pasco::farm::{Denied, Noticeboard, PrivateGraphService, PrivateServiceRun, WeighIn};
use pasco::graph::GraphError;
use pasco::graph::proposer::{Strategy, propose};
use pasco::proof::{RunError, VerifyFuel};
use pasco::{Arena, Fuel};

type Service<'a> = PrivateGraphService<'a, 16>;

fn upgrade(service: &mut Service, budget: &mut VerifyFuel) -> Option<(Strategy, usize)> {
    // Refresh both public inputs after every acceptance. No private inputs
    // or host policy diagnostics are needed to suggest the next candidate.
    let plan = service.plan().unwrap();
    let head = service.head();
    let before = budget.remaining();
    let mut handle = service.auto_upgrade(budget);
    for strategy in Strategy::ALL {
        if let Some(candidate) = propose::<16>(&plan, strategy).unwrap() {
            let frame = candidate.encode::<16>(head).unwrap();
            if handle.try_upgrade(&frame).is_ok() {
                return Some((strategy, before - budget.remaining()));
            }
        }
    }
    None
}

fn execute(service: &Service, arena: &mut Arena) -> PrivateServiceRun {
    let work = service.cost().work;
    let mut short = Fuel::new(work - 1);
    assert!(matches!(
        service.execute_in(arena, &mut short),
        Err(GraphError::Execution(RunError::Fuel(_)))
    ));
    assert_eq!(short.remaining(), work - 1);
    let mut exact = Fuel::new(work);
    let run = service.execute_in(arena, &mut exact).unwrap();
    assert_eq!(exact.remaining(), 0);
    run
}

fn main() {
    let mut yard = Noticeboard::default();
    let weights = [
        52, 61, 48, 55, 63, 50, 57, 60, 49, 54, 58, 51, 56, 62, 53, 59,
    ];
    let (batch, owner) = WeighIn::try_owned(&weights, yard.disclosure()).unwrap();

    // Lower the five ordered outputs of farm.pasco using the Rust builder.
    let mut graph = batch.contract_graph(&owner, 46).unwrap();
    let root = graph.add_extrema().unwrap();
    let gap = graph.project(root, Diff).unwrap();
    let min = graph.project(root, Min).unwrap();
    let max = graph.project(root, Max).unwrap();
    let band = graph
        .project(
            gap,
            And {
                at_least: 10,
                below: 20,
            },
        )
        .unwrap();
    let flag = graph.project(gap, Threshold(10)).unwrap();
    for node in [min, max, gap, band] {
        graph.bind_owner(node).unwrap();
    }
    graph.bind_board(flag, &yard.id()).unwrap();

    let mut service = graph.deploy(GraphPolicy::default()).unwrap();
    let slots = [0, 1, 2, 3].map(|i| service.slot(i).unwrap());
    let review_slot = service.slot(4).unwrap();
    let mut arena = Arena::try_new(16).unwrap();
    let mut budget = VerifyFuel::new(2_000);

    let mut trace = |service: &Service, change: &str, charge: usize| {
        let run = execute(service, &mut arena);
        let views = slots.each_ref().map(|slot| {
            owner
                .read_selection(&run.owner_output(slot).unwrap())
                .unwrap()
        });
        assert_eq!(views, [Weight(48), Weight(63), Difference(15), Flag(true)]);
        let review = run.review(&review_slot).unwrap();
        assert_eq!(owner.read_review(&review), Some(true));
        let revision = service.head().revision;
        let posted = yard.permit().post_review(&review);
        let release = if revision == 1 {
            posted.unwrap();
            println!("Owner reads {views:?} at every revision in epoch 0.");
            println!("rev  epoch  change      work  depth  verify  yard");
            "posted true"
        } else {
            assert_eq!(posted, Err(Denied::AlreadyReleased));
            "already released"
        };
        let epoch = service.epoch();
        let Cost { work, depth } = service.cost();
        println!(
            "{revision:>3}  {epoch:>5}  {change:<10}  {work:>4}  {depth:>5}  {charge:>6}  {release}"
        );
        (revision, epoch, work, depth, charge)
    };

    assert_eq!(trace(&service, "deploy", 0), (1, 0, 46, 17, 0));
    let (strategy, charge) = upgrade(&mut service, &mut budget).unwrap();
    assert_eq!(strategy, Strategy::Bypass);
    assert_eq!(trace(&service, "bypass", charge), (2, 0, 46, 16, 91));
    let (strategy, charge) = upgrade(&mut service, &mut budget).unwrap();
    assert_eq!(strategy, Strategy::Endpoints);
    assert_eq!(trace(&service, "endpoints", charge), (3, 0, 38, 5, 307));
    assert_eq!(upgrade(&mut service, &mut budget), None);
    service.rollback_handle().rollback().unwrap();
    assert_eq!(trace(&service, "rollback", 0), (4, 0, 46, 17, 0));

    // Retire the four owner views. Slot 0 changes meaning in the new epoch.
    // The release belongs to the batch and stays spent.
    let mut next = service.migration_graph(&owner).unwrap();
    let root = next.add_extrema().unwrap();
    let flag = next.project(root, Threshold(10)).unwrap();
    next.bind_board(flag, &yard.id()).unwrap();
    service.authorize_migration(&owner, next).unwrap().commit();
    let run = execute(&service, &mut arena);
    assert!(run.review(&slots[0]).is_none());
    let review = run.review(&service.slot(0).unwrap()).unwrap();
    assert_eq!(
        yard.permit().post_review(&review),
        Err(Denied::AlreadyReleased)
    );
    assert_eq!(yard.posted(), Some(true));
    assert_eq!((service.head().revision, service.epoch()), (5, 1));
    assert!(service.verify_chain());
    println!("Epoch 1 keeps the original release. The yard received exactly one true flag.");
}

#[test]
fn live_farm_trace() {
    main();
}
