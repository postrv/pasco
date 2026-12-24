//! Run with `cargo run --example evolution`.
use newlang::Fuel;
use newlang::evolution::{And, CostImprovement, ExactObservational, Refusal, Rejected, Service};
use newlang::tags::{Flock, MinSheepIndependent, Sheep, Tag};

fn main() {
    let scan = "01 02 03".parse().unwrap();
    let crossed = "02 13 01".parse().unwrap();
    let adjacent = "01 23 02".parse().unwrap();
    let batch = Flock::try_from(
        [(10, 55), (20, 41), (30, 41), (40, 60)].map(|(tag, kg)| Sheep { tag: Tag(tag), kg }),
    )
    .unwrap();
    let rule = And(ExactObservational, CostImprovement::Depth);
    let mut service = Service::<MinSheepIndependent, _>::deploy(&scan, 3, rule).unwrap();
    let show =
        |action: &str,
         service: &Service<MinSheepIndependent, And<ExactObservational, CostImprovement>>| {
            let Tag(tag) = service.run(&batch, &mut Fuel::new(3)).unwrap();
            let cost = service.cost();
            println!(
                "{action:<32}  {}      {}      {}      {tag}",
                service.epoch(),
                cost.work,
                cost.depth
            );
        };

    println!("Action                            Epoch  Work   Depth  Tag");
    show("Deploy scan", &service);
    assert!(matches!(
        service.auto_upgrade().try_upgrade(&crossed),
        Err(Rejected::Step(Refusal::Observation(_)))
    ));
    show("Reject changed tie-break", &service);
    service.auto_upgrade().try_upgrade(&adjacent).unwrap();
    show("Accept shallower equivalent", &service);
    service.authorize_migration(&crossed).unwrap().commit();
    show("Owner changes tie-break", &service);
}
