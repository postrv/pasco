use pasco::Fuel;
use pasco::contract::Value::{self, Difference, Extrema, Flag, Weight};
use pasco::evolution::{Cost, Declined, Rejected};
use pasco::farm::{
    BoardId, Disclosure, Noticeboard, OwnerKey, PrivateGraphService, RuntimeBatch, WeighIn,
};
use pasco::frontend::{HostGrant, compile};
use pasco::graph::GraphError::{FuelExceeded, InvalidWidth, WrongBoard, WrongOwner};
use pasco::graph::proposer::{Strategy, propose};
use pasco::proof::{ProofError, VerifyFuel};

const FARM: &str = include_str!("../examples/farm.pasco");

fn grant<'a>(owner: &'a OwnerKey, board: &'a BoardId) -> HostGrant<'a> {
    HostGrant {
        owner,
        board: Some(board),
        max_fuel: 46,
        max_verify: 2000,
    }
}

fn outputs<const N: usize>(service: &PrivateGraphService<'_, N>, owner: &OwnerKey) -> [Value; 5] {
    let mut fuel = Fuel::new(service.cost().work);
    let run = service.execute(&mut fuel).unwrap();
    assert_eq!(fuel.remaining(), 0);
    std::array::from_fn(|index| {
        let slot = service.slot(index).unwrap();
        if index == 4 {
            assert!(run.owner_output(&slot).is_none());
            Flag(owner.read_review(&run.review(&slot).unwrap()).unwrap())
        } else {
            assert!(run.review(&slot).is_none());
            owner
                .read_selection(&run.owner_output(&slot).unwrap())
                .unwrap()
        }
    })
}

#[test]
fn typed_and_runtime_services_accept_the_same_frames_and_preserve_all_five_outputs() {
    let source = compile(FARM).unwrap();
    let yard = Noticeboard::default();
    let mut readings = [41; 16];
    readings[15] = 61; // Outside the half-open band, still above the review threshold.
    let (batch, key) = WeighIn::try_owned(&readings, yard.disclosure()).unwrap();
    let (dynamic, owner) = RuntimeBatch::owned(readings.to_vec(), yard.disclosure()).unwrap();
    let mut typed = source.deploy(&batch, grant(&key, &yard.id())).unwrap();
    let mut runtime = source
        .deploy_runtime(&dynamic, grant(&owner, &yard.id()))
        .unwrap();
    let expected = [
        Weight(41),
        Weight(61),
        Difference(20),
        Flag(false),
        Flag(true),
    ];
    let mut plan = source.plan();
    for (strategy, fee, work, depth) in [
        (None, 0, 46, 17),
        (Some(Strategy::Bypass), 91, 46, 16),
        (Some(Strategy::Endpoints), 307, 38, 5),
    ] {
        if let Some(strategy) = strategy {
            plan = propose::<16>(&plan, strategy).unwrap().unwrap();
            let frame = plan.encode::<16>(typed.head()).unwrap();
            let mut fuel = VerifyFuel::new(2 * fee);
            typed.auto_upgrade(&mut fuel).try_upgrade(&frame).unwrap();
            assert_eq!(fuel.remaining(), fee);
            runtime.auto_upgrade(&mut fuel).try_upgrade(&frame).unwrap();
            assert_eq!(fuel.remaining(), 0);
        }
        assert_eq!(typed.plan().unwrap(), plan);
        assert_eq!(runtime.plan().unwrap(), plan);
        assert_eq!(typed.head(), runtime.head());
        assert_eq!(typed.cost(), Cost { work, depth });
        assert_eq!(runtime.cost(), typed.cost());
        assert_eq!(outputs(&typed, &key), expected);
        assert_eq!(outputs(&runtime, &owner), expected);
    }
}

#[test]
fn source_verification_limit_applies_even_with_a_larger_host_balance() {
    let yard = Noticeboard::default();
    let (batch, owner) = RuntimeBatch::owned(vec![42; 16], yard.disclosure()).unwrap();
    for limit in [90, 91] {
        let source = compile(&FARM.replace("2000", &limit.to_string())).unwrap();
        assert_eq!(source.policy().max_verify, limit);
        let mut service = source
            .deploy_runtime(&batch, grant(&owner, &yard.id()))
            .unwrap();
        let head = service.head();
        let bypass = propose::<16>(&source.plan(), Strategy::Bypass)
            .unwrap()
            .unwrap();
        let frame = bypass.encode::<16>(head).unwrap();
        let mut balance = VerifyFuel::new(2000);
        let result = service.auto_upgrade(&mut balance).try_upgrade(&frame);
        if limit == 90 {
            assert_eq!(result, Err(Declined));
            assert_eq!(
                service.refusals().back().unwrap().reason,
                Rejected::Proof(ProofError::Exhausted)
            );
            assert_eq!(service.head(), head);
            assert_eq!(balance.remaining(), 2000 - 80);
        } else {
            assert_eq!(result, Ok(()));
            assert_eq!(service.plan().unwrap(), bypass);
            assert_eq!(balance.remaining(), 2000 - 91);
        }
    }
}

#[test]
fn deployment_requires_matching_capabilities_width_and_host_budgets() {
    let yard = Noticeboard::default();
    let board = yard.id();
    let (batch, key) = WeighIn::try_owned(&[42; 16], yard.disclosure()).unwrap();
    let (short, other) = RuntimeBatch::owned(vec![42; 15], yard.disclosure()).unwrap();
    let source = compile(FARM).unwrap();
    let host = || grant(&key, &board);
    let refused = |grant| source.deploy(&batch, grant).err().unwrap();
    assert_eq!(refused(grant(&other, &board)), Rejected::Graph(WrongOwner));
    assert_eq!(
        source.deploy_runtime(&short, grant(&other, &board)).err(),
        Some(Rejected::Graph(InvalidWidth))
    );
    assert_eq!(
        refused(HostGrant {
            max_fuel: 45,
            ..host()
        }),
        Rejected::Graph(FuelExceeded {
            needed: 46,
            limit: 45
        })
    );
    assert_eq!(
        refused(HostGrant {
            max_verify: 1999,
            ..host()
        }),
        Rejected::WorkLimit {
            needed: 2000,
            limit: 1999
        }
    );

    // A declared yard requires permission even if this graph emits nothing there.
    let unused = compile(&FARM.replace("emit yard  <- SpreadFlag(gap, 10)", "")).unwrap();
    assert_eq!(unused.outputs().len(), 4);
    assert!(unused.yard().is_some());
    let (private, owner) = WeighIn::try_owned(&[42; 16], Disclosure::Private).unwrap();
    let wrong = Noticeboard::default().id();
    for service in [source, unused] {
        for board in [None, Some(&wrong)] {
            assert_eq!(
                service.deploy(&batch, HostGrant { board, ..host() }).err(),
                Some(Rejected::Graph(WrongBoard))
            );
        }
        assert_eq!(
            service.deploy(&private, grant(&owner, &board)).err(),
            Some(Rejected::Graph(WrongBoard))
        );
    }
}

#[test]
fn owner_only_runtime_services_cover_singletons_odd_widths_and_the_maximum() {
    for width in [1, 3, 17, 65, 4095, 4096] {
        let work = 3 * width - 2;
        let source = compile(&format!(
            "service Weigh<{width}> {{
                grant {{ fuel <= {work} cost oblivious domain owner {{ observe Extrema; quota 0 }} }}
                graph {{ emit owner <- Extrema(batch) }}
                evolve {{ preserves exact_output improves work verify <= 100 }}
            }}"
        )).unwrap();
        let readings = (1..=width as u16).rev().collect();
        let (batch, owner) = RuntimeBatch::owned(readings, Disclosure::Private).unwrap();
        let host = HostGrant {
            owner: &owner,
            board: None,
            max_fuel: work,
            max_verify: 100,
        };
        let service = source.deploy_runtime(&batch, host).unwrap();
        assert_eq!(
            service.cost(),
            Cost {
                work,
                depth: width - 1
            }
        );
        let mut fuel = Fuel::new(work);
        let run = service.execute(&mut fuel).unwrap();
        let result = run.owner_output(&service.slot(0).unwrap()).unwrap();
        assert_eq!(
            owner.read_selection(&result),
            Some(Extrema(1, width as u16))
        );
        assert_eq!(fuel.remaining(), 0);
    }
    for width in [0, 4097] {
        assert!(matches!(
            RuntimeBatch::owned(vec![0; width], Disclosure::Private),
            Err(ProofError::InvalidWidth)
        ));
    }
}
