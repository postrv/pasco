//! Exercise the composition through the same public admission, stage and
//! delivery APIs used for hand-written monitors.
use pasco::Fuel;
use pasco::decision::WindowGrant;
use pasco::decision::temporal::delivery::{Delivery, DeliveryError, Disposition, Grant, Phase};
use pasco::decision::temporal::signalbook::Artifacts;
use pasco::decision::temporal::{
    Action, AdmissionError, Binding, Controller, Limits, Signal, Stage, StageError, TemporalMonitor,
};
use pasco::digest::sha256;
use std::fs;
use std::path::PathBuf;
use std::time::{SystemTime, UNIX_EPOCH};

const CANARY: &str = include_str!("../examples/canary.law.pasco");
const COUNT: &str = include_str!("../examples/canary.impl.pasco");
const PILOT: &str = "compose Pilot {
    sensor release breach failed_when true
    streak healthy 3 to 5 failed 2
    deadline 6 ticks
    work <= 960
    effects release { advance, rollback, pause }
}";
const GOOD: &[u64] = &[200, 201, 200, 200];
const BAD: &[u64] = &[200, 201, 200, 201];

fn compile(recipe: &str) -> TemporalMonitor {
    let sensor = CANARY.split_once("monitor Canary").unwrap().0;
    TemporalMonitor::compile(&format!("{sensor}{recipe}")).unwrap()
}

fn count(m: &TemporalMonitor) -> Vec<u8> {
    m.sensor().with_impl(COUNT).unwrap().plan_bytes().unwrap()
}

fn strategy(n: u8) -> String {
    format!("strategy Agent {{ advance after {n} }}")
}

fn controller(m: &TemporalMonitor, n: u8) -> Controller {
    m.admit(&strategy(n), Limits::default()).unwrap()
}

fn binding(m: &TemporalMonitor) -> Binding {
    Binding {
        monitor_id: m.monitor_id(),
        deployment: 7,
        stage: 2,
        first_start: 40,
        grant: WindowGrant {
            contract_id: m.sensor().contract_id(),
            recipient: m.recipient().to_owned(),
            sink_id: 11,
            epoch: 3,
            first_tick: 600,
            max_windows: 6,
            max_fuel: 160,
            max_verify: 2000,
        },
    }
}

fn prepare<'m>(m: &'m TemporalMonitor, plan: &[u8]) -> Result<Stage<'m>, StageError> {
    Stage::prepare(m, plan, sha256(plan), binding(m))
}

fn effects(m: &TemporalMonitor, allow: &str) -> String {
    format!(
        "effects v1 monitor {} deployment 7 stage 2 sink 11 epoch 3 first_start 40 \
         first_tick 600 earliest 600 latest 900 initial_bps 500 allow {allow}",
        m.monitor_id()
    )
}

fn approved<'m>(
    m: &'m TemporalMonitor,
    plan: &[u8],
    allow: &str,
) -> Result<(Stage<'m>, Grant), DeliveryError> {
    let text = effects(m, allow);
    Grant::prepare(m, plan, sha256(plan), &text, sha256(text.as_bytes()))
}

struct Root(PathBuf);

impl Root {
    fn new(label: &str) -> Self {
        let nonce = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let name = format!("pasco-compose-{label}-{}-{nonce}", std::process::id());
        let dir = std::env::temp_dir().join(name);
        fs::create_dir(&dir).unwrap();
        Self(dir)
    }
}
impl Drop for Root {
    fn drop(&mut self) {
        fs::remove_dir_all(&self.0).unwrap();
    }
}

#[test]
fn shorthand_respects_the_owner_interval_and_runs_the_closure_check() {
    let m = compile(PILOT);
    for n in [2, 6] {
        assert!(matches!(
            m.admit(&strategy(n), Limits::default()),
            Err(AdmissionError::Invalid(_))
        ));
    }
    let limits = Limits {
        edges: 59,
        ..Limits::default()
    };
    let Err(AdmissionError::Unknown { resource, .. }) = m.admit(&strategy(3), limits) else {
        panic!("expected an incomplete closure check")
    };
    assert_eq!(resource, "edges");
    for n in 3..=5 {
        let used = controller(&m, n).usage();
        assert_eq!((used.states, used.edges), (20, 60));
    }
}

#[test]
fn generated_monitor_matches_consecutive_counts_on_every_six_tick_history() {
    let m = compile(PILOT);
    let stage = prepare(&m, &count(&m)).unwrap();
    assert_eq!(m.holds(), 5);
    assert_eq!(stage.window_id(6), Err(StageError::Schedule));
    for threshold in 3..=5 {
        let c = controller(&m, threshold);
        for mut history in 0..3u32.pow(6) {
            let mut ledger = stage.memory();
            let mut fuel = Fuel::new(24);
            let mut streak = (0, 0);
            for index in 0..6 {
                let (sample, signal, next) = match history % 3 {
                    0 => (Some(GOOD), Signal::Healthy, (streak.0 + 1, 0)),
                    1 => (Some(BAD), Signal::Failed, (0, streak.1 + 1)),
                    _ => (None, Signal::Inconclusive, (0, 0)),
                };
                history /= 3;
                streak = next;
                let expected = match streak {
                    (_, 2) => Action::Rollback,
                    (n, _) if n == threshold => Action::Advance,
                    _ if index == 5 || sample.is_none() => Action::Pause,
                    _ => Action::Hold,
                };
                let id = stage.window_id(index).unwrap();
                let before = fuel.remaining();
                let out = stage.tick(&mut ledger, &c, id, sample, &mut fuel).unwrap();
                assert_eq!((out.signal, out.action), (signal, expected));
                let cost = if sample.is_some() { 4 } else { 0 };
                assert_eq!(before - fuel.remaining(), cost);
                if expected != Action::Hold {
                    break;
                }
            }
        }
    }
}

#[test]
fn reserve_the_actual_plan_price_for_the_entire_horizon_including_the_deadline() {
    let m = compile(PILOT);
    let rank = m.sensor().plan_bytes().unwrap();
    let count = count(&m);
    for (price, plan) in [(160, &rank), (4, &count)] {
        let capped = |budget: u64| compile(&PILOT.replace("960", &budget.to_string()));
        let exact = capped(6 * price);
        let stage = prepare(&exact, plan).unwrap();
        assert_eq!(stage.work_total(), 6 * price);
        let short = capped(6 * price - 1);
        assert!(matches!(prepare(&short, plan), Err(StageError::Plan(_))));
        assert!(approved(&short, plan, "pause").is_err());
    }
    // A shorter deadline permits the same implementation under less work.
    let short = compile(&PILOT.replace("6 ticks", "1 ticks").replace("960", "4"));
    assert!(prepare(&short, &count).is_ok());
    assert!(prepare(&short, &rank).is_err());
    assert!(Stage::prepare(&m, &rank, sha256(&count), binding(&m)).is_err());
}

#[test]
fn changing_the_composition_invalidates_old_bindings_and_controllers() {
    let m = compile(PILOT);
    let plan = count(&m);
    let stage = prepare(&m, &plan).unwrap();
    let mut ledger = stage.memory();
    let id = stage.window_id(0).unwrap();
    let mut fuel = Fuel::new(4);
    let reordered = compile(&PILOT.replace("advance, rollback, pause", "rollback, pause, advance"));
    assert_eq!(m.monitor_id(), reordered.monitor_id());
    for (from, to) in [
        ("960", "959"),
        ("advance, ", ""),
        ("3 to 5", "3 to 4"),
        ("failed 2", "failed 3"),
        ("6 ticks", "5 ticks"),
        ("failed_when true", "failed_when false"),
    ] {
        let changed = compile(&PILOT.replace(from, to));
        assert_eq!(changed.sensor().contract_id(), m.sensor().contract_id());
        assert_ne!(changed.monitor_id(), m.monitor_id());
        let replacement = prepare(&changed, &plan).unwrap();
        assert_ne!(replacement.scope_id(), stage.scope_id());
        let wrong = Stage::prepare(&changed, &plan, sha256(&plan), binding(&m));
        assert_eq!(wrong.err(), Some(StageError::Binding));
        let stale = controller(&changed, 3);
        let rejected = stage.tick(&mut ledger, &stale, id, Some(BAD), &mut fuel);
        assert_eq!(rejected, Err(StageError::Controller));
    }
    assert_eq!(fuel.remaining(), 4);
    let out = stage
        .tick(&mut ledger, &controller(&m, 3), id, Some(BAD), &mut fuel)
        .unwrap();
    assert_eq!(out.action, Action::Hold);
}

#[test]
fn durable_handoff_preserves_a_failure_across_plan_and_controller_replacements() {
    let root = Root::new("swap");
    let m = compile(&PILOT.replace("advance, ", ""));
    let rank = m.sensor().plan_bytes().unwrap();
    let (stage, grant) = approved(&m, &rank, "rollback pause").unwrap();
    let mut sender = Delivery::create(&root.0, stage, grant).unwrap();
    let mut fuel = Fuel::new(164);
    let first = sender.window_id(0).unwrap();
    let result = sender
        .tick(&controller(&m, 5), first, Some(BAD), &mut fuel)
        .unwrap();
    let open = Phase::Open {
        ticks: 1,
        remaining: 4,
    };
    assert_eq!(result.phase, open);
    assert_eq!(fuel.remaining(), 4);
    drop(sender);

    let plan = count(&m);
    let text = effects(&m, "rollback pause");
    let artifacts = Artifacts {
        plan: &plan,
        plan_pin: sha256(&plan),
        effects: &text,
        effects_pin: sha256(text.as_bytes()),
    };
    let linked = m
        .compose(&strategy(3), artifacts, Limits::default())
        .unwrap();
    assert_eq!(linked.stage().work_per_tick(), 4);
    let (stage, grant, fast) = linked.into_parts();
    let mut sender = Delivery::open(&root.0, stage, grant).unwrap();
    let second = sender.window_id(1).unwrap();
    let result = sender.tick(&fast, second, Some(BAD), &mut fuel).unwrap();
    assert_eq!(result.controller_id, fast.id());
    assert_eq!(fuel.remaining(), 0);
    let Phase::Pending(intent) = result.phase else {
        panic!("missing rollback")
    };
    assert_eq!((intent.action, intent.tick), (Action::Rollback, 660));
    assert_eq!(sender.deliver(), Ok(Disposition::Applied));
    let done = sender.status().unwrap();
    assert_eq!(done.phase, Phase::Done(intent));
    assert_eq!(done.rollout.applied, Some(intent));
    assert_eq!(done.rollout.candidate_bps, 0);
}

#[test]
fn neither_a_pinned_grant_nor_a_programmatic_grant_can_expand_effects() {
    let root = Root::new("cap");
    let m = compile(&PILOT.replace("advance, ", ""));
    let plan = count(&m);
    let wider = approved(&m, &plan, "advance rollback");
    assert_eq!(wider.err(), Some(DeliveryError::Effects));
    let stage = prepare(&m, &plan).unwrap();
    let actions = [Action::Pause, Action::Advance];
    let grant = Grant::new(stage.scope_id(), 600, 900, &actions, 500).unwrap();
    let direct = Delivery::create(&root.0, stage, grant);
    assert_eq!(direct.err(), Some(DeliveryError::Effects));
    assert_eq!(fs::read_dir(&root.0).unwrap().count(), 0);
}

#[test]
fn narrowed_authority_withholds_a_valid_advance_permanently() {
    let root = Root::new("narrow");
    let m = compile(PILOT);
    let plan = count(&m);
    let limited = || approved(&m, &plan, "pause rollback").unwrap();
    let (stage, grant) = limited();
    let mut sender = Delivery::create(&root.0, stage, grant).unwrap();
    let c = controller(&m, 3);
    let mut fuel = Fuel::new(12);
    for i in 0..3 {
        let id = sender.window_id(i).unwrap();
        sender.tick(&c, id, Some(GOOD), &mut fuel).unwrap();
    }
    let before = sender.status().unwrap();
    let Phase::Withheld(intent) = before.phase else {
        panic!("expected withholding")
    };
    assert_eq!((intent.action, intent.tick), (Action::Advance, 720));
    assert_eq!(before.rollout.candidate_bps, 500);
    assert_eq!(before.rollout.applied, None);
    assert_eq!(sender.deliver(), Err(DeliveryError::Withheld));
    drop(sender);

    let (stage, wider) = approved(&m, &plan, "advance pause rollback").unwrap();
    assert!(Delivery::open(&root.0, stage, wider).is_err());
    let (stage, grant) = limited();
    let mut resumed = Delivery::open(&root.0, stage, grant).unwrap();
    assert_eq!(resumed.deliver(), Err(DeliveryError::Withheld));
    let id = resumed.window_id(3).unwrap();
    assert_eq!(
        resumed.tick(&c, id, None, &mut fuel),
        Err(DeliveryError::Stage(StageError::Terminal))
    );
    assert_eq!(resumed.status().unwrap(), before);
}
