//! Crash, plan replacement and controller handoff through the public API.
use pasco::Fuel;
use pasco::decision::temporal::{
    Action, Binding, Limits, PendingDelivery, Stage, StageError, Status, TemporalMonitor,
};
use pasco::decision::{WindowError, WindowGrant};
use pasco::digest::sha256;
use std::fs;
use std::path::PathBuf;

const LAW: &str = include_str!("../examples/canary.law.pasco");
const FAST: &str = include_str!("../examples/fast.strategy.pasco");
const SLOW: &str = include_str!("../examples/slow.strategy.pasco");
const GOOD: &[u64] = &[200, 201, 200, 200];
const BAD: &[u64] = &[200, 201, 200, 201];

// PTL1 wraps a 1024-byte payload beginning with a PWL1 checkpoint.
const SECOND: usize = 4096;
const HEADER: usize = 4 + 32 + 8;
const SLOT: usize = HEADER + 1024 + 32;
const CLAIM: usize = 4 + 32 + 6 * 8 + 32;

fn path(label: &str) -> PathBuf {
    let nonce = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .unwrap()
        .as_nanos();
    std::env::temp_dir().join(format!(
        "pasco-temporal-{label}-{}-{nonce}",
        std::process::id()
    ))
}

fn prepare(m: &TemporalMonitor, stage: u64, optimized: bool) -> Stage<'_> {
    let binding = Binding {
        monitor_id: m.monitor_id(),
        deployment: 7,
        stage,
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
    };
    let plan = if optimized {
        m.sensor()
            .with_impl(include_str!("../examples/canary.impl.pasco"))
            .unwrap()
            .plan_bytes()
    } else {
        m.sensor().plan_bytes()
    }
    .unwrap();
    Stage::prepare(m, &plan, sha256(&plan), binding).unwrap()
}

fn pending(status: Status) -> PendingDelivery {
    let Status::Pending(intent) = status else {
        panic!("expected pending delivery, got {status:?}");
    };
    intent
}

#[test]
fn rollback_survives_replacement_and_lost_acknowledgement() {
    let path = path("replace");
    let m = TemporalMonitor::compile(LAW).unwrap();
    let slow = m.admit(SLOW, Limits::default()).unwrap();
    let fast = m.admit(FAST, Limits::default()).unwrap();
    let rank = prepare(&m, 2, false);
    let count = prepare(&m, 2, true);
    let mut first = rank.create(&path).unwrap();
    let mut stale = count.open(&path).unwrap();
    let id = rank.window_id(0).unwrap();
    let mut fuel = Fuel::new(164);
    let hold = rank
        .tick(&mut first, &slow, id, Some(BAD), &mut fuel)
        .unwrap();
    assert_eq!(hold.action, Action::Hold);
    assert_eq!(fuel.remaining(), 4);
    drop(first);

    // A second client opened before the hold must reload the committed claim.
    assert_eq!(
        count.tick(&mut stale, &fast, id, Some(GOOD), &mut fuel),
        Err(StageError::Schedule)
    );
    let mut resumed = count.open(&path).unwrap();
    let second = count.window_id(1).unwrap();
    let result = count
        .tick(&mut resumed, &fast, second, Some(BAD), &mut fuel)
        .unwrap();
    assert_eq!(fuel.remaining(), 0);
    let intent = pending(result.status);
    assert_eq!((intent.action, intent.tick), (Action::Rollback, 660));
    assert_eq!((intent.deployment, intent.stage), (7, 2));
    assert_eq!((intent.sink_id, intent.epoch), (11, 3));
    drop(resumed);

    // Independently replay the incident with a different implementation
    // and no swap. The logical key belongs to the stage, tick and action.
    let replay = |stage: &Stage<'_>| {
        let mut shadow = stage.memory();
        let mut fuel = Fuel::new(320);
        for window in [id, second] {
            stage
                .tick(&mut shadow, &slow, window, Some(BAD), &mut fuel)
                .unwrap();
        }
        pending(stage.status(&mut shadow).unwrap())
    };
    assert_eq!(replay(&rank), intent);
    let other = prepare(&m, 1, false);
    assert!(other.open(&path).is_err());
    assert_eq!(other.status(&mut stale), Err(StageError::Binding));
    let old_key = replay(&other).key;
    assert_ne!(old_key, intent.key);

    // A receiver might already have applied the rollback. Retry only
    // this exact intent until confirmation, even after switching back.
    let mut retry = rank.open(&path).unwrap();
    assert_eq!(rank.status(&mut retry).unwrap(), Status::Pending(intent));
    assert_eq!(
        rank.acknowledge(&mut retry, old_key),
        Err(StageError::Acknowledgement)
    );
    assert_eq!(count.status(&mut stale).unwrap(), Status::Pending(intent));
    let next = rank.window_id(2).unwrap();
    let mut fuel = Fuel::new(160);
    assert_eq!(
        rank.tick(&mut retry, &slow, next, Some(GOOD), &mut fuel),
        Err(StageError::Terminal)
    );
    rank.acknowledge(&mut retry, intent.key).unwrap();
    assert_eq!(
        count.acknowledge(&mut stale, intent.key),
        Err(StageError::Acknowledgement)
    );
    let mut done = count.open(&path).unwrap();
    assert_eq!(count.status(&mut done).unwrap(), Status::Done(intent));
    assert_eq!(
        count.tick(&mut done, &fast, next, Some(BAD), &mut fuel),
        Err(StageError::Terminal)
    );
    assert_eq!(fuel.remaining(), 160);
    fs::remove_file(path).unwrap();
}

#[test]
fn torn_claim_pending_and_ack_restore_one_complete_transaction() {
    let path = path("torn");
    let m = TemporalMonitor::compile(LAW).unwrap();
    let controller = m.admit(FAST, Limits::default()).unwrap();
    let stage = prepare(&m, 2, true);
    let mut ledger = stage.create(&path).unwrap();
    let mut prior = fs::read(&path).unwrap();
    let mut fuel = Fuel::new(8);
    let mut snapshots = Vec::new();
    for i in 0..2 {
        let id = stage.window_id(i).unwrap();
        let outcome = stage
            .tick(&mut ledger, &controller, id, Some(BAD), &mut fuel)
            .unwrap();
        snapshots.push((outcome.status, fs::read(&path).unwrap()));
    }
    let terminal = pending(stage.status(&mut ledger).unwrap());
    stage.acknowledge(&mut ledger, terminal.key).unwrap();
    snapshots.push((Status::Done(terminal), fs::read(&path).unwrap()));
    drop(ledger);

    for (expected, committed) in snapshots {
        assert_eq!(committed.len(), SECOND + SLOT);
        for offset in [0, SECOND] {
            // One slot has synced. Its mirror is old or torn mid-payload.
            for cut in [0, SLOT / 2] {
                let mut damaged = committed.clone();
                let suffix = offset + cut..offset + SLOT;
                damaged[suffix.clone()].copy_from_slice(&prior[suffix]);
                fs::write(&path, damaged).unwrap();
                let mut resumed = stage.open(&path).unwrap();
                assert_eq!(stage.status(&mut resumed).unwrap(), expected);
                if let Status::Open { .. } = expected {
                    let first = stage.window_id(0).unwrap();
                    let replay =
                        stage.tick(&mut resumed, &controller, first, Some(GOOD), &mut fuel);
                    assert_eq!(replay, Err(StageError::Schedule));
                }
                assert_eq!(fs::read(&path).unwrap(), committed);
            }
        }
        prior = committed;
    }
    fs::remove_file(path).unwrap();
}

#[test]
fn a_valid_but_older_release_checkpoint_cannot_reset_the_budget() {
    let path = path("claim");
    let m = TemporalMonitor::compile(LAW).unwrap();
    let stage = prepare(&m, 2, true);
    let strategy = m.admit(SLOW, Limits::default()).unwrap();
    let mut ledger = stage.create(&path).unwrap();
    let original = fs::read(&path).unwrap();
    let id = stage.window_id(0).unwrap();
    stage
        .tick(&mut ledger, &strategy, id, Some(BAD), &mut Fuel::new(4))
        .unwrap();
    drop(ledger);
    let mut held = fs::read(&path).unwrap();
    for offset in [0, SECOND] {
        // Replace only the embedded PWL1 image. Both checksums are valid
        // but its claimed window count disagrees with the held prefix.
        let claim = offset + HEADER..offset + HEADER + CLAIM;
        held[claim.clone()].copy_from_slice(&original[claim]);
        let digest = sha256(&held[offset..offset + SLOT - 32]);
        held[offset + SLOT - 32..offset + SLOT].copy_from_slice(digest.as_bytes());
    }
    fs::write(&path, held).unwrap();
    assert_eq!(
        stage.open(&path).err(),
        Some(StageError::Window(WindowError::CorruptLedger))
    );
    fs::remove_file(path).unwrap();
}

#[test]
fn deadline_counts_all_restarts_and_missing_data_uses_no_release() {
    let m = TemporalMonitor::compile(LAW).unwrap();
    let strategy = m.admit(FAST, Limits::default()).unwrap();
    let stage = prepare(&m, 2, true);
    for (name, last) in [("missing", None), ("deadline", Some(BAD))] {
        let path = path(name);
        drop(stage.create(&path).unwrap());
        let mut fuel = Fuel::new(24);
        for i in 0..5 {
            let mut ledger = stage.open(&path).unwrap();
            let sample = if i % 2 == 0 { GOOD } else { BAD };
            let id = stage.window_id(i).unwrap();
            let r = stage
                .tick(&mut ledger, &strategy, id, Some(sample), &mut fuel)
                .unwrap();
            assert_eq!(
                r.status,
                Status::Open {
                    ticks: u16::from(i) + 1,
                    remaining: 4 - i
                }
            );
        }
        let mut ledger = stage.open(&path).unwrap();
        let id = stage.window_id(5).unwrap();
        let r = stage
            .tick(&mut ledger, &strategy, id, last, &mut fuel)
            .unwrap();
        assert_eq!(pending(r.status).action, Action::Pause);
        assert_eq!(fuel.remaining(), if last.is_none() { 4 } else { 0 });
        drop(ledger);
        let mut reopened = stage.open(&path).unwrap();
        assert_eq!(stage.status(&mut reopened).unwrap(), r.status);
        fs::remove_file(path).unwrap();
    }
}
