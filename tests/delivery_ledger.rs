//! Crash boundaries and independent handles for the two M19 journals.
//! Replace bytes only in disposable test roots, never in a live store.
use pasco::Fuel;
use pasco::decision::WindowGrant;
use pasco::decision::temporal::delivery::{Delivery, Disposition, Grant, Phase};
use pasco::decision::temporal::{Action, Binding, Limits, Stage, TemporalMonitor};
use pasco::digest::sha256;
use std::fs::{self, File};
use std::path::PathBuf;
use std::sync::atomic::{AtomicUsize, Ordering};

const SECOND: usize = 4096;
const SLOT: usize = 4 + 32 + 8 + 1024 + 32;
const OUTBOX: &str = "sink-11-epoch-3.outbox";
const REGISTER: &str = "sink-11-epoch-3.rollout";

struct Store {
    dir: PathBuf,
    monitor: TemporalMonitor,
}

impl Drop for Store {
    fn drop(&mut self) {
        fs::remove_dir_all(&self.dir).unwrap();
    }
}

impl Store {
    fn new() -> Self {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        let serial = NEXT.fetch_add(1, Ordering::Relaxed);
        let nonce = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let dir = std::env::temp_dir().join(format!(
            "pasco-delivery-{}-{nonce}-{serial}",
            std::process::id()
        ));
        let builder = &mut fs::DirBuilder::new();
        #[cfg(unix)]
        {
            use std::os::unix::fs::DirBuilderExt;
            builder.mode(0o700);
        }
        builder.create(&dir).unwrap();
        let monitor =
            TemporalMonitor::compile(include_str!("../examples/canary.law.pasco")).unwrap();
        let s = Self { dir, monitor };
        let (stage, grant) = s.owner(2, 900);
        drop(Delivery::create(&s.dir, stage, grant).unwrap());
        s
    }

    fn owner(&self, stage: u64, latest: u64) -> (Stage<'_>, Grant) {
        let m = &self.monitor;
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
        let plan = m.sensor().plan_bytes().unwrap();
        let stage = Stage::prepare(m, &plan, sha256(&plan), binding).unwrap();
        let grant = Grant::new(
            stage.scope_id(),
            600,
            latest,
            &[Action::Pause, Action::Rollback],
            500,
        )
        .unwrap();
        (stage, grant)
    }

    fn open(&self) -> Delivery<'_> {
        let (stage, grant) = self.owner(2, 900);
        Delivery::open(&self.dir, stage, grant).unwrap()
    }

    fn tick(&self, index: u8, sample: Option<&[u64]>) {
        let controller = self
            .monitor
            .admit(
                include_str!("../examples/fast.strategy.pasco"),
                Limits::default(),
            )
            .unwrap();
        let mut session = self.open();
        let id = session.window_id(index).unwrap();
        session
            .tick(&controller, id, sample, &mut Fuel::new(160))
            .unwrap();
    }

    fn bytes(&self) -> [Vec<u8>; 2] {
        [OUTBOX, REGISTER].map(|name| fs::read(self.dir.join(name)).unwrap())
    }

    fn assert_unreadable(&self) {
        let (stage, grant) = self.owner(2, 900);
        assert!(Delivery::open(&self.dir, stage, grant).is_err());
    }
}

#[test]
fn one_synchronized_slot_recovers_each_commit_even_if_its_mirror_was_torn() {
    let s = Store::new();
    let initial = s.bytes();
    s.tick(0, None);
    let pending = s.bytes();
    let Phase::Pending(intent) = s.open().status().unwrap().phase else {
        panic!("missing intent")
    };
    // Receipt lost before acknowledgement. Reopening must replay the
    // receiver result in place and update only the sender checkpoint.
    {
        let mut d = s.open();
        let receipt = d.permit().unwrap().apply().unwrap();
        assert_eq!(receipt.disposition(), Disposition::Applied);
    }
    let applied = s.bytes();
    {
        let mut d = s.open();
        let receipt = d.permit().unwrap().apply().unwrap();
        assert_eq!(receipt.disposition(), Disposition::Replayed);
        assert_eq!(s.bytes(), applied);
        receipt.acknowledge().unwrap();
    }
    let done = s.bytes();

    for (before, after, side, expected) in [
        (&initial, &pending, 0, Phase::Pending(intent)),
        (&pending, &applied, 1, Phase::Applied(intent)),
        (&applied, &done, 0, Phase::Done(intent)),
    ] {
        assert_eq!(before[1 - side], after[1 - side]);
        assert_ne!(before[side], after[side]);
        assert_eq!(after[side].len(), SECOND + SLOT);
        for slot in [0, SECOND] {
            for cut in [0, SLOT / 2] {
                let mut files = after.clone();
                let suffix = slot + cut..slot + SLOT;
                files[side][suffix.clone()].copy_from_slice(&before[side][suffix]);
                for (name, image) in [OUTBOX, REGISTER].into_iter().zip(files) {
                    fs::write(s.dir.join(name), image).unwrap();
                }
                assert_eq!(s.open().status().unwrap().phase, expected);
                assert_eq!(&s.bytes(), after);
            }
        }
    }
}

#[test]
fn stale_permits_and_receipts_cannot_write_after_completion() {
    let s = Store::new();
    let [mut a, mut b, mut c] = std::array::from_fn(|_| s.open());
    s.tick(0, None);
    let first = a.permit().unwrap();
    let retry = b.permit().unwrap();
    let stale = c.permit().unwrap();
    let lost = first.apply().unwrap();
    assert_eq!(lost.disposition(), Disposition::Applied);
    let copy = retry.apply().unwrap();
    assert_eq!(copy.disposition(), Disposition::Replayed);
    copy.acknowledge().unwrap();
    let done = s.bytes();
    assert!(stale.apply().is_err());
    assert!(lost.acknowledge().is_err());
    assert_eq!(s.bytes(), done);
}

#[test]
fn contention_at_apply_or_ack_requires_reopening_and_replaying_the_same_intent() {
    let s = Store::new();
    s.tick(0, None);
    let pending = s.bytes();
    let lock = |name| {
        let f = File::options()
            .read(true)
            .write(true)
            .open(s.dir.join(name))
            .unwrap();
        f.try_lock().unwrap();
        f
    };
    {
        let mut client = s.open();
        let offer = client.permit().unwrap();
        let _busy = lock(REGISTER);
        assert!(offer.apply().is_err());
    }
    assert_eq!(s.bytes(), pending);
    {
        let mut client = s.open();
        let receipt = client.permit().unwrap().apply().unwrap();
        assert_eq!(receipt.disposition(), Disposition::Applied);
        let _busy = lock(OUTBOX);
        assert!(receipt.acknowledge().is_err());
    }
    let applied = s.bytes();
    assert_eq!(applied[0], pending[0]);
    let mut client = s.open();
    let receipt = client.permit().unwrap().apply().unwrap();
    assert_eq!(receipt.disposition(), Disposition::Replayed);
    receipt.acknowledge().unwrap();
    assert_eq!(s.bytes()[1], applied[1]);
}

#[test]
fn changed_authority_or_legacy_stage_cannot_open_a_live_outbox() {
    let s = Store::new();
    s.tick(0, None);
    let original = s.bytes();
    for (stage, end) in [(2, 840), (3, 900)] {
        let (owner, grant) = s.owner(stage, end);
        assert!(Delivery::open(&s.dir, owner, grant).is_err());
        let (owner, grant) = s.owner(stage, end);
        assert!(Delivery::create(&s.dir, owner, grant).is_err());
    }
    let (legacy, _) = s.owner(2, 900);
    assert!(legacy.open(s.dir.join(OUTBOX)).is_err());
    assert_eq!(s.bytes(), original);
}

#[test]
fn conflicting_but_individually_canonical_histories_are_rejected() {
    let a = Store::new();
    let b = Store::new();
    let empty = a.bytes();
    a.tick(0, None);
    let pause = a.bytes();
    for i in 0..2 {
        b.tick(i, Some(&[201; 4]));
    }
    assert_eq!(b.open().deliver().unwrap(), Disposition::Applied);
    let rollback = b.bytes();
    // Same owner and epoch. Each journal has a valid scope, payload and
    // checksum, but the receipt is missing, premature or for another action.
    for (sender, receiver) in [
        (&rollback, &empty),
        (&empty, &rollback),
        (&pause, &rollback),
    ] {
        fs::write(a.dir.join(OUTBOX), &sender[0]).unwrap();
        fs::write(a.dir.join(REGISTER), &receiver[1]).unwrap();
        a.assert_unreadable();
        assert_eq!(a.bytes(), [sender[0].clone(), receiver[1].clone()]);
    }
}

#[test]
fn missing_or_corrupt_files_never_reprovision_delivery() {
    for name in [OUTBOX, REGISTER] {
        let s = Store::new();
        s.tick(0, None);
        let file = s.dir.join(name);
        for len in [SECOND + SLOT, SECOND + SLOT - 1] {
            fs::write(&file, vec![0; len]).unwrap();
            s.assert_unreadable();
        }
        fs::remove_file(&file).unwrap();
        s.assert_unreadable();
        let (owner, grant) = s.owner(2, 900);
        assert!(Delivery::create(&s.dir, owner, grant).is_err());
        assert!(!file.exists());
    }
}

#[cfg(unix)]
#[test]
fn a_receipt_cannot_acknowledge_against_a_replaced_file() {
    for name in [OUTBOX, REGISTER] {
        let s = Store::new();
        s.tick(0, None);
        let mut client = s.open();
        let receipt = client.permit().unwrap().apply().unwrap();
        let committed = s.bytes();
        let file = s.dir.join(name);
        let old = s.dir.join("old");
        fs::rename(&file, &old).unwrap();
        fs::copy(&old, &file).unwrap();
        assert!(receipt.acknowledge().is_err());
        assert_eq!(s.bytes(), committed);
        assert_eq!(fs::read(old).unwrap(), fs::read(file).unwrap());
    }
}

#[test]
fn racing_workers_commit_only_one_effect() {
    use pasco::decision::WindowError;
    use pasco::decision::temporal::{StageError, delivery::DeliveryError};
    use std::sync::Barrier;
    let s = Store::new();
    s.tick(0, None);
    let mut a = s.open();
    let mut b = s.open();
    // Both handles obtained one-use attempts before either consumed one.
    let permits = [a.permit().unwrap(), b.permit().unwrap()];
    let gate = Barrier::new(2);
    let results = std::thread::scope(|scope| {
        let gate = &gate;
        permits
            .map(|p| {
                scope.spawn(move || {
                    gate.wait();
                    p.apply().map(|r| r.disposition())
                })
            })
            .map(|worker| worker.join().unwrap())
    });
    assert_eq!(
        results
            .iter()
            .filter(|r| **r == Ok(Disposition::Applied))
            .count(),
        1
    );
    for result in results {
        assert!(
            matches!(
                result,
                Ok(_)
                    | Err(DeliveryError::Stage(StageError::Window(
                        WindowError::Storage(std::io::ErrorKind::WouldBlock)
                    )))
            ),
            "{result:?}"
        );
    }
    let before = s.bytes();
    assert_eq!(s.open().deliver().unwrap(), Disposition::Replayed);
    assert_eq!(s.bytes()[1], before[1]);
}

#[test]
fn an_outbox_generation_must_account_for_exactly_the_decisions_and_ack() {
    let s = Store::new();
    s.tick(0, None);
    let mut image = s.bytes()[0].clone();
    for offset in [0, SECOND] {
        image[offset + 36..offset + 44].copy_from_slice(&2u64.to_le_bytes());
        let end = offset + SLOT;
        let checksum = sha256(&image[offset..end - 32]);
        image[end - 32..end].copy_from_slice(checksum.as_bytes());
    }
    fs::write(s.dir.join(OUTBOX), image).unwrap();
    s.assert_unreadable();
}

#[test]
fn owner_grants_require_exact_stage_action_and_clock() {
    use Action::{Pause, Rollback};
    let s = Store::new();
    let scope = s.owner(2, 900).0.scope_id();
    for actions in [
        &[][..],
        &[Action::Hold],
        &[Pause, Pause],
        &[Action::Advance, Rollback, Action::Hold],
    ] {
        assert!(Grant::new(scope, 600, 900, actions, 500).is_err());
    }
    assert!(Grant::new(scope, 600, 900, &[Pause], 0).is_err());
    assert!(Grant::new(scope, 660, 600, &[Pause], 500).is_err());
    for (n, first, end, initial) in [
        (3, 600, 900, 500),
        (2, 601, 900, 500),
        (2, 540, 900, 500),
        (2, 600, 960, 500),
        (2, 600, 900, 501),
    ] {
        let stage = s.owner(n, 900).0;
        let grant = Grant::new(scope, first, end, &[Pause, Rollback], initial).unwrap();
        assert!(Delivery::open(&s.dir, stage, grant).is_err());
    }
    // Semantically identical action sets bind the same scope.
    let grant = Grant::new(scope, 600, 900, &[Rollback, Pause], 500).unwrap();
    let mut open = Delivery::open(&s.dir, s.owner(2, 900).0, grant).unwrap();
    assert!(matches!(open.status().unwrap().phase, Phase::Open { .. }));
}
