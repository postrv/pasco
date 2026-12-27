//! End-to-end host boundaries for borrowed decision windows.
use pasco::Fuel;
use pasco::decision::Decision;
use pasco::decision::runtime::{
    FileLedger, MemoryLedger, PreparedService, ReleaseClaim, ReleaseLedger, ShadowGate,
    WindowError, WindowGrant, WindowId,
};
use std::fs;
use std::path::PathBuf;
use std::sync::{
    Barrier,
    atomic::{AtomicU64, Ordering},
};

const LAW: &str = include_str!("../examples/latency.law.pasco");
const PLAN: &str = include_str!("../examples/latency.impl.pasco");
const SINK: u64 = 31;

fn grant(law: &Decision) -> WindowGrant {
    WindowGrant {
        contract_id: law.contract_id(),
        recipient: "release".into(),
        sink_id: SINK,
        epoch: 2,
        first_tick: 10,
        max_windows: 5,
        max_fuel: 3232,
        max_verify: 2000,
    }
}

fn prepare() -> PreparedService {
    let law = Decision::compile(LAW).unwrap();
    PreparedService::new(law.with_impl(PLAN).unwrap(), grant(&law)).unwrap()
}

fn id(start: u64, tick: u64) -> WindowId {
    WindowId {
        epoch: 2,
        start,
        tick,
    }
}

fn run(
    s: &PreparedService,
    ledger: &mut dyn ReleaseLedger,
    id: WindowId,
    reading: u64,
) -> Result<bool, WindowError> {
    let p = s.permit(ledger, SINK, id)?;
    let mut fuel = Fuel::new(s.work());
    let out = s.run_window(&[reading; 100], &mut fuel, p)?;
    assert_eq!(fuel.remaining(), 0);
    assert_eq!(out.id(), id);
    assert_eq!(out.sink_id(), SINK);
    assert_eq!(out.values().len(), 1);
    Ok(out.values().next().unwrap())
}

#[test]
fn independent_pin_domain_sink_and_host_limits() {
    let original = Decision::compile(LAW).unwrap();
    let changed = Decision::compile(&LAW.replace("201ms", "202ms")).unwrap();
    let g = grant(&original);
    assert_eq!(
        PreparedService::new(changed, g.clone()).err(),
        Some(WindowError::Contract)
    );
    for bad in [
        WindowGrant {
            max_fuel: 3231,
            ..g.clone()
        },
        WindowGrant {
            max_verify: 1999,
            ..g.clone()
        },
    ] {
        // The grant must cover the reviewed policy, even for a cheaper plan.
        assert_eq!(
            PreparedService::new(original.with_impl(PLAN).unwrap(), bad).err(),
            Some(WindowError::Policy)
        );
    }
    let unknown = WindowGrant {
        recipient: "other".into(),
        ..g
    };
    assert_eq!(
        PreparedService::new(original, unknown).err(),
        Some(WindowError::Recipient)
    );
    let service = prepare();
    let mut ledger = MemoryLedger::default();
    assert_eq!(
        service.permit(&mut ledger, SINK + 1, id(0, 10)).err(),
        Some(WindowError::WrongSink)
    );
    assert_eq!(
        service
            .permit(
                &mut ledger,
                SINK,
                WindowId {
                    epoch: 3,
                    ..id(0, 10)
                }
            )
            .err(),
        Some(WindowError::Epoch)
    );
    let other = prepare();
    let p = service.permit(&mut ledger, SINK, id(0, 10)).unwrap();
    let mut fuel = Fuel::new(100);
    assert_eq!(
        other.run_window(&[201; 100], &mut fuel, p).err(),
        Some(WindowError::WrongService)
    );
    assert_eq!(fuel.remaining(), 100);
    assert_eq!(run(&service, &mut ledger, id(0, 10), 201), Ok(true));
}

#[test]
fn width_scalar_and_fuel_errors_never_release() {
    let s = prepare();
    let mut ledger = MemoryLedger::default();
    let mut f = Fuel::new(99);
    let mut attempt = |values: &[u64], fuel: &mut Fuel| {
        let p = s.permit(&mut ledger, SINK, id(0, 10)).unwrap();
        s.run_window(values, fuel, p).err()
    };
    assert_eq!(attempt(&[201; 99], &mut f), Some(WindowError::Width));
    assert!(matches!(
        attempt(&[201; 100], &mut f),
        Some(WindowError::Fuel(_))
    ));
    assert_eq!(f.remaining(), 99);
    f = Fuel::new(100);
    assert_eq!(
        attempt(&[u64::from(u32::MAX) + 1; 100], &mut f),
        Some(WindowError::Scalar)
    );
    assert_eq!(f.remaining(), 0);
    assert_eq!(
        run(&s, &mut ledger, id(0, 10), u64::from(u32::MAX)),
        Ok(true)
    );
    assert_eq!(
        s.permit(&mut ledger, SINK, id(u64::MAX, 20)).err(),
        Some(WindowError::Overflow)
    );
}

#[test]
fn full_u64_range_and_clock_overflow() {
    let law = Decision::compile(&LAW.replace("u32", "u64").replace("3232", "6464")).unwrap();
    let g = WindowGrant {
        max_fuel: 6464,
        first_tick: u64::MAX,
        ..grant(&law)
    };
    let s = PreparedService::new(law, g).unwrap();
    let mut ledger = MemoryLedger::default();
    assert_eq!(run(&s, &mut ledger, id(0, u64::MAX), u64::MAX), Ok(true));
    assert_eq!(
        run(&s, &mut ledger, id(100, u64::MAX), 201),
        Err(WindowError::Overflow)
    );
}

#[test]
fn grant_and_host_budget_survive_replacement_and_rollback() {
    let law = Decision::compile(LAW).unwrap();
    let g = grant(&law);
    let anchor = PreparedService::new(law.clone(), g.clone()).unwrap();
    let next = prepare();
    let mut ledger = MemoryLedger::default();
    assert_eq!(anchor.work(), 3232);
    assert_eq!(next.work(), 100);
    assert_eq!(
        run(&anchor, &mut ledger, id(0, 20), 200),
        Err(WindowError::Cadence)
    );
    assert_eq!(run(&anchor, &mut ledger, id(0, 10), 200), Ok(false));
    for offset in [0, 1, 99] {
        assert_eq!(
            run(&next, &mut ledger, id(offset, 20), 201),
            Err(WindowError::Overlap)
        );
    }
    for tick in [10, 19, 21, 30] {
        assert_eq!(
            run(&next, &mut ledger, id(100, tick), 201),
            Err(WindowError::Cadence)
        );
    }
    assert_eq!(run(&next, &mut ledger, id(100, 20), 201), Ok(true));
    assert_eq!(run(&anchor, &mut ledger, id(200, 30), 200), Ok(false));
    assert_eq!(
        run(&next, &mut ledger, id(300, 40), 201),
        Err(WindowError::Exhausted)
    );

    let tight = PreparedService::new(
        law,
        WindowGrant {
            max_windows: 1,
            ..g
        },
    )
    .unwrap();
    let mut ledger = MemoryLedger::default();
    assert_eq!(run(&tight, &mut ledger, id(0, 10), 200), Ok(false));
    assert_eq!(
        run(&tight, &mut ledger, id(100, 20), 201),
        Err(WindowError::Exhausted)
    );
    assert_eq!(
        run(&anchor, &mut ledger, id(100, 20), 200),
        Err(WindowError::Policy)
    );
}

#[test]
fn epoch_change_does_not_reopen_previous_windows_or_permits() {
    let law = Decision::compile(LAW).unwrap();
    let next_grant = WindowGrant {
        epoch: 3,
        first_tick: 20,
        ..grant(&law)
    };
    let old = prepare();
    let next = PreparedService::new(law, next_grant).unwrap();
    let mut ledger = MemoryLedger::default();
    let window = |start| WindowId {
        epoch: 3,
        ..id(start, 20)
    };
    assert_eq!(run(&old, &mut ledger, id(0, 10), 200), Ok(false));
    assert_eq!(
        run(&next, &mut ledger, window(1), 201),
        Err(WindowError::Overlap)
    );
    assert_eq!(run(&next, &mut ledger, window(100), 201), Ok(true));
    assert_eq!(
        run(&old, &mut ledger, id(200, 30), 200),
        Err(WindowError::Epoch)
    );
}

#[test]
fn one_binding_sees_only_its_ordered_bits_and_rejects_aliases() {
    let law = Decision::compile(
        "service Gate {
        input batch: Batch<u16, 2>
        law high = Max(batch) >= 100
        law low = Min(batch) < 5
        grant { fuel <= 10 cost oblivious
            domain release { observe high, low; quota 3 }
            domain other { observe low; quota 1 }
            domain owner { observe high; quota 0 }
        }
        emit release <- low, high
        emit owner <- high
        emit other <- low
        emit release <- high
        evolve { preserves exact_output improves work verify <= 2000 }
    }",
    )
    .unwrap();
    let g = grant(&law);
    let service = PreparedService::new(law.clone(), g.clone()).unwrap();
    let mut ledger = MemoryLedger::default();
    let permit = service.permit(&mut ledger, SINK, id(0, 10)).unwrap();
    let out = service
        .run_window(&[6, 101], &mut Fuel::new(10), permit)
        .unwrap();
    assert!(out.values().eq([false, true, true]));
    let alias = PreparedService::new(
        law.clone(),
        WindowGrant {
            recipient: "other".into(),
            ..g.clone()
        },
    )
    .unwrap();
    let p = alias.permit(&mut ledger, SINK, id(2, 11)).unwrap();
    assert_eq!(
        alias.run_window(&[6, 101], &mut Fuel::new(10), p).err(),
        Some(WindowError::Policy)
    );
    assert_eq!(
        PreparedService::new(
            law,
            WindowGrant {
                recipient: "owner".into(),
                ..g
            }
        )
        .err(),
        Some(WindowError::Recipient)
    );
    assert_eq!(
        ShadowGate::new(&service, |_| true).err(),
        Some(WindowError::Recipient)
    );
}

#[test]
fn shadow_observations_only_accumulate_counters() {
    let s = prepare();
    let mut gate = ShadowGate::new(&s, |xs| xs.iter().filter(|&&x| x >= 201).count() >= 5).unwrap();
    let mut fuel = Fuel::new(300);
    for hits in [4, 5, 6] {
        let mut window = [200; 100];
        window[..hits].fill(201);
        gate.observe(&window, &mut fuel).unwrap();
    }
    assert!(gate.observe(&[0; 100], &mut fuel).is_err());
    assert_eq!((gate.observed(), gate.disagreements()), (3, 1));
}

#[test]
fn native_windows_share_release_state_and_shadow_borrows_the_original_buffer() {
    let s = prepare();
    let mut ledger = MemoryLedger::default();
    let mut small = [200u16; 100];
    small[..5].fill(u16::MAX);
    let mut medium = [200u32; 100];
    medium[..6].fill(u32::MAX);
    let mut fuel = Fuel::new(5 * s.work());
    let mut old = ShadowGate::new_u16(&s, |xs| {
        assert!(std::ptr::eq(xs, small.as_slice()));
        false
    })
    .unwrap();
    old.observe(&small, &mut fuel).unwrap();
    assert_eq!((old.observed(), old.disagreements()), (1, 0));
    let mut next = ShadowGate::new_u32(&s, |xs| {
        assert!(std::ptr::eq(xs, medium.as_slice()));
        false
    })
    .unwrap();
    next.observe(&medium, &mut fuel).unwrap();
    assert_eq!((next.observed(), next.disagreements()), (1, 1));

    let p = s.permit(&mut ledger, SINK, id(0, 10)).unwrap();
    let out = s.run_window_u16(&small, &mut fuel, p).unwrap();
    assert!(out.values().eq([false]));
    let p = s.permit(&mut ledger, SINK, id(0, 10)).unwrap();
    assert_eq!(
        s.run_window_u32(&medium, &mut fuel, p).err(),
        Some(WindowError::Overlap)
    );
    let p = s.permit(&mut ledger, SINK, id(100, 20)).unwrap();
    let out = s.run_window_u32(&medium, &mut fuel, p).unwrap();
    assert!(out.values().eq([true]));
    assert_eq!(fuel.remaining(), 0);
    assert_eq!(
        run(&s, &mut ledger, id(100, 20), 200),
        Err(WindowError::Overlap)
    );
}

#[test]
fn out_of_range_native_inputs_never_reach_the_ledger_or_legacy_code() {
    let law = Decision::compile(&LAW.replace("u32", "u16")).unwrap();
    let s = PreparedService::new(law.with_impl(PLAN).unwrap(), grant(&law)).unwrap();
    let mut ledger = MemoryLedger::default();
    let mut fuel = Fuel::new(2 * s.work());
    let mut readings = [200u32; 100];
    readings[99] = u32::from(u16::MAX) + 1;
    let mut gate =
        ShadowGate::new_u32(&s, |_| panic!("invalid input reached legacy code")).unwrap();
    assert_eq!(gate.observe(&readings, &mut fuel), Err(WindowError::Scalar));
    assert_eq!((gate.observed(), gate.disagreements()), (0, 0));
    let p = s.permit(&mut ledger, SINK, id(0, 10)).unwrap();
    assert_eq!(
        s.run_window_u32(&readings, &mut fuel, p).err(),
        Some(WindowError::Scalar)
    );
    assert_eq!(fuel.remaining(), 0);
    let mut fuel = Fuel::new(s.work());
    let p = s.permit(&mut ledger, SINK, id(0, 10)).unwrap();
    assert_eq!(
        s.run_window_u16(&[0; 99], &mut fuel, p).err(),
        Some(WindowError::Width)
    );
    assert_eq!(fuel.remaining(), s.work());
    readings[99] -= 1;
    let p = s.permit(&mut ledger, SINK, id(0, 10)).unwrap();
    let out = s.run_window_u32(&readings, &mut fuel, p).unwrap();
    assert!(out.values().eq([false]));
}

#[test]
fn narrow_buffers_preserve_wide_thresholds_and_full_rank_precision() {
    let law = Decision::compile(
        "service Ranges {
            input batch: Batch<u64, 4>
            law rank = OrderStatistic(batch, 2) >= 65536
            law high = CountAtLeast(batch, 4294967296) >= 1
            law low = CountBelow(batch, 65536) >= 3
            law edges = Min(batch) <= 0 && Max(batch) >= 65535
            grant {
                fuel <= 400 cost oblivious
                domain release { observe rank, high, low, edges; quota 4 }
            }
            emit release <- rank, high, low, edges
            evolve { preserves exact_output improves work verify <= 2000 }
        }",
    )
    .unwrap();
    let s = PreparedService::new(law.clone(), grant(&law)).unwrap();
    let mut ledger = MemoryLedger::default();
    let mut fuel = Fuel::new(2 * s.work());
    let p = s.permit(&mut ledger, SINK, id(0, 10)).unwrap();
    let out = s
        .run_window_u16(&[u16::MAX, 1, 0, u16::MAX], &mut fuel, p)
        .unwrap();
    assert!(out.values().eq([false, false, true, true]));
    let p = s.permit(&mut ledger, SINK, id(4, 11)).unwrap();
    let out = s
        .run_window_u32(&[u32::MAX, 1, 65536, 0], &mut fuel, p)
        .unwrap();
    assert!(out.values().eq([true, false, false, true]));
    assert_eq!(fuel.remaining(), 0);
}

#[test]
fn release_state_is_independent_of_private_values_and_choice_of_plan() {
    let law = Decision::compile(LAW).unwrap();
    let anchor = PreparedService::new(law.clone(), grant(&law)).unwrap();
    let mut a = MemoryLedger::default();
    let mut b = MemoryLedger::default();
    let query = id(0, 10);
    {
        let _unused = anchor.permit(&mut a, SINK, query).unwrap();
    }
    assert_eq!(a.encode().unwrap(), b.encode().unwrap());
    assert_eq!(run(&anchor, &mut a, query, 200), Ok(false));
    assert_eq!(run(&prepare(), &mut b, query, 201), Ok(true));
    assert_eq!(a.encode().unwrap(), b.encode().unwrap());
}

#[test]
fn overlapping_windows_need_the_relaxed_policy_and_still_cannot_repeat() {
    let text = LAW
        .replace("window disjoint", "")
        .replace("cadence fixed(10)", "");
    let law = Decision::compile(&text).unwrap();
    let s = PreparedService::new(law.clone(), grant(&law)).unwrap();
    let mut ledger = MemoryLedger::default();
    assert_eq!(run(&s, &mut ledger, id(0, 10), 200), Ok(false));
    assert_eq!(run(&s, &mut ledger, id(1, 12), 201), Ok(true));
    assert_eq!(
        run(&s, &mut ledger, id(1, 13), 201),
        Err(WindowError::Overlap)
    );
    assert_eq!(
        run(&s, &mut ledger, id(2, 11), 201),
        Err(WindowError::Cadence)
    );
}

struct Unavailable;

impl ReleaseLedger for Unavailable {
    fn claim(&mut self, request: ReleaseClaim<'_>) -> Result<(), WindowError> {
        assert_eq!((request.id(), request.sink_id()), (id(0, 10), SINK));
        Err(WindowError::Storage(std::io::ErrorKind::PermissionDenied))
    }
}

#[test]
fn ledger_failure_yields_no_result_and_damaged_state_never_resets() {
    let s = prepare();
    assert!(matches!(
        run(&s, &mut Unavailable, id(0, 10), 201),
        Err(WindowError::Storage(_))
    ));
    let mut memory = MemoryLedger::default();
    let bytes = memory.encode().unwrap();
    assert_eq!(
        bytes,
        MemoryLedger::decode(&bytes).unwrap().encode().unwrap()
    );
    run(&s, &mut memory, id(0, 10), 200).unwrap();
    let bytes = memory.encode().unwrap();
    let mut recovered = MemoryLedger::decode(&bytes).unwrap();
    assert_eq!(
        run(&s, &mut recovered, id(0, 10), 200),
        Err(WindowError::Overlap)
    );
    for i in 0..bytes.len() {
        assert_eq!(
            MemoryLedger::decode(&bytes[..i]).err(),
            Some(WindowError::CorruptLedger)
        );
        let mut changed = bytes;
        changed[i] ^= 1;
        assert_eq!(
            MemoryLedger::decode(&changed).err(),
            Some(WindowError::CorruptLedger)
        );
    }
}

struct Directory(PathBuf);
impl Directory {
    fn create() -> Self {
        static INDEX: AtomicU64 = AtomicU64::new(0);
        let index = INDEX.fetch_add(1, Ordering::Relaxed);
        let path =
            std::env::temp_dir().join(format!("pasco-window-{}-{index}", std::process::id()));
        fs::create_dir(&path).unwrap();
        Self(path)
    }
}
impl Drop for Directory {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

#[test]
fn durable_claims_survive_restart_and_fail_closed_on_corruption() {
    let dir = Directory::create();
    let path = dir.0.join("release");
    assert!(FileLedger::open(&path).is_err());
    let s = prepare();
    let mut ledger = FileLedger::create(&path).unwrap();
    assert!(FileLedger::create(&path).is_err());
    assert_eq!(run(&s, &mut ledger, id(0, 10), 200), Ok(false));
    drop(ledger);
    let mut resumed = FileLedger::open(&path).unwrap();
    assert_eq!(
        run(&s, &mut resumed, id(0, 10), 201),
        Err(WindowError::Overlap)
    );
    assert_eq!(run(&s, &mut resumed, id(100, 20), 201), Ok(true));
    let law = Decision::compile(LAW).unwrap();
    let other = PreparedService::new(
        law.clone(),
        WindowGrant {
            sink_id: SINK + 1,
            ..grant(&law)
        },
    )
    .unwrap();
    let p = other.permit(&mut resumed, SINK + 1, id(200, 30)).unwrap();
    assert_eq!(
        other.run_window(&[201; 100], &mut Fuel::new(3232), p).err(),
        Some(WindowError::WrongSink)
    );
    let mut another = FileLedger::open(&path).unwrap();
    assert_eq!(run(&s, &mut another, id(200, 30), 201), Ok(true));
    assert_eq!(
        run(&s, &mut resumed, id(300, 40), 201),
        Err(WindowError::Exhausted)
    );
    fs::write(&path, b"").unwrap();
    assert_eq!(
        run(&s, &mut resumed, id(200, 30), 201),
        Err(WindowError::CorruptLedger)
    );
    assert_eq!(
        FileLedger::open(&path).err(),
        Some(WindowError::CorruptLedger)
    );
    #[cfg(unix)]
    {
        let symlink = dir.0.join("link");
        std::os::unix::fs::symlink(&path, &symlink).unwrap();
        assert_eq!(
            FileLedger::open(&symlink).err(),
            Some(WindowError::CorruptLedger)
        );
    }
}

#[test]
fn simultaneous_file_clients_can_collect_only_one_release() {
    let dir = Directory::create();
    let path = dir.0.join("release");
    FileLedger::create(&path).unwrap();
    let ledgers: Vec<_> = (0..6).map(|_| FileLedger::open(&path).unwrap()).collect();
    let s = prepare();
    let start = Barrier::new(ledgers.len());
    let won = std::thread::scope(|scope| {
        let threads: Vec<_> = ledgers
            .into_iter()
            .map(|mut ledger| {
                scope.spawn({
                    let start = &start;
                    let service = &s;
                    move || {
                        start.wait();
                        run(service, &mut ledger, id(0, 10), 201).is_ok()
                    }
                })
            })
            .collect();
        threads
            .into_iter()
            .map(|h| usize::from(h.join().unwrap()))
            .sum::<usize>()
    });
    assert_eq!(won, 1);
    assert_eq!(
        run(&s, &mut FileLedger::open(&path).unwrap(), id(0, 10), 201),
        Err(WindowError::Overlap)
    );
}

// Build disk fixtures through the public checkpoint API. The file mirrors
// the same PWL1 bytes on separate blocks, with no extra private data.
type Checkpoint = [u8; 116];
const MIRROR: usize = 4096;
const FILE_SIZE: usize = MIRROR + size_of::<Checkpoint>();

fn checkpoints(s: &PreparedService) -> [Checkpoint; 4] {
    let mut memory = MemoryLedger::default();
    std::array::from_fn(|i| {
        if i != 0 {
            run(s, &mut memory, id((i as u64 - 1) * 100, i as u64 * 10), 200).unwrap();
        }
        memory.encode().unwrap()
    })
}

fn image(first: Checkpoint, second: Checkpoint) -> [u8; FILE_SIZE] {
    let mut bytes = [0; FILE_SIZE];
    bytes[..first.len()].copy_from_slice(&first);
    bytes[MIRROR..].copy_from_slice(&second);
    bytes
}

#[test]
fn each_synced_copy_alone_prevents_replay_and_preserves_the_budget() {
    let dir = Directory::create();
    let path = dir.0.join("ledger");
    let s = prepare();
    let [empty, _, second, third] = checkpoints(&s);
    let mut ledger = FileLedger::create(&path).unwrap();
    assert_eq!(fs::read(&path).unwrap(), image(empty, empty));
    assert_eq!(run(&s, &mut ledger, id(0, 10), 200), Ok(false));
    assert_eq!(run(&s, &mut ledger, id(100, 20), 201), Ok(true));
    drop(ledger);
    let committed = fs::read(&path).unwrap();
    assert_eq!(committed, image(second, second));

    for offset in [0, MIRROR] {
        let mut damaged = committed.clone();
        damaged[offset + second.len() - 1] ^= 1;
        fs::write(&path, damaged).unwrap();
        let mut recovered = FileLedger::open(&path).unwrap();
        assert_eq!(
            run(&s, &mut recovered, id(100, 20), 200),
            Err(WindowError::Overlap)
        );
        assert_eq!(run(&s, &mut recovered, id(200, 30), 201), Ok(true));
        assert_eq!(fs::read(&path).unwrap(), image(third, third));
        let mut reopened = FileLedger::open(&path).unwrap();
        assert_eq!(
            run(&s, &mut reopened, id(300, 40), 200),
            Err(WindowError::Exhausted)
        );
    }
}

#[test]
fn interrupted_mirroring_keeps_the_newer_claim_in_either_slot() {
    let dir = Directory::create();
    let path = dir.0.join("ledger");
    let s = prepare();
    let [empty, first, second, third] = checkpoints(&s);
    // Start zero is a real claim and must sort above an empty checkpoint.
    for (old, new, duplicate, next, expected) in [
        (empty, first, id(0, 10), id(100, 20), second),
        (first, second, id(100, 20), id(200, 30), third),
    ] {
        for interrupted in [image(old, new), image(new, old)] {
            fs::write(&path, interrupted).unwrap();
            let mut resumed = FileLedger::open(&path).unwrap();
            assert_eq!(
                run(&s, &mut resumed, duplicate, 201),
                Err(WindowError::Overlap)
            );
            assert_eq!(run(&s, &mut resumed, next, 200), Ok(false));
            assert_eq!(fs::read(&path).unwrap(), image(expected, expected));
        }
    }
}

#[test]
fn newer_epoch_wins_even_when_its_spent_count_is_lower() {
    let dir = Directory::create();
    let path = dir.0.join("ledger");
    let s = prepare();
    let [_, _, older, _] = checkpoints(&s);
    let law = Decision::compile(LAW).unwrap();
    let scope = WindowGrant {
        epoch: 3,
        first_tick: 30,
        ..grant(&law)
    };
    let next = PreparedService::new(law, scope).unwrap();
    let tick = |start, tick| WindowId {
        epoch: 3,
        start,
        tick,
    };
    let mut memory = MemoryLedger::decode(&older).unwrap();
    run(&next, &mut memory, tick(200, 30), 201).unwrap();
    let newer = memory.encode().unwrap();

    fs::write(&path, image(newer, older)).unwrap();
    let mut resumed = FileLedger::open(&path).unwrap();
    assert_eq!(
        run(&s, &mut resumed, id(200, 30), 200),
        Err(WindowError::Epoch)
    );
    assert_eq!(
        run(&next, &mut resumed, tick(200, 30), 200),
        Err(WindowError::Overlap)
    );
    assert_eq!(run(&next, &mut resumed, tick(300, 40), 200), Ok(false));
}

#[test]
fn damaged_or_conflicting_mirrors_never_reinitialize_the_allowance() {
    let dir = Directory::create();
    let path = dir.0.join("ledger");
    let s = prepare();
    let [_, first, second, third] = checkpoints(&s);
    let mut corrupted = image(first, second);
    corrupted[0] ^= 1;
    corrupted[MIRROR + 1] ^= 1;
    // Same last offset as 'second', but only one window spent.
    let mut divergent = MemoryLedger::default();
    run(&s, &mut divergent, id(100, 10), 200).unwrap();
    let conflict = divergent.encode().unwrap();
    for broken in [
        corrupted,
        image(second, conflict),
        image(conflict, second),
        image(first, third),
    ] {
        fs::write(&path, image(first, first)).unwrap();
        let mut existing = FileLedger::open(&path).unwrap();
        fs::write(&path, broken).unwrap();
        assert_eq!(
            FileLedger::open(&path).err(),
            Some(WindowError::CorruptLedger)
        );
        assert_eq!(
            run(&s, &mut existing, id(100, 20), 201),
            Err(WindowError::CorruptLedger)
        );
        assert_eq!(fs::read(&path).unwrap(), broken);
    }
    for len in [first.len() - 1, first.len() + 1, MIRROR - 1, FILE_SIZE + 1] {
        let mut bytes = image(first, second).to_vec();
        bytes.resize(len, 0);
        fs::write(&path, bytes).unwrap();
        assert_eq!(
            FileLedger::open(&path).err(),
            Some(WindowError::CorruptLedger)
        );
    }
}

#[test]
fn legacy_checkpoint_and_interrupted_extension_upgrade_on_success_only() {
    let dir = Directory::create();
    let path = dir.0.join("ledger");
    let s = prepare();
    let [_, first, second, _] = checkpoints(&s);
    let extending = image(first, second);
    for len in [first.len(), MIRROR, MIRROR + 1, FILE_SIZE - 1] {
        let old = &extending[..len];
        fs::write(&path, old).unwrap();
        let mut resumed = FileLedger::open(&path).unwrap();
        assert_eq!(
            run(&s, &mut resumed, id(0, 10), 201),
            Err(WindowError::Overlap)
        );
        assert_eq!(fs::read(&path).unwrap(), old);
        assert_eq!(run(&s, &mut resumed, id(100, 20), 201), Ok(true));
        assert_eq!(fs::read(&path).unwrap(), image(second, second));
    }
    let mut incomplete = extending[..FILE_SIZE - 1].to_vec();
    incomplete[0] ^= 1;
    fs::write(&path, incomplete).unwrap();
    assert_eq!(
        FileLedger::open(&path).err(),
        Some(WindowError::CorruptLedger)
    );
}

#[cfg(unix)]
#[test]
fn stale_file_handles_refuse_replacements_and_symlinks_to_the_same_inode() {
    use std::os::unix::fs::symlink;
    let dir = Directory::create();
    let path = dir.0.join("ledger");
    let moved = dir.0.join("moved");
    let s = prepare();
    let mut created = FileLedger::create(&path).unwrap();
    run(&s, &mut created, id(0, 10), 200).unwrap();
    let mut opened = FileLedger::open(&path).unwrap();
    let original = fs::read(&path).unwrap();
    fs::rename(&path, &moved).unwrap();

    // A new regular file of the same length is still a different ledger.
    FileLedger::create(&path).unwrap();
    let replacement = fs::read(&path).unwrap();
    for stale in [&mut created, &mut opened] {
        assert!(run(&s, stale, id(100, 20), 201).is_err());
    }
    assert_eq!(fs::read(&path).unwrap(), replacement);
    assert_eq!(fs::read(&moved).unwrap(), original);

    // Following this link would produce the expected device and inode.
    fs::remove_file(&path).unwrap();
    symlink(&moved, &path).unwrap();
    assert_eq!(
        FileLedger::open(&path).err(),
        Some(WindowError::CorruptLedger)
    );
    assert!(run(&s, &mut opened, id(100, 20), 201).is_err());
    assert_eq!(fs::read(&moved).unwrap(), original);
}
