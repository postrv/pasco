//! Check owner closure independently of a candidate's own reachable subset.
//! Each in-memory ledger represents one isolated shadow replay.
use pasco::Fuel;
use pasco::decision::temporal::{
    Action, AdmissionError, Binding, Controller, Limits, ReleasedBits, Selector, Signal, Stage,
    StageError, Status, TemporalMonitor,
};
use pasco::decision::{WindowError, WindowGrant, WindowId};
use pasco::digest::{Digest, sha256};
use std::cell::RefCell;

const OWNER: &str = include_str!("../examples/canary.law.pasco");
const COUNT: &str = include_str!("../examples/canary.impl.pasco");
const FAST: &str = include_str!("../examples/fast.strategy.pasco");
const SLOW: &str = include_str!("../examples/slow.strategy.pasco");
const FORGETFUL: &str = include_str!("../examples/forgetful.strategy.pasco");
const GOOD: &[u64] = &[200, 201, 200, 200];
const BAD: &[u64] = &[200, 201, 200, 201];

fn binding(m: &TemporalMonitor) -> Binding {
    Binding {
        monitor_id: m.monitor_id(),
        deployment: 13,
        stage: 7,
        first_start: 100,
        grant: WindowGrant {
            contract_id: m.sensor().contract_id(),
            recipient: m.recipient().to_owned(),
            sink_id: 42,
            epoch: 11,
            first_tick: 3000,
            max_windows: u64::from(m.holds()) + 1,
            max_fuel: 160,
            max_verify: 2000,
        },
    }
}

fn stage(m: &TemporalMonitor) -> Stage<'_> {
    let plan = m.sensor().with_impl(COUNT).unwrap().plan_bytes().unwrap();
    Stage::prepare(m, &plan, sha256(&plan), binding(m)).unwrap()
}

fn policy(source: &str) -> TemporalMonitor {
    let sensor = OWNER.split_once("monitor Canary").unwrap().0;
    TemporalMonitor::compile(&format!("{sensor}{source}")).unwrap()
}

#[test]
fn admission_charges_closure_and_witness_independently() {
    let m = TemporalMonitor::compile(OWNER).unwrap();
    let admit = |source, limits| m.admit(source, limits);
    let mut exact = Limits {
        states: 20,
        edges: 60,
        witness_ticks: 0,
        ..Limits::default()
    };
    let usage = admit(FAST, exact).unwrap().usage();
    assert_eq!(
        (usage.states, usage.edges, usage.witness_ticks),
        (20, 60, 0)
    );
    exact.scratch_bytes = usage.scratch_bytes;
    assert_eq!(admit(SLOW, exact).unwrap().usage(), usage);
    for (resource, limits) in [
        ("states", Limits { states: 0, ..exact }),
        (
            "states",
            Limits {
                states: 19,
                ..exact
            },
        ),
        ("edges", Limits { edges: 59, ..exact }),
        (
            "scratch bytes",
            Limits {
                scratch_bytes: usage.scratch_bytes - 1,
                ..exact
            },
        ),
    ] {
        let Err(AdmissionError::Unknown {
            resource: exhausted,
            used,
        }) = admit(FAST, limits)
        else {
            panic!("incomplete closure must be unknown for {resource}");
        };
        assert_eq!(exhausted, resource);
        assert!(used.states <= limits.states && used.edges <= limits.edges);
        assert!(used.scratch_bytes <= limits.scratch_bytes);
        assert_eq!(used.witness_ticks, 0);
    }
    let Err(AdmissionError::Unsafe { witness, used }) = admit(FORGETFUL, Limits::default()) else {
        panic!("missing counterexample");
    };
    assert_eq!(witness.signals, [Signal::Failed, Signal::Failed]);
    assert_eq!(witness.allowed().collect::<Vec<_>>(), [Action::Rollback]);
    assert_eq!(used.witness_ticks, 2);
    let limits = Limits {
        witness_ticks: 2,
        scratch_bytes: used.scratch_bytes,
        ..Limits::default()
    };
    assert!(matches!(
        admit(FORGETFUL, limits),
        Err(AdmissionError::Unsafe { .. })
    ));
    let short = Limits {
        witness_ticks: 1,
        ..limits
    };
    assert!(matches!(
        admit(FORGETFUL, short),
        Err(AdmissionError::Unknown {
            resource: "witness ticks",
            ..
        })
    ));
    let short = Limits {
        scratch_bytes: used.scratch_bytes - 1,
        ..limits
    };
    assert!(matches!(
        admit(FORGETFUL, short),
        Err(AdmissionError::Unknown {
            resource: "scratch bytes",
            ..
        })
    ));
    assert!(matches!(
        admit("invalid", exact),
        Err(AdmissionError::Invalid(_))
    ));
}

#[test]
fn shortest_history_can_be_inherited_from_another_strategy() {
    // The early strategy stops immediately on every signal. A predecessor
    // can reach review via failed or via healthy, healthy. The shorter
    // path must win even though the exploration starts with healthy.
    let m = policy(
        "monitor Review {
        sensor release breach failed_when false holds 2 initial first
        state first { healthy allow pause, hold goto wait
                      failed allow rollback, hold goto review inconclusive require pause }
        state wait { healthy require hold goto review
                     failed require pause inconclusive require pause }
        state review { healthy require advance failed require rollback inconclusive require pause }
    }",
    );
    let early = "strategy Early {
        state review { healthy advance failed rollback inconclusive pause }
        state first { healthy pause failed rollback inconclusive pause }
        state wait { healthy hold deadline pause failed pause inconclusive pause }
    }";
    let unsafe_swap = early.replacen("failed rollback", "failed pause", 1);
    let Err(AdmissionError::Unsafe { witness, .. }) = m.admit(&unsafe_swap, Limits::default())
    else {
        panic!("a controller may inherit review even if it cannot reach it alone");
    };
    assert_eq!(witness.signals, [Signal::Failed, Signal::Failed]);
    assert_eq!(witness.node, "review");
    assert_eq!(witness.remaining, 1);
    assert_eq!(witness.proposed, Action::Pause);
    assert_eq!(witness.allowed().collect::<Vec<_>>(), [Action::Rollback]);

    let late = early.replace("healthy pause failed rollback", "healthy hold failed hold");
    let early = m.admit(early, Limits::default()).unwrap();
    let late = m.admit(&late, Limits::default()).unwrap();
    let s = stage(&m);
    let mut fuel = Fuel::new(20);
    for (samples, expected) in [
        (&[GOOD, GOOD][..], Action::Rollback),
        (&[BAD, BAD, BAD][..], Action::Advance),
    ] {
        let mut ledger = s.memory();
        for (i, sample) in samples.iter().enumerate() {
            let last = i + 1 == samples.len();
            let c = if last { &early } else { &late };
            let out = s
                .tick(
                    &mut ledger,
                    c,
                    s.window_id(i as u8).unwrap(),
                    Some(sample),
                    &mut fuel,
                )
                .unwrap();
            // The owner deliberately mapped a false bit to failure.
            assert_eq!(
                out.signal,
                if *sample == GOOD {
                    Signal::Failed
                } else {
                    Signal::Healthy
                }
            );
            assert_eq!(out.action, if last { expected } else { Action::Hold });
        }
    }
    assert_eq!(fuel.remaining(), 0);
}

#[test]
fn rejected_ticks_preserve_the_failure_and_spent_hold_across_plan_and_controller_swaps() {
    let m = TemporalMonitor::compile(OWNER).unwrap();
    let fast = m.admit(FAST, Limits::default()).unwrap();
    let slow = m.admit(SLOW, Limits::default()).unwrap();
    let other =
        TemporalMonitor::compile(&OWNER.replace("failed_when true", "failed_when false")).unwrap();
    let wrong = other.admit(FAST, Limits::default()).unwrap();
    let rank = m.sensor().plan_bytes().unwrap();
    let old = Stage::prepare(&m, &rank, sha256(&rank), binding(&m)).unwrap();
    let s = stage(&m);
    let mut ledger = old.memory();
    let first = old.window_id(0).unwrap();
    let second = s.window_id(1).unwrap();
    assert_eq!(
        second,
        WindowId {
            epoch: 11,
            start: 104,
            tick: 3060
        }
    );
    let mut fuel = Fuel::new(168);
    let out = old
        .tick(&mut ledger, &slow, first, Some(BAD), &mut fuel)
        .unwrap();
    let open = Status::Open {
        ticks: 1,
        remaining: 4,
    };
    assert_eq!(out.status, open);
    assert_eq!(fuel.remaining(), 8);
    for stale in [
        first,
        s.window_id(2).unwrap(),
        WindowId {
            tick: 3061,
            ..second
        },
        WindowId {
            start: 103,
            ..second
        },
        WindowId {
            epoch: 12,
            ..second
        },
    ] {
        assert_eq!(
            s.tick(&mut ledger, &fast, stale, Some(BAD), &mut fuel),
            Err(StageError::Schedule)
        );
    }
    let mut other_binding = binding(&m);
    other_binding.stage += 1;
    let other_stage = Stage::prepare(&m, &rank, sha256(&rank), other_binding).unwrap();
    assert_eq!(
        other_stage.tick(&mut ledger, &fast, second, Some(BAD), &mut fuel),
        Err(StageError::Binding)
    );
    assert_eq!(
        s.tick(&mut ledger, &wrong, second, Some(BAD), &mut fuel),
        Err(StageError::Controller)
    );
    assert_eq!(
        s.tick(&mut ledger, &fast, second, Some(&[0]), &mut fuel),
        Err(StageError::Window(WindowError::Width))
    );
    assert_eq!(fuel.remaining(), 8);
    let mut short = Fuel::new(3);
    assert!(matches!(
        s.tick(&mut ledger, &fast, second, Some(BAD), &mut short),
        Err(StageError::Window(WindowError::Fuel(_)))
    ));
    assert_eq!(short.remaining(), 3);
    assert_eq!(
        s.tick(&mut ledger, &fast, second, Some(&[u64::MAX; 4]), &mut fuel),
        Err(StageError::Window(WindowError::Scalar))
    );
    assert_eq!(fuel.remaining(), 4);
    assert_eq!(s.status(&mut ledger).unwrap(), open);
    let out = s
        .tick(&mut ledger, &fast, second, Some(BAD), &mut fuel)
        .unwrap();
    assert_eq!(out.action, Action::Rollback);
    assert_eq!(fuel.remaining(), 0);
    assert_eq!(old.status(&mut ledger).unwrap(), out.status);
}

struct Adaptive<'a> {
    early: &'a Controller,
    late: &'a Controller,
    seen: RefCell<Vec<Vec<Option<bool>>>>,
}

impl Selector for Adaptive<'_> {
    fn select(&self, prior: &[Option<ReleasedBits>]) -> &Controller {
        let values: Vec<_> = prior
            .iter()
            .map(|value| value.map(ReleasedBits::value))
            .collect();
        let early = values.first() == Some(&Some(false));
        self.seen.borrow_mut().push(values);
        if early { self.early } else { self.late }
    }
}

#[test]
fn selection_sees_prior_released_bits_newest_first_and_equal_histories_agree() {
    let m = TemporalMonitor::compile(OWNER).unwrap();
    let early = m.admit(FAST, Limits::default()).unwrap();
    let late = m.admit(SLOW, Limits::default()).unwrap();
    let rank = m.sensor().plan_bytes().unwrap();
    let reference = Stage::prepare(&m, &rank, sha256(&rank), binding(&m)).unwrap();
    let count = stage(&m);
    let replay = |s: &Stage<'_>, samples: [&[u64]; 4]| {
        let selector = Adaptive {
            early: &early,
            late: &late,
            seen: RefCell::default(),
        };
        let mut ledger = s.memory();
        let mut fuel = Fuel::new(640);
        let mut trace = Vec::new();
        for (i, sample) in samples.iter().enumerate() {
            trace.push(
                s.tick_selected(
                    &mut ledger,
                    &selector,
                    s.window_id(i as u8).unwrap(),
                    Some(sample),
                    &mut fuel,
                )
                .unwrap(),
            );
        }
        assert_eq!(
            s.tick_selected(
                &mut ledger,
                &selector,
                s.window_id(4).unwrap(),
                None,
                &mut fuel
            ),
            Err(StageError::Terminal)
        );
        let high = Some(true);
        let low = Some(false);
        assert_eq!(
            selector.seen.into_inner(),
            [vec![], vec![high], vec![low, high], vec![low, low, high]]
        );
        assert_eq!(
            trace.iter().map(|o| o.controller_id).collect::<Vec<_>>(),
            [late.id(), late.id(), early.id(), early.id()]
        );
        assert_eq!(trace.last().unwrap().action, Action::Advance);
        trace
    };
    assert_eq!(
        replay(&reference, [BAD, GOOD, GOOD, GOOD]),
        replay(
            &count,
            [&[333, 444, 555, 666], &[1; 4], &[0, 99, 299, 45], &[200; 4]]
        )
    );
}

#[test]
fn the_last_tick_must_fit_sensor_grant_clock_and_offsets() {
    for law in [
        OWNER.replace("sensor release breach", "sensor audit breach"),
        OWNER.replace("sensor release breach", "sensor release secret"),
        OWNER.replace("window disjoint", ""),
        OWNER.replace("cadence fixed(60)", ""),
        OWNER.replace("budget 6", ""),
        OWNER.replace("budget 6", "budget 5"),
        OWNER
            .replace("quota 1", "quota 2")
            .replace("emit release <- breach", "emit release <- breach, breach")
            .replace("fuel <= 160", "fuel <= 320"),
    ] {
        assert!(TemporalMonitor::compile(&law).is_err(), "{law}");
    }
    let m = TemporalMonitor::compile(OWNER).unwrap();
    let plan = m.sensor().plan_bytes().unwrap();
    let pin = sha256(&plan);
    let prepare = |b| Stage::prepare(&m, &plan, pin, b);
    let mut b = binding(&m);
    assert!(Stage::prepare(&m, &plan, Digest::ZERO, b.clone()).is_err());
    b.grant.max_windows = 5;
    assert!(matches!(prepare(b), Err(StageError::Binding)));
    let mut b = binding(&m);
    b.monitor_id = Digest::ZERO;
    assert!(matches!(prepare(b), Err(StageError::Binding)));
    let mut b = binding(&m);
    b.grant.first_tick = u64::MAX - 5 * 60;
    b.first_start = u64::MAX - 6 * 4;
    let s = prepare(b.clone()).unwrap();
    assert_eq!(s.window_id(5).unwrap().tick, u64::MAX);
    assert_eq!(s.window_id(6), Err(StageError::Schedule));
    let mut too_late = b.clone();
    too_late.grant.first_tick += 1;
    b.first_start += 1;
    for bad in [too_late, b] {
        assert!(matches!(
            prepare(bad),
            Err(StageError::Window(WindowError::Overflow))
        ));
    }
}

#[test]
fn the_deadline_converts_only_optional_holds_and_missing_data_costs_no_sensor_fuel() {
    for (holds, history, expected) in [
        (0, vec![Some(GOOD)], Action::Pause),
        (1, vec![Some(BAD), Some(BAD)], Action::Rollback),
        (4, vec![Some(GOOD); 5], Action::Advance),
        (5, vec![Some(GOOD), None], Action::Pause),
        (5, vec![None], Action::Pause),
    ] {
        let m =
            TemporalMonitor::compile(&OWNER.replace("holds 5", &format!("holds {holds}"))).unwrap();
        let c = m.admit(SLOW, Limits::default()).unwrap();
        let s = stage(&m);
        let mut ledger = s.memory();
        let mut fuel = Fuel::new(4 * history.iter().flatten().count());
        for (i, sample) in history.iter().copied().enumerate() {
            let outcome = s
                .tick(
                    &mut ledger,
                    &c,
                    s.window_id(i as u8).unwrap(),
                    sample,
                    &mut fuel,
                )
                .unwrap();
            assert_eq!(
                outcome.action,
                if i + 1 == history.len() {
                    expected
                } else {
                    Action::Hold
                }
            );
            if sample.is_none() {
                assert_eq!(outcome.signal, Signal::Inconclusive);
            }
        }
        assert_eq!(fuel.remaining(), 0);
        let Status::Pending(p) = s.status(&mut ledger).unwrap() else {
            panic!()
        };
        assert_eq!(p.action, expected);
        assert_eq!(p.tick, 3000 + 60 * (history.len() as u64 - 1));
    }
}

#[test]
fn maximum_deadline_covers_256_ticks_and_full_length_witness() {
    let source = OWNER
        .split_once("monitor Canary")
        .unwrap()
        .0
        .replace("budget 6", "budget 256");
    let m = TemporalMonitor::compile(&format!("{source} monitor Long {{
        sensor release breach failed_when true holds 255 initial wait
        state wait {{ healthy require hold goto wait failed require rollback inconclusive require pause }}
    }}")).unwrap();
    let proposal = "strategy Wait { state wait {
        healthy hold deadline pause failed rollback inconclusive pause
    } }";
    let c = m.admit(proposal, Limits::default()).unwrap();
    assert_eq!(c.usage().states, 256);
    assert_eq!(c.usage().edges, 768);
    let bad = proposal.replace("deadline pause", "deadline hold");
    let Err(AdmissionError::Unsafe { witness, used }) = m.admit(&bad, Limits::default()) else {
        panic!("missing full-length deadline counterexample");
    };
    assert_eq!(used.witness_ticks, 256);
    assert_eq!(witness.signals, vec![Signal::Healthy; 256]);
    assert_eq!(witness.remaining, 0);
    assert_eq!(witness.allowed().collect::<Vec<_>>(), [Action::Pause]);

    let s = stage(&m);
    let mut ledger = s.memory();
    let mut fuel = Fuel::new(256 * 4);
    for index in 0..=u8::MAX {
        let out = s
            .tick(
                &mut ledger,
                &c,
                s.window_id(index).unwrap(),
                Some(GOOD),
                &mut fuel,
            )
            .unwrap();
        if index < u8::MAX {
            assert_eq!(
                out.status,
                Status::Open {
                    ticks: u16::from(index) + 1,
                    remaining: 254 - index
                }
            );
        } else {
            assert_eq!(out.action, Action::Pause);
        }
    }
    assert_eq!(fuel.remaining(), 0);
    let Status::Pending(intent) = s.status(&mut ledger).unwrap() else {
        panic!()
    };
    assert_eq!(intent.tick, 3000 + 255 * 60);
    assert_eq!(
        s.acknowledge(&mut ledger, Digest::ZERO),
        Err(StageError::Acknowledgement)
    );
    assert_eq!(s.status(&mut ledger).unwrap(), Status::Pending(intent));
    s.acknowledge(&mut ledger, intent.key).unwrap();
    assert_eq!(s.status(&mut ledger).unwrap(), Status::Done(intent));
    assert_eq!(
        s.acknowledge(&mut ledger, intent.key),
        Err(StageError::Acknowledgement)
    );
}

#[test]
fn identities_bind_monitor_semantics_and_ignore_declaration_order() {
    let m = TemporalMonitor::compile(OWNER).unwrap();
    let fast = m.admit(FAST, Limits::default()).unwrap();
    let reordered = |source: &str| {
        let (head, rows) = source.split_once("state fresh").unwrap();
        let (first, rest) = rows.split_once("state one").unwrap();
        let (second, tail) = rest.split_once("state two").unwrap();
        format!("{head}state one{second}state fresh{first}state two{tail}")
    };
    let changed = reordered(OWNER).replace("allow hold, advance", "allow advance, hold");
    let same = TemporalMonitor::compile(&changed).unwrap();
    assert_eq!(same.monitor_id(), m.monitor_id());
    let renamed = reordered(FAST).replace("strategy Fast", "strategy Other");
    let equivalent = same.admit(&renamed, Limits::default()).unwrap();
    assert_eq!(equivalent.id(), fast.id());
    assert_ne!(m.admit(SLOW, Limits::default()).unwrap().id(), fast.id());

    for source in [
        OWNER.replace("holds 5", "holds 4"),
        OWNER.replace("failed_when true", "failed_when false"),
        OWNER.replace("initial fresh", "initial red"),
        OWNER.replacen("goto one", "goto two", 1),
        OWNER.replace("allow hold, advance", "allow hold, pause"),
        OWNER.replace("201ms", "202ms"),
    ] {
        assert_ne!(
            TemporalMonitor::compile(&source).unwrap().monitor_id(),
            m.monitor_id()
        );
    }
}
