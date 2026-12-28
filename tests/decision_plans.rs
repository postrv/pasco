//! Physical admission, canonical encoding, and the host path after replay.
use pasco::Fuel;
use pasco::decision::{
    Decision, MemoryLedger, PreparedService, WindowError, WindowGrant, WindowId,
    plan::MAX_PLAN_BYTES,
};
use pasco::digest::{Digest, sha256};
use std::fs;
use std::process::Command;

const LAW: &str = include_str!("../examples/latency.law.pasco");
const COUNT: &str = "implement breach = CountAtLeast(batch, 201ms) >= 6";
const BELOW: &str = "implement breach = CountBelow(batch, 201ms) <= 94";

#[test]
fn pin_covers_equivalent_plans_with_the_same_cost_and_proof() {
    let law = Decision::compile(LAW).unwrap();
    let count = law.with_impl(COUNT).unwrap();
    let below = law.with_impl(BELOW).unwrap();
    assert_eq!(law.contract_id(), sha256(&law.owner_bytes()));
    assert_eq!(law.owner_bytes(), count.owner_bytes());
    assert_eq!(count.certificate(), below.certificate());
    assert_eq!(count.cost(), below.cost());
    assert_ne!(count.impl_id(), below.impl_id());
    let bytes = count.plan_bytes().unwrap();
    let other = below.plan_bytes().unwrap();
    let pin = sha256(&bytes);
    assert_eq!(
        pin.to_string(),
        "c172aaaa50cf96bb2df7a495d200777a2ca051a13c761477dc4681a403c6f10c"
    );
    assert_eq!(pin.to_string().parse::<Digest>().unwrap(), pin);
    for bad in [
        "".to_owned(),
        "0".repeat(63),
        "0".repeat(65),
        "A".repeat(64),
        "ß".repeat(32),
    ] {
        assert!(bad.parse::<Digest>().is_err());
    }
    assert!(law.load_plan(&other, pin).is_err());
    assert_eq!(
        law.load_plan(&other, sha256(&other)).unwrap().impl_id(),
        below.impl_id()
    );
    assert_eq!(
        law.load_plan(&bytes, pin).unwrap().plan_bytes().unwrap(),
        bytes
    );
    for changed in [
        LAW.replace("release", "elsewhere"),
        LAW.replace("budget 3", "budget 7"),
        LAW.replace("Milliseconds", "Microseconds")
            .replace("201ms", "201us"),
    ] {
        let changed = Decision::compile(&changed).unwrap();
        assert!(changed.load_plan(&bytes, pin).is_err());
    }
}

#[test]
fn truncation_and_mutation_are_checked_even_when_repinned() {
    let law = Decision::compile(LAW).unwrap();
    let bytes = law.with_impl(COUNT).unwrap().plan_bytes().unwrap();
    for n in 0..bytes.len() {
        let prefix = &bytes[..n];
        assert!(law.load_plan(prefix, sha256(prefix)).is_err());
        let mut other = bytes.clone();
        other[n] ^= 1;
        assert!(law.load_plan(&other, sha256(&other)).is_err(), "byte {n}");
    }
    for len in [bytes.len() + 1, MAX_PLAN_BYTES + 1] {
        let mut other = bytes.clone();
        other.resize(len, 0);
        assert!(law.load_plan(&other, sha256(&other)).is_err());
    }
}

#[test]
fn loaded_programs_replay_native_results_and_prices() {
    for (src, imp) in [
        (LAW, COUNT),
        (LAW, BELOW),
        (LAW, "implement breach = breach"),
        (
            include_str!("../examples/evaluation.law.pasco"),
            include_str!("../examples/evaluation.impl.pasco"),
        ),
        (
            include_str!("../examples/quality.law.pasco"),
            include_str!("../examples/quality.impl.pasco"),
        ),
    ] {
        let law = Decision::compile(src).unwrap();
        let plan = law.with_impl(imp).unwrap();
        let bytes = plan.plan_bytes().unwrap();
        let loaded = law.load_plan(&bytes, sha256(&bytes)).unwrap();
        assert_eq!(loaded.cost(), plan.cost());
        assert_eq!(loaded.impl_id(), plan.impl_id());
        assert_eq!(loaded.contract_id(), law.contract_id());
        for case in law.cases(None, 256, None).unwrap().cases {
            let mut fuel = Fuel::new(plan.cost().work);
            assert_eq!(
                loaded.evaluate(&case.input, &mut fuel).unwrap(),
                case.expected
            );
            assert_eq!(fuel.remaining(), 0);
        }
    }
}

#[test]
fn reloading_a_plan_does_not_reset_the_ledger() {
    let law = Decision::compile(LAW).unwrap();
    let grant = WindowGrant {
        contract_id: law.contract_id(),
        recipient: "release".into(),
        sink_id: 12,
        epoch: 1,
        first_tick: 0,
        max_windows: 2,
        max_fuel: 3232,
        max_verify: 2000,
    };
    let old = law.plan_bytes().unwrap();
    let bytes = law.with_impl(COUNT).unwrap().plan_bytes().unwrap();
    let new_pin = sha256(&bytes);
    let original = PreparedService::from_plan(&law, &old, sha256(&old), grant.clone()).unwrap();
    let new = PreparedService::from_plan(&law, &bytes, new_pin, grant.clone()).unwrap();
    assert_eq!((original.work(), new.work()), (3232, 100));
    for bad in [
        WindowGrant {
            max_verify: 1999,
            ..grant.clone()
        },
        WindowGrant {
            max_fuel: 100,
            ..grant.clone()
        },
        WindowGrant {
            recipient: "other".into(),
            ..grant.clone()
        },
        WindowGrant {
            contract_id: Digest::ZERO,
            ..grant.clone()
        },
    ] {
        assert!(PreparedService::from_plan(&law, &bytes, new_pin, bad).is_err());
    }
    let denied = WindowGrant {
        max_verify: 0,
        ..grant
    };
    assert_eq!(
        PreparedService::from_plan(&law, b"bad", new_pin, denied).err(),
        Some(WindowError::Policy.to_string())
    );
    let mut ledger = MemoryLedger::default();
    let mut release = |service: &PreparedService, nth: u64, value: u32| {
        let id = WindowId {
            epoch: 1,
            start: nth * 100,
            tick: nth * 10,
        };
        let permit = service.permit(&mut ledger, 12, id)?;
        let mut fuel = Fuel::new(service.work());
        let out = service.run_window_u32(&[value; 100], &mut fuel, permit)?;
        assert_eq!(fuel.remaining(), 0);
        Ok(out.values().collect::<Vec<_>>())
    };
    assert_eq!(release(&original, 0, 200), Ok(vec![false]));
    assert!(release(&new, 0, 200).is_err());
    assert_eq!(release(&new, 1, 201), Ok(vec![true]));
    assert_eq!(release(&original, 2, 201), Err(WindowError::Exhausted));
}

#[test]
fn cli_preview_requires_the_matching_pin_and_never_overwrites_a_plan() {
    let law = "examples/latency.law.pasco";
    let path = std::env::temp_dir().join(format!("pasco-plan-{}.pdp", std::process::id()));
    let bin = env!("CARGO_BIN_EXE_pasco");
    let export = || {
        Command::new(bin)
            .args([
                "plan",
                "--law",
                law,
                "--impl",
                "examples/latency.impl.pasco",
                "--out",
            ])
            .arg(&path)
            .output()
            .unwrap()
    };
    let output = export();
    assert!(output.status.success(), "{:?}", output.stderr);
    let bytes = fs::read(&path).unwrap();
    assert!(!export().status.success());
    assert_eq!(fs::read(&path).unwrap(), bytes);
    let preview = |pin: &str| {
        Command::new(bin)
            .args(["run", law, "--plan"])
            .arg(&path)
            .args(["--expect-plan", pin, "--batch"])
            .args(["201"; 100])
            .output()
            .unwrap()
    };
    let pin = sha256(&bytes).to_string();
    let ok = preview(&pin);
    assert!(ok.status.success());
    assert!(
        String::from_utf8(ok.stdout)
            .unwrap()
            .contains("breach = true")
    );
    let stale = preview(&Digest::ZERO.to_string());
    assert!(!stale.status.success());
    assert!(stale.stdout.is_empty());
    #[cfg(unix)]
    {
        // Matching the approved digest must never allow a symlink as input.
        let link = path.with_extension("link");
        std::os::unix::fs::symlink(&path, &link).unwrap();
        let refused = Command::new(bin)
            .args(["verify-plan", "--law", law, "--plan"])
            .arg(&link)
            .args(["--expect-plan", &pin])
            .output()
            .unwrap();
        fs::remove_file(link).unwrap();
        assert!(!refused.status.success());
        assert!(refused.stdout.is_empty());
        assert!(String::from_utf8_lossy(&refused.stderr).contains("regular plan file"));
    }
    fs::remove_file(path).unwrap();
}
