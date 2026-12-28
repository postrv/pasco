//! Compose is a read-only preflight. Delivery enforces the same composition
//! when provisioning a real local register and after a controller swap.
use pasco::decision::temporal::repair::{Repair, Request};
use pasco::decision::temporal::{Action, Limits, TemporalMonitor};
use pasco::digest::{Digest, sha256};
use std::fs;
use std::io::Write;
use std::path::PathBuf;
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicUsize, Ordering};

const CANARY: &str = include_str!("../examples/canary.law.pasco");
const RECIPE: &str = "compose Pilot {
    sensor release breach failed_when true
    streak healthy 3 to 5 failed 2
    deadline 6 ticks
    work <= 960
    effects release { advance, rollback, pause }
}";
const AGENT: &str = "strategy Agent { advance after 3 }";

struct Trial {
    dir: PathBuf,
    monitor: TemporalMonitor,
    grant: String,
    rank: Vec<u8>,
    count: Vec<u8>,
}

impl Drop for Trial {
    fn drop(&mut self) {
        fs::remove_dir_all(&self.dir).unwrap();
    }
}

fn source(recipe: &str) -> String {
    let service = CANARY.split_once("monitor Canary").unwrap().0;
    format!("{service}{recipe}\n")
}

impl Trial {
    fn new(recipe: &str) -> Self {
        static SERIAL: AtomicUsize = AtomicUsize::new(0);
        let id = SERIAL.fetch_add(1, Ordering::Relaxed);
        let stamp = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let dir =
            std::env::temp_dir().join(format!("pasco-compose-{}-{stamp}-{id}", std::process::id()));
        fs::create_dir(&dir).unwrap();
        let law = source(recipe);
        let monitor = TemporalMonitor::compile(&law).unwrap();
        let grant = format!(
            "effects v1 monitor {} deployment 7 stage 2 sink 11 epoch 3 first_start 40 \
             first_tick 600 earliest 600 latest 900 initial_bps 500 allow rollback pause\n",
            monitor.monitor_id()
        );
        let rank = monitor.sensor().plan_bytes().unwrap();
        let count = monitor
            .sensor()
            .with_impl(include_str!("../examples/canary.impl.pasco"))
            .unwrap()
            .plan_bytes()
            .unwrap();
        fs::write(dir.join("law"), law).unwrap();
        fs::write(dir.join("strategy"), AGENT).unwrap();
        fs::write(dir.join("plan"), &count).unwrap();
        fs::write(dir.join("effects"), &grant).unwrap();
        Self {
            dir,
            monitor,
            grant,
            rank,
            count,
        }
    }

    fn command(&self, op: &str) -> Command {
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_pasco"));
        cmd.current_dir(&self.dir);
        if op == "compose" {
            cmd.args(["compose", "--law", "law", "--strategy", "strategy"]);
        } else {
            cmd.args(["delivery", op, "--law", "law"]);
        }
        for name in ["plan", "effects"] {
            let bytes = fs::read(self.dir.join(name)).unwrap();
            cmd.arg(format!("--{name}"))
                .arg(name)
                .arg(format!("--expect-{name}"))
                .arg(sha256(&bytes).to_string());
        }
        if op != "compose" {
            cmd.args(["--root", "store"]);
        }
        if op == "tick" {
            cmd.args(["--strategy", "strategy"]);
        }
        cmd
    }

    fn preflight(&self, code: i32) -> String {
        let result = invoke(&mut self.command("compose"), "", code);
        assert_eq!(field(&result, "schema"), r#""pasco.compose/v1""#);
        assert_eq!(fs::read_dir(&self.dir).unwrap().count(), 4);
        result
    }

    fn rejected_before_provisioning(&self) {
        self.preflight(1);
        let store = self.dir.join("store");
        fs::create_dir(&store).unwrap();
        invoke(&mut self.command("init"), "", 1);
        assert_eq!(fs::read_dir(store).unwrap().count(), 0);
    }
}

fn invoke(cmd: &mut Command, input: &str, code: i32) -> String {
    let mut child = cmd
        .arg("--json")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    if let Err(err) = child.stdin.take().unwrap().write_all(input.as_bytes()) {
        // Rejection of a pinned artifact can close stdin before the sample.
        assert_eq!(code, 1);
        assert_eq!(err.kind(), std::io::ErrorKind::BrokenPipe);
    }
    let out = child.wait_with_output().unwrap();
    assert_eq!(out.status.code(), Some(code), "{out:?}");
    assert!(out.stderr.is_empty(), "{out:?}");
    let text = String::from_utf8(out.stdout).unwrap();
    assert_eq!(text.lines().count(), 1);
    assert_eq!(field(&text, "code"), code.to_string());
    text
}

fn field<'a>(line: &'a str, name: &str) -> &'a str {
    let (_, tail) = line
        .split_once(&format!(r#""{name}":"#))
        .unwrap_or_else(|| panic!("missing {name} in {line}"));
    tail.split([',', '}']).next().unwrap()
}

fn digest(text: &str, name: &str) -> Digest {
    field(text, name).trim_matches('"').parse().unwrap()
}

#[test]
fn preflight_checks_the_physical_work_and_reports_the_narrower_effects() {
    let t = Trial::new(RECIPE);
    let id = t.monitor.admit(AGENT, Limits::default()).unwrap().id();
    let count = t.preflight(0);
    assert_eq!(field(&count, "status"), r#""admitted""#);
    assert_eq!(
        digest(&count, "contract_id"),
        t.monitor.sensor().contract_id()
    );
    assert_eq!(digest(&count, "monitor_id"), t.monitor.monitor_id());
    assert_eq!(digest(&count, "controller_id"), id);
    assert_eq!(digest(&count, "plan_digest"), sha256(&t.count));
    assert_eq!(digest(&count, "effects_digest"), sha256(t.grant.as_bytes()));
    for (name, expected) in [
        ("recipient", r#""release""#),
        ("output", r#""breach""#),
        ("failed_when", "true"),
        ("healthy_min", "3"),
        ("healthy_max", "5"),
        ("failures", "2"),
        ("ticks", "6"),
        ("cadence", "60"),
        ("work_per_tick", "4"),
        ("work_total", "24"),
        ("work_limit", "960"),
        ("states", "20"),
        ("edges", "60"),
        ("deployment", "7"),
        ("stage", "2"),
        ("sink", "11"),
        ("epoch", "3"),
        ("first_start", "40"),
        ("first_tick", "600"),
        ("earliest", "600"),
        ("latest", "900"),
        ("initial_bps", "500"),
    ] {
        assert_eq!(field(&count, name), expected, "{name}");
    }
    assert!(count.contains(r#""effects":["advance","rollback","pause"]"#));
    assert!(count.contains(r#""granted":["rollback","pause"]"#));
    fs::write(t.dir.join("plan"), &t.rank).unwrap();
    let rank = t.preflight(0);
    assert_eq!(digest(&rank, "stage_scope"), digest(&count, "stage_scope"));
    assert_eq!(digest(&rank, "plan_digest"), sha256(&t.rank));
    assert_eq!(field(&rank, "work_per_tick"), "160");
    assert_eq!(field(&rank, "work_total"), "960");
}

#[test]
fn bounded_review_reports_unknown_without_claiming_a_controller_or_stage() {
    let t = Trial::new(RECIPE);
    let review = |args: &[&str], code| invoke(t.command("compose").args(args), "", code);
    let exact = review(&["--max-edges", "60", "--max-states", "20"], 0);
    let default = t.preflight(0);
    for field_name in ["controller_id", "stage_scope"] {
        assert_eq!(digest(&exact, field_name), digest(&default, field_name));
    }
    for limit in [
        ["--max-edges", "59"],
        ["--max-states", "19"],
        ["--max-bytes", "1"],
    ] {
        let report = review(&limit, 4);
        assert_eq!(field(&report, "status"), r#""unknown""#);
        assert!(!report.contains(r#""controller_id""#));
        assert!(!report.contains(r#""stage_scope""#));
    }
    review(&["--max-edges", "59", "--max-edges", "60"], 1);
}

#[test]
fn cost_and_effect_violations_block_both_preflight_and_delivery_init() {
    let capped = Trial::new(&RECIPE.replace("960", "24"));
    capped.preflight(0);
    fs::write(capped.dir.join("plan"), &capped.rank).unwrap();
    capped.rejected_before_provisioning();
    // After a valid init, an unaffordable swap still cannot spend a tick.
    fs::write(capped.dir.join("plan"), &capped.count).unwrap();
    invoke(&mut capped.command("init"), "", 0);
    fs::write(capped.dir.join("plan"), &capped.rank).unwrap();
    let input = "3 40 600 200 201 200 201\n";
    invoke(&mut capped.command("tick"), input, 1);
    fs::write(capped.dir.join("plan"), &capped.count).unwrap();
    let first = invoke(&mut capped.command("tick"), input, 0);
    assert_eq!(field(&first, "action"), r#""hold""#);

    let narrow = Trial::new(&RECIPE.replace("advance, rollback, pause", "rollback"));
    narrow.rejected_before_provisioning();
    let wrong = Trial::new(RECIPE);
    fs::write(
        wrong.dir.join("law"),
        source(&RECIPE.replace("effects release", "effects vault")),
    )
    .unwrap();
    wrong.rejected_before_provisioning();
}

#[test]
fn unsafe_agent_table_is_distinct_from_a_malformed_proposal() {
    let t = Trial::new(RECIPE);
    let repair = Repair::new(&t.monitor);
    let request = repair.request();
    let reply = Request::decode(&request)
        .unwrap()
        .reply(|_| Action::Advance)
        .unwrap();
    let proposal = repair.proposal(&reply).unwrap();
    fs::write(t.dir.join("strategy"), &proposal).unwrap();
    let witness = t.preflight(2);
    assert_eq!(field(&witness, "status"), r#""unsafe""#);
    assert_eq!(field(&witness, "proposed"), r#""advance""#);
    assert!(witness.contains(r#""allowed":["hold"]"#));
    invoke(t.command("compose").args(["--max-witness", "0"]), "", 4);
    fs::write(t.dir.join("strategy"), format!("{proposal}\n{AGENT}")).unwrap();
    assert_eq!(field(&t.preflight(1), "status"), r#""invalid""#);
}

#[test]
fn blocked_artifacts_stale_pins_and_extra_authority_cannot_grant_admission() {
    let t = Trial::new(RECIPE);
    let mut old = t.command("compose");
    fs::write(t.dir.join("plan"), &t.rank).unwrap();
    invoke(&mut old, "", 1);
    let mut old = t.command("compose");
    fs::write(t.dir.join("effects"), format!("{}\n", t.grant)).unwrap();
    invoke(&mut old, "", 1);
    t.preflight(0);
    invoke(t.command("compose").args(["--root", "store"]), "", 1);
    #[cfg(unix)]
    for name in ["law", "plan", "strategy", "effects"] {
        let path = t.dir.join(name);
        let saved = t.dir.join("saved");
        fs::rename(&path, &saved).unwrap();
        std::os::unix::fs::symlink(&saved, &path).unwrap();
        invoke(&mut t.command("compose"), "", 1);
        fs::remove_file(&path).unwrap();
        fs::rename(saved, path).unwrap();
    }
    let mut oversized = AGENT.as_bytes().to_vec();
    oversized.resize(pasco::frontend::MAX_SOURCE + 1, b' ');
    for (name, bytes) in [
        ("plan", b"PDP1".to_vec()),
        ("plan", vec![0; pasco::decision::plan::MAX_PLAN_BYTES + 1]),
        (
            "effects",
            t.grant.replace("rollback pause", "hold").into_bytes(),
        ),
        ("strategy", vec![0xff]),
        ("strategy", oversized),
        ("law", CANARY.as_bytes().to_vec()),
    ] {
        let path = t.dir.join(name);
        let saved = fs::read(&path).unwrap();
        fs::write(&path, bytes).unwrap();
        t.preflight(1);
        fs::write(path, saved).unwrap();
    }
}

#[test]
fn the_reviewed_composition_drives_the_same_recoverable_rollout() {
    let t = Trial::new(RECIPE);
    let report = t.preflight(0);
    fs::create_dir(t.dir.join("store")).unwrap();
    let run = |op: &str, input: &str| {
        let row = invoke(&mut t.command(op), input, 0);
        assert_eq!(digest(&row, "stage_scope"), digest(&report, "stage_scope"));
        row
    };
    run("init", "");
    let first = run("tick", "3 40 600 100 200 201 202\n");
    assert_eq!(field(&first, "action"), r#""hold""#);
    assert_eq!(
        digest(&first, "controller_id"),
        digest(&report, "controller_id")
    );
    fs::write(t.dir.join("plan"), &t.rank).unwrap();
    fs::write(t.dir.join("strategy"), AGENT.replace("after 3", "after 5")).unwrap();
    let second = run("tick", "3 44 660 201 200 201 100\n");
    assert_ne!(
        digest(&first, "controller_id"),
        digest(&second, "controller_id")
    );
    assert_eq!(field(&second, "action"), r#""rollback""#);
    run("apply", "");
    let done = run("deliver", "");
    assert_eq!(field(&done, "phase"), r#""done""#);
    assert_eq!(field(&done, "disposition"), r#""replayed""#);
    assert_eq!(field(&done, "candidate_bps"), "0");
    assert_eq!(digest(&done, "intent_key"), digest(&second, "intent_key"));
}

#[test]
fn pin_the_selected_table_and_check_limits_again_before_spending_a_tick() {
    let t = Trial::new(RECIPE);
    let report = t.preflight(0);
    let pin = digest(&report, "controller_id").to_string();
    fs::create_dir(t.dir.join("store")).unwrap();
    invoke(&mut t.command("init"), "", 0);
    let tick = |edges: &str, exit| {
        invoke(
            t.command("tick")
                .args(["--expect-controller", &pin, "--max-edges", edges]),
            "3 40 600 100 100 100 100\n",
            exit,
        )
    };
    // Both tables are legal, but only one won this host's review.
    fs::write(t.dir.join("strategy"), AGENT.replace("after 3", "after 5")).unwrap();
    assert!(tick("60", 1).contains("controller differs"));
    fs::write(t.dir.join("strategy"), AGENT).unwrap();
    assert!(tick("59", 1).contains("exhausted"));
    assert_eq!(
        field(&invoke(&mut t.command("status"), "", 0), "ticks"),
        "0"
    );
    assert_eq!(digest(&tick("60", 0), "controller_id").to_string(), pin);
}
