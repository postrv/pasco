//! Framed, synchronous negotiation. The only input to the child process is
//! a public request. The batch is opened by the host after checking source.

use super::transport::Transport;
use super::{Session, Storage, batch, execute, with_service};
use pasco::evolution::{GraphPolicy, Record};
use pasco::frontend::Program;
use pasco::proof::VerifyFuel;
use pasco::protocol::{Decision, Request};
use pasco::selection::FlockSession;
use pasco::selection_protocol::REPLY_HEADER;
use std::fs::OpenOptions;
use std::io::Write;
use std::path::Path;
use std::process::Command;
use std::time::Duration;

struct Options<'a> {
    attempts: usize,
    total: usize,
    timeout: Duration,
    batch: bool,
    logbook: Option<&'a Path>,
    ledger: Option<&'a Path>,
    implementation: Option<&'a str>,
    expected_head: Option<&'a str>,
    sandbox: Option<&'a Path>,
    command: &'a [String],
}

impl<'a> Options<'a> {
    fn parse(mut args: &'a [String], max_attempts: usize) -> Result<Self, String> {
        let mut opts = Self {
            attempts: max_attempts,
            total: 256_000,
            timeout: Duration::from_secs(5),
            batch: false,
            ledger: None,
            implementation: None,
            expected_head: None,
            logbook: None,
            sandbox: None,
            command: &[],
        };
        let mut seen = std::collections::BTreeSet::new();
        while let Some((flag, tail)) = args.split_first() {
            if !seen.insert(flag) {
                return Err(format!("Duplicate option {flag}."));
            }
            let Some((value, rest)) = tail.split_first() else {
                return Err(format!("Missing value for {flag}."));
            };
            let number = || {
                value
                    .parse::<usize>()
                    .map_err(|_| format!("Expected a nonnegative integer for {flag}."))
            };
            match flag.as_str() {
                "--attempts" => {
                    opts.attempts = number()?;
                    if opts.attempts > max_attempts {
                        return Err(format!("At most {max_attempts} attempts are allowed."));
                    }
                }
                "--verify-total" => opts.total = number()?,
                "--timeout-ms" => {
                    let ms = number()?;
                    if !(1..=3_600_000).contains(&ms) {
                        return Err("Use a timeout from 1 to 3600000 milliseconds.".into());
                    }
                    opts.timeout = Duration::from_millis(ms as u64);
                }
                "--batch" if value == "-" => opts.batch = true,
                "--batch" => {
                    return Err(
                        "For evolve, supply weights on standard input with --batch -.".into(),
                    );
                }
                "--logbook" => opts.logbook = Some(Path::new(value)),
                "--impl" => opts.implementation = Some(value),
                "--expect-head" => opts.expected_head = Some(value),
                "--ledger" => opts.ledger = Some(Path::new(value)),
                "--sandbox" => opts.sandbox = Some(Path::new(value)),
                "--proposer" => {
                    if opts.sandbox.is_some() || tail.iter().any(|s| s == "--sandbox") {
                        return Err(
                            "Choose either --sandbox MODULE.wasm or --proposer COMMAND.".into()
                        );
                    }
                    if value == "builtin" && !rest.is_empty() {
                        return Err("The built-in proposer takes no arguments.".into());
                    }
                    opts.command = tail;
                    break;
                }
                _ => return Err(format!("Unknown evolve option {flag}.")),
            }
            args = rest;
        }
        if opts.ledger.is_some() && opts.ledger == opts.logbook {
            return Err("Use separate paths for --ledger and --logbook.".into());
        }
        if let Some(path) = opts.ledger {
            match std::fs::symlink_metadata(path) {
                Ok(_) => return Err(format!("Ledger {} already exists.", path.display())),
                Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
                Err(e) => return Err(e.to_string()),
            }
        }
        Ok(opts)
    }

    fn spawn(&self, max_reply: usize, tagged: bool) -> Result<Transport, String> {
        if let Some(module) = self.sandbox {
            // Use a host-controlled interpreter and the runner sealed into
            // the binary. A guest path is always data, never a command.
            let python =
                Path::new(env!("CARGO_MANIFEST_DIR")).join("target/sandbox-env/bin/python3");
            if !python.is_file() {
                return Err("Missing Wasmtime environment. See docs/sandbox.md for setup.".into());
            }
            let mut cmd = Command::new(python);
            cmd.env_clear()
                .args(["-I", "-B", "-c", include_str!("../../tools/sandbox.py")])
                .arg(module);
            return Transport::spawn(&mut cmd, self.timeout, max_reply);
        }
        let mut command = match self.command {
            [program, args @ ..] if program != "builtin" => {
                let mut cmd = Command::new(program);
                cmd.args(args);
                cmd
            }
            _ => {
                let mut cmd = Command::new(std::env::current_exe().map_err(|e| e.to_string())?);
                cmd.arg(if tagged {
                    "selection-proposer"
                } else {
                    "proposer"
                });
                cmd
            }
        };
        command.env_clear();
        Transport::spawn(&mut command, self.timeout, max_reply)
    }
}

pub(super) fn revision(history: &[Record], charge: usize) -> Result<(), String> {
    let last = history.last().ok_or("Missing deployment.")?;
    println!(
        "revision {}  work {}  depth {}  verify {}  head {}  {:?}",
        history.len(),
        last.cost.work,
        last.cost.depth,
        charge,
        last.digest,
        last.action
    );
    Ok(())
}

enum Live<'s, 'a> {
    Graph(&'s mut Session<'a>),
    Flock(&'s mut FlockSession),
}

impl Live<'_, '_> {
    fn history(&self) -> &[Record] {
        match self {
            Self::Graph(s) => s.service().history(),
            Self::Flock(s) => s.history(),
        }
    }
    fn request(&self, policy: GraphPolicy, previous: Decision) -> Result<Vec<u8>, String> {
        match self {
            Self::Graph(s) => {
                let service = s.service();
                Request {
                    previous,
                    objective: policy.objective,
                    cost: service.cost(),
                    max_verify: policy.max_verify,
                    max_bytes: policy.limits.max_proof_bytes,
                    width: s.width(),
                    head: service.head(),
                    plan: service
                        .plan()
                        .map_err(|e| format!("Cannot export graph: {e:?}"))?,
                }
                .encode()
            }
            Self::Flock(s) => s.request(previous).and_then(|r| r.encode()),
        }
        .map_err(|e| format!("Cannot encode request: {e:?}"))
    }
}

fn negotiate(
    policy: GraphPolicy,
    mut live: Live<'_, '_>,
    opts: &Options<'_>,
) -> Result<(), String> {
    let mut budget = VerifyFuel::new(opts.total);
    let mut previous = Decision::Initial;
    let mut attempts = 0;
    revision(live.history(), 0)?;
    if opts.attempts > 0 && policy.max_verify > 0 && budget.remaining() > 0 {
        let tagged = matches!(live, Live::Flock(_));
        let max = policy.limits.max_proof_bytes + if tagged { REPLY_HEADER } else { 0 };
        let mut transport = opts.spawn(max, tagged)?;
        while attempts < opts.attempts && budget.remaining() > 0 {
            let request = live.request(policy, previous)?;
            let Some(frame) = transport.exchange(request)? else {
                transport.finish()?;
                break;
            };
            attempts += 1;
            let before = budget.remaining();
            // Reborrow on every round so we can publish the new public head.
            // The outer loop enforces the cumulative attempt limit.
            let result = match &mut live {
                Live::Graph(s) => s.try_upgrade(&mut budget, &frame),
                Live::Flock(s) => s.submit(&mut budget, &frame),
            };
            let charge = before - budget.remaining();
            previous = if result.is_ok() {
                revision(live.history(), charge)?;
                Decision::Accepted
            } else {
                println!("declined  attempt {attempts}  verify {charge}");
                Decision::Declined
            };
        }
    }
    let valid = match &live {
        Live::Graph(s) => s.service().verify_chain(),
        Live::Flock(s) => s.verify_chain(),
    };
    if !valid {
        return Err("Revision chain verification failed.".into());
    }
    println!(
        "Verified {} records  attempts {attempts}  verifier units spent {}",
        live.history().len(),
        opts.total - budget.remaining()
    );
    Ok(())
}

fn write_ledger(path: &Path, history: &[Record]) -> Result<(), String> {
    let mut file = OpenOptions::new()
        .create_new(true)
        .write(true)
        .open(path)
        .map_err(|e| format!("Cannot create ledger {}: {e}", path.display()))?;
    for record in history {
        file.write_all(record.canonical_bytes())
            .map_err(|e| format!("Cannot write ledger: {e}"))?;
    }
    file.sync_all()
        .map_err(|e| format!("Cannot finish ledger: {e}"))?;
    Ok(())
}

pub fn evolve(path: &str, args: &[String]) -> Result<(), String> {
    let text = super::read_source(path)?;
    if pasco::decision::is_decision(&text) {
        return evolve_decision(&text, args);
    }
    let source = super::legacy_source(path, &text)?;
    let opts = Options::parse(args, source.policy().max_attempts)?;
    if opts.implementation.is_some() || opts.expected_head.is_some() {
        return Err("--impl and --expect-head require a decision service.".into());
    }
    if opts.sandbox.is_some() && matches!(source, Program::Flock(_)) {
        return Err("Sandbox modules use the PGQ1 weight graph protocol.".into());
    }
    // A graph-only session uses a fresh inert batch and never executes or
    // releases anything. The revision digest is independent of its values.
    let mut storage = opts
        .logbook
        .map(|path| Storage::open(path, true))
        .transpose()?;
    let saved = storage
        .as_ref()
        .and_then(Storage::bytes)
        .map(<[u8]>::to_vec);
    let source = match source {
        Program::Graph(g) => g,
        Program::Flock(f) => {
            let mut session = FlockSession::open(&f, saved.as_deref())?;
            let input = opts
                .batch
                .then(|| super::flock(&["-".to_owned()], f.width()))
                .transpose()?;
            negotiate(f.policy(), Live::Flock(&mut session), &opts)?;
            if let Some(storage) = &mut storage {
                storage.save(&session.encode()?)?;
            }
            if let Some(path) = opts.ledger {
                write_ledger(path, session.history())?;
            }
            if let Some(input) = input {
                super::select(&f, &session, &input)?;
            }
            return Ok(());
        }
    };
    let weights = if opts.batch {
        super::preflight(&source, saved.as_deref())?;
        batch(&["-".to_owned()], source.width())?
    } else {
        vec![0; source.width()]
    };
    with_service(
        &source,
        weights,
        saved.as_deref(),
        |session, owner, yard| {
            negotiate(source.policy(), Live::Graph(session), &opts)?;
            if let Some(storage) = &mut storage {
                storage.save(&session.encode()?)?;
            }
            if let Some(path) = opts.ledger {
                write_ledger(path, session.service().history())?;
            }
            if opts.batch {
                execute(&source, session.service(), owner, yard)?;
            }
            Ok(())
        },
    )
}

/// Framed UTF-8 requests. The proposer never gets a live binding. Strip
/// author comments from the public input and only return synthetic witnesses.
fn decision_request(
    source: &str,
    book: &pasco::decision::DecisionHistory,
    remaining: usize,
    feedback: &str,
) -> Vec<u8> {
    use pasco::diff::quote;
    let public = source
        .lines()
        .map(|s| {
            let s = s.split_once("//").map_or(s, |(prefix, _)| prefix);
            s.split_once('#').map_or(s, |(prefix, _)| prefix)
        })
        .collect::<Vec<_>>()
        .join("\n");
    let d = book.active();
    let cost = d.cost();
    format!(
        concat!(
            r#"{{"schema":"pasco.propose/v1","law":{},"contract_id":"{}","#,
            r#""impl_id":"{}","head":"{}","work":{},"depth":{},"verify":{},"previous":{}}}"#
        ),
        quote(&public),
        book.contract_id(),
        d.impl_id(),
        book.head_digest(),
        cost.work,
        cost.depth,
        d.verify_limit().min(remaining),
        feedback
    )
    .into_bytes()
}

fn evolve_decision(source: &str, args: &[String]) -> Result<(), String> {
    use pasco::decision::{DecisionHistory, history::MAX_PROPOSAL};
    use pasco::evolution::MAX_RECORDS;
    let opts = Options::parse(args, MAX_RECORDS)?;
    let file = opts.implementation;
    let pin = opts.expected_head;
    if opts.batch
        || (pin.is_some() && opts.logbook.is_none())
        || opts.sandbox.is_some()
        || opts.ledger.is_some()
        || (file.is_some() && !opts.command.is_empty())
        || opts.attempts == 0
    {
        return Err("Expected decision options --logbook [--expect-head HEX], --attempts, --verify-total, --timeout-ms and either --impl or --proposer.".into());
    }
    let mut store = opts
        .logbook
        .map(|p| Storage::open(p, pin.is_none()))
        .transpose()?;
    let mut history = match &store {
        Some(store) if store.bytes().is_some() => {
            super::decisions::open_history(source, store, pin)?
        }
        _ => DecisionHistory::new(source)?,
    };
    let mut budget = VerifyFuel::new(opts.total.min(pasco::logbook::MAX_REPLAY_VERIFY));
    let mut feedback = String::from("null");
    let mut transport = match opts.command {
        [] => None,
        [s] if s == "builtin" => None,
        _ => Some(opts.spawn(MAX_PROPOSAL + 36, false)?),
    };
    let mut declined = false;
    let mut admissions = Vec::new();
    for _ in 0..opts.attempts {
        let head = history.head_digest();
        let draft = if let Some(child) = &mut transport {
            let Some(reply) = child.exchange(decision_request(
                source,
                &history,
                budget.remaining(),
                &feedback,
            ))?
            else {
                break;
            };
            let Some(raw) = reply
                .strip_prefix(b"PDI1")
                .and_then(|x| x.strip_prefix(head.as_bytes()))
            else {
                return Err("Expected a PDI1 proposal bound to the live head.".into());
            };
            std::str::from_utf8(raw)
                .map_err(|_| "Invalid proposal text.")?
                .to_owned()
        } else if let Some(path) = file {
            super::read_source(path)?
        } else {
            let Some(draft) = history.active().count_proposal() else {
                break;
            };
            draft
        };
        match history.try_upgrade(head, &draft, &mut budget) {
            Ok(r) => {
                admissions.push((history.revision(), r.verify_used));
                feedback = r.json();
            }
            Err(r) => {
                declined = true;
                if transport.is_none() {
                    return Err(r.human());
                }
                eprintln!("Declined proposal. {}", r.message);
                feedback = r.json();
            }
        }
        if file.is_some() || budget.remaining() == 0 {
            break;
        }
    }
    if let Some(child) = transport {
        child.finish()?;
    }
    if declined && admissions.is_empty() {
        return Err("No proposal was admitted.".into());
    }
    if let Some(store) = &mut store
        && (store.bytes().is_none() || !admissions.is_empty())
    {
        store.save(&history.encode())?;
    }
    for (revision, used) in admissions {
        println!("Accepted revision {revision}  verify {used}");
    }
    super::decisions::summary(&history);
    Ok(())
}
