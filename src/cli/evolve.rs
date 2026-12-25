//! Framed, synchronous negotiation. The only input to the child process is
//! a public request. The batch is opened by the host after checking source.

use super::transport::Transport;
use super::{Session, Storage, batch, execute, load, with_service};
use pasco::frontend::{CompiledService, RuntimeService};
use pasco::proof::VerifyFuel;
use pasco::protocol::{Decision, Request};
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
            logbook: None,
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
                "--ledger" => opts.ledger = Some(Path::new(value)),
                "--proposer" => {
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
        if let Some(path) = opts.ledger
            && path.try_exists().map_err(|e| e.to_string())?
        {
            return Err(format!("Ledger {} already exists.", path.display()));
        }
        Ok(opts)
    }

    fn spawn(&self, max_reply: usize) -> Result<Transport, String> {
        let mut command = match self.command {
            [program, args @ ..] if program != "builtin" => {
                let mut cmd = Command::new(program);
                cmd.args(args);
                cmd
            }
            _ => {
                let mut cmd = Command::new(std::env::current_exe().map_err(|e| e.to_string())?);
                cmd.arg("proposer");
                cmd
            }
        };
        command.env_clear();
        Transport::spawn(&mut command, self.timeout, max_reply)
    }
}

pub(super) fn revision(service: &RuntimeService<'_>, charge: usize) {
    let cost = service.cost();
    let head = service.head();
    println!(
        "revision {}  work {}  depth {}  verify {}  head {}",
        head.revision, cost.work, cost.depth, charge, head.digest
    );
}

fn negotiate(
    source: &CompiledService,
    session: &mut Session<'_>,
    opts: &Options<'_>,
) -> Result<(), String> {
    let policy = source.policy();
    let mut budget = VerifyFuel::new(opts.total);
    let mut previous = Decision::Initial;
    let mut attempts = 0;
    revision(session.service(), 0);
    if opts.attempts > 0 && policy.max_verify > 0 && budget.remaining() > 0 {
        let mut transport = opts.spawn(policy.limits.max_proof_bytes)?;
        while attempts < opts.attempts && budget.remaining() > 0 {
            let service = session.service();
            let request = Request {
                previous,
                objective: policy.objective,
                cost: service.cost(),
                max_verify: policy.max_verify,
                max_bytes: policy.limits.max_proof_bytes,
                width: source.width(),
                head: service.head(),
                plan: service
                    .plan()
                    .map_err(|e| format!("Cannot export graph: {e:?}"))?,
            }
            .encode()
            .map_err(|e| format!("Cannot encode request: {e:?}"))?;
            let Some(frame) = transport.exchange(request)? else {
                transport.finish()?;
                break;
            };
            attempts += 1;
            let before = budget.remaining();
            // Reborrow on every round so we can publish the new public head.
            // The outer loop enforces the cumulative attempt limit.
            let result = session.try_upgrade(&mut budget, &frame);
            let charge = before - budget.remaining();
            previous = if result.is_ok() {
                revision(session.service(), charge);
                Decision::Accepted
            } else {
                println!("declined  attempt {attempts}  verify {charge}");
                Decision::Declined
            };
        }
    }
    let service = session.service();
    if !service.verify_chain() {
        return Err("Revision chain verification failed.".into());
    }
    println!(
        "Verified {} records  attempts {attempts}  verifier units spent {}",
        service.history().len(),
        opts.total - budget.remaining()
    );
    if let Some(path) = opts.ledger {
        let mut file = OpenOptions::new()
            .create_new(true)
            .write(true)
            .open(path)
            .map_err(|e| format!("Cannot create ledger {}: {e}", path.display()))?;
        for record in service.history() {
            file.write_all(record.canonical_bytes())
                .map_err(|e| format!("Cannot write ledger: {e}"))?;
        }
        file.sync_all()
            .map_err(|e| format!("Cannot finish ledger: {e}"))?;
    }
    Ok(())
}

pub fn evolve(path: &str, args: &[String]) -> Result<(), String> {
    let source = load(path)?;
    let opts = Options::parse(args, source.policy().max_attempts)?;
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
            negotiate(&source, session, &opts)?;
            if let Some(storage) = &mut storage {
                storage.save(&session.encode()?)?;
            }
            if opts.batch {
                execute(&source, session.service(), owner, yard)?;
            }
            Ok(())
        },
    )
}
