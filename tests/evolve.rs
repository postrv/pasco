//! Exercise the host and proposer as separate processes, including binary I/O.
use pasco::digest::{Digest, sha256};
use pasco::evolution::COMPACT_RECORD_BYTES;
use std::fs;
use std::io::Write;
use std::process::{Command, Output, Stdio};

const PASCO: &str = env!("CARGO_BIN_EXE_pasco");

fn evolve() -> Command {
    let mut command = Command::new(PASCO);
    command.args(["evolve", "examples/farm.pasco"]);
    command
}

fn success(out: Output) -> String {
    assert!(out.status.success(), "{out:?}");
    String::from_utf8(out.stdout).unwrap()
}

fn with_batch(command: &mut Command, batch: &str) -> Output {
    let mut host = command
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    host.stdin
        .take()
        .unwrap()
        .write_all(batch.as_bytes())
        .unwrap();
    host.wait_with_output().unwrap()
}

#[test]
fn builtin_records_the_checked_trace_and_will_not_replace_an_existing_ledger() {
    let path = std::env::temp_dir().join(format!("pasco-evolve-{}.ledger", std::process::id()));
    let mut host = evolve();
    host.arg("--ledger")
        .arg(&path)
        .args(["--proposer", "builtin"]);
    let text = success(host.output().unwrap());
    let ledger = fs::read(&path).unwrap();
    let second = host.output().unwrap();
    let after = fs::read(&path).unwrap();
    fs::remove_file(path).unwrap();
    assert!(!second.status.success());
    assert_eq!(after, ledger);

    for (revision, work, depth, verify) in [(1, 46, 17, 0), (2, 46, 16, 91), (3, 38, 5, 307)] {
        let row = text
            .lines()
            .find(|line| line.contains(&format!("revision {revision}")))
            .unwrap_or_else(|| panic!("missing revision {revision} in {text}"));
        assert!(row.contains(&format!("work {work}")), "{row}");
        assert!(row.contains(&format!("depth {depth}")), "{row}");
        assert!(row.contains(&format!("verify {verify}")), "{row}");
    }
    assert!(
        text.contains("Verified 3 records  attempts 2  verifier units spent 398"),
        "{text}"
    );
    assert!(!text.contains("MinWeight = "), "{text}");
    assert_eq!(ledger.len(), 3 * COMPACT_RECORD_BYTES);
    let mut head = Digest::ZERO;
    for record in ledger.as_chunks::<COMPACT_RECORD_BYTES>().0 {
        assert_eq!(&record[..4], b"NLR3");
        assert_eq!(&record[70..102], head.as_bytes());
        head = sha256(record);
    }
    assert!(text.contains(&head.to_string()), "{text}");
}

#[test]
fn attempts_and_verification_fuel_bound_the_final_revision_independently() {
    for (flag, limit, last) in [
        ("--attempts", "0", 1),
        ("--attempts", "1", 2),
        ("--verify-total", "90", 1),
        ("--verify-total", "91", 2),
        ("--verify-total", "397", 2),
        ("--verify-total", "398", 3),
    ] {
        let text = success(
            evolve()
                .args([flag, limit, "--proposer", "builtin"])
                .output()
                .unwrap(),
        );
        assert!(
            text.contains(&format!("revision {last}")),
            "{flag} {limit}: {text}"
        );
        assert!(
            !text.contains(&format!("revision {}", last + 1)),
            "{flag} {limit}: {text}"
        );
    }
}

#[test]
fn invalid_limits_are_rejected_before_the_first_revision() {
    for (flag, value) in [
        ("--attempts", "129"),
        ("--timeout-ms", "0"),
        ("--verify-total", "-1"),
    ] {
        let out = evolve()
            .args([flag, value, "--proposer", "builtin"])
            .output()
            .unwrap();
        assert!(!out.status.success(), "{out:?}");
        assert!(out.stdout.is_empty());
    }
}

#[test]
fn explicit_proposer_uses_the_final_graph_for_the_stdin_batch_once() {
    let batch = "52 61 48 55 63 50 57 60 49 54 58 51 56 62 53 59";
    let text = success(with_batch(
        evolve().args(["--batch", "-", "--proposer", PASCO, "proposer"]),
        batch,
    ));
    let dry_run = success(evolve().args(["--proposer", "builtin"]).output().unwrap());
    assert!(
        text.starts_with(&dry_run),
        "batch changed negotiation: {text}"
    );
    for expected in [
        "revision 3",
        "fuel used 38",
        "MinWeight = 48 kg",
        "Difference = 15 kg",
        "yard  SpreadFlag(10) = true",
    ] {
        assert_eq!(text.matches(expected).count(), 1, "{text}");
    }

    let out = evolve()
        .args(["--batch", batch, "--proposer", "builtin"])
        .output()
        .unwrap();
    assert!(!out.status.success());
    assert!(!String::from_utf8_lossy(&out.stderr).contains(batch));
}

#[cfg(unix)]
mod unix {
    use super::*;
    use pasco::protocol::{Decision, Request};

    #[test]
    fn different_private_answers_produce_identical_proposer_traffic() {
        let dir = std::env::temp_dir().join(format!("pasco-requests-{}", std::process::id()));
        fs::create_dir(&dir).unwrap();
        let capture = |batch, flag| {
            let path = dir.join("requests");
            let mut host = evolve();
            host.args([
                "--batch",
                "-",
                "--proposer",
                "/bin/sh",
                "-c",
                r#"tee "$1" | "$2" proposer"#,
                "capture",
            ])
            .arg(&path)
            .arg(PASCO);
            let text = success(with_batch(&mut host, batch));
            assert!(text.contains(&format!("yard  SpreadFlag(10) = {flag}")));
            let bytes = fs::read(&path).unwrap();
            fs::remove_file(path).unwrap();
            bytes
        };
        let wide = capture("52 61 48 55 63 50 57 60 49 54 58 51 56 62 53 59", true);
        let narrow = capture("49 49 49 49 49 49 49 49 49 49 49 49 49 49 49 49", false);
        fs::remove_dir(dir).unwrap();
        assert_eq!(wide, narrow);

        let mut stream = wide.as_slice();
        for (revision, previous) in [
            (1, Decision::Initial),
            (2, Decision::Accepted),
            (3, Decision::Accepted),
        ] {
            let (len, body) = stream.split_first_chunk().unwrap();
            let (request, rest) = body.split_at(u32::from_le_bytes(*len) as usize);
            let snapshot = Request::decode(request).unwrap();
            assert_eq!(
                (snapshot.head.revision, snapshot.previous),
                (revision, previous)
            );
            stream = rest;
        }
        assert!(stream.is_empty());
    }

    // Drain a complete request before replying. This also lets a fixture
    // wait for the host's next request after submitting a bad proposal.
    fn fixture(reply: &str) -> Output {
        let script = format!(
            r#"
            read_request() {{
                set -- $(dd bs=1 count=4 2>/dev/null | od -An -tu1)
                test "$#" = 4 || exit 20
                length=$(($1 + 256 * ($2 + 256 * ($3 + 256 * $4))))
                test "$(dd bs=1 count=4 2>/dev/null)" = PGQ1 || exit 21
                dd bs=1 count=$((length-4)) >/dev/null 2>&1
            }}
            read_request
            {reply}
        "#
        );
        evolve()
            .args([
                "--attempts",
                "2",
                "--timeout-ms",
                "500",
                "--proposer",
                "/bin/sh",
                "-c",
                &script,
                "fixture",
                PASCO,
            ])
            .output()
            .unwrap()
    }

    #[test]
    fn only_an_explicit_done_followed_by_a_clean_exit_ends_the_protocol() {
        let done = r"printf '\000\000\000\000'";
        let text = success(fixture(done));
        assert!(text.contains("revision 1"));
        assert!(!text.contains("revision 2"));
        for (reply, reason) in [
            ("exit 0", "reply header"),
            (
                r"printf '\000\000\000\000'; exit 7",
                "exited unsuccessfully",
            ),
            (r"printf '\000\000\000\000extra'", "extra output"),
            (r"printf '\001\000'", "reply header"),
            (r"printf '\005\000\000\000PGR1'", "reply body"),
            (r"printf '\377\377\377\377'", "too large"),
        ] {
            let out = fixture(reply);
            assert!(!out.status.success(), "{reply}: {out:?}");
            assert!(
                String::from_utf8_lossy(&out.stderr).contains(reason),
                "{out:?}"
            );
            assert!(!String::from_utf8_lossy(&out.stdout).contains("revision 2"));
        }
    }

    #[test]
    fn a_bogus_complete_frame_costs_fuel_but_never_advances_the_head() {
        let text = success(fixture(
            r"printf '\004\000\000\000NOPE'; read_request; printf '\000\000\000\000'",
        ));
        assert!(text.contains("declined  attempt 1  verify 5"), "{text}");
        assert!(text.contains("Verified 1 records"), "{text}");
        assert!(!text.contains("revision 2"));
    }

    #[test]
    fn the_next_valid_proposal_can_use_the_unchanged_head_after_a_decline() {
        let text = success(fixture(
            r#"printf '\004\000\000\000NOPE'; exec "$1" proposer"#,
        ));
        assert!(text.contains("declined  attempt 1  verify 5"), "{text}");
        assert!(text.contains("revision 2  work 46  depth 16"), "{text}");
        assert!(
            text.contains("Verified 2 records  attempts 2  verifier units spent 96"),
            "{text}"
        );
    }

    #[test]
    fn a_stalled_reply_and_a_stalled_exit_are_both_bounded() {
        for reply in [
            "exec /bin/sleep 3",
            r"printf '\000\000\000\000'; exec /bin/sleep 3",
            r"printf '\000\000\000\000'; exec 1>&-; exec /bin/sleep 3",
        ] {
            let out = fixture(reply);
            assert!(!out.status.success(), "{out:?}");
            assert!(
                String::from_utf8_lossy(&out.stderr)
                    .to_lowercase()
                    .contains("time"),
                "{out:?}"
            );
        }
    }
}
