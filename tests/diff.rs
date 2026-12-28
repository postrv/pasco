use pasco::diff::{Report, compare, quote};
use pasco::evolution::Cost;
use std::fs;
use std::process::Command;

const FARM: &str = include_str!("../examples/farm.pasco");
const FLOCK: &str = include_str!("../examples/flock.pasco");
const HARVEST: &str = include_str!("../examples/harvest.pasco");
const CLI: &str = env!("CARGO_BIN_EXE_pasco");

fn bypass() -> String {
    FARM.replace("Band(gap,", "Band(root,")
        .replace("SpreadFlag(gap,", "SpreadFlag(root,")
}

fn service(width: usize, views: &str) -> String {
    format!(
        "service Test<{width}> {{
        grant {{ fuel <= 500000 cost oblivious domain owner {{ observe Sorted; quota 0 }} }}
        graph {{ r = Extrema(batch) emit owner <- {views} }}
        evolve {{ preserves exact_output improves work verify <= 2000 }}
    }}"
    )
}

#[test]
fn farm_preserves_observations_while_depth_changes() {
    let report = compare(FARM, &bypass());
    assert_eq!(report.code, 0);
    assert_eq!(
        report.before,
        Some(Cost {
            work: 46,
            depth: 17
        })
    );
    assert_eq!(
        report.after,
        Some(Cost {
            work: 46,
            depth: 16
        })
    );
    assert_eq!(report.improves, Some(true));
    assert_eq!(report.verify_used, 5);
    assert_eq!(report.verify_limit, Some(2000));
    assert_eq!(report.witness, None);
    let reverse = compare(&bypass(), FARM);
    assert_eq!(reverse.code, 0);
    assert_eq!(reverse.improves, Some(false));
    for source in [FARM, HARVEST, FLOCK] {
        let report = compare(source, &format!("// harmless change\n{source}"));
        assert_eq!(report.code, 0);
        assert_eq!(report.improves, Some(false));
    }
}

#[test]
fn replay_wrong_polarity_even_when_information_classes_agree() {
    let base = FARM.replace("Band(gap, 10..20)", "SpreadFlag(gap, 10)");
    let changed = FARM.replace("Band(gap, 10..20)", "WithinRange(gap, 10)");
    let review = compare(&base, &changed);
    assert_eq!(review.code, 2);
    assert_eq!(review.slot, Some(3));
    assert_eq!(review.witness, Some(vec![0; 16]));
    let span = review.candidate_span.unwrap();
    assert_eq!(&changed[span.start..span.end], "WithinRange(gap, 10)");
    assert_eq!(
        review.original.as_deref(),
        Some("SpreadFlag(10) = Flag(false)")
    );
    assert_eq!(
        review.proposed.as_deref(),
        Some("WithinRange(10) = Flag(true)")
    );
    assert!(review.policy_changes.is_empty());
}

#[test]
fn policy_and_effect_changes_precede_output_disagreement() {
    let no_post = FARM.replace("emit yard  <- SpreadFlag(gap, 10)", "");
    let switched = FARM
        .replace(
            "emit owner <- Min(root), Max(root), gap, Band(gap, 10..20)",
            "emit yard <- SpreadFlag(gap, 10)",
        )
        .replace(
            "emit yard  <- SpreadFlag(gap, 10)",
            "emit owner <- Min(root), Max(root), gap, Band(gap, 10..20)",
        );
    for (a, b, label) in [
        (FARM, FARM.replace("2000", "2001"), "verify"),
        (FARM, FARM.replace("46", "47"), "fuel"),
        (
            FARM,
            FARM.replace("pareto(work, depth)", "work"),
            "objective",
        ),
        (FARM, FARM.replace("YardWeighIn", "WeighIn"), "service"),
        (FARM, FARM.replace("<16>", "<15>"), "width"),
        (
            FARM,
            FARM.replace("observe Extrema", "observe Sorted"),
            "owner",
        ),
        (&no_post, no_post.replace("quota 1", "quota 0"), "yard"),
        (FARM, no_post.clone(), "output count"),
        (FARM, switched, "recipient"),
        (
            FLOCK,
            FLOCK.replace("MinSheepCanonical", "MinSheepIndependent"),
            "tie policy",
        ),
        (FARM, FLOCK.to_owned(), "input family"),
    ] {
        let review = compare(a, &b);
        assert_eq!(review.code, 3, "{review:?}");
        assert!(
            review.policy_changes.iter().any(|s| s.contains(label)),
            "{review:?}"
        );
    }
    let changed = FARM
        .replace("2000", "2001")
        .replace("Min(root)", "Max(root)");
    let review = compare(FARM, &changed);
    assert_eq!(review.code, 3);
    assert_eq!(review.verify_limit, Some(2000));
    assert_eq!(review.verify_used, 0);
}

#[test]
fn same_recipient_order_and_multiplicity_are_checked() {
    let duplicate = service(5, "Min(r), Max(r), Min(r)");
    let reordered = service(5, "Min(r), Min(r), Max(r)");
    let review = compare(&duplicate, &reordered);
    assert_eq!(review.code, 2);
    assert_eq!(review.slot, Some(1));
    assert_eq!(review.witness, Some(vec![0, 1, 1, 1, 1]));
    assert_eq!(compare(&duplicate, &service(5, "Min(r), Max(r)")).code, 3);
}

#[test]
fn unproved_pairs_and_insufficient_budgets_never_authorize() {
    for (width, a, b) in [
        (1, "Min(r)", "Max(r)"),
        (1, "SpreadFlag(r, 1)", "SpreadFlag(r, 9)"),
        (1, "Bucket(r, 1)", "Bucket(r, 2)"),
        (4, "Min(r)", "OrderStatistic(batch, 0)"),
        (4, "Band(r, 0..10)", "WithinRange(r, 10)"),
    ] {
        let report = compare(&service(width, a), &service(width, b));
        assert_eq!(report.code, 4, "{report:?}");
        assert!(report.witness.is_none());
    }
    let a = service(4, "Min(r), Min(r)");
    let b = service(4, "OrderStatistic(batch, 0), Max(r)");
    let report = compare(&a, &b);
    assert_eq!(report.code, 2);
    assert_eq!(report.slot, Some(1));
    for limit in 0..report.verify_used {
        let low = compare(
            &a.replace("2000", &limit.to_string()),
            &b.replace("2000", &limit.to_string()),
        );
        assert_eq!(low.code, 4);
        assert_eq!(low.verify_used, limit);
        assert!(low.witness.is_none());
    }
    let flock = FLOCK.replace("2000", "0");
    assert_eq!(compare(&flock, &flock).code, 4);
}

#[test]
fn synthetic_witnesses_replay_on_real_graphs() {
    use pasco::Fuel;
    use pasco::farm::{Disclosure, RuntimeBatch};
    use pasco::frontend::{HostGrant, compile};
    for (width, left, right) in [
        (8, "SpreadFlag(r, 65534)", "SpreadFlag(r, 65535)"),
        (3, "Band(r, 250..255)", "Band(r, 250..256)"),
        (5, "Bucket(r, 2048)", "Bucket(r, 2047)"),
        (5, "Pair(r, Min, Diff)", "Pair(r, Max, Diff)"),
        (
            6,
            "CountAtLeast(batch, 65535)",
            "CountAtLeast(batch, 65534)",
        ),
        (7, "CountAtLeast(batch, 0)", "CountAtLeast(batch, 1)"),
        (
            4096,
            "OrderStatistic(batch, 127)",
            "OrderStatistic(batch, 128)",
        ),
        (1, "SumClamped(batch)", "CountAtLeast(batch, 1)"),
    ] {
        let a = service(width, left);
        let b = service(width, right);
        let report = compare(&a, &b);
        assert_eq!(report.code, 2, "{report:?}");
        let batch: Vec<_> = report
            .witness
            .unwrap()
            .into_iter()
            .map(|n| u16::try_from(n).unwrap())
            .collect();
        assert_eq!(batch.len(), width);
        let (input, owner) = RuntimeBatch::owned(batch, Disclosure::Private).unwrap();
        let read = |source| {
            let source = compile(source).unwrap();
            let graph = source
                .deploy_runtime(
                    &input,
                    HostGrant {
                        owner: &owner,
                        board: None,
                        max_fuel: 500000,
                        max_verify: 2000,
                    },
                )
                .unwrap();
            let values = graph.execute(&mut Fuel::new(graph.cost().work)).unwrap();
            let slot = graph.slot(0).unwrap();
            let value = owner
                .read_selection(&values.owner_output(&slot).unwrap())
                .unwrap();
            format!("{:?} = {value:?}", source.outputs()[0].observation)
        };
        assert_eq!(Some(read(&a)), report.original);
        assert_eq!(Some(read(&b)), report.proposed);
    }
}

#[test]
fn quotes_control_characters_and_keeps_nullable_fields() {
    assert_eq!(
        quote("\0\x1b\n\r\t\\\"羊\u{2028}\u{2029}"),
        r#""\u0000\u001b\n\r\t\\\"羊\u2028\u2029""#
    );
    let mut review = Report::invalid("bad\n\"file\"");
    review.second_witness = Some(vec![0, u64::MAX]);
    assert_eq!(
        review.json(),
        concat!(
            r#"{"schema":"pasco.diff/v1","code":1,"status":"invalid","message":"bad\n\"file\"","#,
            r#""before":null,"after":null,"improves":null,"verify_used":0,"verify_limit":null,"#,
            r#""policy_changes":[],"slot":null,"candidate_span":null,"witness":null,"#,
            r#""second_witness":[0,18446744073709551615],"original":null,"proposed":null}"#
        )
    );
}

#[test]
fn cli_exit_codes_and_json_are_stable_and_read_only() {
    let dir = std::env::temp_dir().join(format!("pasco-review-{}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    let invoke = |args: &[&str], code: i32| {
        let output = Command::new(CLI)
            .current_dir(&dir)
            .arg("diff")
            .args(args)
            .output()
            .unwrap();
        assert_eq!(output.status.code(), Some(code), "{output:?}");
        String::from_utf8(output.stdout).unwrap()
    };
    for (base, candidate, code) in [
        (FARM.to_owned(), bypass(), 0),
        (FARM.to_owned(), FARM.replace("Band", "Unknown"), 1),
        (FARM.to_owned(), FARM.replace("Max(root)", "Min(root)"), 2),
        (FARM.to_owned(), FARM.replace("2000", "2001"), 3),
        (FARM.replace("2000", "1"), FARM.replace("2000", "1"), 4),
    ] {
        fs::write(dir.join("a.pasco"), &base).unwrap();
        fs::write(dir.join("b.pasco"), &candidate).unwrap();
        let expected = compare(&base, &candidate);
        assert_eq!(
            invoke(&["a.pasco", "b.pasco", "--json"], code).trim_end(),
            expected.json()
        );
        assert_eq!(
            invoke(&["--against", "a.pasco", "b.pasco"], code).trim_end(),
            expected.human()
        );
        assert_eq!(fs::read_to_string(dir.join("a.pasco")).unwrap(), base);
        assert_eq!(fs::read_to_string(dir.join("b.pasco")).unwrap(), candidate);
    }
    fs::write(dir.join("a.pasco"), vec![b'a'; 65537]).unwrap();
    for args in [
        vec!["--json"],
        vec!["--json", "missing", "b.pasco"],
        vec!["--json", "a.pasco", "b.pasco"],
        vec!["--json", "--json", "b.pasco", "b.pasco"],
    ] {
        let json = invoke(&args, 1);
        assert!(json.contains(r#""schema":"pasco.diff/v1","code":1,"status":"invalid""#));
    }
    assert_eq!(fs::read_dir(&dir).unwrap().count(), 2);
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn human_witnesses_group_only_adjacent_runs_and_preserve_json() {
    let mut report = Report::new(2, "mismatch");
    report.witness = Some(vec![7, 7, 3, 7, 7, 7]);
    report.second_witness = Some(vec![u64::MAX]);
    let json = report.json();
    assert!(json.contains(r#""witness":[7,7,3,7,7,7],"second_witness":[18446744073709551615]"#));
    assert_eq!(
        report.human(),
        "Disproved — mismatch\n  counterexample batch 2× 7, 3, 3× 7\n  second batch 18446744073709551615"
    );
    report.witness_suffix = "us".into();
    assert_eq!(
        report.human(),
        "Disproved — mismatch\n  counterexample batch 2× 7us, 3us, 3× 7us\n  second batch 18446744073709551615us"
    );
    assert_eq!(report.json(), json);
}

#[test]
fn decision_counterexamples_keep_the_law_units_in_both_batches() {
    let latency = include_str!("../examples/latency.law.pasco");
    let report = pasco::decision::review(
        latency,
        "implement breach = CountAtLeast(batch, 201ms) >= 5",
    );
    assert_eq!(report.code, 2);
    let human = report.human();
    assert!(human.contains("counterexample batch 95× 200ms, 5× 201ms\n  second batch 100× 200ms"));
    assert!(!report.json().contains("200ms"));
    let evaluation = include_str!("../examples/evaluation.law.pasco");
    let exposed = evaluation
        .replace("emit release <- pass", "emit release <- enough, floor")
        .replace("quota 1", "quota 2");
    let changed = compare(evaluation, &exposed);
    assert_eq!(changed.code, 3);
    for label in ["counterexample batch", "second batch"] {
        assert!(
            changed
                .human()
                .lines()
                .any(|line| line.contains(label) && line.ends_with("Score"))
        );
    }
}
