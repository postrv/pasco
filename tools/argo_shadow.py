"""Replay an offline Argo AnalysisRun or the frozen synthetic Pasco holdout."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

# -I excludes the script directory. Only import the adapter next to this file.
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from argo_input import parse_run, read_bytes

ROOT = HERE.parent
EXAMPLES = ROOT / "examples"
HOLDOUT = EXAMPLES / "argo" / "manifest.json"
LAW = EXAMPLES / "canary.law.pasco"
IMPL = EXAMPLES / "canary.impl.pasco"
DEFAULT = EXAMPLES / "fast.strategy.pasco"
PLAN = "811deb0df5f50684138b8353170c0e69c2ee79219f780ec460384ae9adfa7a3a"
MONITOR = "6f6b2ac28b783a121a94fe9f312be1f14ac154d56093483578d69571b24b19de"
# The owner pins both the evaluation population and its independent labels.
MANIFEST = "b7a10ce011aba7ff7bf91761f9683526b01f609b59b8a29296cf97e39baeabc0"
CADENCE = 60


def inputs(path, metric):
    if path is not None:
        return [(parse_run(read_bytes(path), metric), "unknown")]
    raw = read_bytes(HOLDOUT)
    if hashlib.sha256(raw).hexdigest() != MANIFEST:
        raise ValueError("the frozen holdout manifest changed")
    manifest = json.loads(raw)
    if manifest["schema"] != "pasco.argo-holdout/v1" or metric != manifest["metric"]:
        raise ValueError("the holdout requires its approved metric")
    result, names = [], set()
    for entry in manifest["runs"]:
        name, truth = entry["file"], entry["truth"]
        if (not re.fullmatch(r"[a-z0-9-]+\.json", name)
                or truth not in {"safe", "unsafe", "unknown"}):
            raise ValueError("invalid holdout entry")
        data = read_bytes(HOLDOUT.parent / name)
        if hashlib.sha256(data).hexdigest() != entry["sha256"]:
            raise ValueError("a frozen AnalysisRun changed")
        run = parse_run(data, metric)
        if run.name in names:
            raise ValueError("duplicate AnalysisRun")
        names.add(run.name)
        result.append((run, truth))
    return result


def invoke(binary, args, text=""):
    # Keep observations off the command line and out of diagnostics.
    result = subprocess.run([binary, *args], input=text, capture_output=True,
                            encoding="utf-8", timeout=20)
    if result.returncode != 0:
        raise ValueError(f"Pasco {args[0]} refused the input (exit {result.returncode})")
    return result.stdout


def replay(binary, strategy, plan, controller_id, run):
    records = []
    for i, window in enumerate(run.windows):
        values = ("missing" if window.values is None else
                  " ".join(str(x) for x in window.values))
        records.append(f"{i * CADENCE} {values}\n")
    if not records:
        raise ValueError("no public clock observations")
    output = invoke(binary, ["shadow", "--law", LAW, "--strategy", strategy,
                             "--plan", plan, "--expect-plan", PLAN,
                             "--expect-monitor", MONITOR, "--jsonl"], "".join(records))
    lines = output.splitlines()
    if len(lines) != len(records):
        raise ValueError("incomplete Pasco trace")
    # The illustrative baseline uses the same released signal. It promotes
    # after two healthy windows or aborts at the first failure, so it always
    # terminates at or before the pinned canary policy.
    baseline_done = terminal = False
    first_difference = None
    trace = []
    for i, (window, line) in enumerate(zip(run.windows, lines)):
        row = json.loads(line)
        missing = window.values is None
        if (row["schema"] != "pasco.shadow/v1" or row["plan_digest"] != PLAN
                or row["monitor_id"] != MONITOR or row["controller_id"] != controller_id
                or row["index"] != i or row["tick"] != i * CADENCE
                or row["missing"] is not missing):
            raise ValueError("wrong sensor, strategy or clock in Pasco trace")
        signal, action = row["signal"], row["action"]
        if terminal:
            if signal is not None or action is not None:
                raise ValueError("expected silence after terminal action")
        elif (signal not in (("inconclusive",) if missing else ("healthy", "failed"))
              or action not in ("advance", "rollback", "pause", "hold")):
            raise ValueError("invalid open-stage observation")
        else:
            terminal = action != "hold"
        baseline = None
        if not baseline_done:
            if signal == "healthy":
                baseline = "hold" if i == 0 else "advance"
            elif signal == "failed":
                baseline = "rollback"
            elif signal == "inconclusive":
                baseline = "pause"
            else:
                raise ValueError("missing evidence for baseline")
            baseline_done = baseline != "hold"
        if first_difference is None and action != baseline:
            first_difference = i
        trace.append({"index": i, "tick": row["tick"], "measurement_phase": window.phase,
                      "evidence": window.reason, "missing": missing, "signal": signal,
                      "baseline": baseline, "pasco": action,
                      "after_divergence": first_difference is not None and i > first_difference})
    return {"name": run.name, "analysis_phase": run.phase, "truth": "unknown",
            "first_disagreement": first_difference, "beyond_horizon": run.truncated,
            "trace": trace}


def ending(run, arm):
    for row in run["trace"]:
        if row[arm] not in (None, "hold"):
            return row[arm], row["index"] + 1
    return "open", len(run["trace"])


def metrics(runs, arm):
    result = {"unsafe_exposure_ticks": 0, "unsafe_advances": 0,
              "unnecessary_aborts": 0, "pauses": 0, "open": 0, "safe_advances": 0}
    times = []
    for run in runs:
        action, ticks = ending(run, arm)
        if run["truth"] == "unsafe":
            result["unsafe_exposure_ticks"] += ticks
            result["unsafe_advances"] += action == "advance"
        elif run["truth"] == "safe":
            result["unnecessary_aborts"] += action == "rollback"
            if action == "advance":
                times.append(ticks)
        result["pauses"] += action == "pause"
        result["open"] += action == "open"
    times.sort()
    # Zero is a measured absence. No labeled examples means no estimate.
    if not any(r["truth"] == "unsafe" for r in runs):
        result["unsafe_exposure_ticks"] = None
        result["unsafe_advances"] = None
    if any(r["truth"] == "safe" for r in runs):
        result["safe_advances"] = len(times)
    else:
        result["safe_advances"] = None
        result["unnecessary_aborts"] = None
    for percentile in (50, 95):
        rank = (percentile * len(times) + 99) // 100
        result[f"safe_advance_p{percentile}_ticks"] = times[rank - 1] if rank else None
    return result


def compare(binary, strategy, path, metric):
    data = inputs(path, metric)
    check = json.loads(invoke(binary, ["monitor", "--law", LAW, "--strategy", strategy, "--json"]))
    if (check["schema"] != "pasco.monitor/v1" or check["status"] != "admitted"
            or check["code"] != 0 or check["monitor_id"] != MONITOR):
        raise ValueError("expected an admitted controller under the pinned owner")
    controller = check["controller_id"]
    runs = []
    with tempfile.TemporaryDirectory(prefix="pasco-shadow-") as tmp:
        plan = Path(tmp) / "sensor.pdp"
        invoke(binary, ["plan", "--law", LAW, "--impl", IMPL, "--out", plan])
        if hashlib.sha256(read_bytes(plan)).hexdigest() != PLAN:
            raise ValueError("expected the pinned canary sensor")
        for run, truth in data:
            record = replay(binary, strategy, plan, controller, run)
            record["truth"] = truth
            runs.append(record)
    divergent = [run for run in runs if run["first_disagreement"] is not None]
    premature = [run for run in divergent
                 if ending(run, "baseline")[0] == "advance"]
    return {"schema": "pasco.argo-shadow/v1", "mode": "offline",
            "dataset": "export" if path else "synthetic holdout",
            "manifest_sha256": None if path else MANIFEST, "metric": metric,
            "monitor_id": MONITOR, "plan_digest": PLAN, "controller_id": controller,
            "cadence_seconds": CADENCE, "run_count": len(runs),
            "truth_counts": {k: sum(r["truth"] == k for r in runs)
                             for k in ("safe", "unsafe", "unknown")},
            "disagreements": len(divergent), "premature_advances_deferred": len(premature),
            "missing_windows": sum(row["missing"] for r in runs for row in r["trace"]),
            "counterfactual_outcomes_unknown": len(divergent),
            "baseline": metrics(runs, "baseline"), "pasco": metrics(runs, "pasco"),
            "runs": runs}


def human(report):
    print(f"Offline Argo shadow replay · {report['dataset']} · {report['run_count']} runs")
    print("Simulated baseline promotes on two healthy windows and aborts on one failure.")
    for run in report["runs"]:
        print(f"\n{run['name']}  Argo {run['analysis_phase']}  label {run['truth']}")
        for row in run["trace"]:
            marker = (" *" if row["index"] == run["first_disagreement"]
                      else " ?" if row["after_divergence"] else "")
            print(f"  {row['tick']:3d}s  {row['evidence']:18s}  {row['signal'] or '-':12s}  "
                  f"baseline {row['baseline'] or '-':8s}  Pasco {row['pasco'] or '-'}{marker}")
        if run["beyond_horizon"]:
            print("  Additional measurements beyond the six-tick horizon were excluded.")
    print(f"\n{report['disagreements']} runs diverged (*) · "
          f"{report['premature_advances_deferred']} early advances deferred · "
          f"{report['missing_windows']} unavailable windows")
    print("After divergence (?) the other rollout outcome is unknown. Later comparisons use fixed inputs.")
    print(f"Labels  {report['truth_counts']['safe']} safe, {report['truth_counts']['unsafe']} unsafe, "
          f"{report['truth_counts']['unknown']} unknown")
    print("\nMetric                                  Baseline     Pasco")
    for key, label in (("unsafe_exposure_ticks", "Unsafe exposure in replay (ticks)"),
                       ("unsafe_advances", "Unsafe advances"),
                       ("unnecessary_aborts", "Unnecessary aborts"),
                       ("pauses", "Pauses"), ("open", "Still open"),
                       ("safe_advances", "Safe advances"),
                       ("safe_advance_p50_ticks", "Safe promotion p50 (ticks)"),
                       ("safe_advance_p95_ticks", "Safe promotion p95 (ticks)")):
        def show(arm):
            n = report[arm][key]
            return str(n) if n is not None else "n/a"
        print(f"{label:39s}{show('baseline'):>9s}{show('pasco'):>10s}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--pasco", type=Path, default=ROOT / "target/debug/pasco")
    parser.add_argument("--strategy", type=Path, default=DEFAULT)
    parser.add_argument("--run", type=Path, help="use one local AnalysisRun instead of the holdout")
    parser.add_argument("--metric", default="latency-ms")
    parser.add_argument("--json", action="store_true")
    args = parser.parse_args()
    try:
        report = compare(args.pasco.resolve(), args.strategy, args.run, args.metric)
    except (OSError, subprocess.SubprocessError, KeyError, TypeError, ValueError) as exc:
        parser.exit(1, f"Shadow replay rejected ({exc})\n")
    if args.json:
        print(json.dumps(report, sort_keys=True, separators=(",", ":"), allow_nan=False))
    else:
        human(report)


if __name__ == "__main__":
    main()
