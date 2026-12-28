"""Learn a canary strategy from owner counterexamples and check its Argo replay."""

import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import argo_shadow as argo

FIXTURES = argo.EXAMPLES / "agency"
SLOW = argo.EXAMPLES / "slow.strategy.pasco"
GUEST = argo.ROOT / "target/search-wasm/wasm32-unknown-unknown/release/pasco_search.wasm"
TRIAL = "bfcd0026888705f757ae2e0f5274f2148da172f0d462917bccc1a6a6250991eb"


def compete(binary, winner):
    result = subprocess.run([
        binary, "compete", "--law", argo.LAW, "--baseline", SLOW,
        "--trial", FIXTURES / "canary.trial", "--expect-trial", TRIAL,
        "--train", FIXTURES / "training.tsv", "--holdout", FIXTURES / "argo.tsv",
        "--strategy", FIXTURES / "four.strategy.pasco", "--sandbox", GUEST,
        "--out", winner, "--json",
    ], stdin=subprocess.DEVNULL, text=True, capture_output=True, timeout=45)
    row = json.loads(result.stdout)
    if (result.returncode or row["schema"] != "pasco.compete/v1" or row["code"] != 0
            or row["status"] != "recommended" or row["trial_digest"] != TRIAL
            or row["monitor_id"] != argo.MONITOR):
        raise ValueError(row.get("message", "no recommendation under the pinned trial"))
    picked = row["holdout"]
    finalist = row["training"]["submissions"][-1]
    if (finalist["entrant"] != 2 or finalist["attempt"] != picked["attempt"]
            or finalist["controller_id"] != picked["controller_id"]
            or finalist["failures"] or picked["failures"]):
        raise ValueError("expected the admitted guest strategy to win both comparisons")
    return row


def verify_suite(digest):
    """Reconstruct every byte, even signals after an earlier terminal action."""
    rows = []
    for run, label in argo.inputs(None, "latency-ms"):
        signals = []
        for window in run.windows:
            if window.values is None:
                signals.append("?")
            else:
                # The third smallest of four is the owner's breach threshold.
                signals.append("F" if sorted(window.values)[2] > 200 else "H")
        rows.append(f"{run.name}\t{label}\t{''.join(signals)}\n")
    if hashlib.sha256("".join(rows).encode("ascii")).hexdigest() != digest:
        raise ValueError("holdout differs from frozen Argo labels or sensor results")


def check_stage(binary, source, controller, expected):
    """Check the same population through the actual PDP1 sensor and M17 stage."""
    replay = argo.compare(binary, source, None, "latency-ms")
    if replay["controller_id"] != controller or replay["plan_digest"] != argo.PLAN:
        raise ValueError("controller or plan changed before replay")
    totals = replay["pasco"]
    counts = replay["truth_counts"]
    delay = 0
    for run in replay["runs"]:
        if run["truth"] == "safe":
            action, ticks = argo.ending(run, "pasco")
            delay += ticks if action == "advance" else 7
    actual = {
        "safe": counts["safe"], "unsafe_runs": counts["unsafe"], "unknown": counts["unknown"],
        "safe_advances": totals["safe_advances"], "unsafe_advances": totals["unsafe_advances"],
        "unsafe_exposure": totals["unsafe_exposure_ticks"], "aborts": totals["unnecessary_aborts"],
        "pauses": totals["pauses"], "open_runs": totals["open"], "safe_delay": delay,
    }
    if actual != expected:
        raise ValueError("holdout metrics disagree with physical shadow replay")
    return {r["name"]: argo.ending(r, "pasco") for r in replay["runs"]}


def demo(binary):
    if not GUEST.is_file():
        raise ValueError("build the search Wasm guest first (see docs/agency.md)")
    with tempfile.TemporaryDirectory(prefix="pasco-agency-") as tmp:
        winner = Path(tmp) / "winner.strategy.pasco"
        result = compete(binary, winner)
        held = result["holdout"]
        verify_suite(result["holdout_digest"])
        before = check_stage(binary, SLOW, result["baseline_id"], held["baseline"])
        after = check_stage(binary, winner, held["controller_id"], held["candidate"])
        changes = [{"run": name, "before": before[name], "after": after[name]}
                   for name in before if before[name] != after[name]]
    return {"schema": "pasco.agency-demo/v1", "competition": result, "changes": changes,
            "argo_manifest": argo.MANIFEST, "plan_digest": argo.PLAN}


def human(report):
    result = report["competition"]
    train = result["training"]
    print("Canary strategy search · offline")
    print(f"Training safe delay   Slow {train['baseline']['safe_delay']}")
    for entry in train["submissions"]:
        name = "Four" if entry["entrant"] == 1 else "Wasm"
        if entry["status"] == "unsafe":
            signals = " ".join(entry["signals"])
            print(f"  {name} rejected on {signals} at {entry['node']}   "
                  f"{entry['proposed']} → {', '.join(entry['allowed'])}")
        else:
            print(f"  {name} admitted   safe delay {entry['metrics']['safe_delay']}")
    held = result["holdout"]
    print(f"{result['attempts']} tables checked, {result['edges']} monitor edges")
    print(f"Recommended for review   {held['controller_id']}")
    print("\nFrozen Argo replay                   Slow   Wasm")
    for key, label in [
            ("safe_delay", "Safe delay (including misses)"), ("safe_advances", "Safe advances"),
            ("unsafe_advances", "Unsafe advances"), ("unsafe_exposure", "Unsafe exposure (ticks)"),
            ("aborts", "Unnecessary rollbacks"), ("pauses", "Pauses"), ("open_runs", "Still open")]:
        print(f"{label:35s}{held['baseline'][key]:6d}{held['candidate'][key]:7d}")
    print("\nChanged decisions")
    for item in report["changes"]:
        old, new = item["before"], item["after"]
        print(f"  {item['run']}   {old[0]} at {old[1]} → {new[0]} at {new[1]}")
    print("PDP1 replay matched both arms on ten synthetic runs. Live outcomes remain unknown.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--pasco", type=Path, default=argo.ROOT / "target/debug/pasco")
    parser.add_argument("--json", action="store_true")
    args = parser.parse_args()
    try:
        report = demo(args.pasco.resolve())
    except (OSError, ValueError, IndexError, KeyError, TypeError, subprocess.SubprocessError) as exc:
        parser.exit(1, f"Trial failed ({exc})\n")
    if args.json:
        print(json.dumps(report, sort_keys=True, separators=(",", ":"), allow_nan=False))
    else:
        human(report)


if __name__ == "__main__":
    main()
