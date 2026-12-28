"""Exercise single-use delivery on three synthetic Argo runs, entirely offline."""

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

EFFECTS = argo.EXAMPLES / "delivery" / "canary.effects"
APPROVAL = "f28f027ca82767102ccbc31cb288fef79d411384429f438d84d58c70a278b706"
SLOW = argo.EXAMPLES / "slow.strategy.pasco"
FAST = argo.DEFAULT
CONTROLLERS = {
    SLOW: "d25db179964eb9a523df8937e989c8f910a4835ada1e3a3a1d7a2e8f401ded5f",
    FAST: "8b4cdae4da5cdcf524cf59fb4282da66a40b8876e234caca3acd6a4ee5667dc0",
}


def check(row, **expected):
    for key, value in expected.items():
        if type(row[key]) is not type(value) or row[key] != value:
            raise ValueError(f"unexpected {key} in Pasco response")


def verify(binary, plan):
    """Compare the artifacts with the owner's independent review before provisioning."""
    argo.invoke(binary, ["plan", "--law", argo.LAW, "--impl", argo.IMPL, "--out", plan])
    for path, pin in [(plan, argo.PLAN), (EFFECTS, APPROVAL)]:
        if hashlib.sha256(argo.read_bytes(path)).hexdigest() != pin:
            raise ValueError(f"owner pin mismatch for {path.name}")
    for strategy, pin in CONTROLLERS.items():
        row = json.loads(argo.invoke(binary, [
            "monitor", "--law", argo.LAW, "--strategy", strategy, "--json"]))
        check(row, schema="pasco.monitor/v1", status="admitted", code=0,
              monitor_id=argo.MONITOR, controller_id=pin)


class Simulation:
    """Each operation starts a new host. Only the two files carry delivery state."""

    def __init__(self, binary, plan, root):
        root.mkdir(mode=0o700)
        self.binary = binary
        self.args = ["--law", argo.LAW, "--plan", plan, "--expect-plan", argo.PLAN,
                     "--effects", EFFECTS, "--expect-effects", APPROVAL, "--root", root]
        self.sender = root / "sink-11-epoch-3.outbox"
        self.receiver = root / "sink-11-epoch-3.rollout"
        initial = self.call("init")
        check(initial, phase="open", candidate_bps=500, frozen=False, ticks=0, intent_key=None)
        self.scope = initial["stage_scope"]

    def call(self, op, *, code=0, strategy=None, text="", lose_reply=False):
        args = [self.binary, "delivery", op, *self.args]
        if strategy:
            args += ["--strategy", strategy]
        result = subprocess.run(
            [*args, "--json"], input=text, text=True, timeout=20,
            stdout=subprocess.DEVNULL if lose_reply else subprocess.PIPE,
            stderr=subprocess.PIPE)
        if result.returncode != code:
            raise ValueError(f"unexpected exit {result.returncode} from delivery {op}")
        if lose_reply:
            return
        row = json.loads(result.stdout)
        check(row, schema="pasco.delivery/v1", code=code)
        if not code:
            check(row, effects_digest=APPROVAL, plan_digest=argo.PLAN)
            if op != "init":
                check(row, stage_scope=self.scope)
        return row

    def decide(self, run, action, signals):
        untouched = self.receiver.read_bytes()
        trace = []
        for i, (window, signal) in enumerate(zip(run.windows, signals, strict=True)):
            strategy = SLOW if action == "rollback" and i == 0 else FAST
            values = "missing" if window.values is None else " ".join(map(str, window.values))
            tick = 600 + i * argo.CADENCE
            row = self.call("tick", strategy=strategy, text=f"3 {40 + 4*i} {tick} {values}\n")
            check(row, controller_id=CONTROLLERS[strategy], signal=signal,
                  candidate_bps=500, frozen=False, disposition=None)
            if i + 1 < len(signals):
                check(row, phase="open", action="hold", intent_key=None)
            else:
                check(row, action=action, phase="withheld" if action == "advance" else "pending",
                      deployment=7, stage=2, sink=11, epoch=3, tick=tick)
                if len(bytes.fromhex(row["intent_key"])) != 32:
                    raise ValueError("invalid terminal intent key")
            trace.append({"controller": "Slow" if strategy == SLOW else "Fast",
                          "tick": tick, "signal": signal, "action": row["action"]})
        if self.receiver.read_bytes() != untouched:
            raise ValueError("decision alone changed the receiver")
        return {"run": run.name, "trace": trace, "intent_key": row["intent_key"],
                "decision_phase": row["phase"]}

    def finish(self, report):
        action = report["trace"][-1]["action"]
        intent = dict(intent_key=report["intent_key"], action=action,
                      tick=report["trace"][-1]["tick"], deployment=7, stage=2, sink=11, epoch=3)
        before = self.receiver.read_bytes()
        pending = self.sender.read_bytes()
        if action == "advance":
            self.call("deliver", code=2)
            final = self.call("status")
            check(final, **intent, phase="withheld", candidate_bps=500, frozen=False)
            if (pending, before) != (self.sender.read_bytes(), self.receiver.read_bytes()):
                raise ValueError("withheld decision mutated durable state")
            return dict(report, phase="withheld", candidate_bps=500, frozen=False,
                        disposition=None, refusal=2)

        if action == "rollback":
            # End the worker after the receiver commits, without reading its response.
            self.call("apply", lose_reply=True)
            recovered = self.call("status")
            check(recovered, **intent, phase="applied", candidate_bps=0, frozen=False)
            applied = self.receiver.read_bytes()
            if pending != self.sender.read_bytes() or before == applied:
                raise ValueError("expected only the receiver to change before acknowledgement")
            report["recovered_phase"] = recovered["phase"]
            result = self.call("deliver")
            check(result, disposition="replayed")
            if applied != self.receiver.read_bytes():
                raise ValueError("retry changed an already committed receiver")
        else:
            result = self.call("deliver")
            check(result, disposition="applied")

        expected = dict(**intent, phase="done", candidate_bps=0 if action == "rollback" else 500,
                        frozen=action == "pause")
        check(result, **expected)
        done, after = self.sender.read_bytes(), self.receiver.read_bytes()
        if done == pending or after == before:
            raise ValueError("missing durable effect or acknowledgement")
        self.call("deliver", code=3)
        check(self.call("status"), **expected)
        if (done, after) != (self.sender.read_bytes(), self.receiver.read_bytes()):
            raise ValueError("completed intent was spent again")
        return dict(report, phase=result["phase"], disposition=result["disposition"],
                    candidate_bps=result["candidate_bps"], frozen=result["frozen"], refusal=3)


def demo(binary):
    runs = {run.name: run for run, _ in argo.inputs(None, "latency-ms")}
    scenarios = [
        ("synthetic-rollback", "rollback", ["failed", "failed"]),
        ("synthetic-error", "pause", ["healthy", "inconclusive"]),
        ("synthetic-healthy", "advance", ["healthy"] * 3),
    ]
    results = []
    with tempfile.TemporaryDirectory(prefix="pasco-delivery-") as tmp:
        plan = Path(tmp) / "sensor.pdp"
        verify(binary, plan)
        for name, action, signals in scenarios:
            host = Simulation(binary, plan, Path(tmp) / name)
            results.append(host.finish(host.decide(runs[name], action, signals)))
    return {"schema": "pasco.delivery-demo/v1", "mode": "local", "initial_bps": 500,
            "effects_digest": APPROVAL, "plan_digest": argo.PLAN, "runs": results}


def human(report):
    print("Local canary register · 5% candidate · owner permits rollback and pause")
    for run in report["runs"]:
        print(f"\n{run['run']}   {run['intent_key'][:12]}…")
        for step in run["trace"]:
            print("  {tick}  {controller:4}  {signal:12}  {action}".format(**step))
        if "recovered_phase" in run:
            print("  Receipt lost. Reopened at 0%. Retry recovered the receipt.")
            print("  Done. The receiver stayed byte-for-byte identical on retry.")
        elif run["frozen"]:
            print("  Done. Missing evidence froze the candidate at 5%.")
        else:
            print("  Withheld. The owner denied advance. Candidate remains at 5%.")
    print("\nAll three checks passed. No live traffic changed.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--pasco", type=Path, default=argo.ROOT / "target/debug/pasco")
    parser.add_argument("--json", action="store_true")
    args = parser.parse_args()
    try:
        report = demo(args.pasco.resolve())
    except (OSError, ValueError, IndexError, KeyError, TypeError, subprocess.SubprocessError) as exc:
        parser.exit(1, f"Delivery demo failed ({exc})\n")
    if args.json:
        print(json.dumps(report, sort_keys=True, separators=(",", ":"), allow_nan=False))
    else:
        human(report)


if __name__ == "__main__":
    main()
