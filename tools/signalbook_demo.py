"""Run a canary and an agent evaluation gate through the same Signalbook host."""

import argparse
import json
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import argo_shadow as argo
from delivery_demo import check

FIXTURES = argo.EXAMPLES / "signalbook"
# Independent review pins. The effect file binds the full logical composition,
# and each controller ID includes the monitor it was admitted against.
CANARY = {
    "plan": argo.PLAN,
    "effects": "3f56a68423a4f414c503ef8274ed2b674950ce280887eff4a6655753bbf67cd6",
    "controllers": {
        3: "7db0c4b688ceea5e9363f4edee6c363945becd443012a8d4c0b2760383ed21ca",
        5: "24ed7195ff55bc07c76e4f9ae88150dd1175e8e51e3ba48e3eaefca0f594c557",
    },
}
EVALUATION = {
    "plan": "2d6ec38226a0b9cad4ab5e51022623d859004b5605518e4e40fe445c5c81f120",
    "effects": "a9ae0bd7ebdc9c0a58801672b4d05d1c2adaecfea0672bab1a44893977a8f59d",
    "controllers": {
        2: "6c8c317da03632e1190b95ba9c25d64a86c790166922078f000792e6ba959f66",
        3: "fbe2482dd40c72f4dda5bb1f90a45566a90743ac1535e6e1549783c52524b9b3",
    },
}


def strategy(threshold):
    name = {2: "two", 3: "three", 5: "five"}[threshold]
    return FIXTURES / f"{name}.strategy.pasco"


class Host:
    """Preflight all selected implementations before creating any receiver."""

    def __init__(self, binary, root, name, pins):
        self.binary = binary
        self.root = root
        self.controllers = pins["controllers"]
        law = FIXTURES / f"{name}.law.pasco"
        self.owner = root / f"{name}.pdo"
        self.plan = root / f"{name}.pdp"
        argo.invoke(binary, ["owner", law, "--out", self.owner])
        argo.invoke(binary, ["plan", "--law", law, "--impl", argo.EXAMPLES / f"{name}.impl.pasco",
                             "--out", self.plan])
        self.artifacts = ["--plan", self.plan, "--expect-plan", pins["plan"],
                          "--effects", FIXTURES / f"{name}.effects", "--expect-effects", pins["effects"]]
        self.law = law
        scope = None
        for threshold, controller in self.controllers.items():
            review = self.invoke(["compose", "--law", law, "--strategy", strategy(threshold),
                                  *self.artifacts])
            check(review, status="admitted", controller_id=controller, recipient="release",
                  plan_digest=pins["plan"], effects_digest=pins["effects"], initial_bps=500)
            if scope is not None:
                check(review, stage_scope=scope)
            scope = review["stage_scope"]
        self.policy = review

    def invoke(self, args, text="", *, code=0, discard=False):
        process = subprocess.run(
            [self.binary, *args, "--json"], input=text, encoding="utf-8", timeout=20,
            stdout=subprocess.DEVNULL if discard else subprocess.PIPE, stderr=subprocess.PIPE)
        if process.returncode != code:
            raise ValueError(f"unexpected exit {process.returncode} from pasco {args[0]}")
        if discard:
            return
        row = json.loads(process.stdout)
        check(row, schema=f"pasco.{args[0]}/v1", code=code)
        if args[0] == "delivery" and not code:
            check(row, stage_scope=self.policy["stage_scope"],
                  plan_digest=self.policy["plan_digest"], effects_digest=self.policy["effects_digest"])
        return row

    def run(self, name, windows, final_action, *, lose_receipt=False):
        # Every run models a separate world. Within a run all workers reopen
        # the exact same pair of files, even when the threshold changes.
        store = self.root / name
        store.mkdir(mode=0o700)
        p = self.policy

        def operation(op, extra=(), text="", **opts):
            return self.invoke(["delivery", op, "--law", self.law, *self.artifacts,
                                "--root", store, *extra], text, **opts)

        check(operation("init"), phase="open", ticks=0, candidate_bps=500, frozen=False)
        trace = []
        for i, (threshold, values, signal) in enumerate(windows):
            tick = p["first_tick"] + i * p["cadence"]
            start = p["first_start"] + i * len(values)
            text = " ".join(map(str, (p["epoch"], start, tick, *values))) + "\n"
            controller = self.controllers[threshold]
            row = operation("tick", ["--strategy", strategy(threshold),
                                      "--expect-controller", controller], text)
            check(row, controller_id=controller, signal=signal, candidate_bps=500, frozen=False)
            if i + 1 < len(windows):
                check(row, action="hold", phase="open", ticks=i + 1, intent_key=None)
            trace.append(dict(threshold=threshold, tick=tick, signal=row["signal"], action=row["action"]))

        key = row["intent_key"]
        if not key or len(bytes.fromhex(key)) != 32:
            raise ValueError("missing terminal intent")
        terminal = dict(action=final_action, tick=tick, intent_key=key, sink=p["sink"], epoch=p["epoch"])
        if final_action not in p["granted"]:
            check(row, **terminal, phase="withheld")
            operation("deliver", code=2)
            phase, bps, frozen, disposition = "withheld", 500, False, None
        else:
            check(row, **terminal, phase="pending")
            if lose_receipt:
                operation("apply", discard=True)
                check(operation("status"), **terminal, phase="applied")
            phase, bps = "done", {"advance": 10000, "rollback": 0, "pause": 500}[final_action]
            frozen = final_action == "pause"
            disposition = "replayed" if lose_receipt else "applied"
            check(operation("deliver"), **terminal, phase=phase, disposition=disposition)
            operation("deliver", code=3)
        status = operation("status")
        check(status, **terminal, phase=phase, candidate_bps=bps, frozen=frozen)
        # All these scenarios use present windows. No raw samples enter the report.
        return dict(name=name, trace=trace, phase=status["phase"], disposition=disposition,
                    candidate_bps=status["candidate_bps"], frozen=status["frozen"], intent_key=key,
                    work=len(trace) * p["work_per_tick"], limit=p["work_limit"])


def demo(binary, lean=False):
    with tempfile.TemporaryDirectory(prefix="pasco-signalbook-") as tmp:
        root = Path(tmp)
        canary = Host(binary, root, "canary", CANARY)
        gate = Host(binary, root, "evaluation", EVALUATION)
        check(canary.policy, output="breach", failed_when=True, ticks=6, work_total=24,
              work_limit=24, effects=["rollback", "pause"], granted=["rollback", "pause"])
        check(gate.policy, output="pass", failed_when=False, ticks=4, work_total=800,
              work_limit=800, effects=["advance", "rollback", "pause"], granted=["advance", "pause"])
        if lean:
            replay = subprocess.run(
                ["sh", argo.ROOT / "proofs/check_signalbook_pilot.sh",
                 canary.owner, canary.plan, gate.owner, gate.plan], cwd=argo.ROOT,
                stdin=subprocess.DEVNULL, capture_output=True, text=True, timeout=180)
            if replay.returncode:
                sys.stderr.write(replay.stderr)
                sys.stderr.write(replay.stdout)
                raise ValueError("Lean replay failed")
        runs = {run.name: run for run, _ in argo.inputs(None, "latency-ms")}
        one, two = runs["synthetic-rollback"].windows
        # 95 passes with the exact floor, then independent violations of the
        # minimum score and of the number of passes. Both disclose one bit.
        good = [80] * 95 + [40] * 5
        low = [80] * 95 + [40] * 4 + [39]
        short = [80] * 94 + [79] * 6
        scenarios = [
            canary.run("canary-rollback", [(5, one.values, "failed"), (3, two.values, "failed")],
                       "rollback", lose_receipt=True),
            gate.run("evaluation-pass", [(3, good, "healthy"), (2, good, "healthy")], "advance"),
            gate.run("evaluation-denied", [(3, low, "failed"), (3, short, "failed")], "rollback"),
            gate.run("evaluation-deadline", [(3, good, "healthy"), (3, low, "failed"),
                                           (3, good, "healthy"), (3, short, "failed")], "pause"),
        ]
        return {"schema": "pasco.signalbook-demo/v1", "mode": "local", "lean": lean, "runs": scenarios}


def human(report):
    print("Signalbook · local rollout register · candidate starts at 5%")
    for run in report["runs"]:
        print(f"\n{run['name']}   sensor work {run['work']}/{run['limit']}")
        for step in run["trace"]:
            print("  tick {tick:3}  after {threshold}  {signal:7}  {action}".format(**step))
        result = {"replayed": "Recovered the lost receipt", "applied": "Applied",
                  None: "Withheld by the owner grant"}[run["disposition"]]
        state = " frozen" if run["frozen"] else ""
        print(f"  {result} · {run['candidate_bps'] / 100:g}% candidate{state}")
    if report["lean"]:
        print("\nLean independently replayed the physical plans and four cases.")
    print("\nNo live traffic or model deployment changed.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--pasco", type=Path, default=argo.ROOT / "target/debug/pasco")
    parser.add_argument("--json", action="store_true")
    parser.add_argument("--lean", action="store_true", help="also replay in Lean 4.10 via elan")
    args = parser.parse_args()
    try:
        report = demo(args.pasco.resolve(), lean=args.lean)
    except (OSError, TypeError, KeyError, ValueError, subprocess.SubprocessError) as exc:
        parser.exit(1, f"Signalbook demo failed ({exc})\n")
    if args.json:
        print(json.dumps(report, sort_keys=True, separators=(",", ":"), allow_nan=False))
    else:
        human(report)


if __name__ == "__main__":
    main()
