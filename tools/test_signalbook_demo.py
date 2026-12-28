"""Exercise the offline Signalbook demo with the debug Pasco CLI."""

import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import signalbook_demo as demo

PASCO = HERE.parent / "target/debug/pasco"


class SignalbookDemo(unittest.TestCase):
    def test_local_replays_from_an_empty_directory(self):
        with tempfile.TemporaryDirectory() as cwd:
            raw = subprocess.check_output(
                [sys.executable, "-I", HERE / "signalbook_demo.py", "--json"],
                cwd=cwd, stdin=subprocess.DEVNULL, timeout=60)
            self.assertEqual(list(Path(cwd).iterdir()), [])
        report = json.loads(raw)
        self.assertEqual(report["schema"], "pasco.signalbook-demo/v1")
        self.assertEqual(report["mode"], "local")
        self.assertIs(report["lean"], False)
        runs = report["runs"]
        self.assertEqual(len({r["intent_key"] for r in runs}), 4)
        self.assertEqual([(r["name"], r["phase"], r["disposition"], r["candidate_bps"],
                           r["frozen"], r["work"], r["limit"]) for r in runs], [
            ("canary-rollback", "done", "replayed", 0, False, 8, 24),
            ("evaluation-pass", "done", "applied", 10000, False, 400, 800),
            ("evaluation-denied", "withheld", None, 500, False, 400, 800),
            ("evaluation-deadline", "done", "applied", 500, True, 800, 800),
        ])

        def step(threshold, tick, signal, action="hold"):
            return dict(threshold=threshold, tick=tick, signal=signal, action=action)

        self.assertEqual([r["trace"] for r in runs], [
            [step(5, 600, "failed"), step(3, 660, "failed", "rollback")],
            [step(3, 0, "healthy"), step(2, 1, "healthy", "advance")],
            [step(3, 0, "failed"), step(3, 1, "failed", "rollback")],
            [step(3, 0, "healthy"), step(3, 1, "failed"),
             step(3, 2, "healthy"), step(3, 3, "failed", "pause")],
        ])
        for run in runs:
            self.assertRegex(run["intent_key"], r"^[0-9a-f]{64}$")

    def test_changed_approvals_and_replaced_controllers_fail_review(self):
        # Both changes are still legal Pasco. Neither matches the owner's review.
        changes = [
            ("evaluation.effects", (demo.FIXTURES / "evaluation.effects").read_bytes() + b"\n",
             "pasco compose"),
            ("five.strategy.pasco", (demo.FIXTURES / "three.strategy.pasco").read_bytes(),
             "controller_id"),
        ]
        for name, data, reason in changes:
            with self.subTest(name=name), tempfile.TemporaryDirectory() as tmp:
                fixtures = shutil.copytree(demo.FIXTURES, Path(tmp) / "signalbook")
                (fixtures / name).write_bytes(data)
                with patch.object(demo, "FIXTURES", fixtures), patch.object(demo.Host, "run") as run:
                    with self.assertRaisesRegex(ValueError, reason):
                        demo.demo(PASCO)
                    run.assert_not_called()


if __name__ == "__main__":
    unittest.main()
