"""Run with Python 3.10+ after building the Pasco CLI."""

import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import delivery_demo as demo

PASCO = demo.argo.ROOT / "target/debug/pasco"


class DeliveryDemo(unittest.TestCase):
    def test_matches_delivery_pilot(self):
        with tempfile.TemporaryDirectory() as cwd:
            raw = subprocess.check_output(
                [sys.executable, "-I", HERE / "delivery_demo.py", "--json", "--pasco", PASCO],
                cwd=cwd, stdin=subprocess.DEVNULL, timeout=60)
            self.assertEqual(list(Path(cwd).iterdir()), [])
        report = json.loads(raw)
        self.assertEqual(report["schema"], "pasco.delivery-demo/v1")
        self.assertEqual(report["mode"], "local")
        self.assertEqual(report["initial_bps"], 500)
        runs = report["runs"]
        self.assertEqual(len({r["intent_key"] for r in runs}), 3)
        self.assertEqual([(r["phase"], r["disposition"], r["candidate_bps"],
                           r["frozen"], r["refusal"]) for r in runs], [
            ("done", "replayed", 0, False, 3),
            ("done", "applied", 500, True, 3),
            ("withheld", None, 500, False, 2),
        ])
        self.assertEqual(runs[0]["recovered_phase"], "applied")
        self.assertEqual([[s["controller"] for s in r["trace"]] for r in runs],
                         [["Slow", "Fast"], ["Fast", "Fast"], ["Fast"] * 3])
        self.assertEqual([(r["trace"][-1]["tick"], r["trace"][-1]["action"]) for r in runs],
                         [(660, "rollback"), (660, "pause"), (720, "advance")])
        for run in runs:
            for step in run["trace"]:
                self.assertEqual(set(step), {"tick", "controller", "signal", "action"})

    def test_altered_grant_or_controller_stops_before_provisioning(self):
        with tempfile.TemporaryDirectory() as directory:
            changed = Path(directory) / "changed.effects"
            changed.write_bytes(demo.EFFECTS.read_bytes().rstrip() + b" advance\n")
            with patch.object(demo, "Simulation") as host:
                with patch.object(demo, "EFFECTS", changed):
                    with self.assertRaisesRegex(ValueError, "owner pin mismatch"):
                        demo.demo(PASCO)
                with patch.dict(demo.CONTROLLERS, {demo.FAST: demo.CONTROLLERS[demo.SLOW]}):
                    with self.assertRaisesRegex(ValueError, "controller_id"):
                        demo.demo(PASCO)
                host.assert_not_called()


if __name__ == "__main__":
    unittest.main()
