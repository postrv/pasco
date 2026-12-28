"""End-to-end tests of the offline adapter with a real Pasco binary."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import argo_shadow as demo


class Shadow(unittest.TestCase):
    def cli(self, *args, ok=True):
        result = subprocess.run([sys.executable, "-I", HERE / "argo_shadow.py", *args, "--json"],
                                capture_output=True, text=True, timeout=30, stdin=subprocess.DEVNULL)
        self.assertEqual(result.returncode, 0 if ok else 1, result.stderr)
        if not ok:
            self.assertEqual(result.stdout, "")
            self.assertNotIn("Traceback", result.stderr)
            return result.stderr
        self.assertEqual(result.stderr, "")
        self.assertEqual(len(result.stdout.splitlines()), 1)
        report = json.loads(result.stdout)
        self.assertEqual(report["schema"], "pasco.argo-shadow/v1")
        return report

    def test_frozen_holdout(self):
        report = self.cli()
        self.assertEqual(report["manifest_sha256"], demo.MANIFEST)
        self.assertEqual(report["run_count"], 10)
        self.assertEqual(report["truth_counts"], {"safe": 3, "unsafe": 2, "unknown": 5})
        self.assertEqual(report["disagreements"], 8)
        self.assertEqual(report["counterfactual_outcomes_unknown"], 8)
        self.assertEqual(report["premature_advances_deferred"], 4)
        self.assertEqual(report["missing_windows"], 3)
        self.assertEqual(report["pasco"], {
            "unsafe_advances": 0, "unsafe_exposure_ticks": 6, "unnecessary_aborts": 0,
            "pauses": 4, "open": 1, "safe_advances": 3,
            "safe_advance_p50_ticks": 4, "safe_advance_p95_ticks": 6,
        })
        self.assertEqual(report["baseline"], {
            "unsafe_advances": 1, "unsafe_exposure_ticks": 3, "unnecessary_aborts": 1,
            "pauses": 2, "open": 0, "safe_advances": 2,
            "safe_advance_p50_ticks": 2, "safe_advance_p95_ticks": 2,
        })
        runs = {run["name"]: run for run in report["runs"]}
        incident = runs["synthetic-late-failure"]
        self.assertEqual(incident["first_disagreement"], 1)
        self.assertEqual([r["pasco"] for r in incident["trace"]],
                         ["hold", "hold", "hold", "rollback"])
        self.assertEqual([r["after_divergence"] for r in incident["trace"]],
                         [False, False, True, True])
        gap = runs["synthetic-gap"]
        self.assertEqual(gap["analysis_phase"], "Successful")
        self.assertEqual(gap["trace"][2]["evidence"], "gap")
        self.assertEqual(gap["trace"][2]["pasco"], "pause")
        self.assertIsNone(gap["trace"][3]["pasco"])
        self.assertEqual(runs["synthetic-deadline"]["trace"][-1]["pasco"], "pause")
        self.assertEqual(runs["synthetic-truncated"]["trace"][-1]["pasco"], "hold")

    def test_external_export_has_no_assumed_truth_or_raw_payload(self):
        data = json.loads((demo.HOLDOUT.parent / "healthy.json").read_bytes())
        result = data["status"]["metricResults"][0]
        # Overall and individual Successful phases cannot override sensor readings.
        for item in result["measurements"]:
            item["value"] = "[1,2,33333337,44444447]"
        with tempfile.TemporaryDirectory() as work:
            path = Path(work) / "export.json"
            path.write_text(json.dumps(data), encoding="utf-8")
            report = self.cli("--run", path)
            self.assertNotIn("33333337", json.dumps(report))
            self.assertIsNone(report["manifest_sha256"])
            self.assertIsNone(report["pasco"]["unsafe_advances"])
            self.assertIsNone(report["pasco"]["unnecessary_aborts"])
            self.assertIsNone(report["pasco"]["safe_advance_p50_ticks"])
            self.assertEqual(report["runs"][0]["truth"], "unknown")
            self.assertEqual([row["pasco"] for row in report["runs"][0]["trace"]],
                             ["hold", "rollback", None])
            result["count"] += 1
            path.write_text(json.dumps(data), encoding="utf-8")
            self.assertNotIn("33333337", self.cli("--run", path, ok=False))

    def test_strategy_admission_and_truncated_evidence(self):
        slow = self.cli("--strategy", demo.EXAMPLES / "slow.strategy.pasco")
        self.assertIsNone(slow["pasco"]["safe_advance_p95_ticks"])
        self.assertEqual(slow["pasco"]["safe_advances"], 0)
        self.cli("--strategy", demo.EXAMPLES / "forgetful.strategy.pasco", ok=False)
        self.cli("--metric", "unknown", ok=False)

    def test_holdout_pin_and_changed_fixture(self):
        actual = demo.HOLDOUT
        with tempfile.TemporaryDirectory() as work:
            manifest = Path(work) / "manifest.json"
            with patch.object(demo, "HOLDOUT", manifest):
                manifest.write_bytes(actual.read_bytes() + b" ")
                with self.assertRaisesRegex(ValueError, "manifest changed"):
                    demo.inputs(None, "latency-ms")
                manifest.write_bytes(actual.read_bytes())
                (manifest.parent / "healthy.json").write_bytes(b"{}")
                with self.assertRaisesRegex(ValueError, "AnalysisRun changed"):
                    demo.inputs(None, "latency-ms")

    def test_partial_or_unbound_trace_rejected(self):
        run = demo.inputs(None, "latency-ms")[0][0]
        for output in ("", "{}\n" * 2, '{"schema":"wrong"}\n' * 3):
            with patch.object(demo, "invoke", return_value=output):
                with self.assertRaises(ValueError):
                    demo.replay(None, None, None, "expected", run)


if __name__ == "__main__":
    unittest.main()
