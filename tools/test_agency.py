"""Run after building the CLI and the import-free Wasm guest in docs/agency.md."""

from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import agency_demo as demo
from test_sandbox import guest

BINARY = demo.argo.ROOT / "target/debug/pasco"
FAST = "8b4cdae4da5cdcf524cf59fb4282da66a40b8876e234caca3acd6a4ee5667dc0"


class Agency(unittest.TestCase):
    def test_pilot_matches_lean_and_the_actual_stage(self):
        report = json.loads(subprocess.check_output(
            [sys.executable, "-I", HERE / "agency_demo.py", "--json"],
            stdin=subprocess.DEVNULL, timeout=60))
        self.assertEqual(report["schema"], "pasco.agency-demo/v1")
        self.assertEqual(len(report["changes"]), 3)
        c = report["competition"]
        self.assertEqual((c["attempts"], c["edges"]), (6, 140))
        rows = c["training"]["submissions"]
        self.assertEqual([(s["node"], s["signals"], s["allowed"]) for s in rows[1:-1]], [
            ("fresh", ["healthy"], ["hold"]),
            ("one", ["healthy", "healthy"], ["hold"]),
            ("red", ["failed", "healthy"], ["hold"]),
            ("red", ["failed", "failed"], ["rollback"]),
        ])
        self.assertTrue(all(s["status"] == "unsafe" and "metrics" not in s for s in rows[1:-1]))
        # Same population, tables and aggregate results as AgencyPilot.pilot.
        self.assertEqual([c["training"]["baseline"]["safe_delay"],
                          rows[0]["metrics"]["safe_delay"], rows[-1]["metrics"]["safe_delay"]],
                         [19, 14, 11])
        self.assertEqual(c["holdout"]["controller_id"], FAST)
        base = {"safe": 3, "unsafe_runs": 2, "unknown": 5, "safe_advances": 0,
                "unsafe_advances": 0, "unsafe_exposure": 6, "aborts": 0, "pauses": 5,
                "open_runs": 3, "safe_delay": 21}
        self.assertEqual(c["holdout"]["baseline"], base)
        self.assertEqual(c["holdout"]["candidate"],
                         dict(base, safe_advances=3, pauses=4, open_runs=1, safe_delay=13))
        with self.assertRaises(ValueError):
            demo.verify_suite("0" * 64)

    def sandbox(self, module, *, attempts=48, code=1):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            if isinstance(module, (bytes, bytearray)):
                (root / "guest.wasm").write_bytes(module)
                module = root / "guest.wasm"
            output = root / "out.pasco"
            policy = (demo.FIXTURES / "canary.trial").read_bytes()
            self.assertEqual(sha256(policy).hexdigest(), demo.TRIAL)
            policy = policy.replace(b"attempts 48", f"attempts {attempts}".encode())
            (root / "policy").write_bytes(policy)
            result = subprocess.run([
                BINARY, "compete", "--law", demo.argo.LAW, "--baseline", demo.SLOW,
                "--trial", root / "policy", "--expect-trial", sha256(policy).hexdigest(),
                "--train", demo.FIXTURES / "training.tsv", "--holdout", demo.FIXTURES / "argo.tsv",
                "--strategy", demo.argo.DEFAULT, "--sandbox", module, "--out", output, "--json",
            ], stdin=subprocess.DEVNULL, text=True, capture_output=True, timeout=45)
            self.assertEqual(result.returncode, code, result.stdout)
            self.assertEqual(result.stderr, "")
            data = json.loads(result.stdout)
            self.assertEqual((data["schema"], data["code"]), ("pasco.compete/v1", code))
            self.assertEqual(output.is_file(), code == 0)
            return data

    def test_empty_reply_does_not_invent_a_candidate(self):
        result = self.sandbox(guest(), code=0)
        self.assertEqual(result["attempts"], 1)
        self.assertEqual(result["holdout"]["controller_id"], FAST)

    def test_no_fallback_after_incomplete_repair(self):
        result = self.sandbox(demo.GUEST, attempts=5, code=4)
        self.assertEqual(result["status"], "unknown")
        self.assertNotIn("holdout", result)

    def test_bad_guest_cannot_publish_an_earlier_winner(self):
        # Wrong protocol, an unbound PTR1, guest trap and forbidden import.
        for module in [
                guest(propose="i32.const 4"),
                guest(propose="i32.const 16 i32.const 0x31525450 i32.store i32.const 72"),
                guest(propose="unreachable"),
                guest(declarations='(import "host" "read" (func))')]:
            with self.subTest(length=len(module)):
                self.assertEqual(self.sandbox(module)["status"], "invalid")


if __name__ == "__main__":
    unittest.main()
