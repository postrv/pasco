"""Run with python3 -I tools/test_evaluation_example.py after building pasco."""
import json
import os
from pathlib import Path
import runpy
import shlex
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch


SCRIPT = Path(__file__).resolve().parents[1] / "examples/test_evaluation.py"
example = runpy.run_path(str(SCRIPT))


def cli(*args, **env):
    return subprocess.run(
        [sys.executable, "-I", SCRIPT, *args],
        env={**os.environ, **env}, capture_output=True, text=True, timeout=40,
    )


def encode(rows):
    return b"\n".join(json.dumps(row).encode() for row in rows)


class Evaluation(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.rows = example["cases"]()

    def test_pytest_entry_and_cli(self):
        example["test_evaluation"]()
        result = cli()
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn(f"matched {len(self.rows)} synthetic", result.stdout)
        missing = cli("--case", "0" * 64)
        self.assertEqual(missing.returncode, 2)
        self.assertIn("no such case", missing.stderr)

    def test_floor_failure_replay_and_offline_fixture(self):
        with tempfile.TemporaryDirectory() as work:
            path = Path(work) / "regression case.json"
            bad = cli("--floor", "39", "--save", path)
            self.assertEqual(bad.returncode, 1, bad.stderr)
            self.assertIn("release.pass failed", bad.stderr)
            self.assertIn("Expected false", bad.stderr)
            self.assertIn("Minimum score 39", bad.stderr)
            saved = path.read_bytes()
            fixture = json.loads(saved)
            self.assertNotIn("index", fixture)
            replay = shlex.split(bad.stderr.split("Replay with ")[1])
            self.assertEqual(replay[:3], ["python3", "-I", str(SCRIPT)])
            self.assertEqual(replay[-2:], ["--case", fixture["id"]])
            self.assertEqual(cli(*replay[3:]).stderr, bad.stderr)
            fixed = cli("--case", fixture["id"])
            self.assertEqual(fixed.returncode, 0, fixed.stderr)
            self.assertIn("matched 1 synthetic", fixed.stdout)
            self.assertEqual(cli("--floor", "39", "--save", path).returncode, 2)
            self.assertEqual(saved, path.read_bytes())

            no_cli = {"PASCO": str(Path(work) / "no-binary")}
            self.assertEqual(cli(**no_cli).returncode, 2)
            failed = cli("--fixture", path, "--floor", "39", **no_cli)
            self.assertEqual(failed.returncode, 1, failed.stderr)
            self.assertEqual(shlex.split(failed.stderr.split("Replay with ")[1])[-1], str(path))
            self.assertEqual(cli("--fixture", path, **no_cli).returncode, 0)

            for change in ({"contract_id": "0" * 64}, {"expected": [True]}, {"input": [80] * 100}):
                path.write_bytes(encode([{**fixture, **change}]))
                self.assertEqual(cli("--fixture", path, **no_cli).returncode, 2)
            path.write_bytes(saved + b" " * 16384)
            self.assertEqual(cli("--fixture", path, **no_cli).returncode, 2)

    def test_validate_whole_suite_before_filtering(self):
        rows = self.rows
        suite = example["suite"]
        for invalid in ([], rows[:-1], rows[::-1], rows + [rows[-1]],
                        [*rows[:-1], dict(rows[0], index=len(rows)-1)]):
            with self.assertRaises(ValueError):
                suite(encode(invalid))
        for field, value in (
            ("schema", "unknown"), ("contract_id", "0" * 64), ("truncated", True),
            ("truncated", 0), ("case_count", float(len(rows))), ("recipient", "owner"),
            ("index", False), ("outputs", ["another"]), ("expected", [0]),
            ("id", "x"), ("unit", ""), ("scalar", "u32"), ("input", [False] * 100),
            ("input", [65536] * 100), ("input", []),
        ):
            with self.subTest(field=field, value=value), self.assertRaises(ValueError):
                suite(encode([{**rows[0], field: value}, *rows[1:]]))
        with self.assertRaisesRegex(ValueError, "duplicate JSON"):
            suite(encode(rows).replace(b'{', b'{"truncated": false,', 1))
        with self.assertRaises(ValueError):
            suite(encode(rows) + b"\n{")

        damaged = encode([*rows[:-1], dict(rows[-1], truncated=True)])
        with patch.object(subprocess, "run", return_value=subprocess.CompletedProcess([], 0, damaged)):
            with self.assertRaisesRegex(ValueError, "truncated"):
                example["cases"]()
        with patch.object(subprocess, "run", side_effect=subprocess.CalledProcessError(4, "pasco")):
            with self.assertRaises(subprocess.CalledProcessError):
                example["cases"]()


if __name__ == "__main__":
    unittest.main()
