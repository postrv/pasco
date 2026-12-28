"""Run a consumer's tests against just the copied helper, law and trusted CLI."""
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[1]
PASCO = shutil.which(os.environ.get("PASCO", str(ROOT / "target/debug/pasco")))
CONTRACT = "8d0af4515f12776d77d80ebca73cf2ec11d3890528d049d26e430a1ada4f9b7b"
GATE = """
import os

def release(scores):
    floor = int(os.environ.get("FLOOR", "40"))
    return sum(score >= 80 for score in scores) >= 95 and min(scores) >= floor
"""
PYTEST_FILE = f"""
import pytest
from pasco_pytest import cases
from gate import release

suite = cases("scores.law.pasco", contract_id="{CONTRACT}", recipient="release")

@pytest.mark.parametrize("case", suite, ids=lambda case: case.id)
def test_release(case):
    case.assert_matches(release(case.input))
"""


class Consumer(unittest.TestCase):
    def setUp(self):
        self.assertIsNotNone(PASCO, "Build the CLI or set PASCO to a trusted binary.")
        folder = tempfile.TemporaryDirectory(prefix="pasco consumer ")
        self.addCleanup(folder.cleanup)
        self.root = Path(folder.name)
        shutil.copyfile(ROOT / "tools/pasco_pytest.py", self.root / "pasco_pytest.py")
        shutil.copyfile(ROOT / "examples/evaluation.law.pasco", self.root / "scores.law.pasco")
        (self.root / "gate.py").write_text(GATE, encoding="utf-8")
        self.env = {k: v for k, v in os.environ.items() if not k.startswith("PYTEST_")}
        self.env.update(PASCO=str(Path(PASCO).resolve()), PYTEST_DISABLE_PLUGIN_AUTOLOAD="1",
                        COLUMNS="250", FLOOR="40")

    @unittest.skipUnless(importlib.util.find_spec("pytest"), "install pytest for node ID replay")
    def test_parametrize_failure_and_single_case_replay(self):
        (self.root / "test_gate.py").write_text(PYTEST_FILE, encoding="utf-8")

        def pytest(target, floor, expected):
            proc = subprocess.run(
                [sys.executable, "-I", "-m", "pytest", "--color=no", "-q", "--tb=short",
                 "--maxfail=1", "-p", "no:cacheprovider", target],
                cwd=self.root, env={**self.env, "FLOOR": str(floor)}, text=True,
                stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=60,
            )
            self.assertEqual(proc.returncode, expected, proc.stdout)
            return proc.stdout

        stream = subprocess.check_output(
            [self.env["PASCO"], "cases", "scores.law.pasco", "--recipient", "release", "--jsonl"],
            cwd=self.root, timeout=30,
        )
        rows = [json.loads(line) for line in stream.splitlines()]
        self.assertGreater(len(rows), 1)
        self.assertIn(f"{len(rows)} passed", pytest("test_gate.py", 40, 0))
        failure = pytest("test_gate.py", 39, 1)
        first = re.search(r"FAILED (test_gate\.py::test_release\[([a-f0-9]{64})\])", failure)
        self.assertIsNotNone(first, failure)
        node, case_id = first.groups()
        witness = next(row for row in rows if row["id"] == case_id)
        self.assertEqual(min(witness["input"]), 39)
        self.assertEqual(witness["expected"], [False])
        replay = pytest(node, 39, 1)
        self.assertIn("1 failed", replay)
        detail = "\n".join(line for line in replay.splitlines() if line.startswith("E "))
        self.assertIn(case_id, detail, replay)
        self.assertIn("1 passed", pytest(node, 40, 0))

    def test_saved_case_replays_without_cli_law_or_site_packages(self):
        def run(source, **env):
            # Only the standard library and the copied files are visible.
            source = f"""
import sys
sys.path.insert(0, ".")
from pasco_pytest import cases, load_fixture
from gate import release
owner = dict(contract_id="{CONTRACT}", recipient="release")
""" + source
            proc = subprocess.run(
                [sys.executable, "-I", "-S", "-c", source], cwd=self.root,
                env={**self.env, **env}, text=True, capture_output=True, timeout=45,
            )
            self.assertEqual(proc.returncode, 0, proc.stderr)
            return proc.stdout.strip()

        saved = run("""
suite = cases("scores.law.pasco", **owner)
case = next(c for c in suite if c.expected != (release(c.input),))
print(case.id, case.save("failure.json"))
""", FLOOR="39")
        case_id, checksum = saved.split()
        self.assertEqual(checksum, hashlib.sha256((self.root / "failure.json").read_bytes()).hexdigest())
        (self.root / "scores.law.pasco").unlink()
        replay = run(f"""
def oracle(scores):
    ordered = sorted(scores)
    return ordered[5] >= 80 and ordered[0] >= 40

for options in [dict(fixture_sha256="{checksum}"), dict(oracle=oracle)]:
    case = load_fixture("failure.json", **owner, **options)
    case.assert_matches(release(case.input))
    print(case.id)
""", PASCO=str(self.root / "missing-cli"), PATH="")
        self.assertEqual(replay.splitlines(), [case_id, case_id])


if __name__ == "__main__":
    unittest.main()
