"""Validate the helper's public API with real CLI output and damaged streams."""
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import Mock, patch


ROOT = Path(__file__).resolve().parents[1]
CLI = os.environ.get("PASCO", ROOT / "target/debug/pasco")
LAW = ROOT / "examples/evaluation.law.pasco"
OWNER = dict(contract_id="8d0af4515f12776d77d80ebca73cf2ec11d3890528d049d26e430a1ada4f9b7b",
             recipient="release")
spec = importlib.util.spec_from_file_location("pasco_pytest", Path(__file__).with_name("pasco_pytest.py"))
helper = importlib.util.module_from_spec(spec)
spec.loader.exec_module(helper)


def encode(rows):
    return b"".join(json.dumps(row).encode() + b"\n" for row in rows)


def oracle(xs):
    return sum(x >= 80 for x in xs) >= 95 and min(xs) >= 40


class TestCases(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.stream = subprocess.check_output(
            [CLI, "cases", LAW, "--recipient", "release", "--jsonl"], timeout=30)
        cls.rows = [json.loads(line) for line in cls.stream.splitlines()]
        cls.version = subprocess.check_output([CLI, "--version"], timeout=30)

    def generate(self, data, **kwargs):
        with patch.object(subprocess, "run", side_effect=[
                subprocess.CompletedProcess([], 0, self.version),
                subprocess.CompletedProcess([], 0, data)]):
            return helper.cases(LAW, **OWNER, **kwargs)

    def test_matches_and_wrong_types(self):
        suite = helper.cases(LAW, pasco=CLI, **OWNER, oracle=oracle)
        self.assertEqual(suite, self.generate(self.stream))
        self.assertEqual([c.id for c in suite], [r["id"] for r in self.rows])
        for case in suite:
            answer = oracle(case.input)
            for ok in (answer, (answer,), [answer]):
                case.assert_matches(ok)
            for bad in (not answer, int(answer), [int(answer)], None, [answer, answer], []):
                with self.assertRaisesRegex(AssertionError, case.id):
                    case.assert_matches(bad)
        with self.assertRaises(AttributeError):
            suite[0].input = ()
        with self.assertRaisesRegex(ValueError, "oracle"):
            helper.cases(LAW, pasco=CLI, **OWNER, oracle=lambda xs: int(oracle(xs)))

    def test_stream_rejected_before_any_oracle_runs(self):
        rows = self.rows
        last = rows[-1]
        probe = Mock(side_effect=oracle)
        self.assertEqual(len(rows), len(self.generate(self.stream)))
        for field, value in [
            ("contract_id", "0" * 64), ("id", "0" * 64), ("schema", "pasco.case/v2"),
            ("recipient", "other"), ("monitor_id", "0" * 64), ("scope", "controller"),
            ("input", [True] * 100), ("input", [65536] * 100), ("input", []),
            ("input", [-1] * 100), ("input", [1.0] * 100), ("input", [1] * 100),
            ("expected", [0]), ("expected", []), ("expected", [False, False]),
            ("case_count", float(len(rows))), ("index", False), ("truncated", True),
            ("truncated", 0), ("outputs", ["changed"]), ("outputs", [0]), ("reason", None),
            ("scalar", "u32"), ("scalar", "u128"), ("unit", "Other"),
        ]:
            with self.subTest(field=field, value=value), self.assertRaises(ValueError):
                self.generate(encode([*rows[:-1], {**last, field: value}]), oracle=probe)
        for data in (
            b"", self.stream[:-1], self.stream + b"\n", self.stream + b"broken\n",
            self.stream.replace(b"{", b'{"scope":"sensor",', 1),
            encode(rows[:-1]), encode(rows[::-1]), encode([*rows[:-1], dict(rows[0], index=len(rows)-1)]),
            encode([{**r, "contract_id": "0" * 64} for r in rows]),
            b"\xff\n", b"null\n", b"[1]\n", b"{}\n" * 257, b'{"a":NaN}\n',
            encode([{k: v for k, v in r.items() if k != "monitor_id"} for r in rows]),
        ):
            with self.assertRaises(ValueError):
                self.generate(data, oracle=probe)
        probe.assert_not_called()

    def test_binds_pins_and_rejects_process_failure(self):
        for change in (dict(contract_id="bogus"), dict(contract_id=None),
                       dict(recipient=""), dict(monitor_id="bad")):
            with patch.object(subprocess, "run") as run, self.assertRaises(ValueError):
                helper.cases(LAW, **{**OWNER, **change})
            run.assert_not_called()
        with patch.object(subprocess, "run", return_value=subprocess.CompletedProcess(
                [], 0, b"pasco 0.2.0\n")) as run, self.assertRaisesRegex(ValueError, "pasco"):
            helper.cases(LAW, **OWNER)
        self.assertEqual(run.call_count, 1)
        for error in (subprocess.CalledProcessError(4, "pasco", output=self.stream),
                      subprocess.TimeoutExpired("pasco", 30, output=self.stream)):
            with patch.object(subprocess, "run", side_effect=[
                    subprocess.CompletedProcess([], 0, self.version), error]) as run:
                with self.assertRaises(type(error)):
                    helper.cases(LAW, **OWNER)
            self.assertTrue(all(call.kwargs["check"] for call in run.call_args_list))

    def test_u64_duplicate_outputs_and_multiple_recipients(self):
        law = """service Mixed { input batch: Batch<u64, 3>
            law high = Max(batch) >= 18446744073709551615
            law low = Min(batch) == 0
            grant { fuel <= 100 cost oblivious
                domain public { observe high, low; quota 3 }
                domain other { observe low; quota 1 } }
            emit public <- high, low, high
            emit other <- low
            evolve { preserves exact_output improves work verify <= 8000 } }"""
        with tempfile.TemporaryDirectory() as work:
            path = Path(work) / "multiple outputs.pasco"
            path.write_text(law)
            # Fresh test-only law. Real applications pin the reviewed ID in source.
            rows = subprocess.check_output([CLI, "cases", path, "--recipient", "public", "--jsonl"])
            pin = json.loads(rows.splitlines()[0])["contract_id"]
            suite = helper.cases(path, pasco=CLI, contract_id=pin, recipient="public")
            other = helper.cases(path, pasco=CLI, contract_id=pin, recipient="other")
        self.assertNotEqual(suite[0].id, other[0].id)
        self.assertTrue(any(2**64-1 in case.input for case in suite))
        for case in suite:
            self.assertEqual(case.outputs, ("high", "low", "high"))
            high = max(case.input) == 2**64-1
            case.assert_matches((high, min(case.input) == 0, high))
            with self.assertRaises(AssertionError):
                case.assert_matches(high)

    def test_composition_requires_matching_monitor(self):
        path = ROOT / "examples/signalbook/evaluation.law.pasco"
        contract = "8627aee45b2ddf1fdb2e8f38cde11663bf38ba6f676d82d3d2136bb170be344f"
        monitor = "fef1afd8061bbd27a5bb5f69923bf9122d038e3621b231ae2058472d67f6fbed"
        owner = dict(contract_id=contract, recipient="release", pasco=CLI)
        suite = helper.cases(path, **owner, monitor_id=monitor)
        self.assertTrue(all(c.monitor_id == monitor for c in suite))
        with self.assertRaises(ValueError):
            helper.cases(path, **owner, monitor_id="0" * 64)
        with self.assertRaises(subprocess.CalledProcessError):
            helper.cases(path, **owner)

    def test_offline_replay_requires_reviewed_answers(self):
        case = self.generate(self.stream)[0]
        with tempfile.TemporaryDirectory() as work:
            path = Path(work) / "saved case.json"
            pin = case.save(path)
            self.assertEqual(pin, hashlib.sha256(path.read_bytes()).hexdigest())
            with self.assertRaises(FileExistsError):
                case.save(path)
            with self.assertRaises(ValueError):
                helper.load_fixture(path, **OWNER)
            with self.assertRaises(ValueError):
                helper.load_fixture(path, **OWNER, fixture_sha256=pin, oracle=lambda xs: not oracle(xs))
            with self.assertRaises(ValueError):
                helper.load_fixture(path, **OWNER, fixture_sha256="0"*64, oracle=oracle)
            self.assertEqual(case, helper.load_fixture(path, **OWNER, fixture_sha256=pin))
            self.assertEqual(case, helper.load_fixture(path, **OWNER, oracle=oracle))
            record = json.loads(path.read_bytes())
            for field, value in [("expected", [not case.expected[0]]), ("id", "1"*64),
                                 ("contract_id", "1"*64), ("scope", "other"),
                                 ("input", [10] * 100), ("schema", "unknown")]:
                path.write_bytes(encode([{**record, field: value}]))
                with self.subTest(field=field), self.assertRaises(ValueError):
                    helper.load_fixture(path, **OWNER, oracle=oracle)
            path.write_bytes(b" " * (128 * 1024 + 1))
            with self.assertRaises(ValueError):
                helper.load_fixture(path, **OWNER, oracle=oracle)

    def test_offline_example_fixture(self):
        with tempfile.TemporaryDirectory() as work:
            path = Path(work) / "legacy.json"
            row = self.rows[0].copy()
            for field in ("index", "case_count", "truncated", "scope", "monitor_id", "reason"):
                del row[field]
            path.write_bytes(encode([{**row, "schema": "pasco.evaluation-fixture/v1"}]))
            case = helper.load_fixture(path, **OWNER, oracle=oracle)
            self.assertEqual(case.id, row["id"])


if __name__ == "__main__":
    unittest.main()
