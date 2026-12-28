"""Run with python3 -I tools/test_argo_input.py."""
import json
import os
from pathlib import Path
import sys
import tempfile
import unittest

TOOLS = Path(__file__).resolve().parent
sys.path.insert(0, str(TOOLS))
from argo_input import HORIZON, MAX_BYTES, load_run, parse_run, read_bytes


METRIC = "latency-ms"
START = "2026-01-01T00:00:00Z"
VECTOR = "[0, 200, 201, 4294967295]"


def measurement(minute=0, phase="Successful", value=VECTOR):
    return {"startedAt": f"2026-01-01T00:{minute:02}:00Z", "phase": phase, "value": value}


def fixture(*samples):
    result = {"name": METRIC, "phase": "Running", "measurements": list(samples),
              "count": sum(x["phase"] in ("Successful", "Failed", "Inconclusive") for x in samples),
              "error": sum(x["phase"] == "Error" for x in samples)}
    return {"apiVersion": "argoproj.io/v1alpha1", "kind": "AnalysisRun",
            "metadata": {"name": "canary.test"}, "status": {"startedAt": START,
            "phase": "Running", "metricResults": [result]}}


def decode(doc, metric=METRIC):
    return parse_run(json.dumps(doc).encode(), metric)


class ArgoInput(unittest.TestCase):
    def test_named_metric_and_independent_aggregate_phases(self):
        doc = fixture(measurement(phase="Failed"))
        doc["spec"] = {"metrics": [{"name": METRIC, "interval": "1m"}]}
        doc["status"]["metricResults"].insert(0, {"name": "other"})
        doc["status"]["phase"] = "Successful"
        run = decode(doc)
        self.assertEqual((run.name, run.phase), ("canary.test", "Successful"))
        self.assertEqual(len(run.windows), 1)
        self.assertFalse(run.truncated)
        window = run.windows[0]
        self.assertEqual((window.phase, window.reason), ("Failed", "measured"))
        self.assertEqual(window.values, (0, 200, 201, 2**32 - 1))
        self.assertNotIn("4294967295", repr(run))

    def test_unusable_phases_never_release_values(self):
        for phase in ("Error", "Inconclusive", "Pending", "Running"):
            with self.subTest(phase=phase):
                window, = decode(fixture(measurement(phase=phase))).windows
                self.assertEqual(window.reason, phase)
                self.assertIsNone(window.values)
        with self.assertRaises(ValueError):
            decode(fixture(measurement(phase="Running"), measurement(1)))

    def test_vector_grammar_and_bounds(self):
        for value in (None, "", "100", [1, 2, 3, 4], "[1,2,3]", "[1,2,3,4,5]",
                      "[1,2,3,true]", "[1,2,3,-1]", "[1,2,3,4294967296]", "[1,2,3,4.5]",
                      "[1,2,3,1e3]", "[1,2,3,NaN]", "[1,2,3,Infinity]", "[]" * 300):
            with self.subTest(value=value):
                w, = decode(fixture(measurement(value=value))).windows
                self.assertIsNone(w.values)
                self.assertEqual(w.reason, "invalid_value")

    def test_no_padding_or_rebasing_a_retained_suffix(self):
        self.assertEqual(decode(fixture()).windows, ())
        doc = fixture(measurement(1), measurement(3))
        run = decode(doc)
        self.assertEqual([w.reason for w in run.windows], ["gap", "measured", "gap", "measured"])
        self.assertIsNone(run.windows[0].phase)
        del doc["status"]["startedAt"]
        self.assertEqual([w.reason for w in decode(doc).windows], ["measured", "gap", "measured"])
        for key, val in (("count", 3), ("count", True), ("successful", 3), ("error", 1)):
            with self.subTest(key=key), self.assertRaises(ValueError):
                result = doc["status"]["metricResults"][0]
                result[key] = val
                try:
                    decode(doc)
                finally:
                    result.pop(key)
                    result["count"] = 2

    def test_missing_zero_counters_and_missing_history(self):
        doc = fixture(measurement(phase="Error"))
        result = doc["status"]["metricResults"][0]
        del result["count"]
        self.assertIsNone(decode(doc).windows[0].values)
        del result["error"]
        with self.assertRaises(ValueError):
            decode(doc)

    def test_fixed_clock_handles_offsets_and_preserves_nanoseconds(self):
        t = measurement()
        t["startedAt"] = "2026-01-01T01:00:00+01:00"
        late = measurement(1)
        late["finishedAt"] = "2026-01-01T00:02:00Z"
        jitter = measurement(2)
        jitter["startedAt"] = "2026-01-01T00:02:00.000000001Z"
        normal, missed, shifted = decode(fixture(t, late, jitter)).windows
        self.assertEqual(normal.reason, "measured")
        self.assertEqual((missed.reason, shifted.reason), ("late", "off_cadence"))
        self.assertIsNone(missed.values)
        self.assertIsNone(shifted.values)

    def test_bound_large_gaps_and_check_tail(self):
        far = measurement()
        far["startedAt"] = "9999-12-31T23:59:00Z"
        run = decode(fixture(measurement(), far))
        self.assertTrue(run.truncated)
        self.assertEqual([w.reason for w in run.windows], ["measured"] + ["gap"] * (HORIZON - 1))
        first_six = [measurement(n) for n in range(6)]
        self.assertFalse(decode(fixture(*first_six)).truncated)
        self.assertTrue(decode(fixture(*first_six, measurement(6))).truncated)
        with self.assertRaises(ValueError):
            decode(fixture(*first_six, measurement(7), measurement(7)))

    def test_reject_ambiguous_or_bad_timestamps(self):
        for samples in ((measurement(2), measurement(1)), (measurement(), measurement()),
                        (measurement() | {"finishedAt": "2026-01-01T00:01:01Z"}, measurement(1)),
                        (measurement(1) | {"finishedAt": START},)):
            with self.assertRaises(ValueError):
                decode(fixture(*samples))
        for stamp in (None, "2026-01-01T00:00:00", "2026-01-01T00:00:00+00:60",
                      "2026-02-31T00:00:00Z", "2025-12-31T23:59:00Z"):
            with self.subTest(stamp=stamp), self.assertRaises(ValueError):
                decode(fixture(measurement() | {"startedAt": stamp}))

    def test_bad_structure_and_unsupported_clocks(self):
        doc = fixture(measurement())
        with self.assertRaises(ValueError):
            decode(doc, "unknown")
        for key, val in (("apiVersion", "v1"), ("kind", "Rollout"), ("metadata", {"name": "\n"}),
                         ("status", None), ("status", {"phase": "Running", "metricResults": {}})):
            with self.subTest(key=key), self.assertRaises(ValueError):
                decode(doc | {key: val})
        for spec in ({"interval": "30s"}, {"interval": "1m", "initialDelay": "3m"}):
            with self.assertRaises(ValueError):
                decode(doc | {"spec": {"metrics": [spec | {"name": METRIC}]}})
        doc["status"]["metricResults"] *= 2
        with self.assertRaises(ValueError):
            decode(doc)

    def test_reject_invalid_json_without_echoing_input(self):
        raw = json.dumps(fixture(measurement())).encode()
        for data in (b"\xff", b"[" * 2000, b" " * (MAX_BYTES + 1),
                     raw.replace(b'"kind":', b'"kind":"private","kind":'),
                     raw.replace(b'"error": 0', b'"private": 0, "private": 1'),
                     raw.replace(b'"count": 1', b'"count": ' + b'1' * 5000),
                     raw.replace(b'"error": 0', b'"private": NaN'),
                     raw.replace(b'"error": 0', b'"private": 1e999')):
            with self.assertRaises(ValueError) as caught:
                parse_run(data, METRIC)
            self.assertNotIn("private", str(caught.exception))
            self.assertNotIn("4294967295", str(caught.exception))

    def test_bounded_file_access(self):
        with tempfile.TemporaryDirectory() as d:
            path = Path(d) / "run.json"
            data = json.dumps(fixture(measurement())).encode()
            path.write_bytes(data)
            self.assertEqual(read_bytes(path), data)
            self.assertEqual(load_run(path, METRIC), parse_run(data, METRIC))
            if os.name == "posix":
                link = Path(d) / "link"
                link.symlink_to(path)
                with self.assertRaises(ValueError):
                    read_bytes(link)
                pipe = Path(d) / "fifo"
                os.mkfifo(pipe)
                with self.assertRaises(ValueError):
                    read_bytes(pipe)
            path.write_bytes(b" " * (MAX_BYTES + 1))
            for bad in (path, path.parent, path.with_suffix(".missing")):
                with self.assertRaises(ValueError):
                    read_bytes(bad)


if __name__ == "__main__":
    unittest.main()
