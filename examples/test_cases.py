"""A pytest test also runnable with just the Python standard library."""
import json
import os
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[1]


def breach(readings):
    return sum(ms > 200 for ms in readings) >= 6


def test_latency():
    result = subprocess.run(
        [os.environ.get("PASCO", ROOT / "target/debug/pasco"), "cases",
         ROOT / "examples/latency.law.pasco", "--recipient", "release", "--jsonl"],
        check=True, capture_output=True, text=True,
    )
    cases = [json.loads(line) for line in result.stdout.splitlines()]
    assert cases
    assert len({case["id"] for case in cases}) == len(cases)
    for index, case in enumerate(cases):
        assert case["schema"] == "pasco.case/v1"
        assert case["contract_id"] == cases[0]["contract_id"]
        assert case["index"] == index and case["case_count"] == len(cases)
        assert not case["truncated"]
        assert case["recipient"] == "release" and case["outputs"] == ["breach"]
        assert case["scalar"] == "u32" and case["unit"] == "Milliseconds"
        assert len(case["input"]) == 100
        assert case["expected"] == [breach(case["input"])], (case["id"], case["reason"])


if __name__ == "__main__":
    test_latency()
