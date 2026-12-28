"""Measure which planted Python mistakes the evaluation fixtures expose."""
import json
import os
from pathlib import Path
import subprocess
import tempfile


ROOT = Path(__file__).resolve().parents[2]
PASCO = os.environ.get("PASCO", ROOT / "target/release/pasco")
LAW = ROOT / "examples/evaluation.law.pasco"
IMPL = ROOT / "examples/evaluation.impl.pasco"


def gate(scores, *, floor=40, required=95, skip=None):
    # Count every score. The optional indexing error affects the floor alone.
    return sum(x >= 80 for x in scores) >= required and all(
        x >= floor for i, x in enumerate(scores) if i != skip
    )


def cases(*options):
    result = subprocess.run(
        [PASCO, "cases", LAW, "--recipient", "release", "--jsonl", *options],
        check=True, text=True, stdout=subprocess.PIPE,
    )
    rows = [json.loads(line) for line in result.stdout.splitlines()]
    if not rows or len({r["id"] for r in rows}) != len(rows):
        raise ValueError("empty suite or duplicate case IDs")
    for i, row in enumerate(rows):
        xs = row["input"]
        if not (
            row["schema"] == "pasco.case/v1"
            and row["contract_id"] == rows[0]["contract_id"]
            and row["index"] == i and row["case_count"] == len(rows)
            and row["truncated"] is False
            and row["recipient"] == "release" and row["outputs"] == ["pass"]
            and row["scalar"] == "u16" and row["unit"] == "Score"
            and len(xs) == 100 and all(type(x) is int and 0 <= x <= 65535 for x in xs)
            and len(row["expected"]) == 1 and row["expected"][0] is gate(xs)
        ):
            raise ValueError(f"invalid fixture or oracle disagreement at index {i}")
    return [row["input"] for row in rows]


def measure(label, windows):
    def caught(**change):
        return any(gate(xs, **change) != gate(xs) for xs in windows)

    floors = sum(caught(floor=f) for f in range(1, 40))
    skipped = sum(caught(skip=i) for i in (0, 49, 99))
    counts = sum(caught(required=n) for n in (94, 96))
    print(f"{label:24} {len(windows):5} {floors:5}/39 {skipped:5}/3 {counts:5}/2")


def main():
    original = IMPL.read_text(encoding="utf-8")
    if original.count("40Score") != 1:
        raise ValueError("expected one floor in evaluation.impl.pasco")
    with tempfile.TemporaryDirectory(prefix="pasco-adoption-") as work:
        wrong = Path(work) / "wrong.impl.pasco"
        wrong.write_text(original.replace("40Score", "39Score"), encoding="utf-8")
        diff = subprocess.run(
            [PASCO, "diff", "--law", LAW, "--impl", wrong, "--json"],
            text=True, stdout=subprocess.PIPE,
        )
        report = json.loads(diff.stdout)
        if (diff.returncode, report["schema"], report["code"], report["status"]) != (
            2, "pasco.diff/v1", 2, "disproved"
        ):
            raise ValueError("expected a disproof for the lowered floor")
        default = cases()
        seeded = cases("--impl", wrong)
        a, b = report["witness"], report["second_witness"]
        if not (seeded[:2] == [a, b] and gate(a) == gate(b)
                and gate(a, floor=39) != gate(b, floor=39)):
            raise ValueError("expected both windows of the disclosure witness")

    # A deliberately targeted comparison designed after seeing the misses.
    hand = []
    for i in (0, 49, 99):
        for score in (39, 40):
            xs = [80] * 100
            xs[i] = score
            hand.append(xs)
    print("Suite                    Cases   Floors    Skips  Counts")
    measure("Default", default)
    measure("With wrong Pasco impl", seeded)
    measure("Hand tests alone", hand)
    measure("Default + hand tests", default + [xs for xs in hand if xs not in default])


if __name__ == "__main__":
    main()
