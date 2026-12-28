"""Exercise existing Python code on public Pasco cases. Also runnable under pytest."""
import argparse
import hashlib
import itertools
import json
import os
from pathlib import Path
import shlex
import subprocess
import sys


HERE = Path(__file__).resolve().parent
LAW = HERE / "evaluation.law.pasco"
# Reviewed identity of this example law. Never take this pin from a saved case.
CONTRACT = "8d0af4515f12776d77d80ebca73cf2ec11d3890528d049d26e430a1ada4f9b7b"
FIXTURE = "pasco.evaluation-fixture/v1"


def release(scores, floor=40):
    """The existing code under test. Use --floor 39 to see a regression."""
    return sum(x >= 80 for x in scores) >= 95 and min(scores) >= floor


def unique_fields(pairs):
    fields = dict(pairs)
    if len(fields) != len(pairs):
        raise ValueError("duplicate JSON field")
    return fields


def reject_constant(value):
    raise ValueError(f"invalid JSON number {value}")


def decode(data, schema):
    row = json.loads(data.decode("utf-8"), object_pairs_hook=unique_fields,
                     parse_constant=reject_constant)
    if (not isinstance(row, dict) or row.get("schema") != schema
            or row.get("contract_id") != CONTRACT or row.get("recipient") != "release"
            or row.get("outputs") != ["pass"] or row.get("scalar") != "u16"
            or row.get("unit") != "Score"):
        raise ValueError("expected the reviewed evaluation law and release.pass interface")

    xs = row.get("input")
    if (not isinstance(xs, list) or len(xs) != 100
            or any(type(x) is not int or not 0 <= x <= 65535 for x in xs)):
        raise ValueError("expected 100 unsigned 16-bit scores")

    digest = hashlib.sha256(b"Pasco public case v1\0" + bytes.fromhex(CONTRACT) + b"release\0")
    for x in xs:
        digest.update(x.to_bytes(8, "little"))
    if row.get("id") != digest.hexdigest():
        raise ValueError("case ID does not match the ordered scores")

    # The case ID covers inputs, not the answer. Independently check the
    # pinned law, including when replaying a fixture without the CLI.
    ordered = sorted(xs)
    answer = ordered[5] >= 80 and ordered[0] >= 40
    expected = row.get("expected")
    if not isinstance(expected, list) or len(expected) != 1 or expected[0] is not answer:
        raise ValueError("expected bit disagrees with the reviewed law")
    return row


def suite(data):
    lines = data.splitlines()
    if not 1 <= len(lines) <= 256:
        raise ValueError("expected 1 to 256 cases")
    rows = []
    seen = set()
    for index, line in enumerate(lines):
        row = decode(line, "pasco.case/v1")
        if (type(row.get("index")) is not int or row["index"] != index
                or type(row.get("case_count")) is not int or row["case_count"] != len(lines)
                or row.get("truncated") is not False or row["id"] in seen):
            raise ValueError(f"incomplete, truncated or duplicate suite at index {index}")
        rows.append(row)
        seen.add(row["id"])
    return rows


def cases():
    debug = HERE.parent / "target/debug/pasco"
    binary = os.environ.get("PASCO", debug if debug.is_file() else "pasco")
    result = subprocess.run(
        [binary, "cases", LAW, "--recipient", "release", "--jsonl"],
        check=True, stdout=subprocess.PIPE, timeout=30,
    )
    return suite(result.stdout)


def save_failure(row, path):
    # Persist only the example, independent of the generator's suite order.
    fields = ("contract_id", "recipient", "outputs", "scalar", "unit", "id", "input", "expected")
    fixture = {"schema": FIXTURE, **{k: row[k] for k in fields}}
    with path.open("x", encoding="utf-8") as stream:
        json.dump(fixture, stream, indent=2)
        stream.write("\n")


def load_fixture(path):
    with path.open("rb") as stream:
        data = stream.read(16385)
    if len(data) > 16384:
        raise ValueError("fixture exceeds 16 KiB")
    return decode(data, FIXTURE)


def check(rows, floor=40, save=None, fixture=None):
    for row in rows:
        xs = row["input"]
        actual = release(xs.copy(), floor)
        expected = row["expected"][0]
        if actual is expected:
            continue
        if save:
            save_failure(row, save)
        runs = []
        for value, group in itertools.groupby(xs):
            count = sum(1 for _ in group)
            runs.append(str(value) if count == 1 else f"{value} × {count}")
        target = ["--fixture", str(fixture)] if fixture else ["--case", row["id"]]
        replay = shlex.join(["python3", "-I", __file__, "--floor", str(floor), *target])
        raise AssertionError(
            f"release.pass failed on synthetic input [{', '.join(runs)}]\n"
            f"Expected {str(expected).lower()} from {LAW.name}. Python returned {actual!r}.\n"
            f"{sum(x >= 80 for x in xs)}/100 reached 80 (need 95). "
            f"Minimum score {min(xs)} (need 40).\n"
            f"Replay with {replay}"
        )


def test_evaluation():
    check(cases())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--floor", type=int, default=40, help="Python minimum score (try 39)")
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--case", help="run a single case by full ID")
    group.add_argument("--fixture", type=Path, help="replay a saved example offline")
    parser.add_argument("--save", type=Path, help="write the first failure to a new JSON file")
    args = parser.parse_args()
    if not 0 <= args.floor <= 65535:
        parser.error("--floor must fit u16")
    if args.fixture and args.save:
        parser.error("--save requires generated cases")

    try:
        rows = [load_fixture(args.fixture)] if args.fixture else cases()
        if args.case is not None:
            rows = [row for row in rows if row["id"] == args.case]
            if not rows:
                raise ValueError("no such case ID in this suite")
        check(rows, args.floor, args.save, args.fixture)
    except AssertionError as error:
        print(error, file=sys.stderr)
        return 1
    except (OSError, ValueError, RecursionError, subprocess.SubprocessError) as error:
        print(f"Cannot check evaluation gate. {error}", file=sys.stderr)
        return 2
    print(f"release.pass matched {len(rows)} synthetic example(s).")
    return 0


if __name__ == "__main__":
    sys.exit(main())
