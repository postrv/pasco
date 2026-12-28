"""Compare compiled Signalbook stages with admitted Lean streak controllers."""

from itertools import product
from pathlib import Path
import re
import subprocess


ROOT = Path(__file__).resolve().parents[1]
# A schedule digit is a controller selection crossed with low/high/absent
# input. The first three digits select the first threshold, the rest the second.
# Headers: minimum, maximum, failures, ticks, failed_when, first, second.
EXHAUSTIVE = (
    (3, 5, 2, 6, 1, 3, 5),  # canary
    (1, 4, 3, 4, 0, 2, 4),  # reversed polarity, interior threshold
    (2, 2, 1, 3, 1, 2, 2),  # mandatory decisions
    (1, 1, 1, 1, 0, 1, 1),
    (2, 3, 2, 1, 1, 2, 3),  # deadline before either threshold
)
# Exercise the full 64-node and 256-tick limits without enumerating 6^256
# histories. Also pin terminal tick and action independently for these cases.
BOUNDARIES = {
    (63, 64, 1, 64, 0, 63, 64): {
        "4" * 64: (64, "A"),
        "4" * 62 + "10": (63, "A"),
    },
    (1, 1, 64, 64, 1, 1, 1): {
        "14" * 32: (64, "R"),
        "14" * 31 + "13": (64, "A"),
    },
    (31, 32, 33, 256, 1, 31, 32): {
        "04" * 128: (256, "P"),
        "04" * 112 + "3" * 32: (256, "A"),
        "04" * 111 + "0" + "4" * 33: (256, "R"),
        "04" * 127 + "05": (256, "P"),
    },
}
# Observation/action pairs. A rejected tick releases neither.
TRACE = re.compile(rb"(?:[hf]H)*(?:hA|fR|[hf?]P)(?:--)*")


def corpus():
    families = []
    for header in EXHAUSTIVE:
        schedules = ["".join(row) for row in product("012345", repeat=header[3])]
        families.append((header, schedules))
    families.extend(BOUNDARIES.items())
    cases, lines = [], []
    for header, schedules in families:
        lines.append(" ".join(map(str, (*header, len(schedules)))))
        for schedule in schedules:
            cases.append((header, schedule))
            lines.append(schedule)
    return cases, ("\n".join(lines) + "\n").encode()


def run(name, command, cases, data):
    output = subprocess.check_output(command, cwd=ROOT, timeout=180, input=data)
    rows = output.splitlines()
    if len(rows) != len(cases) or not output.endswith(b"\n"):
        raise ValueError(f"{name} expected {len(cases)} complete traces")
    for (header, schedule), row in zip(cases, rows):
        if len(row) != 2 * header[3] or not TRACE.fullmatch(row):
            raise ValueError(f"{name} malformed trace {row!r} for {header} / {schedule}")
        if header in BOUNDARIES:
            tick, action = BOUNDARIES[header][schedule]
            if row[2 * tick - 1] != ord(action):
                raise ValueError(f"{name} expected {action} at tick {tick} for {header} / {schedule}")
    return rows


def main():
    cases, data = corpus()
    expected = run("Lean", ["sh", "proofs/check_signalbook.sh"], cases, data)
    actual = run("Rust", ["cargo", "run", "--release", "--locked", "--offline", "--quiet",
                          "--example", "signalbook_traces"], cases, data)
    for (header, schedule), oracle, proposal in zip(cases, expected, actual):
        if oracle != proposal:
            raise ValueError(f"{header} / {schedule} Lean {oracle.decode()}, Rust {proposal.decode()}")
    print(f"Lean and Rust agree on {len(cases):,} Signalbook schedules, "
          f"including all {6**6:,} six-tick canary histories.")


if __name__ == "__main__":
    main()
