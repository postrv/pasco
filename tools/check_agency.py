"""Compare Lean and Rust evidence for every labeled canary prefix."""

from itertools import product
from pathlib import Path
import re
import subprocess


ROOT = Path(__file__).resolve().parents[1]
CASES = tuple(f"{label} {''.join(signals)}" for width in range(1, 7)
              for signals in product("HF?", repeat=width)
              for label in ("safe", "unsafe", "unknown"))
# Four metric vectors (two arms, alone and in a mixed suite), then the
# owner gate in both directions under twenty sets of thresholds.
ROW = re.compile(rb"(?:(?:[0-9]+,){9}[0-9]+ ){4}[01]{20} [01]{20}")


def results(name, command):
    data = subprocess.check_output(command, cwd=ROOT, timeout=180, stdin=subprocess.DEVNULL)
    rows = data.splitlines()
    if len(rows) != len(CASES) or not data.endswith(b"\n"):
        raise ValueError(f"{name} expected {len(CASES)} complete comparisons")
    for case, row in zip(CASES, rows):
        if not ROW.fullmatch(row):
            raise ValueError(f"{name} malformed result for {case}: {row!r}")
    return rows


def main():
    expected = results("Lean", ["sh", "proofs/check_agency.sh"])
    actual = results("Rust", ["cargo", "run", "--release", "--locked", "--offline",
                              "--quiet", "--example", "agency_traces"])
    for case, oracle, proposal in zip(CASES, expected, actual):
        if oracle != proposal:
            raise ValueError(f"{case} Lean {oracle.decode()}, Rust {proposal.decode()}")

    # Each attainable rule must exercise both verdicts. The last four set
    # zero minima or demand an impossible gain. The reverse arm regresses.
    forward = [row.split()[-2] for row in expected]
    for index, column in enumerate(zip(*forward)):
        if set(column) != set(b"01" if index < 16 else b"0"):
            raise ValueError(f"Unexpected gate coverage for rule {index}")
    if any(b"1" in row.split()[-1] for row in expected):
        raise ValueError("Reverse arm unexpectedly passed")
    print(f"Lean and Rust agree on {len(CASES):,} labeled canary prefixes and "
          f"{len(CASES) * 40:,} gate verdicts.")


if __name__ == "__main__":
    main()
