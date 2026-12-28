"""Compare every prefix of bounded delivery attempts against Lean."""

from itertools import product
from pathlib import Path
import re
import subprocess
import tempfile


ROOT = Path(__file__).resolve().parents[1]
PROFILES = ("advance", "rollback", "pause", "too late", "wrong action", "too early")
EVENTS = ("drop request", "drop receipt", "acknowledge")
CASES = tuple(f"{profile} / {', '.join(events)} / final attempt"
              for profile in PROFILES for events in product(EVENTS, repeat=3))
# Sender phase, receiver share and freeze bit, fresh effect count, reply.
FRAME = re.compile(rb"[PWAD]:(?:0|500|10000):[01]:[01]:[-FR]")


def run(name, command):
    data = subprocess.check_output(command, cwd=ROOT, timeout=180, stdin=subprocess.DEVNULL)
    rows = data.splitlines()
    if len(rows) != len(CASES) or not data.endswith(b"\n"):
        raise ValueError(f"{name} expected {len(CASES)} complete schedules")
    for case, row in zip(CASES, rows):
        fields = row.split(b" ")
        if len(fields) != 5 or not all(FRAME.fullmatch(f) for f in fields):
            raise ValueError(f"{name} malformed result for {case}: {row!r}")
    return rows


def main():
    expected = run("Lean", ["sh", "proofs/check_delivery.sh"])
    with tempfile.TemporaryDirectory(prefix="pasco-delivery-") as directory:
        actual = run("Rust", ["cargo", "run", "--release", "--locked", "--offline", "--quiet",
                              "--example", "delivery_traces", "--", directory])
    for case, oracle, observed in zip(CASES, expected, actual):
        if oracle != observed:
            raise ValueError(f"{case} Lean {oracle.decode()}, Rust {observed.decode()}")

    # Confirm coverage of receipt loss, replay, successful completion and
    # each denial. A final intact transport cannot overcome missing authority.
    for index, profile in enumerate(PROFILES):
        rows = expected[27 * index:27 * (index + 1)]
        if index < 3:
            if (not all(row.startswith(b"P:") and row.split()[-1].startswith(b"D:") for row in rows)
                    or not any(b" A:" in row and b":R" in row for row in rows)):
                raise ValueError(f"Missing delivery coverage for {profile}")
        elif any(frame != b"W:500:0:0:-" for row in rows for frame in row.split()):
            raise ValueError(f"Unexpected effect for {profile}")
    print(f"Lean and Rust agree on {len(CASES)} disk-backed delivery schedules "
          f"and {len(CASES) * 5} snapshots.")


if __name__ == "__main__":
    main()
