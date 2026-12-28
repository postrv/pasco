"""M21 holdout. Fixed before inspecting M21 generation or running these cases.

Run with Python 3.10+ and a trusted release build. PASCO overrides the binary.
All decisions depend on comparisons to fixed integers at individual positions.
One value per interval (including singletons at each cutoff) suffices to check
our two oracle formulations and witness every planted mistake independently.
"""
from dataclasses import dataclass
from itertools import product
import argparse
import json
import os
from pathlib import Path
import subprocess
from time import perf_counter
from typing import Callable


HERE = Path(__file__).resolve().parent
PASCO = os.environ.get("PASCO", HERE.parents[1] / "target/release/pasco")
Window = tuple[int, ...]


@dataclass(frozen=True)
class Rule:
    name: str
    output: str
    width: int
    cutoffs: tuple[int, ...]
    oracle: Callable[[Window], bool]
    variants: Callable[[Window], dict[str, bool]]


# Each control transcribes the law. The independent oracle uses the opposite
# formulation (sorting vs counting) and never consumes Pasco's predictions.
def cold(xs):
    warm = sum(x >= 8 for x in xs)
    safe = max(xs) < 12
    return {
        "control": warm <= 1 and safe,
        "no_excursion": warm == 0 and safe,
        "two_excursions": warm <= 2 and safe,
        "strict_warm": sum(x > 8 for x in xs) <= 1 and safe,
        "thaw_at_13": warm <= 1 and max(xs) <= 12,
        "skip_second": warm <= 1 and max(xs[:1] + xs[2:]) < 12,
    }


def surge(xs):
    spike = max(xs) >= 98
    high = sorted(xs)[2] >= 70
    busy = min(xs) > 10
    return {
        "control": spike or (high and busy),
        "idle_blocks_spike": (spike or high) and busy,
        "strict_spike": max(xs) > 98 or (high and busy),
        "strict_median": spike or (sorted(xs)[2] > 70 and busy),
        "upper_rank": spike or (sorted(xs)[3] >= 70 and busy),
        "idle_at_9": spike or (high and min(xs) >= 10),
    }


def jury(xs):
    low = sum(x < 60 for x in xs)
    veto = min(xs) <= 20
    return {
        "control": low == 2 and not veto,
        "allow_majority": low >= 2 and not veto,
        "count_sixty": sum(x <= 60 for x in xs) == 2 and not veto,
        "weak_veto": low == 2 and min(xs) >= 20,
        "invert_veto": low == 2 and veto,
        "first_two_only": xs[0] < 60 and xs[1] < 60 and not veto,
    }


RULES = (
    Rule("cold", "clear", 5, (8, 12),
         lambda xs: sorted(xs)[3] < 8 and sorted(xs)[4] < 12, cold),
    Rule("surge", "shed", 5, (10, 70, 98),
         lambda xs: any(x >= 98 for x in xs) or (
             sum(x < 70 for x in xs) < 3 and all(x >= 11 for x in xs)
         ), surge),
    Rule("jury", "review", 4, (20, 60),
         lambda xs: sorted(xs)[1] < 60 <= sorted(xs)[2] and sorted(xs)[0] > 20, jury),
)


def check_oracle(rule):
    # Cover all ordered combinations, including omission at a specific index.
    values = [0] + [x for t in rule.cutoffs for x in (t, t + 1)]
    names = set(rule.variants((0,) * rule.width)) - {"control"}
    witnessed = set()
    for xs in product(values, repeat=rule.width):
        expected = rule.oracle(xs)
        variants = rule.variants(xs)
        if variants.pop("control") is not expected or set(variants) != names:
            raise ValueError(f"{rule.name} inconsistent oracle at {xs}")
        witnessed.update(name for name, got in variants.items() if got is not expected)
    if not names or names != witnessed:
        raise ValueError(f"{rule.name} no distinguishing input for {sorted(names - witnessed)}")
    return names


def measure(rule):
    names = check_oracle(rule)
    law = HERE / "holdout" / f"{rule.name}.law.pasco"
    start = perf_counter()
    result = subprocess.run(
        [PASCO, "cases", law, "--recipient", "audit", "--jsonl"],
        check=True, stdout=subprocess.PIPE, text=True, timeout=30,
    )
    elapsed = (perf_counter() - start) * 1000
    rows = [json.loads(line) for line in result.stdout.splitlines()]
    if not 1 <= len(rows) <= 256 or len({row["id"] for row in rows}) != len(rows):
        raise ValueError(f"{rule.name} invalid suite size or duplicate IDs")
    detected = set()
    for i, row in enumerate(rows):
        xs = tuple(row["input"])
        if not (
            row["schema"] == "pasco.case/v1"
            and row["contract_id"] == rows[0]["contract_id"]
            and row["index"] == i and row["case_count"] == len(rows)
            and row["truncated"] is False
            and row["recipient"] == "audit" and row["outputs"] == [rule.output]
            and row["scalar"] == "u16" and row["unit"] == ""
            and len(xs) == rule.width and all(type(x) is int and 0 <= x <= 65535 for x in xs)
            and len(row["expected"]) == 1 and row["expected"][0] is rule.oracle(xs)
        ):
            raise ValueError(f"{rule.name} incomplete suite or wrong oracle at index {i}")
        expected = rule.oracle(xs)
        variants = rule.variants(xs)
        detected.update(name for name in names if variants[name] is not expected)

    print(f"{rule.name}: {len(rows)} cases, {len(detected)}/{len(names)} detected, "
          f"{elapsed:.2f} ms CLI")
    print("  caught:", ", ".join(sorted(detected)) or "none")
    print("  missed:", ", ".join(sorted(names - detected)) or "none")
    return names - detected


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description="Measure detection on the fixed M21 rules.")
    parser.add_argument("--require-all", action="store_true", help="fail if any planted error survives")
    options = parser.parse_args()
    misses = [measure(rule) for rule in RULES]
    if options.require_all and any(misses):
        raise SystemExit("Undetected regression in the M21 fixtures")
