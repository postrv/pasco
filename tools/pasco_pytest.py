"""Synthetic Pasco cases for pytest or plain Python 3.10+.

Copy this file alongside your tests. Pass cases() a reviewed contract ID
and use an independently trusted Pasco executable. See docs/pytest.md.
"""
from dataclasses import asdict, dataclass
import hashlib
from itertools import groupby
import json
import os
from pathlib import Path
import re
import subprocess
from typing import Callable


__all__ = ["Case", "cases", "load_fixture"]
_VERSION = "0.2.1"
_FIXTURE = "pasco.fixture/v1"
_MAX_FIXTURE = 128 * 1024
_HEX = re.compile(r"[0-9a-f]{64}")
_NAME = re.compile(r"[A-Za-z][A-Za-z0-9_]{0,95}")
_BITS = {"u16": 16, "u32": 32, "u64": 64}
_Answer = bool | tuple[bool, ...] | list[bool]
_Oracle = Callable[[tuple[int, ...]], _Answer]


def _matches(actual, expected):
    # bool is a subclass of int. Equality alone would also accept 0 and 1.
    if type(actual) is bool:
        actual = (actual,)
    return (type(actual) in (tuple, list) and len(actual) == len(expected)
            and all(a is b for a, b in zip(actual, expected)))


def _summary(xs):
    runs = []
    for value, group in groupby(xs):
        if len(runs) == 8:
            runs.append("…")
            break
        count = sum(1 for _ in group)
        runs.append(str(value) if count == 1 else f"{value} × {count}")
    return "[" + ", ".join(runs) + "]"


@dataclass(frozen=True, slots=True)
class Case:
    """One ordered synthetic input and the recipient's ordered output bits."""

    id: str
    contract_id: str
    recipient: str
    monitor_id: str | None
    scalar: str
    unit: str
    outputs: tuple[str, ...]
    input: tuple[int, ...]
    expected: tuple[bool, ...]
    reason: str

    def assert_matches(self, actual: _Answer) -> None:
        """Check a single bool or an ordered list/tuple of bools."""
        if not _matches(actual, self.expected):
            expected = self.expected[0] if len(self.expected) == 1 else self.expected
            raise AssertionError(
                f"Pasco case {self.id} failed for {self.recipient} {self.outputs!r}\n"
                f"{self.reason}: {_summary(self.input)}\n"
                f"Expected {expected!r}, got {actual!r}"
            )

    def save(self, path: str | Path) -> str:
        """Create a new JSON fixture and return its SHA-256 for separate review."""
        record = {"schema": _FIXTURE, "scope": "sensor", **asdict(self)}
        data = (json.dumps(record, indent=2, sort_keys=True) + "\n").encode("utf-8")
        if len(data) > _MAX_FIXTURE:
            raise ValueError("fixture exceeds 128 KiB")
        with Path(path).open("xb") as stream:
            stream.write(data)
        return hashlib.sha256(data).hexdigest()


def _require(ok, message):
    if not ok:
        raise ValueError(message)


def _pins(contract_id, recipient, monitor_id):
    for pin in [contract_id] + ([] if monitor_id is None else [monitor_id]):
        _require(type(pin) is str and _HEX.fullmatch(pin), "expected 64 lowercase hex digits")
    _require(type(recipient) is str and _NAME.fullmatch(recipient), "invalid recipient")


def _unique(pairs):
    obj = dict(pairs)
    _require(len(obj) == len(pairs), "duplicate JSON field")
    return obj


def _invalid_number(value):
    raise ValueError("non-finite number in JSON")


def _decode(data):
    try:
        obj = json.loads(data.decode("utf-8"), object_pairs_hook=_unique,
                         parse_constant=_invalid_number)
    except RecursionError as error:
        raise ValueError("excessive JSON nesting") from error
    _require(type(obj) is dict, "expected a JSON object")
    return obj


def _case(obj, contract_id, recipient, monitor_id):
    _require(obj.get("contract_id") == contract_id and obj.get("recipient") == recipient,
             "case does not match approved contract and recipient")
    _require(obj.get("scope") == "sensor" and "monitor_id" in obj
             and obj["monitor_id"] == monitor_id, "wrong scope or monitor ID")
    scalar, unit = obj.get("scalar"), obj.get("unit")
    _require(type(scalar) is str and scalar in _BITS and type(unit) is str
             and (unit == "" or _NAME.fullmatch(unit)), "invalid scalar or unit")
    xs = obj.get("input")
    _require(type(xs) is list and 1 <= len(xs) <= 4096
             and all(type(x) is int and 0 <= x < (1 << _BITS[scalar]) for x in xs),
             "invalid input readings")
    outputs, expected = obj.get("outputs"), obj.get("expected")
    _require(type(outputs) is list and 1 <= len(outputs) <= 64
             and all(type(name) is str and _NAME.fullmatch(name) for name in outputs)
             and type(expected) is list and len(expected) == len(outputs)
             and all(type(bit) is bool for bit in expected), "invalid ordered outputs")
    reason = obj.get("reason")
    _require(type(reason) is str and len(reason) <= 4096, "invalid case reason")
    identity = hashlib.sha256(b"Pasco public case v1\0" + bytes.fromhex(contract_id)
                              + recipient.encode("ascii") + b"\0")
    for x in xs:
        identity.update(x.to_bytes(8, "little"))
    _require(obj.get("id") == identity.hexdigest(), "case ID disagrees with ordered input")
    return Case(obj["id"], contract_id, recipient, monitor_id, scalar, unit,
                tuple(outputs), tuple(xs), tuple(expected), reason)


def _suite(data, contract_id, recipient, monitor_id):
    _require(0 < len(data) <= 16 * 1024 * 1024 and data.endswith(b"\n"),
             "empty, incomplete or oversized case stream")
    _require(1 <= data.count(b"\n") <= 256, "expected 1 to 256 cases")
    lines = data.split(b"\n")[:-1]
    suite = []
    seen = set()
    readings = 0
    interface = None
    for index, line in enumerate(lines):
        obj = _decode(line)
        _require(obj.get("schema") == "pasco.case/v1", "expected pasco.case/v1")
        _require(type(obj.get("index")) is int and obj["index"] == index
                 and type(obj.get("case_count")) is int and obj["case_count"] == len(lines)
                 and obj.get("truncated") is False, f"incomplete or truncated suite at {index}")
        case = _case(obj, contract_id, recipient, monitor_id)
        readings += len(case.input)
        _require(readings <= 131072, "more than 131072 readings")
        _require(case.id not in seen, f"duplicate case ID at {index}")
        seen.add(case.id)
        current = (case.outputs, case.unit, case.scalar, len(case.input))
        if interface is None:
            interface = current
        _require(interface == current, f"case interface changed at {index}")
        suite.append(case)
    return tuple(suite)


def _check_oracle(case, oracle):
    if oracle is not None and not _matches(oracle(case.input), case.expected):
        raise ValueError(f"independent oracle disagrees with case {case.id}")


def cases(law: str | Path, *, contract_id: str, recipient: str,
          pasco: str | Path | None = None, monitor_id: str | None = None,
          oracle: _Oracle | None = None) -> tuple[Case, ...]:
    """Validate the full CLI stream before yielding any parameters to pytest.

    Set monitor_id to the approved monitor digest to select a temporal sensor.
    The caller controls the binary, law and pins independently of any case.
    """
    _pins(contract_id, recipient, monitor_id)
    binary = pasco if pasco is not None else os.environ.get("PASCO", "pasco")

    def invoke(*args):
        return subprocess.run([binary, *args], stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
                              timeout=30, check=True).stdout

    _require(invoke("--version") == f"pasco {_VERSION}\n".encode("ascii"),
             f"expected pasco {_VERSION}")
    scope = ["--sensor"] if monitor_id is not None else []
    data = invoke("cases", law, *scope, "--recipient", recipient, "--jsonl")
    suite = _suite(data, contract_id, recipient, monitor_id)
    for case in suite:
        _check_oracle(case, oracle)
    return suite


def load_fixture(path: str | Path, *, contract_id: str, recipient: str,
                 monitor_id: str | None = None, oracle: _Oracle | None = None,
                 fixture_sha256: str | None = None) -> Case:
    """Replay without a CLI using an approved file digest or independent oracle.

    A case ID covers the input, not the expected answer. If both checks
    are supplied, both must succeed.
    """
    _pins(contract_id, recipient, monitor_id)
    _require(oracle is not None or fixture_sha256 is not None,
             "offline replay requires an independent oracle or approved fixture_sha256")
    with Path(path).open("rb") as stream:
        data = stream.read(_MAX_FIXTURE + 1)
    _require(len(data) <= _MAX_FIXTURE, "fixture exceeds 128 KiB")
    if fixture_sha256 is not None:
        _require(hashlib.sha256(data).hexdigest() == fixture_sha256, "fixture digest mismatch")
    obj = _decode(data)
    if obj.get("schema") == "pasco.evaluation-fixture/v1":
        # The existing example saved a plain decision without these fields.
        obj.setdefault("scope", "sensor")
        obj.setdefault("monitor_id", None)
        obj.setdefault("reason", "saved evaluation regression")
    else:
        _require(obj.get("schema") == _FIXTURE, f"expected {_FIXTURE}")
    case = _case(obj, contract_id, recipient, monitor_id)
    _check_oracle(case, oracle)
    return case
