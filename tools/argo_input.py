"""Read one offline Argo Rollouts AnalysisRun for the canary latency sensor.

The owner maps one vector of four whole milliseconds to one public minute.
Neither aggregate phases nor measurement classifications choose an action.
See https://github.com/argoproj/argo-rollouts/blob/master/pkg/apis/rollouts/v1alpha1/analysis_types.go
and https://github.com/argoproj/argo-rollouts/blob/master/metricproviders/prometheus/prometheus.go
"""

from dataclasses import dataclass, field
from datetime import datetime, timezone
import json
import math
import os
from pathlib import Path
import re
import stat


MAX_BYTES = 1_048_576
HORIZON = 6
MINUTE = 60_000_000_000  # nanoseconds
COUNTED = ("Successful", "Failed", "Inconclusive")
PHASES = (*COUNTED, "Error", "Pending", "Running")
STAMP = re.compile(
    r"([0-9]{4}-[0-9]{2}-[0-9]{2}T[0-9]{2}:[0-9]{2}:[0-9]{2})"
    r"(?:\.([0-9]{1,9}))?(Z|[+-](?:[01][0-9]|2[0-3]):[0-5][0-9])"
)


@dataclass(frozen=True, slots=True)
class Window:
    values: tuple[int, ...] | None = field(repr=False)
    reason: str
    phase: str | None


@dataclass(frozen=True, slots=True)
class Run:
    name: str
    phase: str
    windows: tuple[Window, ...]
    truncated: bool


def read_bytes(path: Path) -> bytes:
    """Return a bounded snapshot suitable for both hashing and parsing."""
    try:
        before = path.lstat()
        if not stat.S_ISREG(before.st_mode) or before.st_size > MAX_BYTES:
            raise ValueError("expected a regular AnalysisRun file of at most 1 MiB")

        def opener(name, flags):
            flags |= getattr(os, "O_NOFOLLOW", 0) | getattr(os, "O_NONBLOCK", 0)
            return os.open(name, flags)

        with open(path, "rb", opener=opener) as stream:
            opened = os.fstat(stream.fileno())
            if not stat.S_ISREG(opened.st_mode) or not os.path.samestat(opened, before):
                raise ValueError("AnalysisRun changed during open")
            data = stream.read(MAX_BYTES + 1)
            if len(data) != before.st_size or not os.path.samestat(opened, path.lstat()):
                raise ValueError("AnalysisRun changed during read")
            return data
    except OSError:
        raise ValueError("cannot read AnalysisRun") from None


def _unique(pairs):
    obj = dict(pairs)
    if len(obj) != len(pairs):
        raise ValueError("duplicate JSON key")
    return obj


def _integer(text):
    if len(text) > 21:
        raise ValueError("integer too long")
    return int(text)


def _finite(text):
    value = float(text)
    if not math.isfinite(value):
        raise ValueError("nonfinite JSON number")
    return value


def _object(value):
    if not isinstance(value, dict):
        raise ValueError("expected AnalysisRun object")
    return value


def _named(items, metric):
    if not isinstance(items, list):
        raise ValueError("expected metric array")
    by_name = {}
    for item in items:
        name = _object(item).get("name")
        if not isinstance(name, str) or not name or name in by_name:
            raise ValueError("invalid or duplicate metric name")
        by_name[name] = item
    if metric not in by_name:
        raise ValueError("requested metric absent")
    return by_name[metric]


def _phase(value):
    if value not in PHASES:
        raise ValueError("invalid AnalysisRun phase")
    return value


def _time(value):
    """Exact RFC3339 instant. No rounding a late observation onto a tick."""
    match = STAMP.fullmatch(value) if isinstance(value, str) else None
    if not match:
        raise ValueError("expected RFC3339 timestamp")
    whole, fraction, zone = match.groups()
    try:
        dt = datetime.fromisoformat(whole + ("+00:00" if zone == "Z" else zone))
    except ValueError:
        raise ValueError("invalid AnalysisRun timestamp") from None
    elapsed = dt - datetime(1970, 1, 1, tzinfo=timezone.utc)
    return (elapsed.days * 86400 + elapsed.seconds) * 10**9 + int((fraction or "").ljust(9, "0"))


def _vector(text):
    # The Prometheus provider serializes a vector as a *string*. Keep this
    # grammar narrow so a scalar, fractional value or absent sample cannot pass.
    if not isinstance(text, str) or len(text) > 128 or "-" in text:
        return None
    try:
        xs = json.loads(text)
    except ValueError:
        return None
    if (isinstance(xs, list) and len(xs) == 4
            and all(type(x) is int and 0 <= x < 2**32 for x in xs)):
        return tuple(xs)
    return None


def _check_counts(result, counts):
    # Argo may retain only the last few measurements. A retained suffix
    # cannot establish an initial streak. Errors are outside result.count.
    expected = {"count": sum(counts[p] for p in COUNTED), "error": counts["Error"]}
    for phase in COUNTED:
        if phase.lower() in result:
            expected[phase.lower()] = counts[phase]
    for field_name, count in expected.items():
        value = result.get(field_name, 0)
        if type(value) is not int or value != count:
            raise ValueError("inconsistent metric totals or retained suffix")


def _windows(status, result):
    entries = result.get("measurements", [])
    if not isinstance(entries, list):
        raise ValueError("expected measurement array")
    origin = _time(status["startedAt"]) if "startedAt" in status else None
    previous = -1
    prior_finish = None
    windows = []
    counts = dict.fromkeys(PHASES, 0)
    for index, entry in enumerate(entries):
        phase = _phase(_object(entry).get("phase"))
        counts[phase] += 1
        if phase in ("Pending", "Running") and index + 1 != len(entries):
            raise ValueError("unfinished measurement before later observations")
        start = _time(entry.get("startedAt"))
        finish = _time(entry["finishedAt"]) if "finishedAt" in entry else start
        if finish < start or (prior_finish is not None and start < prior_finish):
            raise ValueError("invalid or overlapping measurement timestamps")
        prior_finish = finish
        if origin is None:
            origin = start
        minute, offset = divmod(start - origin, MINUTE)
        if minute <= previous:
            raise ValueError("out-of-order, duplicate or pre-start measurement minute")
        previous = minute

        # Bound work even for a gap of years. Check chronology and totals
        # through the last exported measurement before returning the prefix.
        while len(windows) < min(minute, HORIZON):
            windows.append(Window(None, "gap", None))
        if minute >= HORIZON:
            continue
        if offset:
            window = Window(None, "off_cadence", phase)
        elif finish - start >= MINUTE:
            window = Window(None, "late", phase)
        elif phase not in ("Successful", "Failed"):
            window = Window(None, phase, phase)
        else:
            values = _vector(entry.get("value"))
            window = Window(values, "measured" if values is not None else "invalid_value", phase)
        windows.append(window)
    _check_counts(result, counts)
    return tuple(windows), previous >= HORIZON


def parse_run(data: bytes, metric: str) -> Run:
    """Decode an exact snapshot. Errors omit provider output and raw readings."""
    if not isinstance(data, bytes) or len(data) > MAX_BYTES:
        raise ValueError("expected at most 1 MiB of AnalysisRun bytes")
    if not isinstance(metric, str) or not metric:
        raise ValueError("expected a named metric")
    try:
        run = json.loads(data.decode("utf-8"), object_pairs_hook=_unique, parse_int=_integer,
                         parse_constant=_finite, parse_float=_finite)
    except (ValueError, RecursionError):
        raise ValueError("expected unambiguous UTF-8 AnalysisRun JSON") from None
    if (_object(run).get("apiVersion") != "argoproj.io/v1alpha1"
            or run.get("kind") != "AnalysisRun"):
        raise ValueError("expected argoproj.io/v1alpha1 AnalysisRun")
    name = _object(run.get("metadata")).get("name")
    if (not isinstance(name, str) or not 1 <= len(name) <= 253
            or not all(re.fullmatch(r"[a-z0-9](?:[a-z0-9-]*[a-z0-9])?", part)
                       for part in name.split("."))):
        raise ValueError("invalid AnalysisRun name")
    if "spec" in run:
        source = _named(_object(run["spec"]).get("metrics"), metric)
        if (source.get("interval") not in ("60s", "1m", "1m0s")
                or source.get("initialDelay", "") not in ("", "0", "0s")):
            raise ValueError("expected one-minute metric without an initial delay")
    status = _object(run.get("status"))
    phase = _phase(status.get("phase"))
    result = _named(status.get("metricResults"), metric)
    if "phase" in result:
        _phase(result["phase"])
    windows, truncated = _windows(status, result)
    return Run(name, phase, windows, truncated)


def load_run(path: Path, metric: str) -> Run:
    return parse_run(read_bytes(path), metric)
