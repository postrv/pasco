"""Review fixed Git snapshots with the owner's manifest and a trusted Pasco CLI.

Run from the repository root. No proposed program, hook or build runs here.
"""
import argparse
import hashlib
from itertools import groupby
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile


VERSION = "0.2.1"
SCOPES = ("cases", "sensor", "controller", "composition")
SOURCE_LIMIT = 65536
HEX = re.compile(r"[0-9a-f]{64}")


def require(ok, message):
    if not ok:
        raise ValueError(message)


def unique(pairs):
    fields = dict(pairs)
    require(len(fields) == len(pairs), "duplicate JSON key")
    return fields


def invalid_number(value):
    raise ValueError("invalid numeric field")


def decode(raw, schema):
    obj = json.loads(raw.decode("utf-8"), object_pairs_hook=unique,
                     parse_float=invalid_number, parse_constant=invalid_number)
    require(type(obj) is dict and obj.get("schema") == schema, f"expected {schema}")
    return obj


def digest(value):
    require(type(value) is str and HEX.fullmatch(value), "expected a full SHA-256 digest")
    return value


def source_path(path):
    require(type(path) is str and 0 < len(path) <= 256 and
            all(re.fullmatch(r"[a-zA-Z0-9_.-]+", p) and p.lower() not in (".", "..", ".git")
                for p in path.split("/")), "expected a literal repository-relative file path")
    return path


def git(*args):
    proc = subprocess.run(["git", "--no-replace-objects", "--literal-pathspecs", *args],
                          stdin=subprocess.DEVNULL, capture_output=True, timeout=20)
    require(proc.returncode == 0, "Git could not read the requested snapshot")
    return proc.stdout


def snapshot(commit):
    require(re.fullmatch(r"[0-9a-f]{40}(?:[0-9a-f]{24})?", commit)
            and git("rev-parse", "--verify", commit).strip() == commit.encode("ascii")
            and git("cat-file", "-t", commit) == b"commit\n",
            "supply a full commit ID present in the local repository")


def blob(commit, path):
    source_path(path)
    row = git("ls-tree", "--full-tree", "-z", commit, "--", path)
    meta, _, name = row.partition(b"\t")
    require(name == path.encode() + b"\0" and meta.startswith(b"100644 blob "),
            f"{path} must be a regular non-executable file in {commit}")
    oid = meta.split()[-1].decode("ascii")
    size = int(git("cat-file", "-s", oid))
    require(0 < size <= SOURCE_LIMIT, f"{path} must contain 1 to {SOURCE_LIMIT} bytes")
    data = git("cat-file", "blob", oid)
    require(len(data) == size, f"incomplete Git blob for {path}")
    data.decode("utf-8")
    return data


def protected(base, candidate, path):
    data = blob(base, path)
    require(data == blob(candidate, path), f"{path} changed and requires owner review")
    return data


def read_manifest(base, candidate, path):
    data = protected(base, candidate, path)
    policy = decode(data, "pasco.review/v1")
    gates = policy.get("gates")
    require(set(policy) == {"schema", "gates"} and type(gates) is list and 1 <= len(gates) <= 16,
            "expected 1 to 16 gates")
    names = set()
    for gate in gates:
        require(type(gate) is dict, "invalid gate")
        name = gate.get("name")
        require(type(name) is str and re.fullmatch(r"[a-zA-Z0-9_-]{1,64}", name)
                and name not in names, "invalid or duplicate gate name")
        names.add(name)
        recipient = gate.get("recipient")
        require(type(recipient) is str and re.fullmatch(r"[a-zA-Z_][a-zA-Z0-9_]*", recipient),
                f"{name} needs a recipient")
        checks = gate.get("required")
        require(type(checks) is list and checks and all(c in SCOPES for c in checks)
                and len(set(checks)) == len(checks), f"invalid required checks for {name}")
        require(("composition" not in checks or "controller" in checks)
                and ("controller" not in checks or "sensor" in checks),
                f"incomplete review requirements for {name}")
        files = {"law"} | {key for check, key in
                           [("sensor", "implementation"), ("controller", "strategy"),
                            ("composition", "effects")] if check in checks}
        require(set(gate) == files | {"name", "recipient", "required"},
                f"missing or unexpected fields for {name}")
        paths = {source_path(gate[key]) for key in files}
        require(len(paths) == len(files) and path not in paths, f"overlapping paths for {name}")
    return gates, hashlib.sha256(data).hexdigest()


def invoke(binary, *args):
    # The executable and argument shapes are trusted. A candidate supplies
    # only bounded data in temporary files with names chosen by this tool.
    result = subprocess.run([binary, *args], stdin=subprocess.DEVNULL,
                            capture_output=True, timeout=30)
    require(len(result.stdout) <= 16 * 1024 * 1024, "unexpectedly large Pasco response")
    return result


def complete(binary, *args):
    result = invoke(binary, *args)
    require(result.returncode == 0, f"Pasco {args[0]} failed with exit {result.returncode}")
    return result.stdout


def check_cases(binary, law, recipient):
    data = complete(binary, "cases", law, "--sensor", "--recipient", recipient, "--jsonl")
    lines = data.splitlines()
    require(1 <= len(lines) <= 256 and data.endswith(b"\n"), "empty or incomplete case stream")
    seen = set()
    readings = 0
    interface = None
    for i, line in enumerate(lines):
        row = decode(line, "pasco.case/v1")
        require(row["scope"] == "sensor" and row["recipient"] == recipient
                and type(row["index"]) is int and row["index"] == i
                and type(row["case_count"]) is int and row["case_count"] == len(lines)
                and row["truncated"] is False, "wrong scope, incomplete or truncated suite")
        contract = digest(row["contract_id"])
        monitor = row["monitor_id"]
        if monitor is not None:
            digest(monitor)
        xs = row["input"]
        outputs, expected = row["outputs"], row["expected"]
        bits = {"u16": 16, "u32": 32, "u64": 64}[row["scalar"]]
        require(type(xs) is list and 1 <= len(xs) <= 4096
                and all(type(x) is int and 0 <= x < 1 << bits for x in xs), "invalid readings")
        readings += len(xs)
        require(readings <= 131072 and type(row["unit"]) is str
                and type(outputs) is list and 1 <= len(outputs) <= 64
                and all(type(name) is str and name for name in outputs)
                and type(expected) is list and len(expected) == len(outputs)
                and all(type(x) is bool for x in expected), "invalid case interface")
        current = (contract, monitor, outputs, bits, row["unit"], len(xs))
        if interface is None:
            interface = current
        require(interface == current, "case interface changed within the stream")
        identity = hashlib.sha256(b"Pasco public case v1\0" + bytes.fromhex(contract)
                                  + recipient.encode() + b"\0")
        for x in xs:
            identity.update(x.to_bytes(8, "little"))
        require(row["id"] == identity.hexdigest() and row["id"] not in seen,
                "duplicate or inconsistent case ID")
        seen.add(row["id"])
    return dict(contract_id=contract, monitor_id=monitor, samples=len(seen))


def summarize(values):
    runs = []
    for value, group in groupby(values):
        if len(runs) == 8:
            runs.append("...")
            break
        count = sum(1 for _ in group)
        runs.append(f"{count} x {value}" if count > 1 else str(value))
    return "[" + ", ".join(runs) + "]"


def checked(binary, scope, *args):
    result = invoke(binary, *args, "--json")
    schema, success = {
        "sensor": ("pasco.diff/v1", "admissible"),
        "controller": ("pasco.monitor/v1", "admitted"),
        "composition": ("pasco.compose/v1", "admitted"),
    }[scope]
    row = decode(result.stdout, schema)
    require(row["scope"] == scope and type(row["code"]) is int
            and row["code"] == result.returncode, "incorrect review scope or exit code")
    if result.returncode != 0 or row["status"] != success:
        message = str(row.get("message", ""))[:512]
        witness = ""
        if row.get("witness"):
            witness = f" Synthetic input {summarize(row['witness'])}."
        if row.get("second_witness"):
            witness += f" Second input {summarize(row['second_witness'])}."
        if row.get("signals"):
            witness = f" Signals {row['signals'][:12]}."
        raise ValueError(f"{scope} {row['status']}: {message}{witness}")
    return row


def review_gate(args, gate, work, checks):
    recipient = gate["recipient"]
    law = work / "law.pasco"
    law.write_bytes(protected(args.base, args.candidate, gate["law"]))
    binary = args.pasco
    impl, strategy = work / "impl.pasco", work / "strategy.pasco"
    binding = None
    controller = None
    for scope in SCOPES:
        if scope not in gate["required"]:
            continue
        entry = {"gate": gate["name"], "recipient": recipient, "scope": scope, "status": "blocked"}
        checks.append(entry)
        if scope == "cases":
            row = check_cases(binary, law, recipient)
            entry["samples"] = row["samples"]
        elif scope == "sensor":
            impl.write_bytes(blob(args.candidate, gate["implementation"]))
            row = checked(binary, scope, "diff", "--sensor", "--law", law, "--impl", impl)
            require(row["policy_changes"] == [] and type(row["recipients"]) is list
                    and recipient in row["recipients"], "policy or recipient mismatch")
            entry["work"] = row["after"]["work"]
        elif scope == "controller":
            strategy.write_bytes(blob(args.candidate, gate["strategy"]))
            row = checked(binary, scope, "monitor", "--law", law, "--strategy", strategy)
            require(row["recipient"] == recipient, "wrong controller recipient")
            controller = digest(row["controller_id"])
            entry["controller_id"] = controller
        else:
            plan, effects = work / "plan.pdp", work / "approved.effects"
            approval = protected(args.base, args.candidate, gate["effects"])
            effects.write_bytes(approval)
            complete(binary, "plan", "--law", law, "--impl", impl, "--out", plan)
            plan_id = hashlib.sha256(plan.read_bytes()).hexdigest()
            effects_id = hashlib.sha256(approval).hexdigest()
            row = checked(binary, scope, "compose", "--law", law, "--strategy", strategy,
                          "--plan", plan, "--expect-plan", plan_id,
                          "--effects", effects, "--expect-effects", effects_id)
            require(row["recipient"] == recipient and row["controller_id"] == controller
                    and row["plan_digest"] == plan_id and row["effects_digest"] == effects_id,
                    "composition does not match the reviewed artifacts")
            entry.update(plan_digest=plan_id, effects_digest=effects_id,
                         controller_id=controller, work_total=row["work_total"])
        identity = (digest(row["contract_id"]), row["monitor_id"])
        if identity[1] is not None or scope in ("controller", "composition"):
            digest(identity[1])
        if binding is None:
            binding = identity
        require(binding == identity, "checks refer to different sensors or monitors")
        entry.update(contract_id=identity[0], monitor_id=identity[1], status="passed")


def main():
    cli = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    cli.add_argument("--pasco", type=Path, required=True, help="trusted path to the Pasco CLI")
    cli.add_argument("--base", required=True, help="full owner commit ID")
    cli.add_argument("--candidate", required=True, help="full proposed commit ID")
    cli.add_argument("--manifest", default=".pasco.json", help="owner file relative to repository root")
    args = cli.parse_args()
    result = dict(schema="pasco.review-result/v1", base=args.base, candidate=args.candidate,
                  status="blocked", checks=[])
    try:
        snapshot(args.base)
        snapshot(args.candidate)
        gates, result["manifest_digest"] = read_manifest(args.base, args.candidate, args.manifest)
        args.pasco = args.pasco.resolve(strict=True)
        require(complete(args.pasco, "--version") == f"pasco {VERSION}\n".encode(),
                f"review requires pasco {VERSION}")
        result["version"] = VERSION
        with tempfile.TemporaryDirectory(prefix="pasco-review-") as root:
            for index, gate in enumerate(gates):
                work = Path(root) / str(index)
                work.mkdir()
                review_gate(args, gate, work, result["checks"])
        result["status"] = "passed"
    except (ValueError, KeyError, TypeError, OSError, RuntimeError, subprocess.SubprocessError) as err:
        result["message"] = str(err)[:1024]
    print(json.dumps(result, allow_nan=False, separators=(",", ":")))
    return 0 if result["status"] == "passed" else 1


if __name__ == "__main__":
    sys.exit(main())
