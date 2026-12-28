"""Bundle a trusted native release build and examples for one pilot platform."""
import argparse
import gzip
import hashlib
from io import BytesIO
from pathlib import Path
import platform
import re
import subprocess
import tarfile
import tempfile


ROOT = Path(__file__).resolve().parents[1]
TARGETS = {
    ("Linux", "x86_64"): "x86_64-unknown-linux-gnu",
    ("Darwin", "arm64"): "aarch64-apple-darwin",
}
FILES = (
    "LICENSE",
    "docs/install.md",
    "docs/pytest.md",
    "docs/review.md",
    "examples/evaluation.law.pasco",
    "examples/test_evaluation.py",
    "tools/pasco_pytest.py",
    "tools/pasco_review.py",
)


def checked_file(root, relative):
    path = root / relative
    if path.resolve() != path or not path.is_file() or not path.stat().st_size:
        raise ValueError(f"expected a nonempty regular file without symlinks at {path}")
    return path


def pack(root, target, version):
    if target != TARGETS.get((platform.system(), platform.machine())):
        raise ValueError(f"unsupported native target {target}")
    if not re.fullmatch(r"(?:0|[1-9][0-9]*)(?:\.(?:0|[1-9][0-9]*)){2}", version):
        raise ValueError("expected a numeric major.minor.patch version")

    stem = f"pasco-{version}-{target}"
    binary = checked_file(root, f"target/{target}/release/pasco")
    files = {"bin/pasco": binary, **{name: checked_file(root, name) for name in FILES}}
    reported = subprocess.run(
        [binary, "--version"], check=True, stdout=subprocess.PIPE, timeout=10,
    ).stdout
    if reported != f"pasco {version}\n".encode("ascii"):
        raise ValueError("compiled version differs from the requested release")

    # Build from an explicit allowlist. Strip host paths, times, user and group.
    destination = root / "target/packages"
    destination.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=destination) as tmp:
        archive = Path(tmp) / f"{stem}.tar.gz"
        with archive.open("xb") as raw, gzip.GzipFile(
            filename="", mode="wb", fileobj=raw, mtime=0
        ) as compressed, tarfile.open(
            fileobj=compressed, mode="w", format=tarfile.USTAR_FORMAT
        ) as bundle:
            for folder in (stem, *(f"{stem}/{d}" for d in ("bin", "docs", "examples", "tools"))):
                entry = tarfile.TarInfo(folder)
                entry.type = tarfile.DIRTYPE
                entry.mode = 0o755
                bundle.addfile(entry)
            for name, source in files.items():
                contents = source.read_bytes()
                entry = tarfile.TarInfo(f"{stem}/{name}")
                entry.mode = 0o755 if name == "bin/pasco" else 0o644
                entry.size = len(contents)
                bundle.addfile(entry, BytesIO(contents))
        digest = hashlib.sha256(archive.read_bytes()).hexdigest()
        checksum = archive.with_suffix(".gz.sha256")
        checksum.write_text(f"{digest}  {archive.name}\n", encoding="ascii")
        return archive.replace(destination / archive.name), checksum.replace(destination / checksum.name)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--target", required=True, choices=TARGETS.values())
    parser.add_argument("--version", required=True, help="expected numeric CLI version")
    args = parser.parse_args()
    try:
        for path in pack(ROOT, args.target, args.version):
            print(path)
    except (OSError, ValueError, subprocess.SubprocessError, tarfile.TarError) as error:
        parser.exit(1, f"Packaging failed. {error}\n")


if __name__ == "__main__":
    main()
