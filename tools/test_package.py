"""Distribution tests using isolated mock builds. CI also installs both real archives."""
import hashlib
import importlib.util
import os
from pathlib import Path
import subprocess
import tarfile
import tempfile
import unittest
from unittest.mock import patch


spec = importlib.util.spec_from_file_location("package", Path(__file__).with_name("package.py"))
package = importlib.util.module_from_spec(spec)
spec.loader.exec_module(package)
VERSION = "0.2.1"


class PackageTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name).resolve()
        for name in package.FILES:
            path = self.root / name
            path.parent.mkdir(exist_ok=True)
            path.write_text(f"example {name}\n", encoding="ascii")
        (self.root / "private.txt").write_bytes(b"unrelated")
        self.target = package.TARGETS["Linux", "x86_64"]
        self.exe = self.root / "target" / self.target / "release/pasco"
        self.exe.parent.mkdir(parents=True)
        self.exe.write_text(f'#!/bin/sh\n[ "$1" = --version ] || exit 1\necho pasco {VERSION}\n',
                            encoding="ascii")
        self.exe.chmod(0o755)
        for attr, value in (("system", "Linux"), ("machine", "x86_64")):
            mock = patch.object(package.platform, attr, return_value=value)
            mock.start()
            self.addCleanup(mock.stop)

    def pack(self, version=VERSION):
        return package.pack(self.root, self.target, version)

    def test_contents_modes_and_checksum(self):
        archive, checksum = self.pack()
        stem = f"pasco-{VERSION}-{self.target}"
        self.assertEqual(archive.name, f"{stem}.tar.gz")
        self.assertEqual(checksum.name, f"{archive.name}.sha256")
        digest = hashlib.sha256(archive.read_bytes()).hexdigest()
        self.assertEqual(checksum.read_bytes(), f"{digest}  {archive.name}\n".encode())
        with tarfile.open(archive) as bundle:
            names = [f"{stem}/{name}" for name in (
                "bin/pasco", "LICENSE", "docs/install.md", "docs/pytest.md", "docs/review.md",
                "examples/evaluation.law.pasco", "examples/test_evaluation.py",
                "tools/pasco_pytest.py", "tools/pasco_review.py",
            )]
            self.assertCountEqual([item.name for item in bundle if item.isfile()], names)
            for item in bundle:
                self.assertTrue(item.isdir() or item.isfile())
                self.assertEqual(Path(item.name).parts[0], stem)
                self.assertNotIn("..", Path(item.name).parts)
                self.assertEqual((item.uid, item.gid, item.mtime), (0, 0, 0))
                executable = item.name == names[0]
                self.assertEqual(item.mode, 0o755 if item.isdir() or executable else 0o644)
                if item.isfile():
                    source = self.exe if executable else self.root / Path(item.name).relative_to(stem)
                    self.assertEqual(bundle.extractfile(item).read(), source.read_bytes())

    def test_metadata_independent(self):
        archive, _ = self.pack()
        contents = archive.read_bytes()
        os.utime(self.exe, (1, 1))
        (self.root / "LICENSE").chmod(0o700)
        self.assertEqual(self.pack()[0].read_bytes(), contents)

    def test_invalid_version_and_foreign_target(self):
        for version in (f"../{VERSION}", "0.2", f"v{VERSION}", f"0{VERSION}", "9.9.9"):
            with self.subTest(version=version), self.assertRaises(ValueError):
                self.pack(version)
        with self.assertRaises(ValueError):
            package.pack(self.root, package.TARGETS["Darwin", "arm64"], VERSION)
        self.assertFalse((self.root / "target/packages").exists())

    def test_symlinks_empty_and_missing_files(self):
        license_path = self.root / "LICENSE"
        license_path.unlink()
        with self.assertRaises(ValueError):
            self.pack()
        license_path.touch()
        with self.assertRaises(ValueError):
            self.pack()
        license_path.unlink()
        license_path.symlink_to(self.root / "private.txt")
        with self.assertRaises(ValueError):
            self.pack()
        self.assertFalse((self.root / "target/packages").exists())

    def test_broken_binary(self):
        self.exe.write_bytes(b"#!/bin/sh\nexit 1\n")
        with self.assertRaises(subprocess.CalledProcessError):
            self.pack()
        self.assertFalse((self.root / "target/packages").exists())

    def test_missing_helper_blocks_packaging(self):
        (self.root / "tools/pasco_pytest.py").unlink()
        with self.assertRaisesRegex(ValueError, "pasco_pytest"):
            self.pack()
        self.assertFalse((self.root / "target/packages").exists())


if __name__ == "__main__":
    unittest.main()
