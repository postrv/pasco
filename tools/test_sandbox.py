"""Cross the same process and binary stream boundary as pasco evolve."""

import struct
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

from wasmtime import wat2wasm


RUNNER = Path(__file__).with_name("sandbox.py")
PLAN = struct.pack("<4sHQ32sBBI", b"PGR1", 1, 1, bytes(32), 0, 0, 0)
REQUEST = struct.pack("<4sBBQQQI", b"PGQ1", 0, 3, 1, 0, 2000, 8192) + PLAN


def packet(data):
    return len(data).to_bytes(4, "little") + data


def guest(*, memory="1", declarations="", request="i32.const 16",
          propose="i32.const 0", result="i32"):
    return wat2wasm(f"""
        (module
          {declarations}
          (memory (export "memory") {memory})
          (func (export "request") (result {result}) {request})
          (func (export "propose") (param i32) (result i32) {propose}))
    """)


class Sandbox(unittest.TestCase):
    def run_guest(self, code, data=packet(REQUEST)):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "guest.wasm"
            path.write_bytes(code)
            return subprocess.run(
                [sys.executable, "-I", RUNNER, path], input=data, env={},
                capture_output=True, timeout=6, check=False,
            )

    def refused(self, code, data=packet(REQUEST)):
        result = self.run_guest(code, data)
        self.assertEqual(result.returncode, 1, result)
        self.assertEqual(result.stdout, b"")
        self.assertNotIn(b"Traceback", result.stderr)
        self.assertNotIn(b"guest_secret", result.stderr)

    def test_round_trip_then_done_uses_one_instance(self):
        # Move the incumbent PGR1 over the PGQ1 header on the first request.
        code = guest(
            declarations="(global $done (mut i32) (i32.const 0))",
            propose="""
                global.get $done if i32.const 0 return end
                i32.const 1 global.set $done
                i32.const 16 i32.const 50 local.get 0 i32.const 34 i32.sub memory.copy
                local.get 0 i32.const 34 i32.sub
            """,
        )
        for plan in (PLAN, PLAN.ljust(8192, b"x")):
            data = packet(REQUEST[:34] + plan) + packet(REQUEST)
            result = self.run_guest(code, data)
            self.assertEqual(result.returncode, 0, result)
            self.assertEqual(result.stdout, packet(plan) + packet(b""))
            self.assertEqual(result.stderr, b"")

    def test_reject_imports_invalid_exports_and_excess_resources(self):
        for code in [
            guest(declarations='(import "wasi_snapshot_preview1" "guest_secret" (func))'),
            guest(declarations='(import "env" "guest_secret" (global i32))'),
            guest(declarations="(memory 1)"),
            guest(declarations="(table 1 funcref) (table 1 funcref)"),
            guest(declarations="(table 4097 funcref)"),
            guest(memory="513"),
            guest(memory="i64 1"),
            guest(memory="1 2 shared"),
            guest(request="i64.const 0", result="i64"),
            wat2wasm("(module)"),
            b"(module)",
            b"\0asm\x01\0\0\0" + bytes(4 << 20),
        ]:
            self.refused(code)

    def test_memory_growth_stops_at_the_store_limit(self):
        # Grow from one page to 512. A further page must fail with -1.
        code = guest(propose="""
            i32.const 511 memory.grow i32.const 1 i32.ne if unreachable end
            i32.const 1 memory.grow i32.const -1 i32.ne if unreachable end
            i32.const 0
        """)
        result = self.run_guest(code)
        self.assertEqual(result.returncode, 0, result)
        self.assertEqual(result.stdout, packet(b""))

    def test_fuel_covers_start_request_and_propose(self):
        spin = "(loop br 0)"
        self.refused(guest(declarations=f"(func $guest_secret {spin}) (start $guest_secret)"))
        self.refused(guest(request=f"{spin} i32.const 16"))
        self.refused(guest(propose=f"{spin} i32.const 0"))

    def test_signed_offsets_lengths_and_invalid_headers(self):
        for code in [
            guest(request="i32.const -100"),
            guest(request="i32.const 65535"),
            guest(propose="i32.const -1"),
            guest(propose="i32.const 8193"),
            guest(request="i32.const 65400", propose="i32.const 137"),
            guest(propose="i32.const 4"),  # echoed PGQ1 is not a PGR1
        ]:
            self.refused(code)
        for wire in [b"\x04", packet(b""), packet(b"NOPE"), packet(REQUEST)[:-1],
                     packet(REQUEST.ljust(8227, b"x"))]:
            self.refused(guest(), wire)


if __name__ == "__main__":
    unittest.main()
