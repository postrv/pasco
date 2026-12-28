"""Run one import-free Wasm proposer over Pasco's framed public protocol."""

import os
import stat
import sys
from pathlib import Path

import wasmtime as wasm


MODULE_BYTES = 4 << 20
MEMORY_BYTES = 32 << 20
TABLE_ELEMENTS = 4096
FUEL = 20_000_000
MAX_REPLY = 8192
MAX_REQUEST = 34 + MAX_REPLY
MAX_STRATEGY_REQUEST = 39 + 6 * 64
MAX_STRATEGY_REPLY = 36 + 6 * 64


class Rejected(Exception):
    """Only fixed host diagnostics may cross the process boundary."""


def read_exact(stream, size):
    chunks = []
    remaining = size
    while remaining > 0:
        chunk = stream.read(remaining)
        if not chunk:
            break
        chunks.append(chunk)
        remaining -= len(chunk)
    return b"".join(chunks)


def load(path, *, strategy=False):
    flags = (
        os.O_RDONLY
        | getattr(os, "O_NOFOLLOW", 0)
        | getattr(os, "O_NONBLOCK", 0)
        | getattr(os, "O_BINARY", 0)
    )
    try:
        fd = os.open(path, flags)
    except OSError as error:
        raise Rejected("Expected a regular Wasm file.") from error
    try:
        info = os.fstat(fd)
        if not stat.S_ISREG(info.st_mode):
            raise Rejected("Expected a regular Wasm file.")
        if info.st_size > MODULE_BYTES:
            raise Rejected("Expected a binary Wasm module up to 4 MiB.")
        with os.fdopen(fd, "rb") as stream:
            fd = -1
            code = stream.read(MODULE_BYTES + 1)
    finally:
        if fd >= 0:
            os.close(fd)
    if len(code) > MODULE_BYTES or not code.startswith(b"\0asm\x01\0\0\0"):
        raise Rejected("Expected a binary Wasm module up to 4 MiB.")

    config = wasm.Config()
    config.consume_fuel = True
    config.max_wasm_stack = 512 << 10
    config.memory_reservation = MEMORY_BYTES
    config.parallel_compilation = False
    config.cranelift_opt_level = "none"
    config.wasm_threads = False
    config.wasm_multi_memory = False
    config.wasm_memory64 = False
    config.wasm_gc = False
    config.wasm_function_references = False
    config.wasm_stack_switching = False
    config.wasm_exceptions = False
    engine = wasm.Engine(config)
    module = wasm.Module(engine, code)
    if module.imports:
        raise Rejected("Proposers cannot import any functions or resources.")

    store = wasm.Store(engine)
    store.set_limits(
        memory_size=MEMORY_BYTES, memories=1, instances=1,
        table_elements=TABLE_ELEMENTS, tables=1,
    )
    store.set_fuel(FUEL)  # Includes any module start function.
    instance = wasm.Instance(store, module, [])
    exports = instance.exports(store)
    memory = exports.get("memory")
    if not isinstance(memory, wasm.Memory):
        raise Rejected("Missing guest memory.")

    def function(name, params):
        export = exports.get(name)
        if isinstance(export, wasm.Func):
            signature = export.type(store)
            if signature.params == params and signature.results == [wasm.ValType.i32()]:
                return export
        raise Rejected("Invalid request or propose export.")

    request = function("request", [])
    propose = function("propose", [wasm.ValType.i32()])
    reply_magic = b"PTR1" if strategy else b"PGR1"
    reply_limit = MAX_STRATEGY_REPLY if strategy else MAX_REPLY

    def exchange(message):
        # Both guest calls draw from one allowance. Wasmtime's memory helpers
        # accept negative slice indices, so validate signed i32 results first.
        store.set_fuel(FUEL)
        offset = request(store)
        if offset < 0 or offset + len(message) > memory.data_len(store):
            raise Rejected("Request does not fit in guest memory.")
        memory.write(store, message, offset)
        length = propose(store, len(message))
        if not 0 <= length <= reply_limit or offset + length > memory.data_len(store):
            raise Rejected("Invalid guest reply bounds.")
        if length == 0:
            return b""
        reply = memory.read(store, offset, offset + length)
        if not reply.startswith(reply_magic):
            raise Rejected("Unexpected proposer reply protocol.")
        return reply

    return exchange


def serve(exchange, source, sink, *, strategy=False):
    request_magic = b"PTQ1" if strategy else b"PGQ1"
    request_limit = MAX_STRATEGY_REQUEST if strategy else MAX_REQUEST
    while prefix := read_exact(source, 4):
        length = int.from_bytes(prefix, "little")
        if len(prefix) != 4 or not 4 <= length <= request_limit:
            raise Rejected("Invalid request length.")
        message = read_exact(source, length)
        if len(message) != length or not message.startswith(request_magic):
            raise Rejected("Expected a complete request for this protocol.")
        reply = exchange(message)
        sink.write(len(reply).to_bytes(4, "little"))
        sink.write(reply)
        sink.flush()
        if not reply:
            break


if __name__ == "__main__":
    strategy = len(sys.argv) == 3 and sys.argv[1] == "--strategy"
    if not strategy and len(sys.argv) != 2:
        sys.exit("Usage: python3 -I tools/sandbox.py [--strategy] FILE.wasm")
    try:
        guest = load(Path(sys.argv[-1]), strategy=strategy)
        serve(guest, sys.stdin.buffer, sys.stdout.buffer, strategy=strategy)
    except Rejected as error:
        sys.exit(str(error))
    except (OSError, wasm.WasmtimeError, wasm.Trap):
        # A trap or compilation error can contain guest-supplied names.
        sys.exit("Proposer could not load or complete the request.")
