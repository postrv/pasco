"""Learn the latency cutoff from synthetic counterexamples over a public law.

This example knows the shape of the solution and the millisecond threshold.
Only the host can admit a candidate. No readings from the service are used.
"""

import json
import struct
import sys


def requests():
    stream = sys.stdin.buffer
    while prefix := stream.read(4):
        size, = struct.unpack("<I", prefix)
        if not 0 < size <= 512 * 1024:
            raise ValueError("invalid request length")
        data = stream.read(size)
        if len(data) != size:
            raise EOFError("truncated request")
        request = json.loads(data)
        if request["schema"] != "pasco.propose/v1":
            raise ValueError("unknown request schema")
        yield request


def send(body):
    stream = sys.stdout.buffer
    stream.write(struct.pack("<I", len(body)) + body)
    stream.flush()


def search():
    low, high = 0, 101
    for request in requests():
        report = request["previous"]
        if report is not None:
            if report["schema"] != "pasco.diff/v1" or report["code"] != 2:
                send(b"")
                return
            # On this witness the law says whether the count reached the
            # unknown cutoff. Restrict the interval before the next proposal.
            hits = sum(x >= 201 for x in report["witness"])
            if report["original"] == "true":
                high = min(high, hits)
            else:
                low = max(low, hits + 1)
        if low > high or request["work"] <= 100:
            send(b"")
            return
        cutoff = (low + high) // 2
        source = f"implement breach = CountAtLeast(batch, 201ms) >= {cutoff}"
        send(b"PDI1" + bytes.fromhex(request["head"]) + source.encode("ascii"))


if __name__ == "__main__":
    search()
