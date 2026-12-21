#!/usr/bin/env python3
"""Exercise the unmodified no-options guest across exact read boundaries.

This runtime regression is distinct from the Lean proofs in replay.py.
"""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

SIZES = (0, 1, 8191, 8192, 8193, 65535, 65536, 65537, 131071, 131072, 131073)


def check(report, n):
    chunks = (n + 65535) // 65536
    counts = {"args_sizes_get": 1, "args_get": 1, "environ_sizes_get": 1,
              "fd_fdstat_get": 2, "fd_read": chunks + 1}
    if chunks:
        counts["fd_write"] = chunks
    expected = {"wasi_snapshot_preview1." + k: v for k, v in counts.items()}
    if (report["status"] != "exit" or report["code"] != 0 or report["faults"] != 0
            or report["imports_without_model"] != [] or report["host_calls"] != sum(counts.values())
            or report["calls"] != expected):
        raise ValueError(f"unexpected host behavior for {n} bytes: {report}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("wasm", type=Path)
    parser.add_argument("--cli", default="wasm2lean")
    parser.add_argument("--report", type=Path, required=True)
    args = parser.parse_args()
    digest = sha256(args.wasm.read_bytes()).hexdigest()
    # Avoid a repeating 64 KiB pattern. A duplicated chunk must be distinguishable.
    payload = b"".join(sha256(i.to_bytes(4, "little")).digest() for i in range(1 + max(SIZES) // 32))
    rows = []
    with TemporaryDirectory() as work:
        for size in SIZES:
            data = payload[:size]
            stdin = Path(work) / "stdin"
            stdin.write_bytes(data)
            report = Path(work) / f"{size}.json"
            run = subprocess.run([args.cli, "wasi-run", str(args.wasm.resolve()), "--argv0", "cat",
                                  "--strict", "--stdin", str(stdin), "--report", str(report)],
                                 stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=120, cwd=work)
            if run.returncode or run.stdout != data or run.stderr:
                raise SystemExit(f"unexpected cat result for {size} bytes: rc={run.returncode}, "
                                 f"stdout bytes={len(run.stdout)}, stderr={run.stderr[:300]!r}")
            result = json.loads(report.read_text())
            check(result, size)
            rows.append(dict(size=size, sha256=sha256(data).hexdigest(), **result))
            print(f"{size:6d} bytes copied, {result['host_calls']} host calls", flush=True)
    args.report.write_text(json.dumps(dict(raw_sha256=digest, mode="strict", cases=rows), indent=2) + "\n")


if __name__ == "__main__":
    main()
