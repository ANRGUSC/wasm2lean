"""Provision disk-backed memory headroom on a disposable Linux CI runner.

The canonical replay exhausted almost all 12 GiB of swap as well as
physical memory before the hosted runner shut down (exit 143).
This is an operational mitigation, not a proof result.
Do not run this on a shared or persistent machine.
"""
import argparse
from pathlib import Path
import shutil
import subprocess
import tempfile
import os

MIB = 1 << 20
GIB = 1 << 30
TARGET = 64 * GIB
MINIMUM = 48 * GIB
DISK_RESERVE = 8 * GIB


def memory_info():
    fields = {}
    for line in Path("/proc/meminfo").read_text().splitlines():
        name, _, value = line.partition(":")
        if name in ("MemTotal", "MemAvailable", "SwapTotal", "SwapFree"):
            amount, unit = value.split()
            if unit != "kB":
                raise ValueError(f"unexpected meminfo unit: {unit}")
            fields[name] = int(amount) * 1024
    return fields


def additional_swap(free_disk, free_swap):
    """Target 64 GiB free swap; retain 8 GiB disk and require 48 GiB."""
    if min(free_disk, free_swap) < 0:
        raise ValueError("invalid capacity")
    # A swapfile has metadata pages, so reserve one MiB of additional
    # file capacity when provisioning to avoid a threshold rounding failure.
    needed = max(0, TARGET - free_swap)
    available = max(0, free_disk - DISK_RESERVE)
    size = min(needed, available) // MIB * MIB
    if free_swap < MINIMUM and free_swap + size < MINIMUM + MIB:
        raise ValueError("runner lacks disk headroom for at least 48 GiB free swap")
    return size


def provision(directory):
    """Create a private swapfile; verify actual available swap after activation."""
    directory = Path(directory).resolve(strict=True)
    before = memory_info()
    free_disk = shutil.disk_usage(directory).free
    print(f"Replay runner capacity: {before}; free disk bytes={free_disk}", flush=True)
    size = additional_swap(free_disk, before["SwapFree"])
    if size:
        fd, name = tempfile.mkstemp(prefix="wasm2lean-replay-", suffix=".swap", dir=directory)
        os.close(fd)
        try:
            # Real allocated blocks, not a sparse file. The file is private
            # (mkstemp mode 0600) and belongs only to this disposable runner.
            subprocess.run(["dd", "if=/dev/zero", f"of={name}", "bs=1M",
                            f"count={size // MIB}", "status=none"], check=True)
            subprocess.run(["mkswap", name], check=True)
            subprocess.run(["sudo", "-n", "swapon", name], check=True)
        except (OSError, subprocess.CalledProcessError):
            Path(name).unlink(missing_ok=True)
            raise
    after = memory_info()
    print(f"Replay runner capacity after swap provisioning: {after}", flush=True)
    if after["SwapFree"] < MINIMUM:
        raise ValueError("runner does not have the required free swap after provisioning")
    # Leave active swap in place until the disposable runner is torn down.


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    args = parser.parse_args()
    if os.environ.get("GITHUB_ACTIONS") != "true" or os.environ.get("RUNNER_ENVIRONMENT") != "github-hosted":
        parser.error("swap provisioning is only supported on GitHub-hosted runners")
    provision(args.directory)


if __name__ == "__main__":
    main()
