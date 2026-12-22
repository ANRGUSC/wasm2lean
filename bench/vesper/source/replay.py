"""Kernel-check integer refutations against Vesper's pinned source definitions."""
import argparse
import hashlib
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory
from urllib.request import urlopen

HERE = Path(__file__).resolve().parent
REV = "cad5caefe38a94a5a48a8a470770640aa81ed891"
BASE = f"https://raw.githubusercontent.com/robot-head/vesper/{REV}/lean"
VERSION = "4.35.0"


def prepare(root, local):
    """Build from a fresh, digest-checked source tree, never precompiled artifacts."""
    libs = set()
    for line in (HERE / "sources.sha256").read_text().splitlines():
        digest, name = line.split()
        if local:
            data = (local / name).read_bytes()
        else:
            with urlopen(f"{BASE}/{name}", timeout=120) as stream:
                data = stream.read()
        if hashlib.sha256(data).hexdigest() != digest:
            raise ValueError(f"Unexpected source digest for {name}")
        path = root / name
        path.parent.mkdir(exist_ok=True)
        path.write_bytes(data)
        libs.add(name.split("/")[0].split(".")[0])
    (root / "lakefile.toml").write_text(
        'name = "vesper_source"\n' +
        "".join(f'[[lean_lib]]\nname = "{name}"\n' for name in sorted(libs))
    )
    (root / "lean-toolchain").write_text(f"leanprover/lean4:v{VERSION}\n")
    shutil.copyfile(HERE / "IntegerReceipt.lean", root / "IntegerReceipt.lean")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean-sources", type=Path,
                        help="read files from Vesper's lean/ directory offline")
    args = parser.parse_args()
    with TemporaryDirectory(prefix="vesper-source-") as temp:
        root = Path(temp)
        prepare(root, args.lean_sources)
        version = subprocess.check_output(["lean", "--version"], cwd=root, text=True)
        if f"version {VERSION}," not in version:
            raise RuntimeError(f"Expected Lean {VERSION}, got {version}")
        subprocess.run(["lake", "build", "KernelReceiptMain"], cwd=root, check=True)
        subprocess.run(["lake", "env", "lean", "IntegerReceipt.lean"], cwd=root, check=True)


if __name__ == "__main__":
    main()
