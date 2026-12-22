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


def prepare(root, local, version):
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
    (root / "lean-toolchain").write_text(f"leanprover/lean4:v{version}\n")
    shutil.copyfile(HERE / "IntegerReceipt.lean", root / "IntegerReceipt.lean")


def replay(root, args):
    prepare(root, args.lean_sources, args.version)
    version = subprocess.check_output(["lean", "--version"], cwd=root, text=True)
    if f"version {args.version}," not in version:
        raise RuntimeError(f"Expected Lean {args.version}, got {version}")
    subprocess.run(["lake", "build", "KernelReceiptMain"], cwd=root, check=True)
    subprocess.run(["lake", "env", "lean", "-s", "131072", "-o",
                    ".lake/build/lib/lean/IntegerReceipt.olean", "IntegerReceipt.lean"],
                   cwd=root, check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean-sources", type=Path,
                        help="read files from Vesper's lean/ directory offline")
    parser.add_argument("--version", choices=(VERSION, "4.37.1"), default=VERSION,
                        help="use Vesper's version by default, or Wasm2Lean's for joint proofs")
    parser.add_argument("--out", type=Path, help="retain the Lean project in a new directory")
    args = parser.parse_args()
    if args.out:
        args.out.mkdir(parents=True)
        replay(args.out, args)
    else:
        with TemporaryDirectory(prefix="vesper-source-") as temp:
            replay(Path(temp), args)


if __name__ == "__main__":
    main()
