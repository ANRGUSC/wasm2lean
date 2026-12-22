"""Kernel-check integer refutations against Vesper's pinned source definitions."""
import argparse
import hashlib
from pathlib import Path
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory
from urllib.request import urlopen

HERE = Path(__file__).resolve().parent
REV = "cad5caefe38a94a5a48a8a470770640aa81ed891"
BASE = f"https://raw.githubusercontent.com/robot-head/vesper/{REV}/lean"
VERSION = "4.35.0"


ROOTS = (
    "replay_of_checkBytes", "integer_of_checkBytes", "single_integer_of_checkBytes",
    "Fixture.concrete", "Fixture.refuted", "Fixture.check_iff",
    "Fixture.verify_iff", "Fixture.checkBytes_iff",
)
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def audit(output):
    """Fail on missing or duplicate reports, or any additional axiom."""
    for root in ROOTS:
        name = re.escape("Wasm2Lean.VesperSource." + root)
        rows = re.findall(rf"^'{name}' depends on axioms: \[([^\]]*)\]$", output, re.M)
        if len(rows) != 1:
            raise RuntimeError(f"Expected exactly one axiom report for {root}")
        unexpected = {s.strip() for s in rows[0].split(",")} - ALLOWED
        if unexpected:
            raise RuntimeError(f"Unexpected axioms for {root}: {sorted(unexpected)}")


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
    target = ".lake/build/lib/lean/IntegerReceipt.olean"
    result = subprocess.run(
        ["lake", "env", "lean", "-s", "131072", "-o", target, "IntegerReceipt.lean"],
        cwd=root, stdout=subprocess.PIPE, text=True,
    )
    print(result.stdout, end="")
    try:
        result.check_returncode()
        audit(result.stdout)
    except Exception:
        (root / target).unlink(missing_ok=True)
        raise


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
