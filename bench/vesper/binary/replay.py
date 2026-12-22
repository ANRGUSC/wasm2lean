"""Rebuild the Vesper interval guard and check the joint safety theorems."""
import argparse
import hashlib
import os
import re
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

from demo import CORE

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]
COMPONENT = HERE.parent / "component"
sys.path.insert(0, str(REPO))
from wasm2lean.lift import blob_lines

GUARD = "48164e80862eab957c035cb5d82de82ccf914659773b6aa2e2ebb888851a9eba"


ROOTS = (
    "Guard.decode_eq", "IntervalGuard.acceptance_iff", "IntervalGuard.sound",
    "IntervalGuard.Pinned.guard_interface", "IntervalGuard.Pinned.check_export",
    "IntervalGuard.Pinned.example_wire", "IntervalGuard.Pinned.toBytes",
    "Validated.pinned",
)


def audit(output):
    """Allow only the standard axioms and require all public proof reports."""
    for root in ROOTS:
        matches = re.findall(rf"^'{re.escape(root)}' depends on axioms: \[([^\]]*)\]$",
                             output, re.M)
        if len(matches) != 1:
            raise RuntimeError(f"Expected one axiom report for {root}")
        axioms = {x.strip() for x in matches[0].split(",")}
        extra = axioms - {"propext", "Classical.choice", "Quot.sound"}
        if extra:
            raise RuntimeError(f"Unexpected axioms for {root}: {sorted(extra)}")


def replay(root, inputs, source):
    core = (inputs / "core0.wasm").resolve()
    data = core.read_bytes()
    if hashlib.sha256(data).hexdigest() != CORE:
        raise ValueError("wrong Vesper core")
    source_lib = (source / ".lake/build/lib/lean").resolve()
    if not (source_lib / "IntegerReceipt.olean").is_file():
        raise FileNotFoundError("run source/replay.py --version 4.37.1 --out SOURCE first")
    env = dict(os.environ, PYTHONPATH=str(REPO), LEAN_PATH=os.pathsep.join(
        map(str, (root, REPO / "lean/.lake/build/lib/lean", source_lib))))
    shutil.copyfile(REPO / "lean/lean-toolchain", root / "lean-toolchain")

    def run(*args):
        subprocess.run(args, cwd=root, env=env, check=True)

    run(sys.executable, HERE / "demo.py", core)
    run(sys.executable, "-m", "wasm2lean", "check", "Guard.wasm", "--keep-custom",
        "--expect-input-sha256", GUARD, "-d", ".", "--report", "guard.json")

    reports = []

    def compile_file(path):
        name = Path(path).name
        shutil.copyfile(path, root / name)
        result = subprocess.run(["lean", "-s", "131072", "-o", name[:-5] + ".olean", name],
                                cwd=root, env=env, stdout=subprocess.PIPE, text=True)
        print(result.stdout, end="", flush=True)
        result.check_returncode()
        reports.append(result.stdout)

    for fn in ("Interval", "Call", "Sound"):
        compile_file(HERE / f"{fn}.lean")
    for fn in ("Replay", "Joint"):
        compile_file(HERE.parent / f"{fn}.lean")

    (root / "Core0").mkdir()
    (root / "Core0/Blob.lean").write_text("\n".join([
        "import Wasm2Lean.Cert", "open Wasm2Lean", "set_option Elab.async false",
        "set_option maxHeartbeats 0", "set_option maxRecDepth 1000000",
        "namespace Core0", *blob_lines(data), "end Core0", ""]))
    run("lean", "-o", "Core0/Blob.olean", "Core0/Blob.lean")
    compile_file(HERE / "Pinned.lean")
    compile_file(HERE / "Refinement.lean")
    compile_file(HERE.parent / "Validated.lean")
    for fn in ("Route", "Projection", "Forced"):
        compile_file(COMPONENT / f"{fn}.lean")
    compile_file(HERE / "Exported.lean")
    audit("\n".join(reports))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("inputs", type=Path, help="extract.py output directory")
    parser.add_argument("source", type=Path, help="source/replay.py output on Lean 4.37.1")
    parser.add_argument("--out", type=Path, help="keep outputs in a new directory")
    opts = parser.parse_args()
    if opts.out:
        opts.out.mkdir()
        replay(opts.out.resolve(), opts.inputs, opts.source)
    else:
        with TemporaryDirectory(prefix="interval-guard-") as tmp:
            replay(Path(tmp), opts.inputs, opts.source)
