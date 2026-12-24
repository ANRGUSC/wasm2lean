"""Split the canonical kernel/export and Nanoda checks across CI runners.

Only the actual, count-checked Lean export is transferred, not an assumed
theorem or a prior successful independent verdict. Bind the artifact to the
kernel job's manifest hash, this exact checkout, and the canonical input.
"""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

import replay
from bench import nanoda

MODULE = "CatCanonicalCat"
FILES = (
    "candidate/CatCanonicalCat.lean",
    "candidate/CatCanonicalCat.log",
    "candidate/final-kernel.json",
    "candidate/CatCanonicalCat.export",
    "lift/lift.json",
    "lift/prefix.json",
)


def digest(path):
    path = Path(path)
    if path.is_symlink() or not path.is_file():
        raise ValueError(f"missing or unsafe handoff file: {path}")
    # The real export is over 1 GB; do not read it into memory.
    h = sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1024 * 1024), b""):
            h.update(chunk)
    return h.hexdigest()


def json_new(path, value):
    with path.open("x") as stream:
        json.dump(value, stream, indent=2)
        stream.write("\n")


def revision():
    return subprocess.check_output(
        ["git", "rev-parse", "HEAD"], cwd=replay.ROOT, text=True).strip()


def validate_kernel(work, wasm):
    candidate = work / "candidate"
    receipt = json.loads((candidate / "final-kernel.json").read_text())
    source = replay.final_source((replay.HERE / "final-cat.lean.in").read_bytes())
    source_hash = sha256(source).hexdigest()
    audit = replay.final_audit((candidate / f"{MODULE}.log").read_text())
    lift = json.loads((work / "lift/lift.json").read_text())
    replay.verify_lift(lift)
    sources = receipt.get("candidate_sources")
    if not (digest(wasm) == replay.DIGEST
            and receipt.get("raw_sha256") == replay.DIGEST
            and receipt.get("revision") == revision()
            and receipt.get("theorem") == MODULE + ".io"
            and receipt.get("kernel_whole_guest_proved") is True
            and receipt.get("whole_guest_proved") is False
            and "nanoda" not in receipt
            and receipt.get("kernel") == audit
            and receipt.get("source_sha256") == source_hash
            and digest(candidate / f"{MODULE}.lean") == source_hash
            and isinstance(sources, dict)
            and sources.get(f"{MODULE}.lean") == source_hash
            and all(isinstance(v, str) and re.fullmatch(r"[0-9a-f]{64}", v)
                    for v in sources.values())
            and receipt.get("lift_claim_sha256") == lift.get("claim_sha256")
            and isinstance(lift.get("claim_sha256"), str)
            and re.fullmatch(r"[0-9a-f]{64}", lift["claim_sha256"])
            and receipt.get("prefix_receipt_sha256") == digest(work / "lift/prefix.json")):
        raise ValueError("kernel handoff does not match exact revision, input, source or audit")
    return receipt


def require_fresh(candidate, names):
    for name in names:
        path = candidate / name
        if path.exists() or path.is_symlink():
            raise ValueError(f"stale final handoff output: {name}")


def prepare(work, wasm):
    """Called only after the complete kernel audit in the producer job."""
    candidate = work / "candidate"
    require_fresh(candidate, ("CatCanonicalCat.export", "final-export.json",
                              "nanoda.json", "final-receipt.json"))
    receipt = validate_kernel(work, wasm)
    exp = candidate / f"{MODULE}.export"
    counts = {MODULE: receipt["kernel"]["theorems"]}
    print("Exporting the audited final theorem and its dependencies.", flush=True)
    row = nanoda.export_module(MODULE, exp, counts, build_dir=work / "lift")
    if "error" in row or row.get("export_bytes", 0) <= 0:
        raise ValueError(f"final Lean export failed: {row}")
    manifest = dict(revision=receipt["revision"], raw_sha256=replay.DIGEST,
                    export=row, files={name: digest(work / name) for name in FILES})
    path = candidate / "final-export.json"
    json_new(path, manifest)
    print(f"Final kernel audit and export complete ({row['export_bytes']} bytes); "
          "independent proof pending.", flush=True)
    return digest(path)


def finish(work, wasm, expected_manifest):
    """Called on a fresh runner with the producer's exact exported proof."""
    candidate = work / "candidate"
    require_fresh(candidate, ("nanoda.json", "final-receipt.json"))
    path = candidate / "final-export.json"
    if digest(path) != expected_manifest:
        raise ValueError("final export manifest digest mismatch")
    manifest = json.loads(path.read_text())
    if manifest.get("files") != {name: digest(work / name) for name in FILES}:
        raise ValueError("final handoff file digest mismatch")
    receipt = validate_kernel(work, wasm)
    exp = candidate / f"{MODULE}.export"
    count = receipt["kernel"]["theorems"]
    row = manifest.get("export")
    if not (manifest.get("revision") == receipt["revision"]
            and manifest.get("raw_sha256") == replay.DIGEST
            and isinstance(row, dict)
            and set(row) == {"module", "namespace_theorems", "export_bytes", "t_export"}
            and row["module"] == MODULE and row["namespace_theorems"] == {MODULE: count}
            and type(row["export_bytes"]) is int
            and row["export_bytes"] == exp.stat().st_size > 0
            and type(row["t_export"]) in (float, int) and row["t_export"] >= 0):
        raise ValueError("invalid final export metadata")
    # Serial checking has repeatedly been interrupted by hosted runner
    # shutdowns. Use the pinned checker's parallel workers, not a reduced
    # root set or a different axiom policy. Keep memory growth observable.
    print(f"Starting independent replay of {row['export_bytes']} bytes with 2 workers", flush=True)
    with TemporaryDirectory(dir=work) as tmp:
        checked = nanoda.check_export(exp, row, 2, tmp, stack_mib=4096, progress_seconds=60)
    rows = [checked]
    json_new(candidate / "nanoda.json", rows)
    print(json.dumps(checked), flush=True)
    replay.final_independent(rows, count)
    receipt.update(whole_guest_proved=True, nanoda=rows,
                   export_sha256=manifest["files"][f"candidate/{MODULE}.export"],
                   export_manifest_sha256=expected_manifest)
    json_new(candidate / "final-receipt.json", receipt)
    print("Exact canonical default cat theorem and independent replay passed.", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("prepare", "finish"))
    parser.add_argument("wasm", type=Path)
    parser.add_argument("work", type=Path)
    parser.add_argument("--manifest-sha256")
    args = parser.parse_args()
    if args.mode == "prepare":
        if args.manifest_sha256 is not None:
            parser.error("prepare does not accept a manifest digest")
        prepare(args.work.resolve(), args.wasm.resolve())
    else:
        if not re.fullmatch(r"[0-9a-f]{64}", args.manifest_sha256 or ""):
            parser.error("finish requires the producer's manifest SHA-256")
        finish(args.work.resolve(), args.wasm.resolve(), args.manifest_sha256)


if __name__ == "__main__":
    main()
