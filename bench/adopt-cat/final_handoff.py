"""Split the canonical kernel/export and Nanoda checks across CI runners.

prepare: after the kernel audit, export the final theorem and its dependencies.
shards:  one part of the independent replay (bench/nanoda_shards.py).
finish:  require that all parts together checked the whole export, and only then
         write the positive receipt.

Only the actual, count-checked Lean export is transferred, not an assumed
theorem or a prior successful independent verdict. Bind the artifact to the
kernel job's manifest hash, the canonical input, and the revision of the kernel
job. Shards and finish may run at a later revision only if every proof input
(bench/proof_inputs.py) is byte-identical there; the receipt names both.
"""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess

import replay
from bench import nanoda, nanoda_shards, proof_inputs, verify_shards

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


def same_proof(kernel):
    """The digest of the proof inputs, equal in the kernel's revision and this checkout."""
    try:
        proof_inputs.require_clean()
        there, here = proof_inputs.digest(kernel), proof_inputs.digest(revision())
    except subprocess.CalledProcessError as exc:
        raise ValueError(f"cannot compare the proof inputs with revision {kernel}") from exc
    if there != here:
        raise ValueError(f"the proof inputs changed since the kernel checked them at {kernel}")
    return here


def validate_kernel(work, wasm):
    """The kernel receipt, and the digest of the proof inputs it stands for."""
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
        raise ValueError("kernel handoff does not match exact input, source or audit")
    return receipt, same_proof(receipt.get("revision"))


def require_fresh(candidate, names):
    for name in names:
        path = candidate / name
        if path.exists() or path.is_symlink():
            raise ValueError(f"stale final handoff output: {name}")


def prepare(work, wasm):
    """Called only after the complete kernel audit in the producer job."""
    candidate = work / "candidate"
    require_fresh(candidate, ("CatCanonicalCat.export", "final-export.json",
                              "nanoda.json", "final-receipt.json", "shards"))
    receipt, inputs = validate_kernel(work, wasm)
    if receipt["revision"] != revision():
        raise ValueError("the kernel audit is from another revision")
    exp = candidate / f"{MODULE}.export"
    counts = {MODULE: receipt["kernel"]["theorems"]}
    print("Exporting the audited final theorem and its dependencies.", flush=True)
    row = nanoda.export_module(MODULE, exp, counts, build_dir=work / "lift")
    if "error" in row or row.get("export_bytes", 0) <= 0:
        raise ValueError(f"final Lean export failed: {row}")
    manifest = dict(revision=receipt["revision"], proof_inputs_sha256=inputs, raw_sha256=replay.DIGEST,
                    export=row, files={name: digest(work / name) for name in FILES})
    path = candidate / "final-export.json"
    json_new(path, manifest)
    print(f"Final kernel audit and export complete ({row['export_bytes']} bytes); "
          "independent proof pending.", flush=True)
    return digest(path)


def accept_export(work, wasm, expected_manifest):
    """On a fresh runner: only the producer's exact export, for this proof and input."""
    candidate = work / "candidate"
    path = candidate / "final-export.json"
    if digest(path) != expected_manifest:
        raise ValueError("final export manifest digest mismatch")
    manifest = json.loads(path.read_text())
    if manifest.get("files") != {name: digest(work / name) for name in FILES}:
        raise ValueError("final handoff file digest mismatch")
    receipt, inputs = validate_kernel(work, wasm)
    exp = candidate / f"{MODULE}.export"
    count = receipt["kernel"]["theorems"]
    row = manifest.get("export")
    # `inputs` comes from git. Manifests before the field existed do not repeat it.
    if not (manifest.get("revision") == receipt["revision"]
            and manifest.get("proof_inputs_sha256", inputs) == inputs
            and manifest.get("raw_sha256") == replay.DIGEST
            and isinstance(row, dict)
            and set(row) == {"module", "namespace_theorems", "export_bytes", "t_export"}
            and row["module"] == MODULE and row["namespace_theorems"] == {MODULE: count}
            and type(row["export_bytes"]) is int
            and row["export_bytes"] == exp.stat().st_size > 0
            and type(row["t_export"]) in (float, int) and row["t_export"] >= 0):
        raise ValueError("invalid final export metadata")
    receipt.update(checker_revision=revision(), proof_inputs_sha256=inputs)
    return receipt, exp, count, manifest["files"][f"candidate/{MODULE}.export"]


def shards(work, wasm, expected_manifest, part):
    """Check one part of the export with Nanoda. No verdict about the whole."""
    out = work / "candidate/shards"
    name = f"part-{part[0]}-of-{part[1]}.json"
    require_fresh(out, (name,))
    receipt, exp, _, export_hash = accept_export(work, wasm, expected_manifest)
    out.mkdir(exist_ok=True)
    rows, failed = nanoda_shards.check(exp, out, part)
    json_new(out / name, dict(export_manifest_sha256=expected_manifest, export_sha256=export_hash,
                              checker_revision=receipt["checker_revision"],
                              part=list(part), unchecked=failed, rows=rows))
    if failed:
        raise ValueError(f"independent replay failed for {len(failed)} declarations: {failed[:20]}")


def finish(work, wasm, expected_manifest):
    """The only place that can write a positive final receipt."""
    candidate = work / "candidate"
    require_fresh(candidate, ("nanoda.json", "final-receipt.json"))
    receipt, exp, count, export_hash = accept_export(work, wasm, expected_manifest)
    results = [json.loads(p.read_text()) for p in sorted((candidate / "shards").glob("*.json"))]
    parts = [r.get("part") for r in results]
    if not parts or sorted(parts) != [[i + 1, len(parts)] for i in range(len(parts))]:
        raise ValueError(f"missing or duplicate parts of the independent replay: {parts}")
    for r in results:
        if not (r.get("export_manifest_sha256") == expected_manifest
                and r.get("export_sha256") == export_hash and r.get("unchecked") == []
                and r.get("checker_revision") == receipt["checker_revision"]):
            raise ValueError("a part of the independent replay failed or used a different export or checker")
    index = verify_shards.Index(exp)
    if index.sha256 != export_hash:
        raise ValueError("the export changed while it was read")
    rows = [nanoda_shards.finish(index, [row for r in results for row in r["rows"]], MODULE)]
    replay.final_independent(rows, count)
    json_new(candidate / "nanoda.json", rows)
    receipt.update(whole_guest_proved=True, nanoda=rows, export_sha256=export_hash,
                   export_manifest_sha256=expected_manifest)
    json_new(candidate / "final-receipt.json", receipt)
    print(json.dumps({**rows[0], "shards": len(rows[0]["shards"])}), flush=True)
    print("Exact canonical default cat theorem and independent replay passed.", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("prepare", "shards", "finish"))
    parser.add_argument("wasm", type=Path)
    parser.add_argument("work", type=Path)
    parser.add_argument("--manifest-sha256")
    parser.add_argument("--part", default="1/1", help="shards only: I/N")
    args = parser.parse_args()
    if args.mode == "prepare":
        if args.manifest_sha256 is not None:
            parser.error("prepare does not accept a manifest digest")
        prepare(args.work.resolve(), args.wasm.resolve())
        return
    if not re.fullmatch(r"[0-9a-f]{64}", args.manifest_sha256 or ""):
        parser.error("a consumer requires the producer's manifest SHA-256")
    if args.mode == "shards":
        part = re.fullmatch(r"([1-9][0-9]*)/([1-9][0-9]*)", args.part)
        if not part or int(part[1]) > int(part[2]):
            parser.error("--part must be I/N with 1 <= I <= N")
        shards(args.work.resolve(), args.wasm.resolve(), args.manifest_sha256, (int(part[1]), int(part[2])))
    else:
        finish(args.work.resolve(), args.wasm.resolve(), args.manifest_sha256)

if __name__ == "__main__":
    main()
