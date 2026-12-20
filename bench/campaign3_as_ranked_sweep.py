#!/usr/bin/env python3
"""Run the proof generator on one frozen, explicitly enumerated development slice."""
import argparse
from collections import Counter
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

from campaign3_frozen import COUNTS, INPUTS, ROOT
from wasm2lean.wasmparse import parse

TOP = Path(__file__).resolve().parents[1]
PROGRAMS = ("as_globals", "as_loops", "as_memory", "as_recursion", "as_sort")
EXPECTED = {"as_globals": 1, "as_loops": 4, "as_memory": 2,
            "as_recursion": 3, "as_sort": 2}
PINNED_MEMORY = {"asc-O0": "4dbfcfd056c81c542255a8e5ab4b57c0f5c698fcb47a9844c8e20b6b0bb358c4",
                 "asc-O3": "75e487df04612f8915ff1a1a4b3260cc7a65d8f83b73d606f45f0e341554a21f"}


def sha(data):
    return hashlib.sha256(data).hexdigest()


def run(cmd, *, env=None, cwd=TOP, check=True):
    return subprocess.run(cmd, check=check, text=True, env=env, cwd=cwd,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("directory", type=Path, help="path for generated source, proof, and result artifacts")
    ap.add_argument("--seconds", type=int, default=20, help="deadline per candidate mapping")
    a = ap.parse_args()
    d = a.directory.resolve()
    d.mkdir(parents=True, exist_ok=True)
    historical = (ROOT / INPUTS["original-dev"] / "results.json").read_bytes()
    candidates = [(task, row) for task in json.loads(historical)["pairs"]
                  if task["family"] == "as" and task["prog"] in PROGRAMS
                  for row in task["pairs"] if row["kind"] == "looping"]
    if Counter(t["prog"] for t, _ in candidates) != EXPECTED:
        raise SystemExit("frozen candidate identities changed")
    ld = d / "SignedLoopRank.lean"
    ld.write_text((TOP / "bench/loop-frozen/SignedLoopRank.lean").read_text())
    lean = str(Path(os.environ["LEAN_BIN"]) / "lean") if os.environ.get("LEAN_BIN") else "lean"
    env = dict(os.environ, LEAN_PATH=f"{TOP}/lean/.lake/build/lib/lean:{d}",
               ELAN_TOOLCHAIN=(TOP / "lean/lean-toolchain").read_text().strip())
    built = run([lean, "-o", str(ld.with_suffix(".olean")), str(ld)], cwd=d, env=env, check=False)
    if built.returncode != 0:
        raise RuntimeError(built.stdout)
    libs, digests, indexes = {}, {}, {}
    for program in PROGRAMS:
        for n in (0, 3):
            ns = program.replace("_", "").title() + f"O{n}"
            wasm = d / f"{program}__asc-O{n}.wasm"
            run([TOP / "tools/node_modules/.bin/asc", TOP / f"bench/src/as/{program}.ts",
                 "-o", wasm, "--runtime", "stub", f"-O{n}", "--initialMemory", "1", "--exportTable"])
            data = wasm.read_bytes()
            module = f"as/{program}/asc-O{n}"
            digests[module] = sha(data)
            if program == "as_memory" and digests[module] != PINNED_MEMORY[f"asc-O{n}"]:
                raise SystemExit(f"{module} differs from its previous pinned artifact")
            decoded = parse(data)
            indexes[module] = {name.decode(): f"f{i}" for name, kind, i in decoded.exports if kind == 0}
            certificate = run([sys.executable, "-m", "wasm2lean", "check", wasm, "--keep-custom",
                               "--expect-input-sha256", digests[module], "-n", ns, "-d", d,
                               "--report", d / f"{ns}.json", "--timeout", "600"], check=False)
            (d / f"{ns}.log").write_text(certificate.stdout)
            libs[module] = d / f"{ns}.lean" if certificate.returncode == 0 else None

    if libs["as/as_loops/asc-O0"] is None:
        raise RuntimeError("the exact binary behind the signed maximum control did not lift")
    boundary = d / "FactBoundary.lean"
    boundary.write_text((TOP / "bench/loop-frozen/FactBoundary.lean").read_text())
    built = run([lean, "-o", str(boundary.with_suffix(".olean")), str(boundary)], cwd=d,
                env=env, check=False)
    (d / "FactBoundary.log").write_text(built.stdout)
    if built.returncode != 0 or "sorryAx" in built.stdout:
        raise RuntimeError(built.stdout)

    def candidate(kind, left, right, lf, rf, name):
        out = d / (name + kind + ".lean")
        record = d / (name + kind + ".json")
        for f in (record, out):
            f.unlink(missing_ok=True)
        opts = ["--ranked"] if kind == "Ranked" else []
        result = run([sys.executable, TOP / "bench/campaign3_lockstep.py", left, right,
                      "--left-function", lf, "--right-function", rf, "--out", out,
                      "--report", record, "--seconds-per-mapping", str(a.seconds),
                      "--lean", lean, *opts], env=env, check=False)
        if not record.is_file():
            raise RuntimeError(result.stdout)
        verdict = json.loads(record.read_text())
        if (result.returncode == 0) != (verdict["status"] in {"proved:kernel", "conditional:kernel"}):
            raise RuntimeError(f"process/report disagreement: {result.stdout}")
        return verdict

    results = []
    for task, row in candidates:
        left_id, right_id, label = task["a"], task["b"], row["label"]
        ident = [left_id, right_id, label, row["kind"]]
        record = dict(identity=ident)
        if not libs[left_id] or not libs[right_id]:
            record["status"] = "open:incomplete exact lifting"
        else:
            left, right = libs[left_id], libs[right_id]
            lf, rf = indexes[left_id][label], indexes[right_id][label]
            name = f"Case{len(results):02}"
            record["exact_lift"] = "proved:kernel"
            record["shared"] = candidate("Shared", left, right, lf, rf, name)
            if record["shared"]["status"] == "proved:kernel":
                record["ranked"] = candidate("Ranked", left, right, lf, rf, name)
            ranked = record.get("ranked", {}).get("status")
            record["status"] = ("proved:kernel:independent-adequate" if ranked == "proved:kernel" else
                                "conditional:kernel:independent-adequate" if ranked == "conditional:kernel" else
                                "proved:kernel:shared-only" if record["shared"]["status"] == "proved:kernel"
                                else "open:lockstep recipe did not establish equivalence")
        print(f"{tuple(ident)}: {record['status']}", flush=True)
        results.append(record)
    if len({tuple(row["identity"]) for row in results}) != len(candidates):
        raise SystemExit("a frozen identity was duplicated or omitted")
    report = dict(cohort="original-dev", historical_report_sha256=sha(historical),
                  full_cohort_looping=COUNTS["original-dev"][1],
                  slice_denominator=len(candidates), not_run_in_full_cohort=COUNTS["original-dev"][1] - len(candidates),
                  compiler=run([TOP / "tools/node_modules/.bin/asc", "--version"]).stdout.strip(),
                  digests=digests, counts=Counter(x["status"] for x in results), outcomes=results,
                  boundary_control="kernel:fact at signed maximum exhausts every budget")
    (d / "sweep.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")


if __name__ == "__main__":
    main()
