#!/usr/bin/env python3
"""Run the proof generator on one frozen, explicitly enumerated development slice."""
import argparse
from collections import Counter
import hashlib
import json
import os
import re
from pathlib import Path
import subprocess
import sys

from campaign3_frozen import COUNTS, INPUTS, ROOT
from campaign3_lockstep import STANDARD
from wasm2lean.wasmparse import parse

TOP = Path(__file__).resolve().parents[1]
PROGRAMS = ("as_globals", "as_loops", "as_memory", "as_recursion", "as_sort")
EXPECTED = {"as_globals": 1, "as_loops": 4, "as_memory": 2,
            "as_recursion": 3, "as_sort": 2}
BASELINE = TOP / "bench/evidence/campaign3-as-ranked-sweep.json"
# Campaign 4 adds the remaining two original-dev AssemblyScript comparisons.
# The historical report pins pair identities, not byte digests. These digests
# pin the reconstructed modules, built with the same locked asc as the slice.
EXTRA_DIGESTS = {
    "as/as_crc/asc-O0": "222b9d9833cf10c986426f30c32e4e80b25433cb249888c88ce49c892ce63de0",
    "as/as_crc/asc-O3": "ce9b092c11e0749e2b553d52c51f5a9fce396e0ed3852a9df547b4b2d0ceb8ba",
}


def sha(data):
    return hashlib.sha256(data).hexdigest()


def run(cmd, *, env=None, cwd=TOP, check=True):
    return subprocess.run(cmd, check=check, text=True, env=env, cwd=cwd,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)


def compile_bundle(d, results, lean, env):
    """Re-elaborate accepted proofs once under separate names for Nanoda."""
    imports, bodies, targets = {"import FactBoundary"}, [], {}
    for i, record in enumerate(results):
        accepted = record.get("ranked", {}).get("status")
        if accepted not in {"proved:kernel", "conditional:kernel"}:
            continue
        namespace = f"Case{i:02}Ranked"
        lines = (d / (namespace + ".lean")).read_text().splitlines()
        imports.update(line for line in lines if line.startswith("import "))
        bodies.append("namespace " + namespace)
        bodies.extend(line for line in lines if not line.startswith("import "))
        bodies.append("end " + namespace)
        target = namespace + ".CampaignLockstep.whole_result_independent_fuel"
        targets[target] = record["identity"]
    if not targets:
        raise RuntimeError("no independently adequate proofs to replay")
    source = d / "CaseBundle.lean"
    source.write_text("\n".join([*sorted(imports), *bodies, ""]))
    obj = source.with_suffix(".olean")
    obj.unlink(missing_ok=True)
    built = run([lean, "-o", obj.name, source.name], cwd=d, env=env, check=False)
    (d / "CaseBundle.log").write_text(built.stdout)
    if built.returncode or "sorryAx" in built.stdout:
        raise RuntimeError(built.stdout[-2000:])
    for target in targets:
        audit = re.search(r"^'" + re.escape(target) + r"' depends on axioms: \[([^\]]*)\]$",
                          built.stdout, re.M)
        if not audit or not set(map(str.strip, audit[1].split(","))) <= STANDARD:
            raise RuntimeError(f"missing or unexpected axiom audit for {target}")
    return {"sha256": sha(source.read_bytes()), "targets": targets}


def check_regressions(results, *, all_as_dev=False):
    """Prevent success on a smaller proof set or an erased rank condition."""
    expected = {"accumulate", "countDown", "fib", "fillInc", "sum", "isSorted", "insertionSort",
                "fibRec", "gcd", "ack"}
    if all_as_dev:
        expected.update({"adler", "crc32"})
    conditional = {"sumTo", "fact"}
    closed, bounded = set(), set()
    for row in results:
        name = row["identity"][2]
        proof = row.get("ranked", {})
        if proof.get("status") == "proved:kernel" and proof.get("assumptions") == []:
            closed.add(name)
        if (proof.get("status") == "conditional:kernel"
                and proof.get("assumptions") == ["signed inclusive upper bound < INT_MAX"]):
            bounded.add(name)
    if not expected <= closed or not conditional <= bounded or conditional & closed:
        raise RuntimeError(f"ranked regression: missing {expected - closed}, "
                           f"incorrectly classified {conditional - bounded | (conditional & closed)}")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("directory", type=Path, help="path for generated source, proof, and result artifacts")
    ap.add_argument("--seconds", type=int, default=20, help="deadline per candidate mapping")
    ap.add_argument("--all-as-dev", action="store_true",
                    help="include every looping AssemblyScript export in the original development cohort")
    a = ap.parse_args()
    d = a.directory.resolve()
    d.mkdir(parents=True, exist_ok=True)
    historical = (ROOT / INPUTS["original-dev"] / "results.json").read_bytes()
    programs = (*PROGRAMS, "as_crc") if a.all_as_dev else PROGRAMS
    expected = {**EXPECTED, "as_crc": 2} if a.all_as_dev else EXPECTED
    candidates = [(task, row) for task in json.loads(historical)["pairs"]
                  if task["family"] == "as" and (a.all_as_dev or task["prog"] in PROGRAMS)
                  for row in task["pairs"] if row["kind"] == "looping"]
    # Keep original bundle target numbers stable in both modes.
    candidates.sort(key=lambda candidate: candidate[0]["prog"] not in PROGRAMS)
    if Counter(t["prog"] for t, _ in candidates) != expected:
        raise SystemExit("frozen candidate identities changed")
    baseline = json.loads(BASELINE.read_text())
    if sha(historical) != baseline["historical_report_sha256"]:
        raise SystemExit("frozen source report differs from the registered sweep")
    lean = str(Path(os.environ["LEAN_BIN"]) / "lean") if os.environ.get("LEAN_BIN") else "lean"
    env = dict(os.environ, LEAN_PATH=f"{TOP}/lean/.lake/build/lib/lean:{d}",
               ELAN_TOOLCHAIN=(TOP / "lean/lean-toolchain").read_text().strip())
    for name in ("SignedLoopRank", "RecursiveRank"):
        ld = d / (name + ".lean")
        ld.write_text((TOP / "bench/loop-frozen" / ld.name).read_text())
        built = run([lean, "-o", str(ld.with_suffix(".olean")), str(ld)], cwd=d, env=env, check=False)
        if built.returncode != 0:
            raise RuntimeError(built.stdout)
    libs, digests, indexes = {}, {}, {}
    pinned = {**baseline["digests"], **EXTRA_DIGESTS}
    for program in programs:
        for n in (0, 3):
            ns = program.replace("_", "").title() + f"O{n}"
            wasm = d / f"{program}__asc-O{n}.wasm"
            run([TOP / "tools/node_modules/.bin/asc", TOP / f"bench/src/as/{program}.ts",
                 "-o", wasm, "--runtime", "stub", f"-O{n}", "--initialMemory", "1", "--exportTable"])
            data = wasm.read_bytes()
            module = f"as/{program}/asc-O{n}"
            digests[module] = sha(data)
            if digests[module] != pinned[module]:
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
    bundle = compile_bundle(d, results, lean, env)
    report = dict(cohort="original-dev", bundle=bundle, historical_report_sha256=sha(historical),
                  full_cohort_looping=COUNTS["original-dev"][1],
                  slice_denominator=len(candidates), not_run_in_full_cohort=COUNTS["original-dev"][1] - len(candidates),
                  compiler=run([TOP / "tools/node_modules/.bin/asc", "--version"]).stdout.strip(),
                  digests=digests, counts=Counter(x["status"] for x in results), outcomes=results,
                  boundary_control="kernel:fact and sumTo at signed maximum exhaust every budget")
    (d / "sweep.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    check_regressions(results, all_as_dev=a.all_as_dev)


if __name__ == "__main__":
    main()
