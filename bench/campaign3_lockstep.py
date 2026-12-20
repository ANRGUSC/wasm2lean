#!/usr/bin/env python3
"""Synthesize an exact common-fuel theorem for a single-loop certificate pair.

The proof checker, not shape matching, decides success. The shape filter is
intentionally incomplete. An unresolved pair is not an inequivalence result.
"""
import argparse
from collections import Counter
from itertools import islice, permutations
import json
from pathlib import Path
import re
import subprocess
import tempfile

STANDARD = {"propext", "Classical.choice", "Quot.sound"}
BINDER = re.compile(r"\(((?:a|l)\d+|sp\d+|g\d+) : ([^()]+)\)")
HEADER = re.compile(r"^theorem (f\d+(?:\.n\d+)?\.(?:eq|eq_zero|eq_succ)) ([^\n]*) :\n(.*?)\s*:= by ",
                    re.M | re.S)


def equations(source, function):
    # Restrict the declaration header to one line. The equality itself may wrap.
    return {name[len(function):]: (sig, equality) for name, sig, equality in HEADER.findall(source)
            if name.startswith(function + ".")}


def shape(source, function):
    eqs = equations(source, function)
    headers = [n[:-8] for n in eqs if n.endswith(".eq_zero") and n != ".eq_zero"]
    if len(headers) != 1 or not {".eq_zero", ".eq_succ"}.issubset(eqs):
        raise ValueError("not a single certified loop header")
    header, = headers
    if header + '.eq_succ' not in eqs:
        raise ValueError('loop header has no successor equation')
    params = BINDER.findall(eqs[header + ".eq_zero"][0])
    entry = BINDER.findall(eqs[".eq_zero"][0])
    for suffix, (sig, equality) in eqs.items():
        if suffix not in {".eq_zero", ".eq_succ", header + ".eq_zero", header + ".eq_succ"}:
            if not suffix.endswith(".eq") or not suffix.startswith(".n"):
                raise ValueError("unexpected node equation")
        # A same-fuel theorem about this function alone cannot relate other module calls.
        others = set(re.findall(r"(?<![\w.])f\d+(?=\.|\s)", equality)) - {function}
        if others:
            raise ValueError("another generated function needs a separate relation")
        # Account for every explicitly typed operand, not just the recognized indices.
        expected = {"host", "fuel", "lf0", "mem", "w"} | {n for n, _ in BINDER.findall(sig)}
        actual = set(re.findall(r"\(([A-Za-z0-9_]+) : ", sig))
        if not actual <= expected or "(mem : Mem)" not in sig or "(w : World σ)" not in sig:
            raise ValueError("unrecognized equation parameters")
    returns = Counter(re.findall(r"\b(?:a|l|sp|g)\d+\b", eqs[header + ".eq_succ"][1]))
    return eqs, header, params, entry, returns


def proof(left, right, lshape, rshape, permutation):
    le, lh, lp, la, _ = lshape
    re_, rh, rp, ra, _ = rshape
    if la != ra or [lp[i][1] for i in permutation] != [ty for _, ty in rp]:
        raise ValueError("cannot align typed parameters")
    imports = "\n".join(f"import {item.split('.')[0]}" for item in (left, right))
    binders = lambda params: " ".join(f"({n} : {ty})" for n, ty in params)
    args = lambda params: " ".join(n for n, _ in params)
    rules = ", ".join(owner + n for owner, source in [(left, le), (right, re_)]
                      for n in source if n.startswith(".n") and n.endswith(".eq"))
    rules = ", " + rules if rules else ""
    return f"""{imports}
open Wasm2Lean
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
namespace CampaignLockstep
private theorem header {{σ : Type}} (host : Host σ) (fuel : Nat) :
  ∀ (lf : Nat) (mem : Mem) (w : World σ) {binders(lp)},
    {left}{lh} host fuel lf mem w {args(lp)} =
    {right}{rh} host fuel lf mem w {args([lp[i] for i in permutation])} := by
  intro lf
  induction lf with
  | zero => intros; simp only [{left}{lh}.eq_zero, {right}{rh}.eq_zero]
  | succ lf ih =>
    intros
    simp only [{left}{lh}.eq_succ, {right}{rh}.eq_succ{rules}, ih]

/-- Whole-result equality at shared fuel, not independent-fuel equivalence. -/
theorem whole_result_shared_fuel {{σ : Type}} (host : Host σ) (fuel : Nat)
    (mem : Mem) (w : World σ) {binders(la)} :
    {left} host fuel mem w {args(la)} = {right} host fuel mem w {args(la)} := by
  cases fuel with
  | zero => simp only [{left}.eq_zero, {right}.eq_zero]
  | succ fuel => simp only [{left}.eq_succ, {right}.eq_succ{rules}, header]
end CampaignLockstep
#print axioms CampaignLockstep.whole_result_shared_fuel
"""


def align(lshape, rshape, limit):
    _, _, lp, la, lc = lshape
    _, _, rp, ra, rc = rshape
    if la != ra or len(lp) != len(rp):
        raise ValueError("parameter shapes differ")
    n = len(lp)
    if n > 6:
        raise ValueError("local correspondence search exceeds six live operands")
    candidates = (p for p in permutations(range(n))
                  if all(lp[j][1] == rp[i][1] for i, j in enumerate(p)))
    def score(p):
        return (sum(abs(lc[lp[j][0]] - rc[rp[i][0]]) for i, j in enumerate(p)),
                sum(i != j for i, j in enumerate(p)), p)
    return islice(sorted(candidates, key=score), limit)


def checked_axes(output):
    pattern = r"^'CampaignLockstep\.whole_result_shared_fuel' depends on axioms: \[([^\]]*)\]$"
    axes = re.search(pattern, output, re.M)
    if not axes:
        return None
    names = sorted(x.strip() for x in axes[1].split(",") if x.strip())
    return names if set(names) <= STANDARD else None


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("left", type=Path)
    ap.add_argument("right", type=Path)
    ap.add_argument("--left-function", required=True)
    ap.add_argument("--right-function", required=True)
    ap.add_argument("--out", type=Path, required=True, help="Lean file in the directory of the certified lifts")
    ap.add_argument("--report", type=Path, required=True)
    ap.add_argument("--lean", default="lean")
    ap.add_argument("--max-mappings", type=int, default=8, choices=range(1, 25))
    ap.add_argument("--seconds-per-mapping", type=int, default=30)
    a = ap.parse_args()
    if ({a.out.resolve(), a.out.with_suffix(".olean").resolve(), a.report.resolve()}
            & {a.left.resolve(), a.right.resolve()}):
        ap.error("output and report must not replace an input certificate")
    if a.report.resolve() in {a.out.resolve(), a.out.with_suffix(".olean").resolve()}:
        ap.error("the report must be distinct from proof files")
    if a.seconds_per_mapping <= 0:
        ap.error("time per mapping must be positive")
    a.out.unlink(missing_ok=True)
    a.out.with_suffix(".olean").unlink(missing_ok=True)
    report = {"status": "unresolved", "variant": "whole-result-shared-fuel", "attempts": 0}
    try:
        for path, f in [(a.left, a.left_function), (a.right, a.right_function)]:
            if not re.fullmatch(r"f\d+", f) or not path.stem.isidentifier():
                raise ValueError("expected simple certified module and generated function names")
        lshape, rshape = shape(a.left.read_text(), a.left_function), shape(a.right.read_text(), a.right_function)
        left, right = f"{a.left.stem}.{a.left_function}", f"{a.right.stem}.{a.right_function}"
        for mapping in align(lshape, rshape, a.max_mappings):
            report["attempts"] += 1
            source = proof(left, right, lshape, rshape, mapping)
            with tempfile.NamedTemporaryFile(mode="w+", dir=a.out.parent, suffix=".lean", prefix="Lockstep") as trial:
                trial.write(source)
                trial.flush()
                try:
                    p = subprocess.run([a.lean, Path(trial.name).name], cwd=a.out.parent,
                                       capture_output=True, text=True, timeout=a.seconds_per_mapping)
                except subprocess.TimeoutExpired:
                    continue
            axioms = checked_axes(p.stdout) if p.returncode == 0 else None
            if axioms is not None:
                a.out.write_text(source)
                report.update(status="proved:kernel", mapping=mapping, axioms=axioms)
                break
    except ValueError as e:
        report["reason"] = str(e)
    a.report.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report))
    return 0 if report["status"] == "proved:kernel" else 1


if __name__ == "__main__":
    raise SystemExit(main())
