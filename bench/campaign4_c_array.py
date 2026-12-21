#!/usr/bin/env python3
"""Check the four original-dev C array loops rebuilt with Lean's Clang.

The source report fixes the set of pairs. Since it did not retain executable
bytes, these are new exact builds. Every generated equivalence theorem covers
all memories and all common initial stack globals, and admits matched traps.
"""
import argparse
import json
import os
from pathlib import Path
import re
import sys
import tempfile

from build import C_CONFIGS, exports_of
from campaign3_as_ranked_sweep import TOP, BASELINE, sha, run
from campaign3_frozen import INPUTS, ROOT
from campaign3_lockstep import OPERAND_REF, checked_axes, raw_invocation, shape
from wasm2lean.wasmparse import parse

PROGRAM = "array_sum"
PINS = {
    "clang-O1": ("ClangO1", "8877392b30296509a77e30453d8afb028a082dab5ac674ddc1a4d0c05f3cfe61"),
    "clang-Os-bulk": ("ClangOs", "e36e287f6760ec62066e14debf6fb974f881a842b431cfde087c59190a5378d6"),
}


def post_test(left, right, ltext, rtext):
    """Pair live header operands in order and canonicalize unused right locals.

    The smaller build reverses the entry test and can leave a spare copy
    of the loaded word in a temporary. An equation proof checks each proposed
    dead operand before the relational induction uses its canonical zero.
    """
    lshape = shape(ltext, left.split(".")[1])
    rshape = shape(rtext, right.split(".")[1])
    le, lh, lp, la, _ = lshape
    re_, rh, rp, ra, _ = rshape
    if not lh or not rh or any(t != "BitVec 32" for _, t in lp + rp):
        raise ValueError("expected word-valued loop frames")

    def raw(elem):
        _, eq, rhs = elem[1].partition("=\n")
        if not eq:
            raise ValueError("expected multiline node equation")
        return rhs

    def live(params, law):
        used = set(OPERAND_REF.findall(raw(law)))
        return [n for n, _ in params if n in used]

    def bind(params):
        return " ".join(f"({n} : {t})" for n, t in params)

    def args(params):
        return " ".join(n for n, _ in params)

    left_live = live(lp, le[lh + ".eq_succ"])
    right_live = live(rp, re_[rh + ".eq_succ"])
    if len(left_live) != len(right_live) or la != ra:
        raise ValueError("different number of used operands")
    mapping = dict(zip(right_live, left_live, strict=True))
    largs = args(lp)
    rargs = " ".join(mapping.get(n, '0#32') for n, _ in rp)
    names = [owner + n for owner, source in [(left, le), (right, re_)]
             for n in source if n.startswith(".n") and n.endswith(".eq")]
    rules = ", ".join(names)
    rt = right + rh
    lt = left + lh
    normal = ""
    norm = ""
    if len(right_live) < len(rp):
        norm = ", canonical"
        canonical = " ".join(n if n in right_live else '0#32' for n, _ in rp)
        normal = f"""
private theorem canonical {{σ : Type}} (host : Host σ) (fuel lf : Nat)
    (mem : Mem) (w : World σ) {bind(rp)} :
    {rt} host fuel lf mem w {args(rp)} =
    {rt} host fuel lf mem w {canonical} := by
  cases lf <;> simp only [{rt}.eq_zero, {rt}.eq_succ]
"""
    header = f"""
open Wasm2Lean
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
namespace CampaignLockstep
attribute [local irreducible] {lt} {rt}
{normal}
private theorem header {{σ : Type}} (host : Host σ) (fuel : Nat) :
    ∀ lf (mem : Mem) (w : World σ) {bind(lp)},
      {lt} host fuel lf mem w {largs} =
      {rt} host fuel lf mem w {rargs} := by
  intro lf
  induction lf with
  | zero => intros; simp only [{lt}.eq_zero, {rt}.eq_zero]
  | succ lf ih =>
    intros
    simp only [{lt}.eq_succ, {rt}.eq_succ, {rules}, ih{norm}]

theorem whole_result_shared_fuel {{σ : Type}} (host : Host σ) (fuel : Nat)
    (mem : Mem) (w : World σ) {bind(la)} :
    {left} host fuel mem w {args(la)} = {right} host fuel mem w {args(la)} := by
  cases fuel with
  | zero => simp only [{left}.eq_zero, {right}.eq_zero]
  | succ fuel =>
    simp only [{left}.eq_succ, {right}.eq_succ, {rules}, header{norm},
      I32.isZero_ofBool, BitVec.sle_eq_not_slt, Bool.cond_not]
#print axioms whole_result_shared_fuel
"""
    lm, li, largs0, ls = raw_invocation(ltext, left)
    rm, ri, rargs0, rs = raw_invocation(rtext, right)
    dec = re.search(r"I32\.isZero \((l\d+) \+ 4294967295#32\)", raw(le[lh + ".eq_succ"]))
    if not dec:
        raise ValueError("no post-tested decrement")
    ctr = dec[1]
    guard = re.search(r"BitVec\.sle ([12])#32 " + ctr + r"\b", raw(le[".n0.eq"]))
    if not guard:
        raise ValueError("expected a positive entry guard")
    start = int(guard[1])
    incoming = "a" + ctr[1:]
    after = " ".join(f"({ctr} + 4294967295#32)" if n == ctr else "_" for n, _ in lp)
    rank = f"""
private theorem dec (x : BitVec 32) (h : 0 < x.toNat) :
    (x + 4294967295#32).toNat = x.toNat - 1 := by
  have one : (1#32).toNat ≤ x.toNat := h
  change (x + -1#32).toNat = _
  rw [BitVec.add_neg_eq_sub, BitVec.toNat_sub_of_le one]
  rfl

private theorem rank_aux {{σ : Type}} (host : Host σ) (fuel : Nat) :
    ∀ lf (mem : Mem) (w : World σ) {bind(lp)},
      0 < {ctr}.toNat → {ctr}.toNat ≤ lf →
      FRes.isOof ({lt} host fuel lf mem w {largs}) = false := by
  intro lf
  induction lf with
  | zero => intros; omega
  | succ lf ih =>
    intro mem w {largs} pos enough
    refine (congrArg (fun z : FRes σ => FRes.isOof z)
      ({lt}.eq_succ host fuel lf mem w {largs})).trans ?_
    cases hs : I32.isZero ({ctr} + 4294967295#32) with
    | true =>
      simp only [hs, Bool.cond_true, {rules}, optK]
      repeat' first | rfl | split
    | false =>
      rw [I32.isZero_eq] at hs
      have nz := BitVec.toNat_pos_of_ne_zero (beq_eq_false_iff_ne.mp hs)
      have step : ({ctr} + 4294967295#32).toNat ≤ lf := by rw [dec _ pos]; omega
      rw [← I32.isZero_eq] at hs
      simp only [hs, Bool.cond_false, {rules}, optK]
      repeat' first | exact ih _ w {after} nz step | rfl | split

theorem whole_result_independent_fuel {{σ : Type}} (host : Host σ) (mem : Mem) (w : World σ)
    {bind(la)} (a b : Nat)
    (ha : {incoming}.toNat + 1 ≤ a) (hb : {incoming}.toNat + 1 ≤ b) :
    {left} host a mem w {args(la)} = {right} host b mem w {args(la)} ∧
    {left} host a mem w {args(la)} ≠ .oof := by
  let q := {incoming}.toNat
  have hn : FRes.isOof ({left} host (q+1) mem w {args(la)}) = false := by
    cases hg : BitVec.sle {start}#32 {incoming} with
    | false =>
      simp only [{left}.eq_succ, {rules}, I32.isZero_ofBool, hg, Bool.not_false, Bool.cond_true, optK]
      repeat' first | rfl | split
    | true =>
      have hmin : {start} ≤ {incoming}.toInt := BitVec.sle_iff_toInt_le.mp hg
      rw [BitVec.toInt_eq_toNat_cond] at hmin
      have hpos : {start} ≤ {incoming}.toNat := by split at hmin <;> omega
      have hd := dec {incoming} (by omega)
      simp only [{left}.eq_succ, {rules}, I32.isZero_ofBool, hg, Bool.not_true, Bool.cond_false, optK]
      repeat' first | rfl | (apply rank_aux <;> (try unfold q) <;> omega) | split
  have done : {left} host (q+1) mem w {args(la)} ≠ .oof := by
    intro he; rw [he] at hn; contradiction
  have stableA := Fuel.invoke_stable host {lm} (q+1) a {li} {largs0} {ls} ha done
  exact ⟨Fuel.equivalent_above host host {lm} {rm} {li} {ri} {largs0} {rargs0} {ls} {rs}
    (fun f => whole_result_shared_fuel host f mem w {args(la)}) (q+1) a b ha hb done,
    fun ho => done (stableA.trans ho)⟩
#print axioms whole_result_independent_fuel
end CampaignLockstep
"""
    return header + rank


def identities():
    report = (ROOT / INPUTS["original-dev"] / "results.json").read_bytes()
    if sha(report) != json.loads(BASELINE.read_text())["historical_report_sha256"]:
        raise ValueError("original development source report changed")
    builds = [f"c/{PROGRAM}/{cfg}" for cfg in PINS]
    rows = [[*builds, p["label"], p["kind"]] for task in json.loads(report)["pairs"]
            if [task["a"], task["b"]] == builds for p in task["pairs"] if p["kind"] == "looping"]
    if sorted(r[2] for r in rows) != ["count_neg", "max_elem", "sum", "sum_sq"]:
        raise ValueError("unexpected development pairs")
    return sha(report), rows


def certify(directory, cfg, tools):
    module, expected = PINS[cfg]
    src = ROOT.parent / "src" / "c" / f"{PROGRAM}.c"
    wasm = directory / f"{PROGRAM}__{cfg}.wasm"
    # Use the registered C flags with the exact compiler and linker shipped
    # with this repository's Lean toolchain. No system compiler fallback.
    with tempfile.TemporaryDirectory(dir=directory) as tmp:
        linker = Path(tmp) / "wasm-ld"
        linker.symlink_to(tools / "ld.lld")
        cmd = C_CONFIGS[cfg](str(src), str(wasm), exports_of(src))
        cmd[0] = tools / "clang"
        run(cmd, env=dict(os.environ, PATH=tmp + os.pathsep + os.environ["PATH"]))
    data = wasm.read_bytes()
    if sha(data) != expected:
        raise ValueError(f"{cfg} output differs from the registered Clang build")
    symbols = {name.decode(): f"f{i}" for name, kind, i in parse(data).exports if kind == 0}
    proc = run([sys.executable, "-m", "wasm2lean", "check", wasm, "--keep-custom",
                "--expect-input-sha256", expected, "-n", module, "-d", directory,
                "--report", directory / f"{module}.json", "--timeout", "600"], check=False,
               env=dict(os.environ, LEAN_BIN=str(tools)))
    (directory / f"{module}.log").write_text(proc.stdout)
    proc.check_returncode()
    return module, (directory / f"{module}.lean").read_text(), symbols


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("directory", type=Path)
    args = ap.parse_args()
    d = args.directory.resolve()
    d.mkdir(parents=True, exist_ok=True)
    report = d / "array-sweep.json"
    report.unlink(missing_ok=True)
    historical, rows = identities()
    if os.environ.get("LEAN_BIN"):
        tools = Path(os.environ["LEAN_BIN"]).resolve()
    else:
        tools = Path(run(["lean", "--print-prefix"], cwd=TOP / "lean").stdout.strip()) / "bin"
    left, right = [certify(d, cfg, tools) for cfg in PINS]
    source = [f"import {left[0]}", f"import {right[0]}"]
    for _, _, label, _ in rows:
        lfun = f"{left[0]}.{left[2][label]}"
        rfun = f"{right[0]}.{right[2][label]}"
        source.extend([f"namespace {label}", post_test(lfun, rfun, left[1], right[1]), f"end {label}"])
    proof = d / "ArrayBundle.lean"
    proof.write_text("\n".join(source) + "\n")
    obj = proof.with_suffix(".olean")
    obj.unlink(missing_ok=True)
    built = run([tools / "lean", "-o", obj.name, proof.name], cwd=d, check=False,
                env=dict(os.environ, LEAN_PATH=f"{TOP}/lean/.lake/build/lib/lean:{d}"))
    (d / "ArrayBundle.log").write_text(built.stdout)
    if built.returncode or "sorryAx" in built.stdout:
        raise RuntimeError(built.stdout[-2000:])
    targets = {}
    for row in rows:
        namespace = row[2] + ".CampaignLockstep"
        for target in ("whole_result_shared_fuel", "whole_result_independent_fuel"):
            axioms = checked_axes(built.stdout, target, namespace=namespace)
            if axioms is None:
                raise ValueError(f"missing or unexpected axiom audit for {namespace}.{target}")
            targets[f"{namespace}.{target}"] = dict(identity=row, axioms=axioms)
    receipt = dict(cohort="original-dev", historical_report_sha256=historical,
                   compiler=run([tools / "clang", "--version"]).stdout.splitlines()[0],
                   digests={f"c/{PROGRAM}/{k}": v[1] for k, v in PINS.items()},
                   pairs=len(rows), bundle_sha256=sha(proof.read_bytes()), targets=targets)
    report.write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n")
    print(f"Lean accepted both fuel scopes for {len(rows)} original-dev C array comparisons")


if __name__ == "__main__":
    main()
