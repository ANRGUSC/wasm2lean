#!/usr/bin/env python3
"""Synthesize an exact common-fuel theorem for a single-loop certificate pair.

The proof checker, not shape matching, decides success. The shape filter is
intentionally incomplete. An unresolved pair is not an inequivalence result.
"""
import argparse
from collections import Counter
from heapq import heappop, heappush
from itertools import islice, permutations
import json
from pathlib import Path
import re
import subprocess
import tempfile

STANDARD = {"propext", "Classical.choice", "Quot.sound"}
OPERAND = r"(?:a|l|s|sp|g)\d+"
BINDER = re.compile(r"\((" + OPERAND + r") : ([^()]+)\)")
OPERAND_REF = re.compile(r"\b" + OPERAND + r"\b")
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
    returns = Counter(OPERAND_REF.findall(eqs[header + ".eq_succ"][1]))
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
    le, _, lp, la, lc = lshape
    re_, _, rp, ra, rc = rshape
    if la != ra or len(lp) != len(rp):
        raise ValueError("parameter shapes differ")
    n = len(lp)
    if n > 48:
        raise ValueError("local correspondence search exceeds 48 live operands")
    lt = [ty for _, ty in lp]
    rt = [ty for _, ty in rp]
    if Counter(lt) != Counter(rt):
        raise ValueError("typed live-operand histograms differ")

    # Contents of a split loop body may appear in successor node equations,
    # not in the header itself. The original small exhaustive ranking is
    # kept unchanged; the larger heuristic also looks at those node uses.
    if n > 6:
        if le:
            lc = Counter(x for _, eq in le.values() for x in OPERAND_REF.findall(eq))
        if re_:
            rc = Counter(x for _, eq in re_.values() for x in OPERAND_REF.findall(eq))

    def score(p):
        return (sum(abs(lc[lp[j][0]] - rc[rp[i][0]]) for i, j in enumerate(p)),
                sum(i != j for i, j in enumerate(p)), p)

    if n <= 6:
        candidates = (p for p in permutations(range(n))
                      if all(lt[j] == rt[i] for i, j in enumerate(p)))
        return islice(sorted(candidates, key=score), limit)

    # Monotonic use-count matching in each type class minimizes the first
    # (absolute count-difference) component. It is only a search heuristic:
    # Lean checks the actual equivalence and no candidate is itself evidence.
    best = [None] * n
    for ty in sorted(set(lt)):
        left = sorted((i for i, t in enumerate(lt) if t == ty),
                      key=lambda i: (lc[lp[i][0]], i))
        right = sorted((i for i, t in enumerate(rt) if t == ty),
                       key=lambda i: (rc[rp[i][0]], i))
        for i, j in zip(right, left, strict=True):
            best[i] = j

    def neighborhood():
        pending, seen = [], set()

        def enqueue(p):
            if p not in seen:
                seen.add(p)
                heappush(pending, score(p))

        enqueue(tuple(best))
        if lt == rt:
            enqueue(tuple(range(n)))
        for _ in range(limit):
            if not pending:
                return
            _, _, p = heappop(pending)
            yield p
            for i in range(n):
                for j in range(i + 1, n):
                    if rt[i] == rt[j]:
                        q = list(p)
                        q[i], q[j] = q[j], q[i]
                        enqueue(tuple(q))

    return neighborhood()


def checked_axes(output, theorem="whole_result_shared_fuel"):
    pattern = r"^'CampaignLockstep\." + re.escape(theorem) + r"' depends on axioms: \[([^\]]*)\]$"
    axes = re.search(pattern, output, re.M)
    if not axes:
        return None
    names = sorted(x.strip() for x in axes[1].split(",") if x.strip())
    return names if set(names) <= STANDARD else None


def raw_invocation(text, full_name):
    module, f = full_name.split(".")
    match = re.search(r"^def " + re.escape(f) + r" [^\n]+ :=\n  invoke host fuel module "
                      r"(\d+) (\[[^\n]*?\]) (⟨mem, \[[^\n]*?\], w⟩)\s*$", text, re.M)
    if not match:
        raise ValueError("function entry does not expose an exact invocation")
    index, args, store = match.groups()
    return module + ".module", index, args, store


def countdown_ranked_proof(shared_source, left, right, ltext, rtext, lshape):
    """Propose a non-wrapping unsigned decrement rank; Lean checks every edge."""
    eqs, header_name, params, entries, _ = lshape
    eq = eqs[header_name + ".eq_succ"][1]
    match = re.search(r"I32\.isZero \(I32\.ofBool \((l\d+) == 0#32\)\)", eq)
    if not match:
        raise ValueError("no supported signed or unsigned countdown guard")
    counter = match[1]
    incoming = "a" + counter[1:]
    if (counter, "BitVec 32") not in params or (incoming, "BitVec 32") not in entries:
        raise ValueError("countdown counter is not a supported incoming word")
    lm, li, la, ls = raw_invocation(ltext, left)
    rm, ri, ra, rs = raw_invocation(rtext, right)
    header = left + header_name
    bind = lambda pp: " ".join(f"({n} : {t})" for n, t in pp)
    args = lambda pp: " ".join(n for n, _ in pp)
    nodes = [left + name[:-3] for name in eqs if name.startswith(".n") and name.endswith(".eq")]
    rules = ", ".join(n + ".eq" for n in nodes)
    opaque = " ".join([header] + nodes)
    after = " ".join(f"({counter} - 1#32)" if n == counter else "_" for n, _ in params)
    newline_rules = ", " + rules if rules else ""
    script = shared_source + f"""
namespace CampaignLockstep
set_option linter.unusedSimpArgs false
attribute [local irreducible] {opaque}

private theorem countdown_aux {{σ : Type}} (host : Host σ) (fuel : Nat) :
    ∀ lf (mem : Mem) (w : World σ) {bind(params)},
      {counter}.toNat < lf →
      FRes.isOof ({header} host fuel lf mem w {args(params)}) = false := by
  intro lf
  induction lf with
  | zero => intros; omega
  | succ lf ih =>
    intro mem w {args(params)} bound
    refine (congrArg (fun z : FRes σ => FRes.isOof z)
      ({header}.eq_succ host fuel lf mem w {args(params)})).trans ?_
    cases hs : ({counter} == 0#32) with
    | true =>
      simp only [I32.isZero_ofBool, hs, Bool.not_true, Bool.cond_false{newline_rules}, FRes.isOof]
    | false =>
      have nz : {counter} ≠ 0#32 := beq_eq_false_iff_ne.mp hs
      have one : (1#32).toNat ≤ {counter}.toNat := by
        change 1 ≤ {counter}.toNat
        by_cases h0 : {counter}.toNat = 0
        · exact False.elim (nz (BitVec.eq_of_toNat_eq (by simpa using h0)))
        · omega
      have smaller : ({counter} - 1#32).toNat < lf := by
        rw [BitVec.toNat_sub_of_le one]
        have hpos : 1 ≤ {counter}.toNat := one
        change {counter}.toNat - 1 < lf
        omega
      simp only [I32.isZero_ofBool, hs, Bool.not_false, Bool.cond_true{newline_rules}]
      exact ih _ w {after} smaller

/-- Whole-result equivalence at independently adequate fuel for an unsigned
counts-to-zero loop, including no fuel exhaustion at these bounds. -/
theorem whole_result_independent_fuel {{σ : Type}} (host : Host σ) (mem : Mem) (w : World σ)
    {bind(entries)} (a b : Nat)
    (ha : {incoming}.toNat + 2 ≤ a) (hb : {incoming}.toNat + 2 ≤ b) :
    {left} host a mem w {args(entries)} = {right} host b mem w {args(entries)} ∧
    {left} host a mem w {args(entries)} ≠ .oof := by
  let q := {incoming}.toNat + 1
  have hn : FRes.isOof ({left} host (q+1) mem w {args(entries)}) = false := by
    simp only [{left}.eq_succ{newline_rules}]
    apply countdown_aux
    dsimp only [q]
    omega
  have done : {left} host (q+1) mem w {args(entries)} ≠ .oof := by
    intro he
    rw [he] at hn
    contradiction
  have stableA := Fuel.invoke_stable host {lm} (q+1) a {li} {la} {ls} ha done
  exact ⟨Fuel.equivalent_above host host {lm} {rm} {li} {ri} {la} {ra} {ls} {rs}
    (fun f => whole_result_shared_fuel host f mem w {args(entries)}) (q+1) a b ha hb done,
    fun ho => done (stableA.trans ho)⟩

#print axioms whole_result_independent_fuel
end CampaignLockstep
"""
    return script, []


def ranked_proof(shared_source, left, right, ltext, rtext, lshape):
    """Emit a signed unit-increment ranking proof, not a guessed certificate.

    The schema only proposes a signed rank: the generated proof has to check
    the guard, back edge, entry and all memory outcomes in Lean. Any other
    control shape is outside this recipe until another proof is implemented.
    """
    eqs, header_name, params, entries, _ = lshape
    match = re.search(r"BitVec\.(slt|sle) (l\d+) (l\d+)", eqs[header_name + ".eq_succ"][1])
    if not match:
        return countdown_ranked_proof(shared_source, left, right, ltext, rtext, lshape)
    guard, counter, limit = match.groups()
    inclusive = guard == "sle"
    rank = "inclusiveRank" if inclusive else "rank"
    decrease = "inclusive_down" if inclusive else "rank_down"

    incoming_limit = "a" + limit[1:]
    if ((counter, "BitVec 32") not in params or (limit, "BitVec 32") not in params
            or (incoming_limit, "BitVec 32") not in entries or counter == limit):
        raise ValueError("rank guard operands are not supported")
    lm, li, la, ls = raw_invocation(ltext, left)
    rm, ri, ra, rs = raw_invocation(rtext, right)
    header = left + header_name
    bind = lambda pp: " ".join(f"({name} : {ty})" for name, ty in pp)
    args = lambda pp: " ".join(name for name, _ in pp)
    all_nodes = [left + eq[:-3] for eq in eqs if eq.startswith(".n") and eq.endswith(".eq")]
    stable_rules = ", ".join(node + ".eq" for node in all_nodes)
    hypothesis = f" (nonWrapping : {limit}.toInt < 2147483647) →" if inclusive else ""
    hyp_intro = " nonWrapping" if inclusive else ""
    top_hyp = f" (nonWrapping : {incoming_limit}.toInt < 2147483647)" if inclusive else ""
    decrease_hyp = " nonWrapping" if inclusive else ""
    opaque = " ".join([header] + all_nodes)
    next_args = " ".join(
        limit if n == limit else f"({counter} + 1#32)" if n == counter else "_"
        for n, _ in params)
    close = f"first | exact ih _ w {next_args}{hyp_intro} next_rank | rfl"
    for _ in range(4):
        close = f"first | exact ih _ w {next_args}{hyp_intro} next_rank | rfl | (split <;> ({close}))"
    share = shared_source.replace("open Wasm2Lean\n", "import SignedLoopRank\nopen Wasm2Lean\n", 1)
    source = share+f"""
namespace CampaignLockstep
set_option linter.unusedSimpArgs false
attribute [local irreducible] {opaque}

private theorem rank_aux {{σ : Type}} (host : Host σ) (fuel : Nat) :
    ∀ lf (mem : Mem) (w : World σ) {bind(params)},
     {hypothesis} SignedLoopRank.{rank} {limit} {counter} < lf →
      FRes.isOof ({header} host fuel lf mem w {args(params)}) = false := by
  intro lf
  induction lf with
  | zero => intros; omega
  | succ lf ih =>
    intro mem w {args(params)}{hyp_intro} enough
    refine (congrArg (fun z : FRes σ => FRes.isOof z)
      ({header}.eq_succ host fuel lf mem w {args(params)})).trans ?_
    cases hs : BitVec.{guard} {counter} {limit} with
    | false =>
      simp only [I32.isZero_ofBool, hs, Bool.not_false, Bool.cond_true, {stable_rules}, FRes.isOof]
    | true =>
      simp only [I32.isZero_ofBool, hs, Bool.not_true, Bool.cond_false, {stable_rules}, optK, Bool.cond_eq_ite, Bool.false_eq_true, ite_true, ite_false]
      have next_rank : SignedLoopRank.{rank} {limit} ({counter} + 1#32) < lf :=
        Nat.lt_of_lt_of_le (SignedLoopRank.{decrease} {limit} {counter}{decrease_hyp} hs)
          (Nat.le_of_lt_succ enough)
      {close}

/-- Exact whole-result equivalence on independent adequate budgets.
    The fuel bound does not assert successful return: a trap is also a result. -/
theorem whole_result_independent_fuel {{σ : Type}} (host : Host σ) (mem : Mem) (w : World σ)
    {bind(entries)}{top_hyp} (a b : Nat)
    (ha : {incoming_limit}.toInt.toNat + 2 ≤ a) (hb : {incoming_limit}.toInt.toNat + 2 ≤ b) :
    {left} host a mem w {args(entries)} = {right} host b mem w {args(entries)} ∧
    {left} host a mem w {args(entries)} ≠ .oof := by
  let q := {incoming_limit}.toInt.toNat + 1
  have hn : FRes.isOof ({left} host (q+1) mem w {args(entries)}) = false := by
    simp only [{left}.eq_succ, {stable_rules}]
    apply rank_aux
    all_goals first | exact nonWrapping | (simp [q, SignedLoopRank.{rank}] <;> omega)
  have done : {left} host (q+1) mem w {args(entries)} ≠ .oof := by
    intro he; rw [he] at hn; contradiction
  have stableA := Fuel.invoke_stable host {lm} (q+1) a {li} {la} {ls} ha done
  exact ⟨Fuel.equivalent_above host host {lm} {rm} {li} {ri} {la} {ra} {ls} {rs}
    (fun f => whole_result_shared_fuel host f mem w {args(entries)}) (q+1) a b ha hb done,
    fun ho => done (stableA.trans ho)⟩

#print axioms whole_result_independent_fuel
end CampaignLockstep
"""
    return source, (["signed inclusive upper bound < INT_MAX"] if inclusive else []) 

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
    ap.add_argument("--ranked", action="store_true",
                    help="also require a separate fully checked independent-fuel theorem")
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
    report = {"status": "unresolved", "variant": ("whole-result-independent-adequate-fuel"
              if a.ranked else "whole-result-shared-fuel"), "attempts": 0}
    try:
        for path, f in [(a.left, a.left_function), (a.right, a.right_function)]:
            if not re.fullmatch(r"f\d+", f) or not path.stem.isidentifier():
                raise ValueError("expected simple certified module and generated function names")
        ltext, rtext = a.left.read_text(), a.right.read_text()
        lshape, rshape = shape(ltext, a.left_function), shape(rtext, a.right_function)
        left, right = f"{a.left.stem}.{a.left_function}", f"{a.right.stem}.{a.right_function}"
        for mapping in align(lshape, rshape, a.max_mappings):
            report["attempts"] += 1
            source = proof(left, right, lshape, rshape, mapping)
            target = "whole_result_shared_fuel"
            rank_conditions = []
            if a.ranked:
                source, rank_conditions = ranked_proof(source, left, right, ltext, rtext, lshape)
                target = "whole_result_independent_fuel"
            with tempfile.NamedTemporaryFile(mode="w+", dir=a.out.parent, suffix=".lean", prefix="Lockstep") as trial:
                trial.write(source)
                trial.flush()
                try:
                    p = subprocess.run([a.lean, Path(trial.name).name], cwd=a.out.parent,
                                       capture_output=True, text=True, timeout=a.seconds_per_mapping)
                except subprocess.TimeoutExpired:
                    continue
            axioms = checked_axes(p.stdout, target) if p.returncode == 0 else None
            if axioms is not None:
                a.out.write_text(source)
                report.update(status="conditional:kernel" if rank_conditions else "proved:kernel",
                              mapping=mapping, axioms=axioms, assumptions=rank_conditions)
                break
    except ValueError as e:
        report["reason"] = str(e)
    a.report.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report))
    return 0 if report["status"] in {"proved:kernel", "conditional:kernel"} else 1


if __name__ == "__main__":
    raise SystemExit(main())
