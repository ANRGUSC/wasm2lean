#!/usr/bin/env python3
"""Synthesize exact shared or independently adequate fuel loop proofs.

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


def callees(eqs, function):
    return sorted({name for _, body in eqs.values()
                   for name in re.findall(r"(?<![\w.])f\d+(?=\.|\s)", body)} - {function})


def leaf_rules(owner, eqs):
    module, function = owner.split(".")
    calls = callees(eqs, function)
    if not calls:
        return []
    return [f"{module}.{f}.{law}" for f in calls for law in ("eq_succ", "n0.eq")] + [
        "callRetK", "decodeTuple", "decodeVal"]


def loop_headers(eqs):
    return sorted((name[:-8] for name in eqs if name.startswith(".n") and name.endswith(".eq_zero")),
                  key=lambda h: eqs[h + ".eq_zero"][0].count("(lf"))


def shape(source, function):
    eqs = equations(source, function)
    headers = loop_headers(eqs)
    if len(headers) > 2 or not {".eq_zero", ".eq_succ"}.issubset(eqs):
        raise ValueError("expected recursion or at most two loop headers")
    # In direct recursion the entry is itself the induction point. Require
    # an actual self call in a node RHS; a loop-free body is not a target.
    header = headers[0] if headers else ""
    if not header and not any(
            name.endswith(".eq") and re.search(r"\b" + re.escape(function) + r" host fuel ", eq)
            for name, (_, eq) in eqs.items()):
        raise ValueError("no loop header or direct recursion")
    if any(h + '.eq_succ' not in eqs for h in headers):
        raise ValueError('loop header has no successor equation')
    params = BINDER.findall(eqs[header + ".eq_zero"][0])
    if len(headers) == 2:
        inner = headers[1]
        if ("(lf0 : Nat)" in eqs[header + ".eq_zero"][0]
                or "(lf0 : Nat)" not in eqs[inner + ".eq_zero"][0]
                or "(lf1 : Nat)" not in eqs[inner + ".eq_succ"][0]
                or BINDER.findall(eqs[inner + ".eq_zero"][0]) != params
                or callees(eqs, function)):
            raise ValueError("expected nested loops with a common local frame and no calls")
    entry = BINDER.findall(eqs[".eq_zero"][0])
    # A one-block leaf may disappear under inlining. Its exact successor
    # equation is usable only at positive call fuel, handled in proof().
    for other in callees(eqs, function):
        leaf = equations(source, other)
        if (not header or set(leaf) != {".eq_succ", ".eq_zero", ".n0.eq"}
                or "callRetK" in leaf[".n0.eq"][1] or callees(leaf, other)):
            raise ValueError("another generated function needs a separate relation")
    laws = {prefix + law for prefix in ["", *headers] for law in (".eq_zero", ".eq_succ")}
    for suffix, (sig, _) in eqs.items():
        if suffix not in laws:
            if not suffix.endswith(".eq") or not suffix.startswith(".n"):
                raise ValueError("unexpected node equation")
        # Account for every explicitly typed operand, not just the recognized indices.
        expected = {"host", "fuel", "lf0", "mem", "w"} | {n for n, _ in BINDER.findall(sig)}
        if len(headers) == 2:
            expected.add("lf1")
        actual = set(re.findall(r"\(([A-Za-z0-9_]+) : ", sig))
        if not actual <= expected or "(mem : Mem)" not in sig or "(w : World σ)" not in sig:
            raise ValueError("unrecognized equation parameters")
    returns = Counter(OPERAND_REF.findall(eqs[header + ".eq_succ"][1]))
    if len(headers) == 2:
        returns.update(OPERAND_REF.findall(eqs[headers[1] + ".eq_succ"][1]))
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
    if not lh or not rh:
        if lh != rh:
            raise ValueError("cannot align recursion with an explicit loop")
        return f"""{imports}
open Wasm2Lean
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
namespace CampaignLockstep
attribute [local irreducible] {left} {right}
theorem whole_result_shared_fuel {{σ : Type}} (host : Host σ) :
    ∀ fuel (mem : Mem) (w : World σ) {binders(la)},
    {left} host fuel mem w {args(la)} = {right} host fuel mem w {args(la)} := by
  intro fuel
  induction fuel with
  | zero => intros; simp only [{left}.eq_zero, {right}.eq_zero]
  | succ fuel ih =>
    intros
    simp only [{left}.eq_succ, {right}.eq_succ{rules}, ih, I32.isZero_ofBool, Bool.cond_not]
    all_goals simp only [I32.isZero, sealv_eq]
end CampaignLockstep
#print axioms CampaignLockstep.whole_result_shared_fuel
"""
    lhs, rhs = loop_headers(le), loop_headers(re_)
    if len(lhs) != len(rhs):
        raise ValueError("loop depths differ")
    nested = inner_rule = ""
    if len(lhs) == 2:
        li, ri = left + lhs[1], right + rhs[1]
        nested = f"""    have inner : ∀ (k : Nat) (mem : Mem) (w : World σ) {binders(lp)},
        {li} host fuel lf k mem w {args(lp)} =
        {ri} host fuel lf k mem w {args([lp[i] for i in permutation])} := by
      intro k
      induction k with
      | zero => intros; simp only [{li}.eq_zero, {ri}.eq_zero]
      | succ k step =>
        intros
        simp only [{li}.eq_succ, {ri}.eq_succ{rules}, step, ih, bne_guard, BitVec.add_comm,
          BitVec.and_comm, BitVec.xor_comm]
"""
        inner_rule = ", inner"
    leaves = leaf_rules(left, le) + leaf_rules(right, re_)
    loop_fuel = "(fuel + 1)" if leaves else "fuel"
    split = "cases fuel <;> " if leaves else ""
    if leaves:
        rules += ", " + ", ".join(dict.fromkeys(leaves))
        rules += f", {left}{lh}.eq_zero, {right}{rh}.eq_zero"
    return f"""{imports}
open Wasm2Lean
set_option linter.unusedSimpArgs false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
namespace CampaignLockstep
private theorem bne_guard (x : BitVec 32) :
    I32.isZero (I32.ofBool (x != 0#32)) = I32.isZero x := by
  rw [I32.isZero_ofBool]
  simp only [I32.isZero, sealv_eq, bne, Bool.not_not]

private theorem header {{σ : Type}} (host : Host σ) (fuel : Nat) :
  ∀ (lf : Nat) (mem : Mem) (w : World σ) {binders(lp)},
    {left}{lh} host {loop_fuel} lf mem w {args(lp)} =
    {right}{rh} host {loop_fuel} lf mem w {args([lp[i] for i in permutation])} := by
  intro lf
  induction lf with
  | zero => intros; simp only [{left}{lh}.eq_zero, {right}{rh}.eq_zero]
  | succ lf ih =>
{nested}    intros
    simp only [{left}{lh}.eq_succ, {right}{rh}.eq_succ{rules}, ih{inner_rule}, bne_guard, BitVec.add_comm]

/-- Whole-result equality at shared fuel, not independent-fuel equivalence. -/
theorem whole_result_shared_fuel {{σ : Type}} (host : Host σ) (fuel : Nat)
    (mem : Mem) (w : World σ) {binders(la)} :
    {left} host fuel mem w {args(la)} = {right} host fuel mem w {args(la)} := by
  cases fuel with
  | zero => simp only [{left}.eq_zero, {right}.eq_zero]
  | succ fuel => {split}simp only [{left}.eq_succ, {right}.eq_succ{rules}, header]
end CampaignLockstep
#print axioms CampaignLockstep.whole_result_shared_fuel
"""


def align(lshape, rshape, limit):
    le, _, lp, la, lc = lshape
    re_, _, rp, ra, rc = rshape
    if la != ra or len(lp) < len(rp):
        raise ValueError("parameter shapes differ")
    if not lshape[1] or not rshape[1]:
        if lshape[1] != rshape[1]:
            raise ValueError("cannot align recursion with an explicit loop")
        return iter([tuple(range(len(lp)))])
    n = len(lp)
    if n > 48:
        raise ValueError("local correspondence search exceeds 48 live operands")
    lt = [ty for _, ty in lp]
    rt = [ty for _, ty in rp]
    # Loop-local temporaries sometimes disappear after optimization. An
    # injection leaves unmatched left operands universally quantified in
    # the induction hypothesis. Lean must prove they cannot affect the
    # matched back edge, return, or trap. Entry parameters still match 1:1.
    if n != len(rp) and n > 6:
        raise ValueError("unequal-width search limited to six operands")
    if Counter(rt) - Counter(lt):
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
        candidates = (p for p in permutations(range(n), len(rp))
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


def checked_axes(output, theorem="whole_result_shared_fuel", *, namespace="CampaignLockstep"):
    pattern = r"^'" + re.escape(namespace + "." + theorem) + r"' depends on axioms: \[([^\]]*)\]$"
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
    match = re.search(r"I32\.isZero \(I32\.ofBool \((l\d+) (==|!=) 0#32\)\)", eq)
    signed = re.search(r"I32\.isZero \(I32\.ofBool \(BitVec\.slt 0#32 (l\d+)\)\)", eq)
    if signed:
        counter = signed[1]
        test = f"BitVec.slt 0#32 {counter}"
        nonzero = "by intro h; rw [h] at hs; contradiction"
        stop, step = "false", "true"
        stop_rules = "I32.isZero_ofBool, hs, Bool.not_false, Bool.cond_true"
        step_rules = "I32.isZero_ofBool, hs, Bool.not_true, Bool.cond_false"
    elif match:
        counter = match[1]
        test = f"({counter} == 0#32)"
        nonzero = "beq_eq_false_iff_ne.mp hs"
        stop, step = "true", "false"
        if match[2] == "!=":
            stop_rules = "I32.isZero_ofBool, bne, hs, Bool.not_true, Bool.not_false, Bool.cond_true"
            step_rules = "I32.isZero_ofBool, bne, hs, Bool.not_true, Bool.not_false, Bool.cond_false"
        else:
            stop_rules = "I32.isZero_ofBool, hs, Bool.not_true, Bool.cond_false"
            step_rules = "I32.isZero_ofBool, hs, Bool.not_false, Bool.cond_true"
    else:
        raise ValueError("no supported signed or unsigned countdown guard")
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
    cases hs : {test} with
    | {stop} =>
      simp only [{stop_rules}{newline_rules}, FRes.isOof]
    | {step} =>
      have nz : {counter} ≠ 0#32 := {nonzero}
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
      simp only [{step_rules}{newline_rules}]
      exact ih _ w {after} smaller

/-- Whole-result equivalence at independently adequate fuel for a
decrementing loop, including no fuel exhaustion at these bounds. -/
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


def recursive_ranked_proof(shared, left, right, ltext, rtext, lshape):
    """Rank self calls in the lifted equations, including calls in continuations."""
    eqs, _, _, entries, _ = lshape
    if entries == [("a0", "BitVec 32")]:
        rank = "a0.toNat"
    elif entries == [("a0", "BitVec 32"), ("a1", "BitVec 32")]:
        # Euclidean remainder descends on the second operand alone. In
        # nested recursion the continuation may use any returned word.
        remainder = any(" % " in body for _, body in eqs.values())
        rank = "a1.toNat" if remainder else "a0.toNat * 4294967296 + a1.toNat"
    else:
        raise ValueError("recursive ranking requires one or two i32 arguments")
    lm, li, la, ls = raw_invocation(ltext, left)
    rm, ri, ra, rs = raw_invocation(rtext, right)
    args = " ".join(n for n, _ in entries)
    rules = ", ".join(left + k for k in eqs if k.endswith(".eq"))
    return "import RecursiveRank\n" + shared + f"""
namespace CampaignLockstep
open RecursiveRank
private theorem adequate {{σ : Type}} (host : Host σ) :
    ∀ fuel (mem : Mem) (w : World σ) ({args} : BitVec 32),
     {rank} < fuel → {left} host fuel mem w {args} ≠ .oof := by
  intro fuel
  induction fuel with
  | zero => intros; exact False.elim (Nat.not_lt_zero _ (by assumption))
  | succ fuel ih =>
    intro mem w {args} enough
    simp only [{left}.eq_succ, {rules}, I32.isZero_ofBool, Bool.cond_not]
    simp only [I32.isZero, sealv_eq, Bool.cond_eq_ite, beq_iff_eq]
    repeat' first
      | split
      | (apply through_call; case' hk => intro vs m gs world)
      | (apply ih; apply Nat.lt_of_lt_of_le _ (Nat.le_of_lt_succ enough)
         first
         | with_reducible apply rem_down; assumption
         | with_reducible apply signed_down <;> first | assumption | decide
         | with_reducible apply lex_left; assumption
         | with_reducible apply lex_right; assumption)
      | (intro bad; contradiction)

theorem whole_result_independent_fuel {{σ : Type}} (host : Host σ) (mem : Mem) (w : World σ)
    ({args} : BitVec 32) (a b : Nat)
    (ha : {rank} + 1 ≤ a) (hb : {rank} + 1 ≤ b) :
    {left} host a mem w {args} = {right} host b mem w {args} ∧
    {left} host a mem w {args} ≠ .oof := by
  let q := {rank}
  have done := adequate host (q + 1) mem w {args} (Nat.lt_succ_self q)
  exact ⟨Fuel.equivalent_above host host {lm} {rm} {li} {ri} {la} {ra} {ls} {rs}
    (fun f => whole_result_shared_fuel host f mem w {args}) (q+1) a b ha hb done,
    adequate host a mem w {args} ha⟩
end CampaignLockstep
#print axioms CampaignLockstep.whole_result_independent_fuel
""", []


def nested_rank_aux(left, eqs, params, limit, counter, rules, outer_next):
    """Rank an outer loop with either reverse or fixed-count inner loop.

    The inner budget resets to the call's loop fuel, so a maximum suffices.
    A fall-through must discharge the outer induction hypothesis, including
    the state after any prior stores. Lean verifies the actual initial value,
    guard, and back edge against the proposed rank in every case.
    """
    outer, inner = loop_headers(eqs)
    body = eqs[inner + ".eq_succ"][1]
    reverse = re.search(r"BitVec\.sle 0#32 (l\d+)", body)
    fixed = re.search(r"BitVec\.slt (l\d+) (\d+)#32", body)
    match = reverse or fixed
    if not match or (match[1], "BitVec 32") not in params or match[1] in {limit, counter}:
        raise ValueError("no independent signed guard on the inner loop")
    j = match[1]
    if reverse:
        floor = None
        guard = f"BitVec.sle 0#32 {j}"
        rank = f"SignedLoopRank.reverseRank {j}"
        decrease = f"SignedLoopRank.reverse_down {j} hg"
        budget = f"{limit}.toInt.toNat"
        initial, step = f"({counter} - 1#32)", f"({j} - 1#32)"
        start = f"have start := SignedLoopRank.reverse_start {limit} {counter} pos hs fuel (Nat.le_of_lt budget)"
    else:
        floor = int(fixed[2])
        if floor >= 2**31:
            raise ValueError("inner signed limit is negative")
        guard = f"BitVec.slt {j} {floor}#32"
        rank = f"SignedLoopRank.rank {floor}#32 {j}"
        decrease = f"SignedLoopRank.rank_down {floor}#32 {j} hg"
        budget = f"max {limit}.toInt.toNat {floor}"
        initial, step = "0#32", f"({j} + 1#32)"
        start = f"""have start : SignedLoopRank.rank {floor}#32 0#32 < fuel := by
        change {floor} < fuel
        omega"""
    rest = [(n, t) for n, t in params if n not in {limit, counter}]
    bind = lambda pp: " ".join(f"({n} : {t})" for n, t in pp)
    args = lambda pp: " ".join(n for n, _ in pp)
    step_args = " ".join(step if n == j else "_" for n, _ in rest)
    start_args = " ".join(initial if n == j else "_" for n, _ in rest)
    return floor, f"""
private theorem rank_aux {{σ : Type}} (host : Host σ) (fuel : Nat) :
    ∀ lf (mem : Mem) (w : World σ) {bind(params)},
      0 ≤ {counter}.toInt → {budget} < fuel →
      SignedLoopRank.rank {limit} {counter} < lf →
      FRes.isOof ({left}{outer} host fuel lf mem w {args(params)}) = false := by
  intro lf
  induction lf with
  | zero => intros; omega
  | succ lf ih =>
    intro mem w {args(params)} pos budget enough
    refine (congrArg (fun z : FRes σ => FRes.isOof z)
      ({left}{outer}.eq_succ host fuel lf mem w {args(params)})).trans ?_
    cases hs : BitVec.slt {counter} {limit} with
    | false =>
      simp only [I32.isZero_ofBool, hs, Bool.not_false, Bool.cond_true, {rules}, FRes.isOof]
    | true =>
      have pos' : 0 ≤ ({counter} + 1#32).toInt := by
        rw [SignedLoopRank.inc_exact {limit} {counter} hs]; omega
      have next := Nat.lt_of_lt_of_le (SignedLoopRank.rank_down {limit} {counter} hs)
        (Nat.le_of_lt_succ enough)
      have inner : ∀ k (m : Mem) {bind(rest)},
          {rank} < k →
          FRes.isOof ({left}{inner} host fuel lf k m w {args(params)}) = false := by
        intro k
        induction k with
        | zero => intros; omega
        | succ k step =>
          intro m {args(rest)} bound
          refine (congrArg (fun z : FRes σ => FRes.isOof z)
            ({left}{inner}.eq_succ host fuel lf k m w {args(params)})).trans ?_
          have stop : I32.isZero 0#32 = true := by simp [I32.isZero_eq]
          cases hg : {guard} with
          | false =>
            simp only [I32.isZero_ofBool, hg, Bool.not_false, Bool.cond_true, stop, {rules}, optK]
            repeat' first | exact ih _ w {outer_next} pos' budget next | rfl | split
          | true =>
            have smaller := Nat.lt_of_lt_of_le ({decrease})
              (Nat.le_of_lt_succ bound)
            simp only [I32.isZero_ofBool, hg, Bool.not_true, Bool.cond_false, {rules}, optK,
              Bool.cond_eq_ite, Bool.false_eq_true, ite_false]
            repeat' first
              | exact ih _ w {outer_next} pos' budget next
              | exact step _ {step_args} smaller
              | rfl
              | split
      {start}
      simp only [I32.isZero_ofBool, hs, Bool.not_true, Bool.cond_false, optK]
      repeat' first | exact inner fuel _ {start_args} start | rfl | split
"""


def ranked_proof(shared_source, left, right, ltext, rtext, lshape):
    """Emit a signed unit-increment ranking proof, not a guessed certificate.

    The schema only proposes a signed rank: the generated proof has to check
    the guard, back edge, entry and all memory outcomes in Lean. Any other
    control shape is outside this recipe until another proof is implemented.
    """
    eqs, header_name, params, entries, _ = lshape
    if not header_name:
        return recursive_ranked_proof(shared_source, left, right, ltext, rtext, lshape)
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
    leaves = leaf_rules(left, eqs)
    loop_fuel = "(fuel + 1)" if leaves else "fuel"
    stable_rules = ", ".join([node + ".eq" for node in all_nodes] + leaves)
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
    bound = f"{incoming_limit}.toInt.toNat"
    headers = loop_headers(eqs)
    if len(headers) == 2:
        if inclusive:
            raise ValueError("nested outer loop needs a strict signed guard")
        opaque += " " + left + headers[1]
        floor, aux = nested_rank_aux(left, eqs, params, limit, counter, stable_rules, next_args)
        if floor is not None:
            bound = f"max {bound} {floor}"
    else:
        aux = f"""
private theorem rank_aux {{σ : Type}} (host : Host σ) (fuel : Nat) :
    ∀ lf (mem : Mem) (w : World σ) {bind(params)},
     {hypothesis} SignedLoopRank.{rank} {limit} {counter} < lf →
      FRes.isOof ({header} host {loop_fuel} lf mem w {args(params)}) = false := by
  intro lf
  induction lf with
  | zero => intros; omega
  | succ lf ih =>
    intro mem w {args(params)}{hyp_intro} enough
    refine (congrArg (fun z : FRes σ => FRes.isOof z)
      ({header}.eq_succ host {loop_fuel} lf mem w {args(params)})).trans ?_
    cases hs : BitVec.{guard} {counter} {limit} with
    | false =>
      simp only [I32.isZero_ofBool, hs, Bool.not_false, Bool.cond_true, {stable_rules}, FRes.isOof]
    | true =>
      simp only [I32.isZero_ofBool, hs, Bool.not_true, Bool.cond_false, {stable_rules}, optK, Bool.cond_eq_ite, Bool.false_eq_true, ite_true, ite_false]
      have next_rank : SignedLoopRank.{rank} {limit} ({counter} + 1#32) < lf :=
        Nat.lt_of_lt_of_le (SignedLoopRank.{decrease} {limit} {counter}{decrease_hyp} hs)
          (Nat.le_of_lt_succ enough)
      {close}
"""
    source = share+f"""
namespace CampaignLockstep
set_option linter.unusedSimpArgs false
attribute [local irreducible] {opaque}
{aux}
/-- Exact whole-result equivalence on independent adequate budgets.
    The fuel bound does not assert successful return: a trap is also a result. -/
theorem whole_result_independent_fuel {{σ : Type}} (host : Host σ) (mem : Mem) (w : World σ)
    {bind(entries)}{top_hyp} (a b : Nat)
    (ha : {bound} + 2 ≤ a) (hb : {bound} + 2 ≤ b) :
    {left} host a mem w {args(entries)} = {right} host b mem w {args(entries)} ∧
    {left} host a mem w {args(entries)} ≠ .oof := by
  let q := {bound} + 1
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
