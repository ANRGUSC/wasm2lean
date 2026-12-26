#!/usr/bin/env python3
"""Generate checked continuation proofs for the canonical f660 locale helper.

The untrusted path proposal supplies concrete registers and finite read bytes;
every operation, copy, indirect target and continuation is independently
checked against the exact guest equations. Large memory copies are compressed
into a checked little-endian range. Snapshot proofs follow the invocation tree
rather than reducing whole nested calls in a single kernel evaluation.
"""
import argparse
import hashlib
import json
import re
from pathlib import Path
from guest_trace import Guest
from guest_trace_lean import DIGEST, args, vals, literal, entry, seq, projections, conjoin
from wasm2lean.lift import ModuleLifter

# The existing scoped lift already supplies these five functions.
SCOPED = {813, 814, 816, 817}
LIMIT = 25 * 65536
MAXIMUM = 65536
NS = "CatLocale660"
DATA = NS+"Data"
PATHS = NS+"Paths"
DATA_CHECK_CHUNK = 350
COMPACT_WRITES = 128
COPY_CHUNK = 128
COMPACT_SPLIT_THRESHOLD = 1000
COMPACT_TAIL_CHUNK = 32
SNAPSHOT_LITERAL_CHUNK = 128
DATA_PHYSICAL_DECL_CHUNK = 120
DATA_PHYSICAL_BYTE_CHUNK = 180_000
PATH_DEF_CHUNK = 2500
PROOF_DECL_CHUNK = 350
PROOF_BYTE_CHUNK = 500_000


def rename(f, name):
    return name if f in SCOPED else name.replace(f"f{f}.", f"locale660{f}.", 1)


def node(c, st, g, mem):
    if st is None:
        return f"FRes.ok {vals(c.result,g.m.func_type(c.function)[1])} ⟨{mem}, {vals(c.final_globals,g.m.global_types)}, w⟩"
    fl=g.lifted[c.function]
    lf=" ".join(str(n) for n in st.fuel)
    return f"{rename(c.function,st.node.name)} host {c.fuel-1} {lf} {mem} w {args(st.globals,g.m.global_types)} {args(st.registers,fl.ltys)} {args(st.stack,st.node.stack_types)}"


def compressed(step):
    copies={i:(d,s,bytes(v)) for i,d,s,v in step.copies}
    if len(copies)!=len(step.copies): raise ValueError("overlapping copy markers")
    page_checks={}
    for i,n in step.pages: page_checks.setdefault(i,[]).append(n)
    i=0
    while i<len(step.operations):
        for n in page_checks.pop(i,[]): yield ("pages",n)
        if i in copies:
            d,s,data=copies.pop(i)
            if not data: raise ValueError("zero copy needs additional bound proof")
            n=len(data)
            assert step.operations[i:i+n]==[("read",8,s+j,v) for j,v in enumerate(data)]
            assert step.operations[i+n:i+2*n]==[("write",8,d+j,v) for j,v in enumerate(data)]
            yield ("copy",d,s,n,int.from_bytes(data,"little"))
            i+=2*n
        else:
            yield step.operations[i]
            i+=1
    for n in page_checks.pop(i,[]): yield ("pages",n)
    if page_checks: raise ValueError("unconsumed page checks")
    if copies: raise ValueError("unconsumed copy markers")


def path_op(o):
    if o[0]=="call": return f"t{o[2].ident}"
    if o[0]=="pages": return f"(.pages {o[1]})"
    if o[0]=="grow": return f"(.grow {o[1]} {o[2]})"
    if o[0]=="copy":
        _,d,s,n,v=o
        return f"(.leaf (.copy {d} {s} {n} {hex(v)}))"
    k,b,a,v=o
    assert k in ("read","write")
    return f"(.leaf (.leaf (.{k} .b{b} {a} {v})))"


def op_effect(o,m):
    if o[0]=="pages": return m
    if o[0]=="grow": return f"({m}.grown {o[2]})"
    if o[0]=="call": return f"(t{o[2].ident}.effect {m})"
    if o[0]=="copy":
        _,d,s,n,v=o
        return f"({m}.writeN {d} {n} {hex(v)})"
    k,b,a,v=o
    if k=="read": return m
    return f"({m}.write{b} {a} {v}#{b})"


def valid_op(o,m):
    if o[0]=="pages": return f"{m}.pages = {o[1]}"
    if o[0]=="grow": return f"({m}.pages = {o[1]} ∧ {m}.grow {o[2]} = some {op_effect(o,m)})"
    if o[0]=="call": return f"t{o[2].ident}.Valid {m}"
    if o[0]=="copy":
        _,d,s,n,v=o
        return f"{m}.copy {d} {s} {n} = some {op_effect(o,m)}"
    k,b,a,v=o
    if k=="read": return f"{m}.load{b} {a} = some {v}#{b}"
    return f"{m}.store{b} {a} {v}#{b} = some {op_effect(o,m)}"


def indirect_type(g,slot,callee,m):
    ps,rs=g.m.func_type(callee.function)
    pstr="["+", ".join("."+x for x in ps)+"]"
    rstr="["+", ".join("."+x for x in rs)+"]"
    return (f"callIndirectFn (mkEnv Coreutils.module host {callee.fuel}) 0 ⟨{pstr}, {rstr}⟩ {slot}#32 "
            f"{vals(callee.args,ps)} ⟨{m}, {vals(callee.globals,g.m.global_types)}, w⟩ = {entry(callee,g,m)}")


def supplemental(raw,functions,out,calls):
    ml=ModuleLifter(raw,"Coreutils",strip_custom=False)
    ml.build(set(functions))
    for f in functions:
        ns=f"{NS}Lift{f}"
        prefix=f"locale660{f}"
        parts=[*ml.lifters[f].code_defs(),*ml.parts["fn"][f]]
        # Include exactly the definition/equation dependency closure of the
        # observed node equations and the full original body. Unvisited
        # branch nodes remain defined whenever a visited equation names
        # them; no semantics or proof step is replaced.
        decls={}
        for part in parts:
            match=re.match(rf"(?:def|defnode|theorem|abbrev) (f{f}\.[\w.]+)\b",part)
            if match: decls[match[1]]=part
        need={f"f{f}.c0",f"f{f}.eq_succ"}
        need.update(s.before.node.name+(".eq_succ" if s.before.node.kind=="hdr" else ".eq")
                    for c in calls if c.function==f for s in c.steps)
        todo=list(need)
        while todo:
            name=todo.pop()
            for ref in re.findall(rf"\bf{f}\.[\w.]+\b",decls[name]):
                if ref in decls and ref not in need:
                    need.add(ref);todo.append(ref)
        selected=[part for name,part in decls.items() if name in need]
        renamed=[re.sub(rf"\bf{f}\.",f"{prefix}.",line) for line in selected]
        source="\n".join(["import Coreutils","open Coreutils",*ml.OPTIONS,"set_option Elab.async false",
            f"namespace {ns}",ml.NONCOMP,*renamed,
            f"theorem same_body : {prefix}.c0 = Coreutils.f{f}.c0 := by kernel_rfl",
            "end",f"end {ns}",""])
        (out/(ns+".lean")).write_text(source)


def explicit_step_simp(header):
    """The same tactic with written-out conditionals, for the steps that need it."""
    macro,=re.findall(r"^local macro \"step_simp \".*?\]\)$",header,re.M|re.S)
    assert macro.count("Bool.cond_true, Bool.cond_false")==1
    return macro.replace('"step_simp "','"step_simp_explicit "').replace(
        "Bool.cond_true, Bool.cond_false","condTrue, condFalse")+"\n"


def emit(g,root,directory,make_lifts):
    directory.mkdir(exist_ok=True,parents=True)
    all_functions=sorted(g.lifted)
    missing=sorted(set(all_functions)-SCOPED)
    if make_lifts: supplemental(g.ml.data,missing,directory,g.calls)
    src="""-- Generated by guest_locale660_lean.py, not a trusted runtime check.
import Coreutils
import Wasm2Lean
import CatGrowingTrace
import CatFillWrites
import Showcase.AbstractCalls
import Wasm2Lean.Fuel
"""
    src+="".join(f"import {NS}Lift{f}\n" for f in missing)
    src+="open Wasm2Lean Coreutils CatGrowingTrace\n"
    src+="".join(f"open {NS}Lift{f}\n" for f in missing)
    src+="""
namespace CatLocale660
set_option maxRecDepth 30000
set_option maxHeartbeats 500000
set_option linter.all false
set_option Elab.async false

@[local congr] theorem lazyCond {α : Type} (b b' : Bool) (h : b = b') (x y : α) :
    (bif b then x else y) = (bif b' then x else y) := by rw [h]
@[local congr] theorem lazyOpt {α β : Type} (x x' : Option β) (h : x = x') (f : β → α) (e : α) :
    optK x f e = optK x' f e := by rw [h]
@[local congr] theorem lazyCall {σ α : Type} (rs gs : List ValType) (r r' : FRes σ) (h : r = r')
    (ok : Tuple rs → Mem → Tuple gs → World σ → α) (trap : Store σ → α)
    (exit : BitVec 32 → Store σ → α) (oof invalid unsupported : α) :
    callRetK rs gs r ok trap exit oof invalid unsupported =
      callRetK rs gs r' ok trap exit oof invalid unsupported := by rw [h]

private theorem chainStep {α : Type} (p q : Path) (a b c : Mem → α) (m : Mem)
    (left : ∀ m, p.Valid m → a m = b (p.effect m))
    (right : ∀ m, q.Valid m → b m = c (q.effect m))
    (h : (.seq p q : Path).Valid m) : a m = c ((.seq p q : Path).effect m) :=
  Eq.trans (left m h.1) (right _ h.2)

local macro "step_simp " "[" hs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [optK, growK, callRetK, decodeTuple, decodeVal, I32.isZero_eq, I32.isIdx_eq, I32.ofBool, Nat.reduceBEq,
    Bool.cond_true, Bool.cond_false, Bool.not_true, Bool.not_false, Nat.reduceAdd,
    Nat.add_zero, Nat.zero_add, BitVec.reduceOfNat, BitVec.reduceToNat, BitVec.reduceAdd,
    BitVec.reduceSub, BitVec.reduceMul, BitVec.reduceDiv, BitVec.reduceMod, BitVec.reduceUDiv, BitVec.reduceUMod, BitVec.reduceSDiv, BitVec.reduceSRem, BitVec.reduceBEq, BitVec.reduceBNe,
    BitVec.reduceAnd, BitVec.reduceOr, BitVec.reduceXOr, BitVec.reduceULE, BitVec.reduceULT,
    BitVec.reduceSLT, BitVec.reduceSLE, BitVec.reduceSetWidth,
    BitVec.reduceSignExtend, I32.shl, I32.shrU, I32.shrS, I32.rotl, I32.rotr,
    I32.ext8s, I32.ext16s, I32.clz, BitVec.reduceClz, I64.shl, I64.shrU,
    I64.shrS, I64.rotl, I64.rotr, I64.isZero_eq, I64.ext8s, I64.ext16s, I64.ext32s, I64.clz,
    BitVec.reduceHShiftLeft, BitVec.reduceHShiftLeft', BitVec.reduceHShiftRight,
    BitVec.reduceHShiftRight', BitVec.reduceShiftLeft, *, $hs,*])

/-! `Bool.cond_true` holds by computation, so `simp` leaves no trace of it in the
proof: a checker has to find `(bif true then x else y) = x` again by comparing
terms. When `x` is itself a `bif`, Nanoda first compares the two branches with
each other. For the table size in f645 (a shift by a count of leading zeros)
that comparison of two unequal numbers ran out of memory at 60 GB. These two
lemmas say the same, but are not proved by `rfl`, so each use is written out. -/
theorem condTrue {α : Type} (x y : α) : (bif true then x else y) = x := Eq.trans rfl rfl
theorem condFalse {α : Type} (x y : α) : (bif false then x else y) = y := Eq.trans rfl rfl

"""
    src+=explicit_step_simp(src)
    src+="""
attribute [local irreducible] Coreutils.module Mem.writeN Mem.copy
  Mem.write8 Mem.write16 Mem.write32 Mem.write64 Mem.store8 Mem.store16 Mem.store32 Mem.store64
  Mem.load8 Mem.load16 Mem.load32 Mem.load64
"""
    src+="attribute [local irreducible] "+" ".join(f"f{f}" for f in all_functions)+"\n"
    src+="variable {σ : Type} (host : Host σ) (m : Mem) (w : World σ)\n"
    common=src
    for slot,target in sorted({(o[1],o[2].function) for c in g.calls for st in c.steps for o in st.operations if o[0]=="call" and o[1] is not None}):
        ps,rs=g.m.func_type(target)
        pstr="["+", ".join("."+x for x in ps)+"]"
        rstr="["+", ".join("."+x for x in rs)+"]"
        aa=[f"a{i}" for i in range(len(ps))]
        binders=" ".join(f"({a} : BitVec {t[1:]})" for a,t in zip(aa,ps))
        argvalues="["+", ".join(f".{t} {a}" for a,t in zip(aa,ps))+"]"
        src+=f"""
theorem slot_{slot} (hi : host.indirect = none) (fuel : Nat)
    (m : Mem) (w : World σ) (g0 g1 : BitVec 32) {binders} :
    callIndirectFn (mkEnv Coreutils.module host fuel) 0 ⟨{pstr}, {rstr}⟩ {slot}#32 {argvalues}
      ⟨m, [.i32 g0,.i32 g1],w⟩ =
    f{target} host fuel m w g0 g1 {" ".join(aa)} := by
  have atSlot : tableLookup Coreutils.module.elems {slot} = some {target} := by rw [tableLookup_eq]; kernel_rfl
  have table : Coreutils.module.staticTable = true := by kernel_rfl
  have ft : Coreutils.module.funcType {target} = some ⟨{pstr}, {rstr}⟩ := by kernel_rfl
  have imported : Coreutils.module.nImportedFuncs = 14 := by kernel_rfl
  simp only [callIndirectFn, mkEnv, hi, table, atSlot, ft, callFn, imported, BitVec.reduceToNat,
    Nat.not_lt_zero, Bool.false_eq_true, not_false_eq_true, or_false, ↓reduceIte, Nat.reduceLT, Option.some.injEq]
  unfold f{target}
  rfl
"""
    support=src.replace("namespace CatLocale660",f"namespace {NS}Support")
    (directory/(NS+"Support.lean")).write_text(support+f"\nend {NS}Support\n")
    defs=[]
    proofs=[]
    operations={}
    for c in reversed(g.calls):
        leafs=[]
        for i,s in enumerate(c.steps):
            name=f"t{c.ident}s{i}"
            ops=operations[(c.ident,i)]=list(compressed(s))
            defs.append(f"def {name} : Path := {seq([path_op(o) for o in ops])}")
            leafs.append(name)
            mem="m"
            h=[]; facts=[]
            child=[]
            for o,pr in zip(ops,projections(len(ops))):
                h.append(valid_op(o,mem))
                if o[0]=="call":
                    target=o[2]
                    label=f"call{len(child)}"
                    child.append(f"  have {label} : {entry(target,g,mem)} = {node(target,None,g,f'(t{target.ident}.effect {mem})')} := run{target.ident} host {mem} w hi {pr}")
                    facts.append(label)
                    if o[1] is not None:
                        slotname=f"indirect{len(child)}"
                        child.append(f"  have {slotname} : {indirect_type(g,o[1],target,mem)} := slot_{o[1]} host hi {target.fuel} {mem} w {args(target.globals,g.m.global_types)} {args(target.args,g.m.func_type(target.function)[0])}")
                        facts.append(slotname)
                elif o[0]=="grow": facts.extend([pr+".1",pr+".2"])
                else: facts.append(pr)
                mem=op_effect(o,mem)
            numeric=[]
            for width,op,v,result in sorted(set(s.numerics)):
                if op=="ctz":
                    label=f"numeric{len(numeric)}"
                    numeric.append(f"  have {label} : I{width}.{op} {v}#{width} = {result}#{width} := by kernel_rfl")
                    facts.append(label)
            child.extend(numeric)
            rule=rename(c.function,s.before.node.name)+(".eq_succ" if s.before.node.kind=="hdr" else ".eq")
            pre=f"  change {conjoin(h)} at h\n" if h else ""
            simplify="step_simp []"
            if (c.function==814 and s.before.node.name=="f814.n4"
                and s.after is not None and s.after.node.name in ("f814.n11","f814.n9")):
                # This equation contains a large, unvisited allocator branch.
                # Normalize the sole actual load and the observed condition
                # explicitly instead of traversing that branch in simp.
                assert len(ops)==1 and ops[0][:3]==("read",32,1624168)
                value=ops[0][3]
                l3,l5=s.before.registers[3],s.before.registers[5]
                outer="true" if l5>value else "false"
                simplify=f"""
    have addr : (0#32).toNat + 1624168 = 1624168 := by kernel_rfl
    rewrite [addr, fact0]
    change (bif I32.isZero (I32.ofBool (BitVec.ule {l5}#32 {value}#32)) then _ else _) = _
    have cond : I32.isZero (I32.ofBool (BitVec.ule {l5}#32 {value}#32)) = {outer} := by rw [I32.isZero_eq]; kernel_rfl
    rewrite [cond]"""
                if outer=="true":
                    inner="true" if l3!=0 else "false"
                    simplify+=f"""
    change (bif I32.isZero (I32.ofBool ({l3}#32 == 0#32)) then _ else _) = _
    have cond2 : I32.isZero (I32.ofBool ({l3}#32 == 0#32)) = {inner} := by rw [I32.isZero_eq]; kernel_rfl
    rewrite [cond2]"""
                simplify+="\n    first | rfl | exact True.intro"
            if c.function==645 and any(op=="clz" for _,op,_,_ in s.numerics):
                simplify="step_simp_explicit []"
            if c.function==437 and s.before.node.name=="f437.n2":
                # br_table with ten nested conditions and large unvisited
                # continuations: reduce only the concrete branch selector.
                assert not facts
                v=s.before.registers[8]
                signed=((v&255)^128)-128
                outer="true" if (signed-48)%256>=10 else "false"
                simplify=f"""
    have cond : I32.isZero (I32.ofBool (BitVec.ult (((I32.ext8s {v}#32) + 4294967248#32) &&& 255#32) 10#32)) = {outer} := by rw [I32.isZero_eq]; kernel_rfl
    rewrite [cond]"""
                if outer=="true":
                    ix=(v-36)%2**32
                    for j in range(min(ix+1,10)):
                        b="true" if ix==j else "false"
                        simplify+=f"""
    change (bif I32.isIdx ({v}#32 + 4294967260#32) {j} then _ else _) = _
    have idx{j} : I32.isIdx ({v}#32 + 4294967260#32) {j} = {b} := by rw [I32.isIdx_eq]; kernel_rfl
    rewrite [idx{j}]"""
                simplify+="\n    rfl"
            if c.function==645 and s.before.node.name=="f645.n9" and ops:
                # memory.fill is atomic in the lift; the trace records one
                # consecutive byte store per byte for its finite path model.
                n=len(ops)
                d=ops[0][2]
                assert ops==[("write",8,d+j,255) for j in range(n)]
                assert n==s.before.registers[10]
                assert len(facts)==n
                simplify=f"""
    have fit := (Mem.store8_eq_some_iff.mp fact{n-1}).1
    simp only [Mem.size_write8] at fit
    have filled : m.fill {d} 255#32 {n} = some (CatFillWrites.writes m {d} ((255#32).setWidth 8) {n}) := by
      exact CatFillWrites.exactFill m {d} 255#32 {n} fit
    have condition : I32.isZero (I32.ofBool ({n}#32 == 0#32)) = true := by rw [I32.isZero_eq]; kernel_rfl
    rewrite [condition]
    change optK (m.fill {d} 255#32 {n}) _ _ = _
    rewrite [filled]
    rfl"""
            # Simplifying an equation as a local simp rule can repeatedly
            # rewrite successor continuations or unvisited branches. Rewrite
            # the observed transition once, then remove the equation from simp.
            binders=" ".join(["eqStep",*(f"fact{i}" for i in range(len(facts)))])
            once=f"  rename_i {binders}\n  rewrite [eqStep]\n  clear eqStep\n"
            proofs.append(f"""theorem step{c.ident}s{i} (hi : host.indirect = none) (h : {name}.Valid m) :
    {node(c,s.before,g,"m")} =
    {node(c,s.after,g,f"({name}.effect m)")} := by
{pre}  change _ = {node(c,s.after,g,mem)}
{chr(10).join(child)}
  abstract_calls [@{rule}{", " if facts else ""}{", ".join(facts)}]
{once}  as_aux_lemma => {simplify}
""")
            if c.function==713 and s.before.node.name=="f713.n7" and c.ident==20:
                # The actual f421 child is a large 3076-step path. Kernel
                # conversion of its concrete effect inside the semantic
                # step timed out. Prove the identical step for arbitrary
                # path p with its checked callee equation, then specialize
                # to the real child and its established run theorem.
                assert i==3 and len(ops)==6 and ops[3][0]=="call"
                target=ops[3][2]
                assert target.ident==35 and target.function==421
                original=proofs[-1]
                thm=f"step{c.ident}s{i}"
                pexpr=f"({seq([path_op(o) for o in ops]).replace('t35','p')} : Path)"
                callee=f"    (callee : ∀ m : Mem, p.Valid m → {entry(target,g,'m')} =\n      {node(target,None,g,'(p.effect m)')})"
                generic=original.replace(f"theorem {thm} (hi : host.indirect = none) (h : {name}.Valid m)",
                    f"theorem {thm}Generic (p : Path)\n{callee}\n    (hi : host.indirect = none) (h : {pexpr}.Valid m)")
                generic=generic.replace(f"{name}.effect",f"{pexpr}.effect")
                generic=re.sub(r"\bt35\b","p",generic)
                generic,n=re.subn(r" := run35 host [^\n]+", " := callee _ h.2.1",generic)
                assert n==1
                wrapper=original.split(" := by\n",1)[0]+f" := by\n  exact {thm}Generic host m w t35 (fun m h => run35 host m w hi h) hi h\n"
                proofs[-1]=generic+"\n"+wrapper
            if c.ident==0 and i in (1,3):
                # Root invokes large child paths including the exact f713
                # trace. Generalize all child paths before checking the
                # semantic caller equation, then specialize to real paths.
                targets=[o[2] for o in ops if o[0]=="call"]
                assert len(targets)==3
                ids=[target.ident for target in targets]
                original=proofs[-1]
                thm=f"step{c.ident}s{i}"
                path_expr=seq([path_op(o) for o in ops])
                for ident in ids:
                    path_expr=re.sub(rf"\bt{ident}\b",f"p{ident}",path_expr)
                pexpr=f"({path_expr} : Path)"
                params=" ".join(f"(p{ident} : Path)" for ident in ids)
                callee="\n".join(f"    (callee{target.ident} : ∀ m : Mem, p{target.ident}.Valid m → {entry(target,g,'m')} = {node(target,None,g,f'(p{target.ident}.effect m)')})" for target in targets)
                generic=original.replace(f"theorem {thm} (hi : host.indirect = none) (h : {name}.Valid m)",
                    f"theorem {thm}Generic {params}\n{callee}\n    (hi : host.indirect = none) (h : {pexpr}.Valid m)")
                generic=generic.replace(f"{name}.effect",f"{pexpr}.effect")
                for ident in ids:
                    generic=re.sub(rf"\bt{ident}\b",f"p{ident}",generic)
                    generic,n=re.subn(rf" := run{ident} host [^\n]+ w hi (\S+)",rf" := callee{ident} _ \1",generic)
                    assert n==1
                pathargs=" ".join(f"t{ident}" for ident in ids)
                hargs="\n    ".join(f"(fun m h => run{ident} host m w hi h)" for ident in ids)
                wrapper=original.split(" := by\n",1)[0]+f" := by\n  exact {thm}Generic host m w {pathargs}\n    {hargs} hi h\n"
                proofs[-1]=generic+"\n"+wrapper
        def join(lo,hi):
            if lo+1==hi:
                return leafs[lo],f"step{c.ident}s{lo}"
            mid=(lo+hi)//2
            left,pl=join(lo,mid); right,pr=join(mid,hi)
            name=f"t{c.ident}g{lo}_{hi}"
            defs.append(f"def {name} : Path := .seq {left} {right}")
            thm=f"step{c.ident}g{lo}_{hi}"
            proofs.append(f"""theorem {thm} (hi : host.indirect = none) (h : {name}.Valid m) :
    {node(c,c.steps[lo].before,g,"m")} =
    {node(c,c.steps[hi-1].after,g,f"({name}.effect m)")} := by
  change {left}.Valid m ∧ {right}.Valid ({left}.effect m) at h
  change _ = {node(c,c.steps[hi-1].after,g,f"({right}.effect ({left}.effect m))")}
  rw [{pl} host m w hi h.1, {pr} host _ w hi h.2]
""")
            if c.ident==0 or (c.ident==20 and lo==0 and hi in (151,302)):
                # Avoid defeq reduction of the concrete giant subpath while
                # composing two semantic equations. The generic chain lemma
                # checks the composition before the concrete substitution.
                header=proofs[-1].split(" := by\n",1)[0]
                proofs[-1]=header+f""" := by
  exact chainStep {left} {right}
    (fun m => {node(c,c.steps[lo].before,g,'m')})
    (fun m => {node(c,c.steps[mid].before,g,'m')})
    (fun m => {node(c,c.steps[hi-1].after,g,'m')}) m
    (fun m h => {pl} host m w hi h)
    (fun m h => {pr} host m w hi h) h
"""
            return name,thm
        name,thm=join(0,len(leafs))
        defs.append(f"def t{c.ident} : Path := {name}")
        proofs.append(f"""theorem run{c.ident} (hi : host.indirect = none) (h : t{c.ident}.Valid m) :
    {entry(c,g,"m")} =
    {node(c,None,g,f"(t{c.ident}.effect m)")} := by
  rw [{rename(c.function, f"f{c.function}.eq_succ")}]
  exact {thm} host m w hi h
""")
    # The original 49,854 path declarations exhausted memory in one module.
    # Build bounded noncomputable definition shards; each imports only the
    # earlier shards it directly references. The definitions retain kernel
    # reduction (noncomputable only suppresses executable code generation).
    path_header=f"""import Wasm2Lean
import CatGrowingTrace
open Wasm2Lean CatGrowingTrace
namespace {PATHS}
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
noncomputable section
"""
    path_owner={}
    path_modules=[]
    path_refs=re.compile(r"\bt\d+\w*\b")
    for i in range(0,len(defs),PATH_DEF_CHUNK):
        ns=f"{PATHS}Part{i//PATH_DEF_CHUNK}"
        group=defs[i:i+PATH_DEF_CHUNK]
        deps=set()
        for decl in group:
            name,body=decl[4:].split(" : ",1)
            deps.update(path_owner[r] for r in path_refs.findall(body)
                        if r in path_owner and path_owner[r]!=ns)
            path_owner[name]=ns
        source="".join(f"import {d}\n" for d in sorted(deps))+path_header+"\n".join(group)+f"\nend\nend {PATHS}\n"
        (directory/(ns+".lean")).write_text(source)
        path_modules.append(ns)
    # Split even the largest invocation across modules. Names are globally
    # unique and every dependency is declared before its consumer. Avoid the
    # original all-prior-parts import chain, which needlessly loaded unrelated
    # call proofs in every shard.
    chunks=[]; chunk=[]; size=0
    for decl in proofs:
        if chunk and (len(chunk)>=PROOF_DECL_CHUNK or size+len(decl)>PROOF_BYTE_CHUNK):
            chunks.append(chunk); chunk=[]; size=0
        chunk.append(decl); size+=len(decl)
    if chunk: chunks.append(chunk)
    proof_owner={}
    proof_refs=re.compile(r"\b(?:run\d+|step\d+[sg]\d+(?:_\d+)?)\b")
    for i,chunk in enumerate(chunks):
        ns=f"{NS}ProofPart{i}"
        deps=set(); paths=set()
        for decl in chunk:
            names=re.findall(r"^theorem (\w+)",decl,re.M)
            deps.update(proof_owner[r] for r in proof_refs.findall(decl)
                        if r in proof_owner and proof_owner[r]!=ns)
            paths.update(path_owner[r] for r in path_refs.findall(decl))
            for name in names: proof_owner[name]=ns
        body=common[common.index("open Wasm2Lean Coreutils"):]
        body=body.replace("open Wasm2Lean Coreutils CatGrowingTrace",f"open Wasm2Lean Coreutils CatGrowingTrace {PATHS}")
        body=body.replace("namespace CatLocale660",f"namespace {ns}")
        body=body.replace(f"namespace {ns}", "open "+" ".join([NS+"Support",*sorted(deps)])+f"\nnamespace {ns}",1)
        source=f"import {NS}Support\n"+"".join(f"import {d}\n" for d in sorted(deps|paths))+body+"\n"+"\n".join(chunk)+f"\nend {ns}\n"
        (directory/(ns+".lean")).write_text(source)
    lastproof=proof_owner["run0"]
    # Compress adjacent seed bytes into little-endian range values.
    items=[]
    for a,v in sorted(g.read_seed.items()):
        if items and items[-1][1]<128 and a==items[-1][0]+items[-1][1]:
            p,n,w=items[-1]
            items[-1]=(p,n+1,w+(v<<(8*n)))
        else: items.append((a,1,v))
    data="".join(f"import {d}\n" for d in path_modules)+path_header
    data+="def snapshot0 : Snapshot.Seed := ["+", ".join(f"({a},{n},{hex(v)})" for a,n,v in items)+"]\n"
    data+=f"def state0 : Snapshot.State := ({LIMIT}, snapshot0)\n"
    data+=f"theorem preserves_maximum (m : Mem) : (t0.effect m).maxPages = m.maxPages := Path.maxPages t0 m\nend\nend {PATHS}\n"
    (directory/(PATHS+".lean")).write_text(data)
    checks=[]
    latest=0
    limit=LIMIT
    snapshot=list(items)
    pending=0
    # Keep logical checkpoint/part indices unchanged. A large compact
    # snapshot uses named bounded list chunks; the final literal is kept
    # for the independent sparse-source generator, which replaces it with
    # the same balanced complete source before final replay.
    compact_literals={}
    def literal(xs):
        return "["+", ".join(f"({a},{n},{hex(v)})" for a,n,v in xs)+"]"
    def balanced(names):
        if not names:return "[]"
        if len(names)==1:return names[0]
        mid=len(names)//2
        return f"({balanced(names[:mid])} ++ {balanced(names[mid:])})"
    def compact_split(prefix,tail,compacted,new,old,limit):
        prefix_name=f"compactPre{new}"
        pre_out=prefix_name+"Out"
        pre_ok=prefix_name+"Ok"
        def covered(p,q):
            return p[0]<=q[0] and q[0]+q[1]<=p[0]+p[1]
        cp=[]
        for p in reversed(prefix):
            cp=[p]+[q for q in cp if not covered(p,q)]
        def filtered(xs):
            return [q for q in xs if not any(covered(p,q) for p in prefix)]
        assert cp+filtered(tail)==compacted
        lines=[f"def {prefix_name} : CatByteTrace.Snapshot := {literal(prefix)}",
               f"def {pre_out} : CatByteTrace.Snapshot := {literal(cp)}",
               f"theorem {pre_ok} : CatSnapshotCompact.compact {prefix_name} = {pre_out} := by kernel_rfl"]
        chunks=[]
        for i in range(0,len(tail),COMPACT_TAIL_CHUNK):
            j=i//COMPACT_TAIL_CHUNK
            xs=tail[i:i+COMPACT_TAIL_CHUNK]
            t,u,k=(f"compactTail{new}_{j}",f"compactOut{new}_{j}",f"compactOk{new}_{j}")
            lines.extend([f"def {t} : CatByteTrace.Snapshot := {literal(xs)}",
                          f"def {u} : CatByteTrace.Snapshot := {literal(filtered(xs))}",
                          f"theorem {k} : CatSnapshotCompactSplit.tailFilter {prefix_name} {t} = {u} := by kernel_rfl"])
            chunks.append((t,u,k))
        def join(lo,hi):
            if lo+1==hi:return chunks[lo]
            mid=(lo+hi)//2
            a,b,c=join(lo,mid);d,e,f=join(mid,hi)
            t,u,k=(f"compactTail{new}_{lo}_{hi}",f"compactOut{new}_{lo}_{hi}",f"compactOk{new}_{lo}_{hi}")
            lines.extend([f"def {t} : CatByteTrace.Snapshot := {a} ++ {d}",
                          f"def {u} : CatByteTrace.Snapshot := {b} ++ {e}",
                          f"theorem {k} : CatSnapshotCompactSplit.tailFilter {prefix_name} {t} = {u} := CatSnapshotCompactSplit.filter_append_checked {prefix_name} {a} {d} {b} {e} {c} {f}"])
            return t,u,k
        assert chunks
        t,u,k=join(0,len(chunks))
        # The old and new complete snapshot equalities check list order
        # and every entry against the original raw/compact states.
        lines.extend([
            f"theorem compactRaw{new} : state{old}.2 = {prefix_name} ++ {t} := by kernel_rfl",
            f"theorem compactOutEq{new} : state{new}.2 = {pre_out} ++ {u} := by kernel_rfl",
            f"""theorem compactExact{new} : CatGrowingCheckpoint.normalizePrefix {len(prefix)} state{old} = state{new} := by
  change (state{old}.1, CatSnapshotCompact.compactPrefix {len(prefix)} state{old}.2) = state{new}
  rw [compactRaw{new}]
  rw [show {len(prefix)} = {prefix_name}.length from rfl]
  rw [CatSnapshotCompactSplit.split_checked {prefix_name} {t} {pre_out} {u} {pre_ok} {k}]
  exact Prod.ext rfl compactOutEq{new}.symm"""])
        return "\n".join(lines)
    def next_snapshot(ops):
        nonlocal latest,limit,pending,snapshot
        ws=[]
        for o in ops:
            if o[0]=="write": ws.append((o[2],o[1]//8,o[3]))
            elif o[0]=="copy": ws.append((o[1],o[3],o[4]))
            elif o[0]=="grow":
                assert o[1]*65536==limit
                ws.append((limit,o[2]*65536,0))
                limit+=o[2]*65536
            else: assert o[0] in ("read","pages")
        before=latest
        if ws:
            pending+=len(ws)
            snapshot=list(reversed(ws))+snapshot
            latest+=1
            expr=f"state{before}.2"
            for a,n,v in ws: expr=f"({a},{n},{hex(v)}) :: {expr}"
            checks.append(f"def state{latest} : Snapshot.State := ({limit},{expr})")
        return before,latest
    def atomic(name,path,ops):
        nonlocal latest,pending,snapshot
        before,after=next_snapshot(ops)
        raw=name+"raw" if pending>=COMPACT_WRITES else name
        if len(ops)==1 and ops[0][0]=="copy" and ops[0][3]>COPY_CHUNK:
            # Check the original source in bounded pieces; only join the
            # source integer, not the writes. The final operation stays a
            # single atomic memory.copy, including overlapping copies.
            _,d,a,n,value=ops[0]
            def read(lo,hi):
                label=f"{raw}read{lo}_{hi}"
                v=(value>>(8*lo))%(256**(hi-lo))
                f=f"state{before}.2.get"
                statement=f"theorem {label} : CatByteTrace.readLE {f} {a+lo} {hi-lo} = some {hex(v)} := "
                if hi-lo<=COPY_CHUNK:
                    checks.append(statement+"krfl%")
                else:
                    mid=(lo+hi)//2
                    left,x=read(lo,mid); right,y=read(mid,hi)
                    checks.append(statement+f"CatCopyChunks.readJoinTo {f} {a+lo} {mid-lo} {hi-mid} {hex(x)} {hex(y)} {hex(v)} {left} {right} (krfl%)")
                return label,v
            proof,_=read(0,n)
            checks.append(f"""theorem {raw} : CatGrowingCheckpoint.Checked {MAXIMUM} {path} state{before} state{after} := by
  apply CatGrowingCheckpoint.Checked.raw
  change (CatStartupCopy.Snapshot.applyPath (.copy {d} {a} {n} {hex(value)}) state{before}.1 state{before}.2).map (fun ys => (state{before}.1,ys)) = some state{after}
  rw [CatCopyChunks.applyCopy state{before}.2 state{before}.1 {d} {a} {n} {hex(value)} (by decide) (by decide) {proof}]
  kernel_rfl""")
        else:
            checks.append(f"theorem {raw} : CatGrowingCheckpoint.Checked {MAXIMUM} {path} state{before} state{after} := .raw _ _ _ (krfl%)")
        if pending>=COMPACT_WRITES:
            # A literal checkpoint cuts the growing chain of stateN.2
            # projections. The exact, finite prefix compaction is rechecked in
            # Lean and cannot invent any memory facts.
            compacted=snapshot[pending:]
            for a,n,v in reversed(snapshot[:pending]):
                compacted=[(a,n,v)]+[r for r in compacted if not (a<=r[0] and r[0]+r[1]<=a+n)]
            latest+=1
            flat=f"def state{latest} : Snapshot.State := ({limit},{literal(compacted)})"
            split=len(snapshot[pending:])>=COMPACT_SPLIT_THRESHOLD
            if split:
                # Small named chunks bound elaboration, and exact list
                # equalities in compact_split check the shared list order.
                names=[]; declarations=[]
                for j in range(0,len(compacted),SNAPSHOT_LITERAL_CHUNK):
                    label=f"state{latest}Chunk{j//SNAPSHOT_LITERAL_CHUNK}"
                    names.append(label)
                    declarations.append(f"def {label} : CatByteTrace.Snapshot := {literal(compacted[j:j+SNAPSHOT_LITERAL_CHUNK])}")
                declarations.append(f"def state{latest} : Snapshot.State := ({limit},{balanced(names)})")
                compact_literals[latest]=(len(checks),flat)
                checks.append("\n".join(declarations))
                certificate=compact_split(snapshot[:pending],snapshot[pending:],compacted,latest,after,limit)
                proof=f"compactExact{latest}"
            else:
                checks.append(flat)
                certificate=""
                proof="(krfl%)"
            checks.append((certificate+"\n" if certificate else "")+f"theorem {name} : CatGrowingCheckpoint.Checked {MAXIMUM} {path} state{before} state{latest} := CatGrowingCheckpoint.compactPrefixTo {MAXIMUM} {pending} {path} state{before} state{after} state{latest} {raw} {proof}")
            snapshot=compacted; pending=0; after=latest
        return name,path,before,after
    def compose(name,path,left,right):
        l,lp,before,mid=left
        r,rp,m2,after=right
        assert mid==m2
        checks.append(f"theorem {name} : CatGrowingCheckpoint.Checked {MAXIMUM} {path} state{before} state{after} := .seq {lp} {rp} state{before} state{mid} state{after} {l} {r}")
        return name,path,before,after
    def verify_op(c,i,lo,hi,ops):
        # If this trace slice has no callee, its bounded check is a single
        # kernel reduction. Otherwise descend into the call tree and combine.
        name=f"v{c.ident}s{i}o{lo}_{hi}"
        path=seq([path_op(o) for o in ops[lo:hi]])
        subset=ops[lo:hi]
        if not any(o[0]=="call" or (o[0]=="copy" and o[3]>COPY_CHUNK) for o in subset):
            return atomic(name,path,subset)
        if lo+1==hi:
            return verify_call(ops[lo][2]) if ops[lo][0]=="call" else atomic(name,path,subset)
        mid=(lo+hi)//2
        l=verify_op(c,i,lo,mid,ops);r=verify_op(c,i,mid,hi,ops)
        return compose(name,path,l,r)
    def verify_call(c):
        segments=[]
        for i,s in enumerate(c.steps):
            path=f"t{c.ident}s{i}"
            ops=operations[(c.ident,i)]
            if not any(o[0]=="call" or (o[0]=="copy" and o[3]>COPY_CHUNK) for o in ops):
                result=atomic(f"v{c.ident}s{i}",path,ops)
            else:
                name,p,before,after=verify_op(c,i,0,len(ops),ops)
                result=(name,path,before,after)
            segments.append(result)
        def combine(lo,hi):
            if lo+1==hi: return segments[lo]
            m=(lo+hi)//2
            l=combine(lo,m);r=combine(m,hi)
            return compose(f"v{c.ident}g{lo}_{hi}",f"t{c.ident}g{lo}_{hi}",l,r)
        th,_,before,after=combine(0,len(segments))
        checks.append(f"theorem v{c.ident} : CatGrowingCheckpoint.Checked {MAXIMUM} t{c.ident} state{before} state{after} := {th}")
        return f"v{c.ident}",f"t{c.ident}",before,after
    th,_,before,after=verify_call(root)
    assert before==0
    # Independent sparse-source generator needs the canonical flat final
    # list to recover the exact shared source; it rewrites only this
    # declaration before Lean replay, leaving compactExact checked.
    if after in compact_literals:
        index,flat=compact_literals[after]
        checks[index]=flat
    previous=PATHS
    namespaces=[PATHS]
    data_order=[]
    for i in range(0,len(checks),DATA_CHECK_CHUNK):
        ns=f"{NS}DataPart{i//DATA_CHECK_CHUNK}"
        logical="\n".join(checks[i:i+DATA_CHECK_CHUNK])
        # A large compact proof expands one logical check into many
        # bounded declarations. Compile them in smaller, ordered modules
        # to release elaboration memory. All retain the same logical
        # namespace; state names, checkpoint IDs and theorem names do not
        # change. The last physical module keeps the original part name.
        if "theorem compactExact" in logical:
            declarations=re.split(r"(?=^(?:def|theorem) )",logical,flags=re.M)
            physical=[]; group=[]; size=0
            for decl in declarations:
                if not decl.strip():continue
                if group and (len(group)>=DATA_PHYSICAL_DECL_CHUNK or size+len(decl)>DATA_PHYSICAL_BYTE_CHUNK):
                    physical.append("".join(group)); group=[]; size=0
                group.append(decl); size+=len(decl)
            if group:physical.append("".join(group))
        else:
            physical=[logical]
        for j,body in enumerate(physical):
            mod=ns if j+1==len(physical) else f"{ns}Sub{j}"
            source=(f"import {previous}\nimport CatGrowingCheckpoint\nimport CatCopyChunks\nimport CatSnapshotCompactSplit\nopen Wasm2Lean CatGrowingTrace "+" ".join(namespaces)+f"\nnamespace {ns}\n"
                    "set_option maxRecDepth 100000\nset_option maxHeartbeats 0\nset_option Elab.async false\nnoncomputable section\n"
                    +body+f"\nend\nend {ns}\n")
            (directory/(mod+".lean")).write_text(source)
            previous=mod
            data_order.append(mod)
        namespaces.append(ns)
    (directory/(NS+"DataOrder.txt")).write_text("\n".join(data_order)+"\n")
    data=f"import {previous}\nopen Wasm2Lean CatGrowingTrace "+" ".join(namespaces)+f"""
namespace {DATA}
noncomputable section
def snapshot0 : Snapshot.Seed := {PATHS}.snapshot0
def t0 : Path := {PATHS}.t0
def finalState : Snapshot.State := state{after}
theorem verified : CatGrowingCheckpoint.Checked {MAXIMUM} t0 {PATHS}.state0 finalState := {th}
#print axioms verified
end
end {DATA}
"""
    (directory/(DATA+".lean")).write_text(data)
    proof=f"""import {lastproof}
import {DATA}
open Wasm2Lean Coreutils CatGrowingTrace {PATHS}
namespace {NS}
variable {{σ : Type}} (host : Host σ) (m : Mem) (w : World σ)
attribute [local irreducible] Coreutils.module f660

theorem run0 (hi : host.indirect = none) (h : t0.Valid m) :
    {entry(root,g,"m")} =
    {node(root,None,g,"(t0.effect m)")} :=
  {lastproof}.run0 host m w hi h

theorem run_model (hi : host.indirect = none) (fit : m.size = {LIMIT}) (max : m.maxPages = {MAXIMUM}) (h : CatByteTrace.Models m snapshot0.get) :
    {entry(root,g,"m")} =
    {node(root,None,g,"(t0.effect m)")} :=
  run0 host m w hi (CatGrowingCheckpoint.sound {MAXIMUM} t0 m {PATHS}.state0 {DATA}.finalState fit.symm max.symm h {DATA}.verified).1

theorem run_stable (hi : host.indirect = none) (fit : m.size = {LIMIT}) (max : m.maxPages = {MAXIMUM}) (h : CatByteTrace.Models m snapshot0.get)
    (budget : Nat) (enough : 92 ≤ budget) :
    f660 host budget m w 1047792#32 0#32 1048192#32 1047928#32 1624688#32 3#32 =
      .ok [] ⟨t0.effect m, [.i32 1047792#32, .i32 0#32], w⟩ := by
  have ok := run_model host m w hi fit max h
  rw [f660] at ok ⊢
  have done : invoke host 92 Coreutils.module 660 [.i32 1048192#32, .i32 1047928#32, .i32 1624688#32, .i32 3#32]
      ⟨m, [.i32 1047792#32, .i32 0#32], w⟩ ≠ .oof := by rw [ok]; nofun
  rw [← Fuel.invoke_stable host Coreutils.module 92 budget 660 _ _ enough done]
  exact ok

#print axioms run0
#print axioms run_model
#print axioms run_stable
end {NS}
"""
    (directory/(NS+".lean")).write_text(proof)


def main():
    p=argparse.ArgumentParser()
    p.add_argument("wasm",type=Path);p.add_argument("out",type=Path)
    p.add_argument("--frames",type=Path)
    p.add_argument("--seed",type=Path,default=Path(__file__).with_name("locale660-seed.json"))
    p.add_argument("--no-lifts",action="store_true",help="reuse previously generated supplemental lifts")
    a=p.parse_args()
    raw=a.wasm.read_bytes()
    if hashlib.sha256(raw).hexdigest()!=DIGEST: raise ValueError("wrong canonical guest")
    seed={int(x):int(y) for x,y in json.loads(a.seed.read_text()).items()}
    mem=bytearray(LIMIT)
    for k,v in seed.items(): mem[k]=v
    g=Guest(raw,mem,[1047792,0])
    root=g.invoke(660,[1048192,1047928,1624688,3],92)
    if g.read_seed!=seed or root.result!=[] or root.final_globals!=[1047792,0]:
        raise ValueError("different read footprint")
    if a.frames:
        full=Guest(raw,(a.frames/"14bc1.before").read_bytes(),[1047792,0])
        full.invoke(660,[1048192,1047928,1624688,3],92)
        if full.memory!=(a.frames/"14bc1.after").read_bytes() or full.read_seed!=seed:
            raise ValueError("V8 differential failed")
    emit(g,root,a.out,not a.no_lifts)

if __name__=="__main__": main()
