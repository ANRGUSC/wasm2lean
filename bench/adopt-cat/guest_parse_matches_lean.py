#!/usr/bin/env python3
"""Generate checked continuation proofs for the canonical f26 startup helper.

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
SCOPED = {26, 813, 814, 816, 817}
LIMIT = 26 * 65536
NS = "CatParseMatches"
DATA = NS+"Data"
PATHS = NS+"Paths"
DATA_CHECK_CHUNK = 350
PROOF_STEP_CHUNK = 250
LARGE_CALL_CHUNK = 64


def rename(f, name):
    return name if f in SCOPED else name.replace(f"f{f}.", f"parseMatches{f}.", 1)


def node(c, st, g, mem):
    if st is None:
        return f"FRes.ok {vals(c.result,g.m.func_type(c.function)[1])} ⟨{mem}, {vals(c.final_globals,g.m.global_types)}, w⟩"
    fl=g.lifted[c.function]
    lf=" ".join(str(n) for n in st.fuel)
    return f"{rename(c.function,st.node.name)} host {c.fuel-1} {lf} {mem} w {args(st.globals,g.m.global_types)} {args(st.registers,fl.ltys)} {args(st.stack,st.node.stack_types)}"


def compressed(step):
    copies={i:(d,s,bytes(v)) for i,d,s,v in step.copies}
    if len(copies)!=len(step.copies): raise ValueError("overlapping copy markers")
    i=0
    while i<len(step.operations):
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
    if copies: raise ValueError("unconsumed copy markers")


def path_op(o):
    if o[0]=="call": return f"t{o[2].ident}"
    if o[0]=="copy":
        _,d,s,n,v=o
        return f"(.copy {d} {s} {n} {hex(v)})"
    k,b,a,v=o
    assert k in ("read","write")
    return f"(.leaf (.{k} .b{b} {a} {v}))"


def op_effect(o,m):
    if o[0]=="call": return f"(t{o[2].ident}.effect {m})"
    if o[0]=="copy":
        _,d,s,n,v=o
        return f"({m}.writeN {d} {n} {hex(v)})"
    k,b,a,v=o
    if k=="read": return m
    return f"({m}.write{b} {a} {v}#{b})"


def valid_op(o,m):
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
        prefix=f"parseMatches{f}"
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


def emit(g,root,directory,make_lifts):
    directory.mkdir(exist_ok=True,parents=True)
    all_functions=sorted(g.lifted)
    missing=sorted(set(all_functions)-SCOPED)
    if make_lifts: supplemental(g.ml.data,missing,directory,g.calls)
    src="""-- Generated by guest_parse_matches_lean.py, not a trusted runtime check.
import Coreutils
import Wasm2Lean
import CatStartupCopy
import Showcase.AbstractCalls
import Wasm2Lean.Fuel
"""
    src+="".join(f"import {NS}Lift{f}\n" for f in missing)
    src+=f"import {PATHS}\nopen Wasm2Lean Coreutils CatStartupCopy {PATHS}\n"
    src+="".join(f"open {NS}Lift{f}\n" for f in missing)
    src+="""
namespace CatParseMatches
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

local macro "step_simp " "[" hs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [optK, callRetK, decodeTuple, decodeVal, I32.isZero_eq, I32.isIdx_eq, I32.ofBool, Nat.reduceBEq,
    Bool.cond_true, Bool.cond_false, Bool.not_true, Bool.not_false, Nat.reduceAdd,
    Nat.add_zero, Nat.zero_add, BitVec.reduceOfNat, BitVec.reduceToNat, BitVec.reduceAdd,
    BitVec.reduceSub, BitVec.reduceMul, BitVec.reduceBEq, BitVec.reduceBNe,
    BitVec.reduceAnd, BitVec.reduceOr, BitVec.reduceXOr, BitVec.reduceULE, BitVec.reduceULT,
    BitVec.reduceSLT, BitVec.reduceSLE, BitVec.reduceSetWidth,
    BitVec.reduceSignExtend, I32.shl, I32.shrU, I32.shrS, I32.rotl, I32.rotr,
    I32.ext8s, I32.ext16s, I32.clz, BitVec.reduceClz, I64.shl, I64.shrU,
    BitVec.reduceHShiftLeft, BitVec.reduceHShiftLeft', BitVec.reduceHShiftRight,
    BitVec.reduceHShiftRight', BitVec.reduceShiftLeft, *, $hs,*])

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
    support=src.replace("namespace CatParseMatches",f"namespace {NS}Support")
    (directory/(NS+"Support.lean")).write_text(support+f"\nend {NS}Support\n")
    defs=[]
    proofs=[]
    chunks=[]
    chunk_steps=0
    operations={}
    for c in reversed(g.calls):
        if proofs and chunk_steps+len(c.steps)>PROOF_STEP_CHUNK:
            chunks.append(proofs)
            proofs=[]
            chunk_steps=0
        chunk_steps+=len(c.steps)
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
            logic=f"  abstract_calls [@{rule}{', ' if facts else ''}{', '.join(facts)}]\n  as_aux_lemma => step_simp []"
            if len(c.steps)>PROOF_STEP_CHUNK and s.before.node.kind=="hdr":
                # Rewrite the abstracted recursive header equation exactly
                # once, then remove it. Leaving it in the simp set permits
                # the same general equation to rewrite the later loop
                # continuation at a smaller fuel, expanding unvisited nodes.
                names=" ".join(["eqStep"]+[f"fact{k}" for k in range(len(facts))])
                logic=(f"  abstract_calls [@{rule}{', ' if facts else ''}{', '.join(facts)}]\n"
                       f"  rename_i {names}\n  rewrite [eqStep]\n  clear eqStep\n"
                       "  as_aux_lemma => step_simp []")
            if c.function==814 and s.before.node.name=="f814.n4" and len(ops)==1:
                # Select the actual branch before simp touches the large
                # inactive bins. These are checked literal rewrites.
                dv=ops[0][3]
                l3,l5=s.before.registers[3],s.before.registers[5]
                first=l5>dv
                logic=(f"  rw [{rule}]\n  rw [show (0#32).toNat + 1624168 = 1624168 by rfl, h, optK]\n"
                       f"  rw [show I32.isZero (I32.ofBool (BitVec.ule {l5}#32 {dv}#32)) = {str(first).lower()} by "
                       f"simp only [I32.isZero_eq, I32.ofBool, BitVec.reduceULE, BitVec.reduceBEq, Bool.cond_false, Bool.cond_true], Bool.cond_{str(first).lower()}]")
                if first:
                    assert l3==0
                    logic+=f"\n  rw [show I32.isZero (I32.ofBool ({l3}#32 == 0#32)) = false by simp only [I32.isZero_eq, I32.ofBool, BitVec.reduceBEq, Bool.cond_true], Bool.cond_false]"
            proofs.append(f"""private theorem step{c.ident}s{i} (hi : host.indirect = none) (h : {name}.Valid m) :
    {node(c,s.before,g,"m")} =
    {node(c,s.after,g,f"({name}.effect m)")} := by
{pre}  change _ = {node(c,s.after,g,mem)}
{chr(10).join(child)}
{logic}
""")
        def join(lo,hi):
            if lo+1==hi:
                return leafs[lo],f"step{c.ident}s{lo}"
            mid=(lo+hi)//2
            left,pl=join(lo,mid); right,pr=join(mid,hi)
            name=f"t{c.ident}g{lo}_{hi}"
            defs.append(f"def {name} : Path := .seq {left} {right}")
            thm=f"step{c.ident}g{lo}_{hi}"
            proofs.append(f"""private theorem {thm} (hi : host.indirect = none) (h : {name}.Valid m) :
    {node(c,c.steps[lo].before,g,"m")} =
    {node(c,c.steps[hi-1].after,g,f"({name}.effect m)")} := by
  change {left}.Valid m ∧ {right}.Valid ({left}.effect m) at h
  change _ = {node(c,c.steps[hi-1].after,g,f"({right}.effect ({left}.effect m))")}
  rw [{pl} host m w hi h.1, {pr} host _ w hi h.2]
""")
            return name,thm
        name,thm=join(0,len(leafs))
        defs.append(f"def t{c.ident} : Path := {name}")
        proofs.append(f"""theorem run{c.ident} (hi : host.indirect = none) (h : t{c.ident}.Valid m) :
    {entry(c,g,"m")} =
    {node(c,None,g,f"(t{c.ident}.effect m)")} := by
  rw [{rename(c.function, f"f{c.function}.eq_succ")}]
  exact {thm} host m w hi h
""")
    if proofs: chunks.append(proofs)
    # Each module has bounded proof size; all already checked callees are
    # imported via the preceding part. This also bounds elaborator caches.
    previous=NS+"Support"
    opened=[previous]
    def module(name, imports, namespaces, proofs):
        # Reuse the local congr / simplification commands without reimporting
        # all lift modules directly. Their namespaces are available from Support.
        body=common[common.index("open Wasm2Lean Coreutils"):]
        body=body.replace("namespace CatParseMatches",f"namespace {name}")
        body=body.replace(f"namespace {name}", "open "+" ".join(namespaces)+f"\nnamespace {name}",1)
        source="".join(f"import {dep}\n" for dep in imports)+body+"\n"+"\n".join(proofs)+f"\nend {name}\n"
        (directory/(name+".lean")).write_text(source)

    for i,chunk in enumerate(chunks):
        ns=f"{NS}ProofPart{i}"
        # A single invocation can exceed the outer chunk limit. Split its
        # balanced continuation tree into independent bounded subtrees,
        # exporting only each subtree root, not its individual step lemmas.
        runs=[p for p in chunk if p.startswith("theorem run")]
        leaves=[p for p in chunk if re.match(r"private theorem step\d+s\d+ ",p)]
        if len(leaves)>PROOF_STEP_CHUNK:
            assert len(runs)==1
            def bounds(p):
                if m:=re.match(r"private theorem step\d+s(\d+) ",p):
                    x=int(m[1]); return x,x+1
                if m:=re.match(r"private theorem step\d+g(\d+)_(\d+) ",p):
                    return int(m[1]),int(m[2])
                return None
            def subtrees(lo,hi,limit=LARGE_CALL_CHUNK):
                if hi-lo<=limit:
                    yield lo,hi
                else:
                    mid=(lo+hi)//2
                    yield from subtrees(lo,mid,limit)
                    yield from subtrees(mid,hi,limit)
            def extract(proofs,lo,hi):
                subtree=[]
                rest=[]
                for p in proofs:
                    b=bounds(p)
                    if b and lo<=b[0] and b[1]<=hi:
                        if b==(lo,hi):
                            p=p.replace("private theorem ", "theorem ",1)
                        subtree.append(p)
                    else:
                        rest.append(p)
                assert len(subtree)==2*(hi-lo)-1
                return subtree,rest
            imports=[]
            remaining=list(chunk)
            for j,(lo,hi) in enumerate(subtrees(0,len(leaves))):
                subtree,remaining=extract(remaining,lo,hi)
                sub=f"{ns}Chunk{j}"
                # f303's first 52 nodes include substantially larger
                # equations than its subsequent loops; cap their per-module
                # proof footprint at 13 steps. This is a pinned input split.
                if (i,j)==(14,0):
                    pieces=[]
                    for k,(plo,phi) in enumerate(subtrees(lo,hi,13)):
                        piece,subtree=extract(subtree,plo,phi)
                        part=f"{sub}Piece{k}"
                        module(part,[previous],opened,piece)
                        pieces.append(part)
                    module(sub,pieces,opened+pieces,subtree)
                else:
                    module(sub,[previous],opened,subtree)
                imports.append(sub)
            module(ns,imports,opened+imports,remaining)
        else:
            module(ns,[previous],opened,chunk)
        previous=ns
        opened.append(ns)
    lastproof=previous
    # Compress adjacent seed bytes into little-endian range values.
    items=[]
    for a,v in sorted(g.read_seed.items()):
        if items and a==items[-1][0]+items[-1][1]:
            p,n,w=items[-1]
            items[-1]=(p,n+1,w+(v<<(8*n)))
        else: items.append((a,1,v))
    data=f"""-- Generated by guest_parse_matches_lean.py from the canonical input footprint.
import Wasm2Lean
import CatStartupCopy
open Wasm2Lean CatStartupCopy
namespace {PATHS}
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
"""+ "\n".join(defs)+"\n"
    data+="def snapshot0 : Snapshot.Seed := ["+", ".join(f"({a},{n},{hex(v)})" for a,n,v in items)+"]\n"
    data+=f"theorem preserves_size (m : Mem) : (t0.effect m).size = m.size := Path.size t0 m\nend {PATHS}\n"
    (directory/(PATHS+".lean")).write_text(data)
    checks=[]
    latest=0
    def next_snapshot(ops):
        nonlocal latest
        ws=[]
        for o in ops:
            if o[0]=="write": ws.append((o[2],o[1]//8,o[3]))
            elif o[0]=="copy": ws.append((o[1],o[3],o[4]))
            else: assert o[0]=="read"
        before=latest
        if ws:
            latest+=1
            expr=f"snapshot{before}"
            for a,n,v in ws: expr=f"({a},{n},{hex(v)}) :: {expr}"
            checks.append(f"def snapshot{latest} : Snapshot.Seed := {expr}")
        return before,latest
    def atomic(name,path,ops):
        before,after=next_snapshot(ops)
        checks.append(f"theorem {name} : Snapshot.applyPath {path} {LIMIT} snapshot{before} = some snapshot{after} := krfl%")
        return name,path,before,after
    def compose(name,path,left,right):
        l,lp,before,mid=left
        r,rp,m2,after=right
        assert mid==m2
        checks.append(f"theorem {name} : Snapshot.applyPath {path} {LIMIT} snapshot{before} = some snapshot{after} := Snapshot.applySeq {lp} {rp} {LIMIT} snapshot{before} snapshot{mid} snapshot{after} {l} {r}")
        return name,path,before,after
    def verify_op(c,i,lo,hi,ops):
        # If this trace slice has no callee, its bounded check is a single
        # kernel reduction. Otherwise descend into the call tree and combine.
        name=f"v{c.ident}s{i}o{lo}_{hi}"
        path=seq([path_op(o) for o in ops[lo:hi]])
        if not any(o[0]=="call" for o in ops[lo:hi]):
            return atomic(name,path,ops[lo:hi])
        if lo+1==hi:
            return verify_call(ops[lo][2])
        mid=(lo+hi)//2
        l=verify_op(c,i,lo,mid,ops);r=verify_op(c,i,mid,hi,ops)
        return compose(name,path,l,r)
    def verify_call(c):
        segments=[]
        for i,s in enumerate(c.steps):
            path=f"t{c.ident}s{i}"
            ops=operations[(c.ident,i)]
            if not any(o[0]=="call" for o in ops):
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
        checks.append(f"theorem v{c.ident} : Snapshot.applyPath t{c.ident} {LIMIT} snapshot{before} = some snapshot{after} := {th}")
        return f"v{c.ident}",f"t{c.ident}",before,after
    th,_,before,after=verify_call(root)
    assert before==0
    previous=PATHS
    namespaces=[PATHS]
    for i in range(0,len(checks),DATA_CHECK_CHUNK):
        ns=f"{NS}DataPart{i//DATA_CHECK_CHUNK}"
        source=(f"import {previous}\nopen Wasm2Lean CatStartupCopy "+" ".join(namespaces)+f"\nnamespace {ns}\n"
                "set_option maxRecDepth 100000\nset_option maxHeartbeats 0\nset_option Elab.async false\n"
                +"\n".join(checks[i:i+DATA_CHECK_CHUNK])+f"\nend {ns}\n")
        (directory/(ns+".lean")).write_text(source)
        previous=ns
        namespaces.append(ns)
    data=f"import {previous}\nopen Wasm2Lean CatStartupCopy "+" ".join(namespaces)+f"""
namespace {DATA}
def snapshot0 : Snapshot.Seed := {PATHS}.snapshot0
def t0 : Path := {PATHS}.t0
def finalSnapshot : Snapshot.Seed := snapshot{after}
theorem verified : Snapshot.applyPath t0 {LIMIT} snapshot0 = some finalSnapshot := {th}
#print axioms verified
end {DATA}
"""
    (directory/(DATA+".lean")).write_text(data)
    proof=f"""import {lastproof}
import {DATA}
open Wasm2Lean Coreutils CatStartupCopy {PATHS}
namespace {NS}
variable {{σ : Type}} (host : Host σ) (m : Mem) (w : World σ)
attribute [local irreducible] Coreutils.module f26

theorem run0 (hi : host.indirect = none) (h : t0.Valid m) :
    {entry(root,g,"m")} =
    {node(root,None,g,"(t0.effect m)")} :=
  {lastproof}.run0 host m w hi h

theorem run_model (hi : host.indirect = none) (fit : {LIMIT} ≤ m.size) (h : CatByteTrace.Models m snapshot0.get) :
    {entry(root,g,"m")} =
    {node(root,None,g,"(t0.effect m)")} :=
  run0 host m w hi (Snapshot.sound t0 m {LIMIT} snapshot0 {DATA}.finalSnapshot fit h {DATA}.verified).1

theorem run_stable (hi : host.indirect = none) (fit : {LIMIT} ≤ m.size) (h : CatByteTrace.Models m snapshot0.get)
    (budget : Nat) (enough : 92 ≤ budget) :
    f26 host budget m w 982368#32 0#32 982432#32 982688#32 982496#32 1#32 =
      .ok [] ⟨t0.effect m, [.i32 982368#32, .i32 0#32], w⟩ := by
  have ok := run_model host m w hi fit h
  rw [f26] at ok ⊢
  have done : invoke host 92 Coreutils.module 26 [.i32 982432#32, .i32 982688#32, .i32 982496#32, .i32 1#32]
      ⟨m, [.i32 982368#32, .i32 0#32], w⟩ ≠ .oof := by rw [ok]; nofun
  rw [← Fuel.invoke_stable host Coreutils.module 92 budget 26 _ _ enough done]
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
    p.add_argument("--seed",type=Path,default=Path(__file__).with_name("parse-matches-seed.json"))
    p.add_argument("--no-lifts",action="store_true",help="reuse previously generated supplemental lifts")
    a=p.parse_args()
    raw=a.wasm.read_bytes()
    if hashlib.sha256(raw).hexdigest()!=DIGEST: raise ValueError("wrong canonical guest")
    seed={int(x):int(y) for x,y in json.loads(a.seed.read_text())}
    mem=bytearray(LIMIT)
    for k,v in seed.items(): mem[k]=v
    g=Guest(raw,mem,[982368,0])
    root=g.invoke(26,[982432,982688,982496,1],92)
    if g.read_seed!=seed or root.result!=[] or root.final_globals!=[982368,0]:
        raise ValueError("different read footprint")
    if a.frames:
        full=Guest(raw,(a.frames/"140e.before").read_bytes(),[982368,0])
        full.invoke(26,[982432,982688,982496,1],92)
        if full.memory!=(a.frames/"140e.after").read_bytes() or full.read_seed!=seed:
            raise ValueError("V8 differential failed")
    emit(g,root,a.out,not a.no_lifts)

if __name__=="__main__": main()
