#!/usr/bin/env python3
"""Prepare sparse final projection. All Data and projection checks remain required.

Run before checking the Data shards: use the same complete source snapshot in
the last ordinary Data checkpoint and the sparse projection. No observed
equality of independently proposed snapshots is assumed.
"""
import ast
from pathlib import Path
import re
import sys

out = Path(sys.argv[1])
known = Path(__file__).with_name("CatCommandModeledTransferCore.lean")
target = ast.literal_eval(next(l for l in known.read_text().splitlines()
                              if l.startswith("def known :")).split(" := ",1)[1])
state = re.search(r"^def finalState : Snapshot.State := (state\d+)$",
                  (out/"CatLocale660Data.lean").read_text(),re.M)[1]
pattern = re.compile(rf"^def {state} : Snapshot.State := (.*)$",re.M)
matches = [(p,pattern.search(p.read_text())) for p in out.glob("CatLocale660DataPart*.lean")]
(data_part,m), = [(p,m) for p,m in matches if m is not None]
size,source = ast.literal_eval(m[1])

def literal(xs):
    return "[" + ", ".join(f"({a},{n},{hex(v)})" for a,n,v in xs) + "]"

def overlap(p,regions):
    a,n,_ = p
    return any(a+n>b and b+k>a for b,k,_ in regions)

def tree(rs):
    if len(rs)==1:
        return f".leaf {rs[0][0]} {rs[0][1]}"
    k=len(rs)//2
    return (f".node {min(a for a,b in rs)} {max(b for a,b in rs)} "
            f"({tree(rs[:k])}) ({tree(rs[k:])})")

header = """open Wasm2Lean CatByteTrace
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
"""
def emit(name,imports,ns,lines):
    (out/(name+".lean")).write_text("\n".join("import "+m for m in imports)+"\n"+
        header+f"namespace {ns}\n"+"\n".join(lines)+f"\nend {ns}\n")

ns="CatLocale660SparseParts"
tmod="CatLocale660SparseTarget"
rmod="CatLocale660SparseReduced"
emit(tmod,["CatSnapshotTreeFilter"],ns,[
    f"def target : Snapshot := {literal(target)}",
    f"def tree : CatSnapshotTreeFilter.Tree := {tree([(a,a+n) for a,n,_ in target])}",
    "theorem treeValid : tree.valid = true := by kernel_rfl",
    "theorem treeRanges : tree.ranges = CatSnapshotFilter.targetRanges target := by rfl"])
groups=[source[i:i+32] for i in range(0,len(source),32)]
kept=[[p for p in g if overlap(p,target)] for g in groups]
sparse=[p for g in kept for p in g]
emit(rmod,["CatByteTrace"],ns,[f"def sparse : Snapshot := {literal(sparse)}"])
lines=[]
counter=0
def combine(triples,prefix):
    global counter
    if len(triples)==1: return triples[0]
    k=len(triples)//2
    ls,ld,lp=combine(triples[:k],prefix)
    rs,rd,rp=combine(triples[k:],prefix)
    name=f"{prefix}_{counter}"
    counter+=3
    lines.extend([f"def {name}src : Snapshot := {ls} ++ {rs}",
        f"def {name}dst : Snapshot := {ld} ++ {rd}",
        f"theorem {name}ok : CatSnapshotTreeFilter.filter tree {name}src = {name}dst :=",
        f"  CatSnapshotTreeFilter.appendChecked tree {ls} {rs} _ _ {lp} {rp}"])
    return name+"src",name+"dst",name+"ok"
parts=[]
part_triples=[]
for i in range(0,len(groups),8):
    name=f"CatLocale660SparsePart{i//8}"
    parts.append(name)
    lines=[]
    for j in range(i,min(i+8,len(groups))):
        lines.extend([f"def raw{j} : Snapshot := {literal(groups[j])}",
            f"def kept{j} : Snapshot := {literal(kept[j])}",
            f"theorem check{j} : CatSnapshotTreeFilter.filter tree raw{j} = kept{j} := by kernel_rfl"])
    counter=0
    prefix=f"group{i//8}"
    src,dst,ok=combine([(f"raw{j}",f"kept{j}",f"check{j}")
                        for j in range(i,min(i+8,len(groups)))],prefix)
    lines.extend([f"def {prefix}src : Snapshot := {src}",
        f"def {prefix}dst : Snapshot := {dst}",
        f"theorem {prefix}ok : CatSnapshotTreeFilter.filter tree {prefix}src = {prefix}dst := {ok}"])
    part_triples.append((prefix+"src",prefix+"dst",prefix+"ok"))
    emit(name,[tmod],ns,lines)
lines=[]
counter=0
src,dst,proof=combine(part_triples,"all")
lines.extend([f"def source := {src}",
    f"def computedSparse := {dst}",
    f"theorem filterEq : CatSnapshotTreeFilter.filter tree source = computedSparse := {proof}"])
emit(ns,parts,ns,lines)
# Check the target in independent small groups, retaining only entries
# overlapping *that group*. Both filters are justified by kernel theorems.
pieces=[target[i:i+4] for i in range(0,len(target),4)]
checks=[]
cns="CatLocale660SparseProjection"
for i,g in enumerate(pieces):
    name=f"CatLocale660SparseCheckPart{i}"
    checks.append(name)
    smaller=[p for p in sparse if overlap(p,g)]
    emit(name,[tmod,rmod],cns,[
        f"def chunk{i} : Snapshot := {literal(g)}",
        f"def small{i} : Snapshot := {literal(smaller)}",
        f"theorem filtered{i} : CatSnapshotFilter.filter (CatSnapshotFilter.targetRanges chunk{i}) sparse = small{i} := by kernel_rfl",
        f"theorem smallCheck{i} : CatLocaleTailSeed.projected small{i}.get chunk{i} = true := by kernel_rfl",
        f"theorem checked{i} : CatLocaleTailSeed.projected sparse.get chunk{i} = true := CatSnapshotFilter.projectedFilter sparse chunk{i} small{i} filtered{i} smallCheck{i}"])
    path=out/(name+".lean")
    path.write_text(path.read_text().replace(header+f"namespace {cns}\n",
        f"open Wasm2Lean CatByteTrace {ns}\nnamespace {cns}\n"+header.split("\n",1)[1]))
lines=[f"open {ns}", """private theorem checkedAppend (f : Model) (xs ys : Snapshot)
    (hx : CatLocaleTailSeed.projected f xs = true)
    (hy : CatLocaleTailSeed.projected f ys = true) :
    CatLocaleTailSeed.projected f (xs ++ ys) = true := by
  simp only [CatLocaleTailSeed.projected,List.all_append,Bool.and_eq_true] at *
  exact ⟨hx,hy⟩"""]
counter=0
def combine_checks(pairs):
    global counter
    if len(pairs)==1: return pairs[0]
    k=len(pairs)//2
    l,lp=combine_checks(pairs[:k])
    r,rp=combine_checks(pairs[k:])
    name=f"join{counter}"
    counter+=1
    lines.extend([f"def {name} : Snapshot := {l} ++ {r}",
        f"theorem {name}ok : CatLocaleTailSeed.projected sparse.get {name} = true :=",
        f"  checkedAppend sparse.get {l} {r} {lp} {rp}"])
    return name,name+"ok"
joined,ok=combine_checks([(f"chunk{i}",f"checked{i}") for i in range(len(pieces))])
lines.extend([f"theorem checked : CatLocaleTailSeed.projected sparse.get target = true := {ok}"])
checked_mod="CatLocale660SparseChecked"
agreement_mod="CatLocale660SparseAgreement"
emit(checked_mod,checks,cns,lines)
# Relate the checked concatenation of kept entries to the flat lookup
# snapshot in independent groups. The actual source snapshot is unchanged.
agreement_parts=[]
agreements=[]
flat_mod="CatLocale660SparseFlatGroups"
flat_lines=[]
for i,name in enumerate(parts):
    ag=f"CatLocale660SparseAgreementPart{i}"
    agreement_parts.append(ag)
    ps=[p for g in kept[i*8:(i+1)*8] for p in g]
    flat=f"flat{i}"
    ok=f"flat{i}Ok"
    flat_lines.append(f"def {flat} : Snapshot := {literal(ps)}")
    emit(ag,[name,flat_mod],ns,[f"theorem {ok} : group{i}dst = {flat} := by rfl"])
    agreements.append((f"group{i}dst",flat,ok))
emit(flat_mod,["CatByteTrace"],ns,flat_lines)
lines=[f"open {ns}"]
flat_lines=[f"open {ns}"]
counter=0
def join_agreements(triples):
    global counter
    if len(triples)==1: return triples[0]
    k=len(triples)//2
    l,lf,lp=join_agreements(triples[:k])
    r,rf,rp=join_agreements(triples[k:])
    j=counter
    counter+=3
    name=f"flatAll{j}"
    flat_lines.append(f"def {name} : Snapshot := {lf} ++ {rf}")
    lines.extend([f"theorem {name}Ok : all_{j}dst = {name} := by",
        f"  change {l} ++ {r} = {lf} ++ {rf}",
        f"  rw [{lp}, {rp}]"])
    return f"all_{j}dst",name,name+"Ok"
orig,flat,ok=join_agreements(agreements)
flat_join="CatLocale660SparseFlatJoin"
flat_lines.append(f"theorem flatSame : {flat} = sparse := rfl")
emit(flat_join,[flat_mod,rmod],cns,flat_lines)
lines.extend([f"theorem flatEq : computedSparse = {flat} := {ok}",
    "theorem sameReduced : computedSparse = sparse := flatEq.trans flatSame"])
emit(agreement_mod,[ns,flat_join,*agreement_parts],cns,lines)
emit(cns,[checked_mod,agreement_mod],cns,[f"open {ns}",
    """theorem project (m : Mem) (h : Models m source.get) : Models m target.get :=
  CatSnapshotTreeFilter.project m source target h tree treeValid treeRanges sparse (filterEq.trans sameReduced) checked""",
    "#print axioms project"])
emit("CatLocale660FinalProjection",["CatLocale660Data","CatCommandModeledTransferCore",cns],
     "CatLocale660FinalProjection",[f"open {ns}", """
noncomputable section
def model : Model := CatLocale660Data.finalState.2.get
-- The actual Data checkpoint must check the shared source representation.
theorem actual : CatLocale660Data.finalState.2 = source := rfl
theorem sameTarget : target = CatCommandModeledTransferCore.known := rfl
theorem project (m : Mem) (h : Models m model) :
    Models m CatCommandModeledTransferCore.known.get := by
  rw [←sameTarget]
  apply CatLocale660SparseProjection.project m
  unfold model at h
  rw [actual] at h
  exact h
#print axioms project
end"""])
# Change only the representation of the final literal, never its data
# validation. Its existing checkpoint and Data theorems must still check.
data_part.write_text(f"import {ns}\n"+pattern.sub(
    f"def {state} : Snapshot.State := ({size},{ns}.source)",data_part.read_text()))
(out/"locale660-projection-modules.txt").write_text("\n".join(
    [tmod,rmod,*parts,ns,*checks,checked_mod,flat_mod,flat_join,*agreement_parts,agreement_mod,cns])+"\n")
print(f"generated {len(source)} source entries, {len(sparse)} sparse entries, {len(target)} target ranges")
