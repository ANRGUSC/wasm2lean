#!/usr/bin/env python3
"""Generate replayable certificates for canonical no-option cat cleanup.

The small evaluator only *proposes* a trace. Lean checks each read and
write against the finite preheader layout and independently rewrites the
lifted guest functions against it. An incorrect proposal fails to prove.
"""
import argparse
import hashlib
import json
import operator
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from wasm2lean.lift import ModuleLifter  # noqa: E402

DIGEST = "316191156f08cebc9c0f3e1046a5e1163a316a17fc9810c0db82f19ee7f95fa0"
BINARY = {
    "add": operator.add, "sub": operator.sub, "mul": operator.mul,
    "and": operator.and_, "or": operator.or_, "xor": operator.xor,
    "shrU": lambda x, y: x >> (y % 32),
    "shl": lambda x, y: x << (y % 32),
    "rotl": lambda x, y: (x << (y % 32)) | (x >> (32 - y % 32)),
    "ne": operator.ne, "eq": operator.eq, "ltU": operator.lt,
    "geU": operator.ge, "gtU": operator.gt,
}


def execute(lift, words, index, args, visits):
    """Follow the integer-only cleanup path. Record nested calls in order."""
    module = lift.m
    _, locals_, code = module.funcs[index - module.n_imported_funcs]
    registers = list(args) + [0] * len(locals_)
    stack, log = [], []

    if index == 817:
        # The allocator trace is indexed by the same program points as the
        # lift. This lets each Lean lemma stop at a real Wasm continuation.
        fn = lift.lifters[817]
        code = fn.root
        nodes = {(n.L.id, n.pos): int(n.name.split(".n")[1]) for n in fn.nodes.values()}
        visits[args[0]] = []

    def block(instructions):
        wrapped = index == 817
        code_list = instructions.instrs if wrapped else instructions
        for i, (op, *a) in enumerate(code_list):
            if wrapped and (instructions.id, i) in nodes:
                visits[args[0]].append((nodes[instructions.id, i], len(log), registers.copy()))
            if op in ("loop", "block"):
                while True:
                    depth = block(a[1])
                    if depth is not None and depth > 0:
                        return depth - 1
                    if depth != 0 or op != "loop":
                        break
            elif op == "br":
                return a[0]
            elif op == "br_if":
                if stack.pop():
                    return a[0]
            elif op == "return":
                # Leave all structures in the current call.
                return sys.maxsize
            elif op in ("i32.const", "i64.const"):
                stack.append(a[0])
            elif op == "local.get":
                stack.append(registers[a[0]])
            elif op == "local.set":
                registers[a[0]] = stack.pop()
            elif op == "local.tee":
                registers[a[0]] = stack[-1]
            elif op in ("ibinop", "irelop"):
                y, x = stack.pop(), stack.pop()
                stack.append(BINARY[a[1]](x, y) & 0xffffffff)
            elif op == "ieqz":
                stack.append(int(stack.pop() == 0))
            elif op == "iunop" and a[1] == "clz":
                stack.append(32 - stack.pop().bit_length())
            elif op == "select":
                cond, y, x = stack.pop(), stack.pop(), stack.pop()
                stack.append(x if cond else y)
            elif op == "load" and a[0] == "i32":
                p = stack.pop() + a[2]
                stack.append(words[p])
                log.append(("read", p, words[p]))
            elif op == "store":
                v, p = stack.pop(), stack.pop() + a[2]
                words[p] = v
                if a[0] == "i32":
                    log.append(("write", p, v))
                elif a[0] == "i64" and v == 0:
                    words[p + 4] = 0
                    log.append(("clear", p, 0))
                else:
                    raise ValueError("unexpected store")
            elif op in ("call", "call_indirect"):
                if op == "call_indirect" and stack.pop() != 107:
                    raise ValueError("unexpected destructor")
                callee = a[0] if op == "call" else 250
                params = (stack.pop(), stack.pop())[::-1] if callee == 96 else (stack.pop(),)
                log.append((callee, params, execute(lift, words, callee, params, visits)))
            else:
                raise ValueError(op)
        if wrapped and (instructions.id, len(code_list)) in nodes:
            visits[args[0]].append((nodes[instructions.id, len(code_list)], len(log), registers.copy()))

    block(code)
    return log


def sequence(terms):
    """Build a balanced Trace.seq tree to bound elaborator recursion."""
    if len(terms) == 1:
        return terms[0]
    if not terms:
        raise ValueError("empty cleanup trace")
    mid = len(terms) // 2
    return f"(.seq {sequence(terms[:mid])}\n    {sequence(terms[mid:])})"


def path(log):
    parts = []
    for op, p, v in log:
        if isinstance(op, int):
            parts.append(call_id(op, p))
        elif op == "clear":
            parts.append(f"(.clear {p})")
        else:
            parts.append(f"(.{op} {p} {v})")
    return sequence(parts)


def call_id(op, params):
    return f"t{op}_{params[0]}"


def lookup(items):
    if not items:
        return "none"
    i = len(items) // 2
    k, v = items[i]
    return (f"(bif a == {k} then some {v} else bif Nat.ble a {k} then\n    {lookup(items[:i])}"
            f" else\n    {lookup(items[i+1:])})")


def trace_paths(log):
    for op, params, body in log:
        if isinstance(op, int):
            if op == 816:
                [(target, _, body)] = body
                if target != 817:
                    raise ValueError("unexpected allocator")
            else:
                yield from trace_paths(body)
            yield call_id(op, params), op, params, body


def data(layout, calls, groups, pieces):
    definitions = []
    for name, op, _, body in calls:
        if op != 816 or len(pieces[name]) == 1:
            expr = path(body)
        else:
            parts = []
            for i, (_, log, _) in enumerate(pieces[name]):
                part = piece_name(name, pieces[name], i)
                definitions.append(f"def {part} : Trace :=\n  {path(log)}")
                parts.append(part)
            expr = sequence(parts)
        definitions.append(f"def {name} : Trace :=\n  {expr}")
    definitions.extend(f"def {name} : Trace :=\n  {path(body)}" for name, body in groups)
    steps = sequence([name for name, _ in groups])
    # Each certificate check uses the same state as the corresponding
    # Trace.seq node. Split checks keep kernel memory bounded on CI.
    checks = []
    def check(parts, model):
        if len(parts) == 1:
            name = f"check_{parts[0]}"
            checks.append(f"theorem {name} : {parts[0]}.check {model} = true := krfl%")
            return name
        mid = len(parts) // 2
        left = check(parts[:mid], model)
        prefix = sequence(parts[:mid])
        right = check(parts[mid:], f"(Trace.update {prefix} {model})")
        return f"(checkSeq _ _ _ {left} {right})"

    verified_drop = check([name for name, _ in groups], "seed")
    verified_name = check(["t816_1624672"], "(dropPath.update seed)")
    verified_writer = check(["t816_1668400"], "writerModel")
    return f"""-- Generated by generate-heap.py from canonical Wasm and heap-layout.json.
import Wasm2Lean
import CatHeapTrace
open CatHeapTrace
namespace CatHeapData
set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

def seed : Trace.Model := fun a =>
  if (982368 ≤ a ∧ a + 4 ≤ 982528) ∨
      (1048224 ≤ a ∧ a + 4 ≤ 1623772) ∨ 1624160 ≤ a then
    {lookup(sorted(layout.items()))}
  else none
""" + "\n\n".join(definitions) + f"""

def dropPath : Trace := {steps}
def mainPath : Trace := .seq dropPath t816_1624672
def writerModel : Trace.Model := fun a =>
  if 1624160 ≤ a then mainPath.update seed a else none

private theorem checkSeq (x y : Trace) (seed : Trace.Model)
    (hx : x.check seed = true) (hy : y.check (x.update seed) = true) :
    (Trace.seq x y).check seed = true := by
  simp only [Trace.check, hx, hy, Bool.and_self]

{chr(10).join(checks)}

theorem verified : mainPath.check seed = true ∧ t816_1668400.check writerModel = true := by
  have hd : dropPath.check seed = true := {verified_drop}
  exact ⟨checkSeq _ _ _ hd {verified_name}, {verified_writer}⟩

#print axioms verified
end CatHeapData
"""


STEPS = """
@[local congr] theorem lazyCond {α : Type} (b b' : Bool) (h : b = b') (x y : α) :
    (bif b then x else y) = (bif b' then x else y) := by rw [h]

@[local congr] theorem lazyOpt {α β : Type} (x x' : Option β) (h : x = x') (f : β → α) (e : α) :
    optK x f e = optK x' f e := by rw [h]

@[local congr] theorem lazyCall {σ α : Type} (rs gs : List ValType) (r r' : FRes σ) (h : r = r')
    (ok : Tuple rs → Mem → Tuple gs → World σ → α) (trap : Store σ → α)
    (exit : BitVec 32 → Store σ → α) (oof invalid unsupported : α) :
    callRetK rs gs r ok trap exit oof invalid unsupported =
      callRetK rs gs r' ok trap exit oof invalid unsupported := by rw [h]

local macro "heap_step " "[" hs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [callRetK, decodeTuple, decodeVal, optK, I32.isZero_eq, I32.ofBool,
    Bool.cond_true, Bool.cond_false, Nat.reduceAdd, Nat.add_zero, Nat.zero_add,
    I32.shl, I32.shrU, I32.rotl, I32.clz, BitVec.reduceClz, BitVec.reduceHShiftLeft,
    BitVec.reduceHShiftLeft', BitVec.reduceHShiftRight, BitVec.reduceHShiftRight',
    BitVec.reduceShiftLeft, BitVec.reduceToNat, BitVec.reduceAdd,
    BitVec.reduceSub, BitVec.reduceMul, BitVec.reduceBEq, BitVec.reduceBNe, BitVec.reduceAnd,
    BitVec.reduceOr, BitVec.reduceXOr, BitVec.reduceULE, BitVec.reduceULT, *, $hs,*])
"""


def chunks(log, visits):
    """Cut long dlmalloc paths on lifted boundaries, outside inner loops."""
    points = [0]
    previous = 0
    for i, (node, pos, _) in enumerate(visits):
        if node not in (2, 10, 21, 29, 19, 9) or pos - previous < 8 or len(log) - pos < 5:
            continue
        points.append(i)
        previous = pos
    points.append(len(visits))
    result = []
    for lo, hi in zip(points, points[1:]):
        start = visits[lo][1]
        end = visits[hi][1] if hi < len(visits) else len(log)
        out = visits[hi] if hi < len(visits) else None
        result.append((visits[lo:hi], log[start:end], out))
    return result


def node_call(state, memory):
    if state is None:
        return f".ok [] ⟨{memory}, [.i32 sp, .i32 g], w⟩"
    node, _, registers = state
    locals_ = " ".join(f"{v}#32" for v in registers)
    return f"f817.n{node} host {budget(4)} {memory} w sp g\n      {locals_}"


def piece_name(name, segments, i):
    return name if len(segments) == 1 else f"{name}s{i}"


def certify_free(name, addr, segments):
    src = []
    proof = []
    for i, ((nodes, _, out), projection) in enumerate(zip(segments, projections(segments))):
        part = piece_name(name, segments, i)
        def solve(steps):
            rules = ", ".join(f"@f817.n{k}.eq" + ("_succ" if k in (23, 37, 40) else "")
                              for k, _, _ in steps)
            return f"  abstract_calls [{rules}, h]\n  as_aux_lemma => heap_step [h]"

        theorem = f"part{addr}_{i}"
        cut = next((j for j, (k, _, _) in enumerate(nodes) if k == 29), 0)
        # The large-bin unlink first locates the parent without changing
        # memory. Keep that search separate from the tree update at n29.
        start = nodes[0]
        prefix = ""
        if cut:
            src.append(f"""
private theorem {theorem}Find (h : {part}.Valid m) :
    {node_call(start, "m")} =
    {node_call(nodes[cut], "m")} := by
  dsimp only [{part}, Trace.Valid, Trace.effect] at h
{solve(nodes[:cut])}
""")
            prefix = f"  rw [{theorem}Find host fuel m w sp g h]\n"
        src.append(f"""
private theorem {theorem} (h : {part}.Valid m) :
    {node_call(start, "m")} =
    {node_call(out, f"({part}.effect m)")} := by
{prefix}  dsimp only [{part}, Trace.Valid, Trace.effect] at h ⊢
{solve(nodes[cut:])}
""")
        proof.append(f"  rw [{theorem} host fuel _ w sp g {projection}]")
    if len(segments) > 1:
        proof.insert(0, f"  dsimp only [{name}, Trace.Valid, Trace.effect] at h ⊢")
    steps = "\n".join(proof)
    src.append(f"""
theorem {free_name(addr)} (h : {name}.Valid m) :
    f816 host {budget(6)} m w sp g {addr}#32 =
      .ok [] ⟨{name}.effect m, [.i32 sp, .i32 g], w⟩ := by
  rw [f816.eq_succ, f816.n0.eq, f817.eq_succ]
{steps}
  simp only [callRetK, decodeTuple, decodeVal]
""")
    return "".join(src)


def free_proofs(calls, pieces):
    src = f"""-- Generated by generate-heap.py. Each theorem invokes the actual free.
import Coreutils
import Showcase.AbstractCalls
import CatHeapData
open Wasm2Lean Coreutils CatHeapTrace CatHeapData
namespace CatHeapFree
set_option linter.all false
set_option maxHeartbeats 150000
set_option maxRecDepth 30000
set_option Elab.async false
attribute [local irreducible] Coreutils.module f816 f817
  Mem.write32 Mem.write64 Mem.load32 Mem.store32 Mem.store64

{STEPS}

variable {{σ : Type}} (host : Host σ) (fuel : Nat) (m : Mem) (w : World σ) (sp g : BitVec 32)
"""
    for name, op, params, _ in calls:
        if op == 816:
            src += certify_free(name, params[0], pieces[name])
    return src + """
#print axioms freeName
#print axioms freeWriter
end CatHeapFree
"""


def free_name(addr):
    return {1624672: "freeName", 1668400: "freeWriter"}.get(addr, f"free{addr}")


def budget(n):
    return "(fuel" + "+1" * n + ")"


def projections(xs, root="h"):
    """Projection paths for the balanced sequence produced by sequence()."""
    if len(xs) == 1:
        yield root
    else:
        mid = len(xs) // 2
        yield from projections(xs[:mid], root + ".1")
        yield from projections(xs[mid:], root + ".2")


def calls_at(name, log, fuel):
    proof = f"  dsimp only [{name}, Trace.Valid, Trace.effect] at h ⊢\n"
    used = ["h"]
    for (op, p, _), src in zip(log, projections(log)):
        if not isinstance(op, int):
            continue
        if op == 816:
            theorem, need = "CatHeapFree." + free_name(p[0]), 6
        elif op == 96:
            theorem, need = "arc" + str(p[0]), 10
        else:
            theorem, need = "osString", 9
        label = f"c{p[0]}"
        args = "host" if op == 816 else "strict nan"
        proof += f"  have {label} := {theorem} {args} {budget(fuel-need)} _ w sp g {src}\n"
        proof += f"  simp only [Nat.add_assoc, Nat.reduceAdd] at {label}\n"
        used.append(label)
    return proof, ", ".join(used)


def entry_steps(body):
    """Unroll each of the two single-item nested vector traversals."""
    calls = [f"c{p[0]}" for op, p, _ in body if isinstance(op, int)]
    if len(calls) != 7:
        raise ValueError("unexpected entry drop")
    return f"""  rw [f72.n3.eq_succ]
  heap_step [h, {calls[0]}, f72.n5.eq]
  rw [f72.n9.eq_succ]
  heap_step [h]
  rw [f72.n12.eq_succ]
  heap_step [h, {calls[1]}, {calls[2]}, {calls[3]}, f72.n16.eq, f72.n21.eq,
    f72.n11.eq, f72.n15.eq, f72.n20.eq, f72.n8.eq, f72.n10.eq]
  rw [f72.n14.eq_succ]
  heap_step [h]
  rw [f72.n19.eq_succ]
  heap_step [h, {calls[4]}, {calls[5]}, {calls[6]}, f72.n24.eq, f72.n26.eq,
    f72.n18.eq, f72.n23.eq, f72.n25.eq, f72.n13.eq, f72.n17.eq, f72.n22.eq]"""


def drop_proofs(calls, groups):
    steps = STEPS.replace("I32.isZero_eq, I32.ofBool", "Nat.add_assoc, I32.isZero_eq, I32.ofBool")
    result = f"""-- Generated by generate-heap.py. The default ArgMatches destructor.
import CatHeapFree
import CatEntry
open Wasm2Lean Coreutils CatHeapTrace CatHeapData
namespace CatHeapDrop
set_option linter.all false
set_option maxHeartbeats 400000
set_option Elab.async false
set_option maxRecDepth 30000

{steps}

theorem slot107 : tableLookup Coreutils.module.elems 107 = some 250 := by
  rw [tableLookup_eq]
  kernel_rfl
theorem signature250 : Coreutils.module.funcType 250 = some ⟨[.i32], []⟩ := by kernel_rfl
theorem notImported250 : ¬ 250 < Coreutils.module.nImportedFuncs := by
  have h : Coreutils.module.nImportedFuncs = 14 := by kernel_rfl
  rw [h]
  decide

variable (strict : Bool) (nan : NanChoice) (fuel : Nat) (m : Mem)
  (w : World Wasi.State) (sp g : BitVec 32)

local notation "host" => Wasi.host Coreutils.module nan strict

theorem typed_drop (a : BitVec 32) :
    callIndirectFn (mkEnv Coreutils.module host fuel)
      0 ⟨[.i32], []⟩ 107#32 [.i32 a] ⟨m, [.i32 sp, .i32 g], w⟩ =
    f250 host fuel m w sp g a := by
  simp only [callIndirectFn, mkEnv, Wasi.host, CatEntry.table_static, slot107,
    signature250, callFn, notImported250, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
    Nat.not_lt_zero, Bool.false_eq_true, not_false_eq_true, false_or, ↓reduceIte]
  rfl

attribute [local irreducible] Coreutils.module f72 f96 f250 f816 Mem.write32 Mem.store32 Mem.load32
"""
    for name, op, params, body in calls:
        if op == 816:
            continue
        if op == 250:
            title, n, extra = "osString", 9, ""
        else:
            title, n, extra = f"arc{params[0]}", 10, ", f96.n2.eq, typed_drop"
        proof, used = calls_at(name, body, n-1)
        abstract = f"@f{op}.n0.eq, @f{op}.n1.eq{extra}".replace(", f96.", ", @f96.")
        abstract = abstract.replace(", typed_drop", ", @typed_drop")
        args = " ".join(f"{x}#32" for x in params)
        result += f"""
theorem {title} (h : {name}.Valid m) :
    f{op} host {budget(n)} m w sp g {args} =
      .ok [] ⟨{name}.effect m, [.i32 sp, .i32 g], w⟩ := by
{proof}  rw [f{op}.eq_succ]
  abstract_calls [{abstract}, {used}]
  as_aux_lemma => heap_step [h]
"""

    # The local values below are the compiled outer loop's live registers.
    # Lean checks each next register tuple by rewriting the lifted body.
    states = []
    base = 1679440
    prior = [0] * 9
    for i, (_, entry) in enumerate(groups[1:-1]):
        states.append([982396, base, 11, i, *prior])
        strings, items = entry[17][2], entry[19][2]
        prior = [base + i*60, 1, 1, strings, items, strings, 0, items+12, 1]
    states.append([982396, base, 11, 11, *prior])

    def continuation(i, memory):
        regs = " ".join(f"{v}#32" for v in states[i])
        head = "f72.n2" if i == 11 else "f72.n3"
        lf = "" if i == 11 else " " + budget(11-i)
        return f"{head} host {budget(11)}{lf} {memory} w sp g\n      {regs}"

    for i, (name, body) in enumerate(groups):
        proof, used = calls_at(name, body, 11)
        if i == 0:
            lhs = f"f72 host {budget(12)} m w sp g 982396#32"
            step, rules = "f72.eq_succ", "f72.n0.eq, f72.n1.eq"
        elif i == len(groups)-1:
            lhs = continuation(11, "m")
            step, rules = "f72.n2.eq", "f72.n4.eq, f72.n6.eq"
        else:
            lhs = continuation(i-1, "m")
        if 0 < i < len(groups)-1:
            logic = entry_steps(body)
        else:
            logic = f"""  rw [{step}]
  abstract_calls [{rules.replace("f72.", "@f72.")}, {used}]
  as_aux_lemma => heap_step [h]"""
        rhs = (continuation(i, f"({name}.effect m)") if i < len(groups)-1 else
               f".ok [] ⟨{name}.effect m, [.i32 sp, .i32 g], w⟩")
        result += f"""
theorem run_{name} (h : {name}.Valid m) :
    {lhs} =
    {rhs} := by
{proof}{logic}
"""
    result += f"""
theorem drop (h : dropPath.Valid m) :
    f72 host (fuel+12) m w sp g 982396#32 =
      .ok [] ⟨dropPath.effect m, [.i32 sp, .i32 g], w⟩ := by
  dsimp only [dropPath, Trace.Valid, Trace.effect] at h ⊢
  change f72 host {budget(12)} m w sp g 982396#32 = _
"""
    for (name, _), src in zip(groups, projections(groups)):
        result += f"  rw [run_{name} strict nan fuel _ w sp g {src}]\n"
    return result + """
#print axioms typed_drop
#print axioms drop
end CatHeapDrop
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("wasm", type=Path)
    parser.add_argument("out", type=Path)
    args = parser.parse_args()
    wasm = args.wasm.read_bytes()
    if hashlib.sha256(wasm).hexdigest() != DIGEST:
        parser.error("expected canonical normalized cat")
    lift = ModuleLifter(wasm, "Coreutils")
    lift.build(only={817})
    visits = {}
    layout = {int(k): v for k, v in json.loads((HERE / "heap-layout.json").read_text()).items()}
    words = layout.copy()
    drop = execute(lift, words, 72, (982396,), visits)
    name = execute(lift, words, 816, (1624672,), visits)
    # Shutdown changes the stack and writer state. Use only allocator words.
    heap = {a: v for a, v in words.items() if a >= 1624160}
    writer = execute(lift, heap, 816, (1668400,), visits)
    calls = list(trace_paths(drop + [(816, (1624672,), name), (816, (1668400,), writer)]))
    # f72 includes a prelude, eleven iterations and a final release.
    if len(drop) != 5 + 11 * 28 + 3:
        raise ValueError("unexpected shape of ArgMatches destructor")
    groups = [("prelude", drop[:5])]
    groups.extend((f"entry{i}", drop[5+28*i:33+28*i]) for i in range(11))
    groups.append(("epilogue", drop[313:]))
    pieces = {key: chunks(body, visits[params[0]])
              for key, op, params, body in calls if op == 816}
    args.out.mkdir(parents=True, exist_ok=True)
    (args.out / "CatHeapData.lean").write_text(data(layout, calls, groups, pieces))
    (args.out / "CatHeapFree.lean").write_text(free_proofs(calls, pieces))
    (args.out / "CatHeapDrop.lean").write_text(drop_proofs(calls, groups))


if __name__ == "__main__":
    main()
