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


def execute(module, words, index, args):
    """Follow the integer-only cleanup path. Record nested calls in order."""
    _, locals_, code = module.funcs[index - module.n_imported_funcs]
    registers = list(args) + [0] * len(locals_)
    stack, log = [], []

    def block(instructions):
        for op, *a in instructions:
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
                log.append((callee, params, execute(module, words, callee, params)))
            else:
                raise ValueError(op)

    block(code)
    return log


def sequence(terms):
    """Build a balanced Trace.seq tree to bound elaborator recursion."""
    if len(terms) == 1:
        return terms[0]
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


def data(layout, calls, groups):
    definitions = [f"def {name} : Trace :=\n  {path(body)}"
                   for name, _, _, body in calls]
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


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("wasm", type=Path)
    parser.add_argument("out", type=Path)
    args = parser.parse_args()
    wasm = args.wasm.read_bytes()
    if hashlib.sha256(wasm).hexdigest() != DIGEST:
        parser.error("expected canonical normalized cat")
    module = ModuleLifter(wasm, "Coreutils").m
    layout = {int(k): v for k, v in json.loads((HERE / "heap-layout.json").read_text()).items()}
    words = layout.copy()
    drop = execute(module, words, 72, (982396,))
    name = execute(module, words, 816, (1624672,))
    # Shutdown changes the stack and writer state. Use only allocator words.
    heap = {a: v for a, v in words.items() if a >= 1624160}
    writer = execute(module, heap, 816, (1668400,))
    calls = list(trace_paths(drop + [(816, (1624672,), name), (816, (1668400,), writer)]))
    # f72 includes a prelude, eleven iterations and a final release.
    groups = [("prelude", drop[:5])]
    groups.extend((f"entry{i}", drop[5+28*i:33+28*i]) for i in range(11))
    groups.append(("epilogue", drop[313:]))
    args.out.mkdir(parents=True, exist_ok=True)
    (args.out / "CatHeapData.lean").write_text(data(layout, calls, groups))


if __name__ == "__main__":
    main()
