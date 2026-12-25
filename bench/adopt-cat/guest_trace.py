#!/usr/bin/env python3
"""Propose concrete integer execution paths at the lifter's equation boundaries.

This evaluator is not a trusted checker. Every emitted step must be proved
against the exact lifted equation, and every memory precondition must be
discharged separately. Unsupported execution is rejected rather than guessed.
"""
from dataclasses import dataclass, field
from pathlib import Path
import sys
import operator

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from wasm2lean.lift import ModuleLifter, FuncLifter


@dataclass
class State:
    node: object
    fuel: tuple
    globals: list
    registers: list
    stack: list


@dataclass
class Step:
    before: State
    after: State = None
    operations: list = field(default_factory=list)
    copies: list = field(default_factory=list)
    pages: list = field(default_factory=list)
    numerics: list = field(default_factory=list)


@dataclass
class Invocation:
    ident: int
    function: int
    fuel: int
    args: list
    globals: list
    steps: list = field(default_factory=list)
    result: list = field(default_factory=list)
    final_globals: list = field(default_factory=list)


def signed(v, w):
    return v - (1 << w) if v >> (w - 1) else v


def binary(op, x, y, w):
    mask = (1 << w) - 1
    s, t = signed(x, w), signed(y, w)
    if op == "shl": return (x << (y % w)) & mask
    if op == "shrU": return x >> (y % w)
    if op == "shrS": return (s >> (y % w)) & mask
    if op == "rotl": return ((x << (y % w)) | (x >> (-y % w))) & mask
    if op == "rotr": return ((x >> (y % w)) | (x << (-y % w))) & mask
    ops = {"add": operator.add, "sub": operator.sub, "mul": operator.mul,
           "and": operator.and_, "or": operator.or_, "xor": operator.xor,
           "eq": operator.eq, "ne": operator.ne, "lt": operator.lt,
           "le": operator.le, "gt": operator.gt, "ge": operator.ge,
           "divU": operator.floordiv, "remU": operator.mod}
    if op.endswith("S"):
        return int(ops[op[:-1]](s, t)) & mask
    if op.endswith("U") and op not in ops:
        op = op[:-1]
    return int(ops[op](x, y)) & mask


def width(ty):
    if "_" in ty:
        return int(ty.split("_")[1].strip("su"))
    return int(ty[1:])


class Recorder(FuncLifter):
    def lift_node(self, node):
        super().lift_node(node)
        self.segments[node.name] = self.seg

    def lift(self):
        self.segments = {}
        super().lift()


class Guest:
    def __init__(self, wasm, memory, globals):
        self.ml = ModuleLifter(wasm, "Coreutils", strip_custom=False)
        self.m = self.ml.m
        self.memory = bytearray(memory)
        self.globals = list(globals)
        self.lifted = {}
        self.calls = []
        self.read_seed = {}
        self.written = set()
        self.table = {}
        for mode, indices in self.m.elems:
            if mode[0] == "active":
                assert mode[1] == 0 and len(mode[2]) == 1 and mode[2][0][0] == "i32.const"
                for slot, target in enumerate(indices, mode[2][0][1]):
                    self.table[slot] = target
        self.ml.func_slot = lambda f: (0, 0, "dummy", "dummy")

    def lift(self, f):
        if f not in self.lifted:
            self.lifted[f] = Recorder(self.ml, f)
            self.lifted[f].lift()
        return self.lifted[f]

    def read(self, step, bits, addr):
        n = bits // 8
        assert 0 <= addr and addr+n <= len(self.memory)
        for j in range(addr, addr+n):
            if j not in self.written:
                self.read_seed[j] = self.memory[j]
        val = int.from_bytes(self.memory[addr:addr+n], "little")
        step.operations.append(("read", bits, addr, val))
        return val

    def write(self, step, bits, addr, val):
        n = bits // 8
        val %= 1 << bits
        assert 0 <= addr and addr+n <= len(self.memory)
        self.memory[addr:addr+n] = val.to_bytes(n, "little")
        self.written.update(range(addr, addr+n))
        step.operations.append(("write", bits, addr, val))

    def invoke(self, f, args, fuel):
        assert f >= self.m.n_imported_funcs, ("import", f, args)
        assert fuel > 0, ("fuel", f)
        fl = self.lift(f)
        call = Invocation(len(self.calls), f, fuel, args.copy(), self.globals.copy())
        self.calls.append(call)
        fuel -= 1
        regs = list(args) + [0] * len(fl.decl_locals)
        stack, loops = [], []
        node = fl.nodes[("n", fl.root.id, 0)]
        def state():
            assert len(stack) == len(node.stack_types), (node.name, stack, node.stack_types)
            return State(node, tuple(loops), self.globals.copy(), regs.copy(), stack.copy())
        def branch(fr, depth):
            for _ in range(depth):
                fr = fr.parent
            if fr.kind == "func":
                return None
            count = fr.np if fr.kind == "loop" else fr.nr
            stack[fr.base:] = stack[-count:] if count else []
            if fr.kind == "loop":
                del loops[fr.nloops:]
                return fr.hdr
            del loops[fr.parent.nloops:]
            return fl.nodes[("n", fr.parent_list.id, fr.parent_pos+1)]
        while node is not None:
            step = Step(state())
            call.steps.append(step)
            if node.kind == "hdr":
                assert loops[-1] > 0, ("loop exhausted", node.name)
                loops[-1] -= 1
            seg, fr, L, pos = fl.segments[node.name], node.frame, node.L, node.pos
            while True:
                if pos == len(L.instrs):
                    assert seg.stops[L.id] == ("end", pos)
                    node = branch(fr, 0) if fr.kind != "loop" else fl.nodes[("n", fr.parent_list.id, fr.parent_pos+1)]
                    if fr.kind == "loop":
                        stack[fr.base:] = stack[-fr.nr:] if fr.nr else []
                        del loops[fr.parent.nloops:]
                    break
                if seg.stops[L.id] == ("cut", pos):
                    node = fl.nodes[("n", L.id, pos)]
                    break
                op, *a = L.instrs[pos]
                if op in ("block", "loop", "if"):
                    condition = stack.pop() if op == "if" else None
                    fr = fl.frames[(L.id,pos)]
                    if op == "loop":
                        loops.append(fuel)
                        node = fr.hdr
                        break
                    L, pos = a[1] if op != "if" or condition else a[2], 0
                    continue
                if op == "br":
                    node = branch(fr,a[0])
                    break
                if op == "br_if":
                    if stack.pop():
                        node = branch(fr,a[0])
                        break
                elif op == "br_table":
                    i = stack.pop()
                    node = branch(fr,a[0][i] if i<len(a[0]) else a[1])
                    break
                elif op == "return":
                    node = None
                    break
                elif op in ("call","call_indirect"):
                    slot = stack.pop() if op == "call_indirect" else None
                    target = a[0] if slot is None else self.table[slot]
                    ps,rs = self.m.func_type(target)
                    if slot is not None:
                        assert self.m.types[a[0]] == (ps,rs) and a[1] == 0
                    params = stack[-len(ps):] if ps else []
                    if ps: del stack[-len(ps):]
                    if target < self.m.n_imported_funcs:
                        # Differential proposal only. The proof generator must
                        # independently justify imported effects; it currently
                        # rejects traces containing these operations.
                        assert target == 6 and params[0] in (0,1,2), (target,params)
                        addr=params[1]
                        for i,v in enumerate((0,0x3fffffff,0x3fffffff)):
                            self.write(step,64,addr+8*i,v)
                        step.operations.append(("import", target, params))
                        stack.append(0)
                    else:
                        child = self.invoke(target,params,fuel)
                        step.operations.append(("call",slot,child))
                        stack.extend(child.result)
                elif op in ("i32.const","i64.const"):
                    stack.append(a[0])
                elif op == "local.get": stack.append(regs[a[0]])
                elif op == "local.set": regs[a[0]] = stack.pop()
                elif op == "local.tee": regs[a[0]] = stack[-1]
                elif op == "global.get": stack.append(self.globals[a[0]])
                elif op == "global.set": self.globals[a[0]] = stack.pop()
                elif op in ("ibinop","irelop"):
                    y,x = stack.pop(),stack.pop()
                    stack.append(binary(a[1], x,y,int(a[0][1:])))
                elif op == "ieqz": stack.append(int(stack.pop()==0))
                elif op == "iunop":
                    v,w = stack.pop(),int(a[0][1:])
                    if a[1] == "clz": stack.append(w-v.bit_length())
                    elif a[1] == "ctz": stack.append((v & -v).bit_length()-1 if v else w)
                    elif a[1] == "popcnt": stack.append(v.bit_count())
                    elif a[1] in ("ext8s", "ext16s", "ext32s"): stack.append(signed(v % (1 << int(a[1][3:-1])), int(a[1][3:-1])) % (1 << w))
                    else: raise ValueError((op,a))
                    step.numerics.append((w,a[1],v,stack[-1]))
                elif op == "cvt":
                    v = stack.pop()
                    conv = {"wrapI64":lambda v: v&0xffffffff,
                            "extendI32S":lambda v:signed(v,32)&0xffffffffffffffff,
                            "extendI32U":lambda v:v}
                    stack.append(conv[a[0]](v))
                elif op == "load":
                    bits=width(a[0]); v=self.read(step,bits,stack.pop()+a[2])
                    if a[0].endswith("s"): v=signed(v,bits)%(1<<int(a[0][1:3]))
                    stack.append(v)
                elif op == "store":
                    val,addr=stack.pop(),stack.pop()+a[2]
                    self.write(step,width(a[0]),addr,val)
                elif op == "memory.copy":
                    n,src,dst = stack.pop(),stack.pop(),stack.pop()
                    assert src+n<=len(self.memory) and dst+n<=len(self.memory)
                    begin=len(step.operations)
                    data = [self.read(step,8,src+i) for i in range(n)]
                    for i,v in enumerate(data): self.write(step,8,dst+i,v)
                    step.copies.append((begin,dst,src,data))
                elif op == "memory.fill":
                    n,v,dst = stack.pop(),stack.pop(),stack.pop()
                    for i in range(n): self.write(step,8,dst+i,v)
                elif op == "memory.size":
                    count = len(self.memory)//65536
                    step.pages.append((len(step.operations), count))
                    stack.append(count)
                elif op == "memory.grow":
                    n=stack.pop()
                    old=len(self.memory)//65536
                    assert len(self.m.mems)==1
                    maximum=self.m.mems[0][1]
                    if old+n <= (maximum if maximum is not None else 65536):
                        self.memory.extend(b"\0"*(n*65536))
                        self.written.update(range(old*65536,(old+n)*65536))
                        step.operations.append(("grow",old,n))
                        stack.append(old)
                    else:
                        stack.append(0xffffffff)
                elif op == "select":
                    c,y,x=stack.pop(),stack.pop(),stack.pop()
                    stack.append(x if c else y)
                elif op == "drop": stack.pop()
                elif op == "nop": pass
                else: raise ValueError((f,node.name,op,a))
                pos += 1
            if node is not None:
                step.after = state()
        n=len(fl.ft[1])
        call.result = stack[-n:] if n else []
        call.final_globals = self.globals.copy()
        return call


if __name__ == "__main__":
    import argparse
    from collections import Counter
    p=argparse.ArgumentParser()
    p.add_argument("wasm",type=Path)
    p.add_argument("before",type=Path)
    p.add_argument("after",type=Path)
    p.add_argument("func",type=int)
    p.add_argument("stack",type=int)
    p.add_argument("args",type=int,nargs="+")
    p.add_argument("--fuel",type=int,default=92)
    a=p.parse_args()
    g=Guest(a.wasm.read_bytes(),a.before.read_bytes(),[a.stack,0])
    c=g.invoke(a.func,a.args,a.fuel)
    print("result:",c.result,"globals:",c.final_globals)
    print("calls:",len(g.calls),"steps:",sum(len(c.steps) for c in g.calls),"seed bytes:",len(g.read_seed))
    print("callees:",Counter(c.function for c in g.calls))
    assert g.memory == a.after.read_bytes(), "output memory disagrees with V8"
