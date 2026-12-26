#!/usr/bin/env python3
"""A fast regression for the loop certificates, with negative controls.

Two builds of one small loop (test at the top, test at the bottom) must be proved equal by Lean.
Five wrong builds (another value stored, operands swapped, a trap dropped, another constant, another
loop bound) must be refused twice:
the search must find nothing, and Lean must reject the certificate of the right build when it is
put on the wrong one.
"""
import json
from pathlib import Path
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from bench.campaign8 import emit, search, step, sweep  # noqa: E402
from wasm2lean import check  # noqa: E402
from wasm2lean.wasmparse import parse  # noqa: E402

I32, VOID = 0x7F, 0x40
GET, SET, TEE = 0x20, 0x21, 0x22


def leb(n):
    out = bytearray()
    while True:
        b, n = n & 127, n >> 7
        out.append(b | (128 if n else 0))
        if not n:
            return bytes(out)


def sleb(n):
    out = bytearray()
    while True:
        b, n = n & 127, n >> 7
        done = n == 0 and not b & 64 or n == -1 and b & 64
        out.append(b if done else b | 128)
        if done:
            return bytes(out)


def section(i, items):
    body = leb(len(items)) + b''.join(items)
    return bytes([i]) + leb(len(body)) + body


def module(code):
    """one exported function (pointer, count) -> i32 with one more local, and one page of memory"""
    body = bytes([1, 1, I32]) + bytes(code) + b'\x0b'
    return b'\0asm\1\0\0\0' + section(1, [bytes([0x60, 2, I32, I32, 1, I32])]) + section(3, [b'\0']) + \
        section(5, [b'\0\1']) + section(7, [b'\1f\0\0']) + section(10, [leb(len(body)) + body])


def const(n):
    return [0x41, *sleb(n)]


def work(stored=0, swapped=False, trap=True, seven=7):
    """x = mem[p]; trap if x = seven; mem[p] = x - n; sum += x; p += 4"""
    a, b = [GET, 0, 0x28, 2, 0], [GET, 1]
    return [GET, 0, 0x28, 2, 0, *const(seven), 0x46, 0x04, VOID, 0x00 if trap else 0x01, 0x0B,
            GET, 2, GET, 0, 0x28, 2, 0, 0x6A, SET, 2,
            GET, 0, *(b + a if swapped else a + b), 0x6B, *const(stored), 0x6A, 0x36, 2, 0,
            GET, 0, *const(4), 0x6A, SET, 0]


def top():
    return module([0x02, VOID, 0x03, VOID, GET, 1, 0x45, 0x0D, 1, *work(),
                   GET, 1, *const(-1), 0x6A, SET, 1, 0x0C, 0, 0x0B, 0x0B, GET, 2])


def bottom(step=1, **kw):
    return module([GET, 1, 0x04, VOID, 0x03, VOID, *work(**kw),
                   GET, 1, *const(step), 0x6B, TEE, 1, 0x0D, 0, 0x0B, 0x0B, GET, 2])


WRONG = {'stored value': dict(stored=1), 'swapped operands': dict(swapped=True), 'dropped trap': dict(trap=False),
         'other constant': dict(seven=8), 'other loop bound': dict(step=2)}


def main():
    data = {'top': top(), 'bottom': bottom(), **{'wrong%d' % i: bottom(**kw) for i, kw in enumerate(WRONG.values())}}
    mods = {k: step.Mod(parse(v), k) for k, v in data.items()}
    P, order, cuts, why = search.prove_pair(mods['top'], mods['bottom'], 0, 0, 10)
    if P is None:
        raise SystemExit('the right build was not proved: %s' % why)
    good = emit.theorem(P, order, cuts, 'M_top', 'M_bottom', 'Good', 'f')
    texts = [good]
    for i, name in enumerate(WRONG):
        r = search.prove_pair(mods['top'], mods['wrong%d' % i], 0, 0, 10)
        if r[0] is not None:
            raise SystemExit('the search accepted: ' + name)
        cert = good[good.index('def cert'):good.index('theorem ok')].replace('M_bottom', 'M_wrong%d' % i)
        texts.append('namespace Wrong%d\n%sexample : cert.ok = false := krfl%%\nend Wrong%d' % (i, cert, i))
    text = sweep.lean_file(data, texts)
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / 'Regress.lean'
        path.write_text(text)
        r = check.run_lean([path.name], tmp, check.LIB, timeout=600)
    axioms = sweep.audit(r['out'])
    print(json.dumps(dict(rc=r['rc'], wall=round(r['wall'], 1), rejected=list(WRONG),
                          axioms={k: sorted(v) for k, v in axioms.items()})))
    if r['rc'] or r['timed_out'] or set(axioms) != {'Good.agree', 'Good.decoded'} or \
            any(not v <= check.STD_AXIOMS for v in axioms.values()):
        print(r['out'][:4000])
        raise SystemExit(1)


if __name__ == '__main__':
    main()
