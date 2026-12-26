#!/usr/bin/env python3
"""A fast regression for the loop certificates, with negative controls.

Class S2: two builds of one small loop (test at the top, test at the bottom) must be proved equal by Lean.
Five wrong builds (another value stored, operands swapped, a trap dropped, another constant, another
loop bound) must be refused twice:
the search must find nothing, and Lean must reject the certificate of the right build when it is
put on the wrong one.

Class S3: the same loop with its three locals in a stack frame. Refused must be: a frame address
that escapes into the program's memory, a load through a pointer that the other build does not use,
a slot that overlaps another one, a missing store, and the right certificate with a wrong slot map
or a frame that is too small.

Class S4: the loop with a check that calls a function which never returns. Without the class, or
when that function does return, the pair must be refused.

Two frames (`Sim/Stack.lean`): the framed loop against one with a larger frame and another slot map.
Refused must be: an escaping address or a missing store in the second build, a wrong slot map for
either build, a frame that is too small, and a certificate that hides the places where a build uses
its frame. Matched calls: a recursive sum with and without a frame. Refused must be: a call with
another argument, a call of nothing, a stack pointer that is not put back, and a certificate that
claims no matched call. The search must also refuse two builds with an array in their frames: the
theorem would assume that no unlisted instruction touches the frame, and every run breaks that.
"""
import json
from pathlib import Path
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from bench.campaign8 import emit, frames, premise, search, stack, step, sweep, terms  # noqa: E402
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


def module(code, other=None):
    """one exported function (pointer, count) -> i32 with one more local, one page of memory, and a
    stack pointer at its end; `other` is the code of a second function without arguments"""
    def body(n, c):
        x = (bytes([1, 1, I32]) if n else b'\0') + bytes(c) + b'\x0b'
        return leb(len(x)) + x
    fs = [body(1, code)] + ([] if other is None else [body(0, other)])
    return b'\0asm\1\0\0\0' + section(1, [bytes([0x60, 2, I32, I32, 1, I32]), bytes([0x60, 0, 0])]) + \
        section(3, [bytes([min(i, 1)]) for i in range(len(fs))]) + section(5, [b'\0\1']) + \
        section(6, [bytes([I32, 1, *const(65536), 0x0B])]) + section(7, [b'\1f\0\0']) + section(10, fs)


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


def framed(escape=False, stray=False, total=4, keep=True, size=16):
    """`top` as an unoptimised build: the pointer, the count and the sum live in the 16 bytes below
    the stack pointer (at 12, 8 and `total`)"""
    def at(k, *v):
        return [GET, 2, *v, 0x36, 2, k]

    def get(k):
        return [GET, 2, 0x28, 2, k]
    value = [GET, 2, *const(total), 0x6A] if escape else [*get(12), 0x28, 2, 0, *get(8), 0x6B]
    return module([0x23, 0, *const(size), 0x6B, SET, 2, *at(12, GET, 0), *at(8, GET, 1), *at(total, *const(0)),
                   0x02, VOID, 0x03, VOID, *get(8), 0x45, 0x0D, 1,
                   *get(12), 0x28, 2, 0, *const(7), 0x46, 0x04, VOID, 0x00, 0x0B,
                   *([*get(8), 0x28, 2, 0, 0x1A] if stray else []),
                   *at(total, *get(total), *get(12), 0x28, 2, 0, 0x6A),
                   *([*get(12), *value, 0x36, 2, 0] if keep else []),
                   *at(12, *get(12), *const(4), 0x6A), *at(8, *get(8), *const(-1), 0x6A), 0x0C, 0, 0x0B, 0x0B, *get(total)])


def checked(returns=False):
    """`bottom` with a check: when the count is 9, call the second function, and then change the sum"""
    return module([GET, 1, 0x04, VOID, 0x03, VOID, GET, 1, *const(9), 0x46, 0x04, VOID, 0x10, 1,
                   GET, 2, *const(1), 0x6A, SET, 2, 0x0B, *work(),
                   GET, 1, *const(1), 0x6B, TEE, 1, 0x0D, 0, 0x0B, 0x0B, GET, 2], [] if returns else [0x00])


FRAMES = {'escaping address': dict(escape=True), 'load through a stray pointer': dict(stray=True),
          'overlapping slots': dict(total=6), 'missing store': dict(keep=False)}


def recursive(frame, step=4, call=True, back=True):
    """the sum of n numbers by recursion; with `frame` the arguments live in a frame"""
    def body(p, n):
        return [*p, 0x28, 2, 0, *p, *const(step), 0x6A, *n, *const(-1), 0x6A, *([0x10, 0] if call else [0x6A]), 0x6A]
    if not frame:
        return module([GET, 1, 0x45, 0x04, VOID, *const(0), 0x0F, 0x0B, *body([GET, 0], [GET, 1])])
    leave = [GET, 2, *const(16), 0x6A, 0x24, 0]
    return module([0x23, 0, *const(16), 0x6B, TEE, 2, 0x24, 0, GET, 2, GET, 0, 0x36, 2, 12, GET, 2, GET, 1, 0x36, 2, 8,
                   GET, 2, 0x28, 2, 8, 0x45, 0x04, VOID, *leave, *const(0), 0x0F, 0x0B,
                   *body([GET, 2, 0x28, 2, 12], [GET, 2, 0x28, 2, 8]), *(leave if back else [])])


def local_array(extra):
    """store the second argument in a frame, and copy it to an array in the same frame at an index that varies"""
    place = [GET, 2, *const(extra), 0x6A, GET, 0, *const(1), 0x71, *const(4), 0x6C, 0x6A]
    return module([0x23, 0, *const(16 + extra), 0x6B, SET, 2, GET, 2, GET, 1, 0x36, 2, 12 + extra,
                   *place, GET, 2, 0x28, 2, 12 + extra, 0x36, 2, 0, *place, 0x28, 2, 0])


SECOND = {'escaping address in the second build': dict(escape=True), 'missing store in the second build': dict(keep=False)}
CALLS = {'call with another argument': dict(step=8), 'call that is left out': dict(call=False),
         'stack pointer that is not put back': dict(back=False)}


def refuse(name, cert, wrong=None):
    """Lean text: the certificate, with the modules `wrong` for others, is refused"""
    for a, b in (wrong or {}).items():
        if a not in cert:
            raise SystemExit('the certificate has no ' + a)
        cert = cert.replace(a, b)
    return 'namespace %s\n%sexample : cert.ok = false := krfl%%\nend %s' % (name, cert, name)


def frame_cases(mods):
    """the right theorems of the classes S3 and S4, and the refused certificates"""
    def cert(text):
        return text[text.index('def cert'):text.index('theorem ok')]
    texts, refused = [], []
    P, _, cuts, why = frames.prove_frame(mods['framed'], mods['bottom'], 0, 0, 10)
    if P is None or P.K != 16:
        raise SystemExit('the build with a frame was not proved: %s' % why)
    texts.append(emit.frame_theorem(P, cuts, 'M_framed', 'M_bottom', 'Frame', 'f'))
    good = cert(texts[0])
    for i, name in enumerate(FRAMES):
        if frames.prove_frame(mods['framed%d' % i], mods['bottom'], 0, 0, 10)[0] is not None:
            raise SystemExit('the search accepted: ' + name)
        texts.append(refuse('Framed%d' % i, good, {'M_framed.': 'M_framed%d.' % i}))
        refused.append(name)
    lay = good[good.index('lay := ['):good.index(']', good.index('lay := [')) + 1]
    for name, a, b in (('wrong slot map', lay, lay.replace(', 8)', ', 0)')), ('missing slot', lay, lay.replace('(.i32, 8), ', '')),
                       ('frame too small', 'K := 16', 'K := 8')):
        texts.append(refuse('Map%d' % len(refused), good, {a: b}))
        refused.append(name)
    P, _, cuts, why = frames.prove_frame(mods['checked'], mods['bottom'], 0, 0, 10, dbg=True)
    if P is None or P.K:
        raise SystemExit('the build with a check was not proved: %s' % why)
    texts.append(emit.frame_theorem(P, cuts, 'M_checked', 'M_bottom', 'Checked', 'f'))
    good = cert(texts[-1])
    for name, a, b, dbg in (('check without class S4', 'dbg := true', 'dbg := false', False),
                            ('panic function that returns', 'M_checked.', 'M_returns.', True)):
        if frames.prove_frame(mods['returns' if dbg else 'checked'], mods['bottom'], 0, 0, 10, dbg=dbg)[0] is not None:
            raise SystemExit('the search accepted: ' + name)
        texts.append(refuse('Check%d' % len(refused), good, {a: b}))
        refused.append(name)
    return texts, refused


def stack_cases(mods):
    """the same for the certificates with two frames and with matched calls"""
    def cert(text):
        return text[text.index('def cert'):text.index('theorem ok')]

    def prove(a, b):
        return stack.prove_stack(mods[a], mods[b], 0, 0, 10)
    texts, refused = [], []
    P, order, cuts, why = prove('framed', 'large')
    if P is None or P.K != 32 or not all(P.lay):
        raise SystemExit('two builds with frames were not proved: %s' % why)
    if premise.meets(mods['framed'], mods['large'], 0, 0, P.K, P.own)[1:] < (1, 1):
        raise SystemExit('no run meets the premises of the right certificate')
    texts.append(emit.stack_theorem(P, order, cuts, 'M_framed', 'M_large', 'Two', 'f'))
    good = cert(texts[0])
    for i, name in enumerate(SECOND):
        if prove('framed', 'large%d' % i)[0] is not None:
            raise SystemExit('the search accepted: ' + name)
        texts.append(refuse('Large%d' % i, good, {'M_large.': 'M_large%d.' % i}))
        refused.append(name)
    line = {k: good[good.index('  %s := ' % k):good.index('\n', good.index('  %s := ' % k))] for k in ('lay', "lay'", 'own', "own'")}
    for name, a, b in (('wrong first slot map', line['lay'], line['lay'][:-1] + ', (.i32, 2)]'),
                       ('wrong second slot map', line["lay'"], line["lay'"][:-1] + ', (.i32, 2)]'),
                       ('two frames that are too small', 'K := 32', 'K := 16'),
                       ('hidden places of the first build', line['own'], '  own := []'),
                       ('hidden places of the second build', line["own'"], "  own' := []")):
        texts.append(refuse('Two%d' % len(refused), good, {a: b}))
        refused.append(name)
    if prove('array', 'array2')[0] is not None:
        raise SystemExit('the search accepted a pair whose premises never hold')
    # the same pair, if only the slots were listed: runs finish, and none meets the premises
    listed = [{(12 + n, len(f[2]) - i - 1) for i, x in enumerate(f[2]) if x[0] in ('load', 'store') and x[3] == 12 + n}
              for n, f in ((0, mods['array'].m.funcs[0]), (16, mods['array2'].m.funcs[0]))]
    s = terms.cst('w32', 1024)
    if [frames.reaches(terms.cst('w32', a), off, 8, s, 16) for a, off in
            ((1000, 0), (1001, 0), (0, 1004), (1020, 0), (1024, 0))] != [False, True, True, True, False]:
        raise SystemExit('an access that starts below the frame and reaches into it was let pass')
    runs = dict(zip(('runs', 'met'), premise.meets(mods['array'], mods['array2'], 0, 0, 32, listed)))
    if not sweep.empty(runs):
        raise SystemExit('the test of the premises let an array in the frame pass: %s' % runs)
    P, order, cuts, why = prove('deep', 'flat')
    if P is None or len(order) < 2:
        raise SystemExit('the recursive builds were not proved with matched calls: %s' % why)
    texts.append(emit.stack_theorem(P, order, cuts, 'M_deep', 'M_flat', 'Calls', 'f'))
    good = cert(texts[-1])
    for i, name in enumerate(CALLS):
        if prove('deep%d' % i, 'flat')[0] is not None:
            raise SystemExit('the search accepted: ' + name)
        texts.append(refuse('Deep%d' % i, good, {'M_deep.': 'M_deep%d.' % i}))
        refused.append(name)
    pairs = good[good.index('  pairs := ['):good.index('  f := ')]
    texts.append(refuse('Alone', good, {pairs: '  pairs := []\n'}))
    refused.append('matched call without its pair')
    return texts, refused


def stuck(pipe, rows, mods, seconds, first):
    """in place of the search: the second row never ends"""
    for n in range(first, len(rows)):
        while n == 1:
            pass
        pipe.send((n, {'cls': 'S2'}, None))


def stopped():
    """a row whose search never ends is reported as `time`, and the others are searched"""
    out = sweep.searched([('a', 'b', str(i)) for i in range(3)], {}, 1, stuck, 2)
    if len(out) != 3 or out[1][0]['reason'] != {'row': 'time'} or any(out[i][0] != {'cls': 'S2'} for i in (0, 2)):
        raise SystemExit('a search that hangs was not stopped: %s' % out)
    return 1


def main():
    data = {'top': top(), 'bottom': bottom(), **{'wrong%d' % i: bottom(**kw) for i, kw in enumerate(WRONG.values())}}
    data.update(framed=framed(), checked=checked(), returns=checked(True),
                **{'framed%d' % i: framed(**kw) for i, kw in enumerate(FRAMES.values())})
    data.update(large=framed(total=0, size=32), array=local_array(0), array2=local_array(16), deep=recursive(True), flat=recursive(False),
                **{'large%d' % i: framed(total=0, size=32, **kw) for i, kw in enumerate(SECOND.values())},
                **{'deep%d' % i: recursive(True, **kw) for i, kw in enumerate(CALLS.values())})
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
        texts.append(refuse('Wrong%d' % i, good[good.index('def cert'):good.index('theorem ok')], {'M_bottom': 'M_wrong%d' % i}))
    more, refused = frame_cases(mods)
    texts += more
    more, others = stack_cases(mods)
    texts += more
    refused += others
    text = sweep.lean_file({k: v for k, v in data.items() if not k.startswith('array')}, texts)
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / 'Regress.lean'
        path.write_text(text)
        r = check.run_lean([path.name], tmp, check.LIB, timeout=600)
    axioms = sweep.audit(r['out'])
    print(json.dumps(dict(rc=r['rc'], wall=round(r['wall'], 1), rejected=list(WRONG) + refused, refused_by_the_search=['array in both frames'], stopped=stopped(),
                          axioms={k: sorted(v) for k, v in axioms.items()})))
    if r['rc'] or r['timed_out'] or set(axioms) != {n + x for n in ('Good', 'Frame', 'Checked', 'Two', 'Calls') for x in ('.agree', '.decoded')} or \
            any(not v <= check.STD_AXIOMS for v in axioms.values()):
        print(r['out'][:4000])
        raise SystemExit(1)


if __name__ == '__main__':
    main()
