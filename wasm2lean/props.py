"""Properties of lifted functions that Lean derives without help.

This module is untrusted, like the lifter: it only writes Lean commands.  Each
property is a theorem that Lean either proves or rejects; a rejected one is
reported as "not proved", never as proved.

  stack-free summaries   `fN.sx` and `fN.stackfree` (see lean/Wasm2Lean/Summary.lean)

      fN.sx          fN host (fuel+1) mem g… a… = <the result, with stores whose bounds
                     follow from the hypotheses turned into total writes and loads over
                     those writes resolved>
      fN.stackfree   FRes.view sp (fN …) = <the same, seen at and above the stack pointer:
                     the writes into the dead frame are gone>

    hypotheses: the frame fits (`N ≤ sp`) and the stack pointer is inside the memory.

  python3 -m wasm2lean.props stackfree module.wasm [-n NS] [-d DIR] [-j N] [--report R.json]
"""
import argparse, json, os, re, sys, time

from .lift import ModuleLifter
from . import check as C

MAX_LEAVES = 64          # a summary is one expression: no more leaves than this
HEARTBEATS = 4000000     # per summary


def walk(body):
    todo = [body]
    while todo:
        for ins in todo.pop():
            yield ins
            if ins[0] in ('block', 'loop'):
                todo.append(ins[2])
            elif ins[0] == 'if':
                todo.append(ins[2])
                todo.append(ins[3])


def stack_pointer(m):
    """index of the shadow stack pointer: the mutable i32 global that most functions read
    first thing (LLVM's `__stack_pointer`); failing that the first mutable i32 global;
    None if the module has no mutable i32 global"""
    n_imp = len(m.imported_global_types)
    cand = [n_imp + i for i, g in enumerate(m.globals) if g[0] == 'i32' and g[1]]
    if not cand:
        return None
    votes = {}
    for _, _, body in m.funcs:
        if body and body[0][0] == 'global.get' and body[0][1] in cand:
            votes[body[0][1]] = votes.get(body[0][1], 0) + 1
    if votes:
        return max(sorted(votes), key=lambda g: votes[g])
    return cand[0]


def frame_size(fl, sp):
    """bytes below the stack pointer that the function addresses: the largest `N` in a term
    `g<sp> - N` of its equations (0: it does not go below the stack pointer)"""
    if sp is None or fl is None:
        return 0
    pat = re.compile(r'\(g%d - (\d+)#32\)' % sp)
    n = 0
    for _, _, _, rhs, _ in fl.eqs:
        for x in pat.findall(rhs):
            n = max(n, int(x))
    return n if n < (1 << 31) else 0


def leaves(fl):
    """number of leaves of the function's summary when every node is inlined (None: a loop)"""
    rhs = {name[:-3]: r for name, _, _, r, _ in fl.eqs if name.endswith('.eq') and '.n' in name}
    if any(nd.kind == 'hdr' for nd in fl.nodes.values()):
        return None
    pat = re.compile(re.escape(fl.F) + r'\.n\d+\b')
    memo = {}

    def go(n):
        if n not in memo:
            memo[n] = 0          # cycle guard (there is none without loop headers)
            succ = pat.findall(rhs.get(n, ''))
            memo[n] = max(1, sum(go(s) for s in succ)) if succ else max(1, rhs.get(n, '').count('bif '))
        return memo[n]
    return go(fl.F + '.n0')


class Props:
    def __init__(self, ml):
        self.ml = ml
        self.m = ml.m
        self.sp = stack_pointer(self.m)

    def eligible(self, f):
        """(ok, reason, frame size)"""
        m = self.m
        nimp = m.n_imported_funcs
        fl = self.ml.lifters.get(f)
        if fl is None or not getattr(fl, 'lifted', False):
            return False, 'not lifted', 0
        body = m.funcs[f - nimp][2]
        n = frame_size(fl, self.sp)
        if fl.partial:
            return False, 'reaches an instruction without semantics', n
        lv = leaves(fl)
        if lv is None:
            return False, 'loop', n
        if any(ins[0] in ('call', 'call_indirect') for ins in walk(body)):
            return False, 'call', n
        if lv > MAX_LEAVES:
            return False, 'more than %d paths' % MAX_LEAVES, n
        return True, '', n

    def extent(self, f):
        """the largest `static offset + width` of a load or store of the function"""
        width = {'i32': 4, 'i64': 8, 'f32': 4, 'f64': 8}
        ext = 0
        for ins in walk(self.m.funcs[f - self.m.n_imported_funcs][2]):
            if ins[0] in ('load', 'store'):
                op = ins[1]
                w = width.get(op) or int(re.search(r'_(\d+)', op).group(1)) // 8
                ext = max(ext, ins[3] + w)
        return ext

    def stackfree(self, f, sep=False):
        """Lean commands for the stack-free summary of function `f`.

        sep: add, for every i32 parameter, the hypothesis that the parameter read as an
        address stays clear of the function's frame (for accesses of the function's extent)"""
        ml = self.ml
        fl = ml.lifters[f]
        ok, why, n = self.eligible(f)
        if not ok:
            return None, why
        F = fl.F
        params = ml.entry_params(f, fuel=True)
        ev = ml.entry_vars(f)
        hyps = ''
        hv = ''
        sp = self.sp
        if sp is not None:
            hyps = ' (hsp : %d ≤ g%d.toNat) (hmem : g%d.toNat ≤ mem.size)' % (n, sp, sp)
            hv = ' hsp hmem'
            if sep:
                ext = self.extent(f)
                for i, t in enumerate(self.m.func_type(f)[0]):
                    if t == 'i32':
                        hyps += ' (hp%d : a%d.toNat + %d ≤ g%d.toNat - %d ∨ g%d.toNat ≤ a%d.toNat)' % (
                            i, i, ext, sp, n, sp, i)
                        hv += ' hp%d' % i
        eqs = [F + '.eq_succ'] + [name for name, _, _, _, _ in fl.eqs if name.endswith('.eq') and '.n' in name]
        out = ['set_option maxHeartbeats %d in' % HEARTBEATS,
               'w2l_summary %s.sx %s%s :\n    %s host (fuel + 1)%s := by\n  w2l_sf [%s]' % (
                   F, params, hyps, F, ev, ', '.join(eqs))]
        if sp is not None:
            out += ['set_option maxHeartbeats %d in' % HEARTBEATS,
                    'w2l_summary %s.stackfree %s%s :\n    FRes.view g%d.toNat (%s host (fuel + 1)%s) avoiding g%d := by\n'
                    '  w2l_view [%s.sx host fuel%s%s]' % (F, params, hyps, sp, F, ev, sp, F, ev, hv)]
        return out, ''

    def file(self, funcs, imports, sep=False):
        """(text, {function: (first line, last line)} of the summaries, {function: reason not attempted})"""
        ml = self.ml
        lines = ['import Wasm2Lean'] + ['import %s' % i for i in imports]
        lines += ml.OPTIONS + ['namespace %s\n' % ml.name]
        spans, skipped = {}, {}
        for f in funcs:
            cmds, why = self.stackfree(f, sep)
            if cmds is None:
                skipped[f] = why
                continue
            a = sum(x.count('\n') + 1 for x in lines) + 1
            lines += cmds
            b = sum(x.count('\n') + 1 for x in lines)
            spans[f] = (a, b)
            lines.append('')
        lines.append('end %s' % ml.name)
        return '\n'.join(lines) + '\n', spans, skipped


ERR = re.compile(r'^[^\n:]*:(\d+):\d+: error', re.M)


def run_stackfree(ml, outdir, jobs=1, timeout=1800):
    """lift + check the module, then attempt the stack-free summary of every function:
    first without separation hypotheses, then, for the functions where that fails, with them.

    Returns dict(check=…, functions={f: 'proved' | 'proved (separation)' | 'not proved' |
                 'skipped: reason'}, frame={f: bytes}, wall=seconds, out=Lean output)"""
    ck = C.check(ml, outdir, jobs=jobs, timeout=timeout, split=True)
    P = Props(ml)
    nimp = ml.m.n_imported_funcs
    funcs = list(range(nimp, nimp + len(ml.m.funcs)))
    res = {'check': ck, 'functions': {}, 'frame': {}, 'wall': 0.0, 'out': ''}
    for f in funcs:
        res['frame'][f] = frame_size(ml.lifters.get(f), P.sp)
    todo = funcs
    for stage, (sep, label) in enumerate(((False, 'proved'), (True, 'proved (separation)'))):
        text, spans, skipped = P.file(todo, [ml.name] + (['%s.Props' % ml.name] if stage else []), sep)
        if stage == 0:
            for f, why in skipped.items():
                res['functions'][f] = 'skipped: ' + why
        if not spans:
            break
        if not (ck['ok'] and not ck['bad']):
            for f in spans:
                res['functions'][f] = 'not proved'
            break
        path = os.path.join(ml.name, 'Props%s.lean' % ('Sep' if stage else ''))
        with open(os.path.join(outdir, path), 'w') as fh:
            fh.write(text)
        t0 = time.time()
        r = C.run_lean((['-o', path[:-5] + '.olean'] if stage == 0 else []) + [path], outdir,
                       C.LIB + os.pathsep + outdir, timeout)
        res['wall'] += time.time() - t0
        res['out'] += r['out']
        bad_lines = [int(x) for x in ERR.findall(r['out'])]
        todo = []
        for f, (a, b) in spans.items():
            if any(a <= ln <= b for ln in bad_lines) or r['timed_out']:
                res['functions'][f] = 'not proved'
                todo.append(f)
            else:
                res['functions'][f] = label
        if not todo or P.sp is None:
            break
    return res


def main():
    ap = argparse.ArgumentParser(prog='wasm2lean.props')
    ap.add_argument('cmd', choices=['stackfree'])
    ap.add_argument('wasm')
    ap.add_argument('-n', '--name', default=None)
    ap.add_argument('-d', '--dir', default=os.path.join(C.LEAN_DIR, 'Generated'))
    ap.add_argument('-j', '--jobs', type=int, default=2)
    ap.add_argument('--report', default=None)
    a = ap.parse_args()
    data = open(a.wasm, 'rb').read()
    name = a.name or re.sub(r'[^A-Za-z0-9_]', '_', os.path.basename(a.wasm).rsplit('.', 1)[0])
    name = name[0].upper() + name[1:] if name[0].isalpha() else 'M_' + name
    ml = ModuleLifter(data, name)
    res = run_stackfree(ml, a.dir, jobs=a.jobs)
    names = ml.m.func_names
    for f, st in sorted(res['functions'].items()):
        print('  f%-4d %-24s frame %-5d %s' % (f, names.get(f, '')[:24], res['frame'][f], st))
    n = len(res['functions'])
    pr = sum(1 for s in res['functions'].values() if s.startswith('proved'))
    at = sum(1 for s in res['functions'].values() if not s.startswith('skipped'))
    print('stack-free summaries: %d proved of %d attempted (%d functions), %.1f s' % (pr, at, n, res['wall']))
    if a.report:
        json.dump({'functions': {str(k): v for k, v in res['functions'].items()},
                   'frame': {str(k): v for k, v in res['frame'].items()}, 'wall': res['wall']}, open(a.report, 'w'), indent=1)
    if pr < at:
        for line in res['out'].split('\n'):
            if 'error' in line:
                print('  ' + line[:240])
                break


if __name__ == '__main__':
    main()
