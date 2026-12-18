"""Properties of lifted functions that Lean derives without help.

This module is untrusted, like the lifter: it only writes Lean commands.  Each
property is a theorem that Lean either proves or rejects; a rejected one is
reported as "not proved", never as proved.

  stack-free summaries   `fN.stackfree` (see lean/Wasm2Lean/Summary.lean)

      fN.stackfree   FRes.view (sp - K) sp (fN host (fuel+1) mem g… a…) = <the result as seen
                     outside the dead frame [sp - K, sp): no load or store goes through
                     the stack pointer any more>

    hypotheses: the frame fits (`K ≤ sp`), the stack pointer is inside the memory, and
    one separation hypothesis per address that the function reads or writes outside its
    frame ("this access is clear of [sp - K, sp)").  Lean finds the separation hypotheses
    itself; they are part of the theorem.

  python3 -m wasm2lean.props stackfree module.wasm [-n NS] [-d DIR] [-j N] [--report R.json]
"""
import argparse, json, os, re, sys, time

from .lift import ModuleLifter, LEAN_TY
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


def _tokens(text, pos, n):
    """the next `n` arguments of an application written at `text[pos:]` (balanced parentheses)"""
    out = []
    while len(out) < n and pos < len(text):
        while pos < len(text) and text[pos] == ' ':
            pos += 1
        if pos >= len(text) or text[pos] in ')\n':
            break
        start = pos
        if text[pos] == '(':
            depth = 0
            while pos < len(text):
                if text[pos] == '(':
                    depth += 1
                elif text[pos] == ')':
                    depth -= 1
                    if depth == 0:
                        pos += 1
                        break
                pos += 1
        else:
            while pos < len(text) and text[pos] not in ' )\n':
                pos += 1
        out.append(text[start:pos])
    return out


def frame_size(fl, sp):
    """bytes below the stack pointer at entry that the function addresses (0: it does not go
    below the stack pointer).

    Within one equation: the largest total of a chain `((g<sp> - A) - B)`, also through a
    `let`.  Across equations: a node that is entered with the stack pointer global already
    lowered (`fN.nK … (g<sp> - A) …`, after a `global.set`) starts A bytes down.  The number
    is a guess that Lean checks: with a frame too small the summary is not stack-free and the
    command that asks for it fails."""
    if sp is None or fl is None:
        return 0
    g = 'g%d' % sp
    sub = re.compile(r'\((@\d+|%s) - (\d+)#32\)' % g)
    add = re.compile(r'\((@\d+|%s) \+ (\d+)#32\)' % g)
    alias = re.compile(r'let (\w+) := @(\d+)\b')
    call = re.compile(re.escape(fl.F) + r'\.(n\d+) host fuel')
    local, succ = {}, {}
    for name, _, _, rhs, _ in fl.eqs:
        if '.n' in name and (name.endswith('.eq') or name.endswith('.eq_succ')):
            node = name.split('.')[1]
        elif name.endswith('.eq_succ'):
            node = ''                     # the entry equation
        else:
            continue
        cur, mx = rhs, 0
        for _ in range(200):
            m = sub.search(cur)
            if m:
                tot = (0 if m.group(1) == g else int(m.group(1)[1:])) + int(m.group(2))
                if tot >= 1 << 31:
                    tot = 0
                mx = max(mx, tot)
                cur = cur[:m.start()] + '@%d' % tot + cur[m.end():]
                continue
            m = add.search(cur)
            if m:
                tot = max(0, (0 if m.group(1) == g else int(m.group(1)[1:])) - int(m.group(2)))
                cur = cur[:m.start()] + '@%d' % tot + cur[m.end():]
                continue
            m = alias.search(cur)
            if m:
                cur = cur[:m.start()] + cur[m.end():]
                cur = re.sub(r'\b%s\b' % re.escape(m.group(1)), '@' + m.group(2), cur)
                continue
            break
        local[node] = max(local.get(node, 0), mx)
        for m in call.finditer(cur):
            toks = _tokens(cur, m.end(), 8 + sp)
            k = next((i for i, t in enumerate(toks) if re.fullmatch(r'mem\d*', t)), None)
            if k is None or k + 2 + sp >= len(toks):
                continue
            t = toks[k + 2 + sp]
            succ.setdefault(node, []).append((m.group(1), int(t[1:]) if re.fullmatch(r'@\d+', t) else 0))
    disp = {'': 0}
    for _ in range(len(local) + 2):
        changed = False
        for node, outs in succ.items():
            if node not in disp:
                continue
            for nxt, d in outs:
                if disp.get(nxt, -1) < disp[node] + d:
                    disp[nxt] = disp[node] + d
                    changed = True
        if not changed:
            break
    n = max([disp.get(node, 0) + mx for node, mx in local.items()] or [0])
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
    """plans and writes the summaries of a module's functions"""

    def __init__(self, ml):
        self.ml = ml
        self.m = ml.m
        self.sp = stack_pointer(self.m)
        self.info = {}
        self.callers = {}
        nimp = self.m.n_imported_funcs
        for f in range(nimp, nimp + len(self.m.funcs)):
            self.plan(f, ())
        for f, d in self.info.items():
            if d['ok']:
                for g in d['callees']:
                    self.callers.setdefault(g, set()).add(f)

    def plan(self, f, stack):
        """info[f] = dict(ok, why, frame, depth D, range K, callees): a function gets a summary
        when it is lifted completely, has no loop, and calls only functions with a summary"""
        if f in self.info:
            return self.info[f]
        m = self.m
        nimp = m.n_imported_funcs
        fl = self.ml.lifters.get(f)
        d = {'ok': False, 'why': '', 'frame': 0, 'D': 1, 'K': 0, 'callees': []}
        self.info[f] = d
        if fl is None or not getattr(fl, 'lifted', False):
            d['why'] = 'not lifted'
            return d
        body = m.funcs[f - nimp][2]
        n = d['frame'] = frame_size(fl, self.sp)
        d['K'] = n
        if fl.partial:
            d['why'] = 'reaches an instruction without semantics'
            return d
        lv = leaves(fl)
        if lv is None:
            d['why'] = 'loop'
            return d
        callees = []
        for ins in walk(body):
            if ins[0] == 'call_indirect':
                d['why'] = 'indirect call'
                return d
            if ins[0] == 'call':
                if ins[1] < nimp:
                    d['why'] = 'call to an import'
                    return d
                if ins[1] not in callees:
                    callees.append(ins[1])
        if lv > MAX_LEAVES:
            d['why'] = 'more than %d paths' % MAX_LEAVES
            return d
        for g in callees:
            if g == f or g in stack:
                d['why'] = 'recursion'
                return d
            dg = self.plan(g, stack + (f,))
            if not dg['ok']:
                d['why'] = 'recursion' if dg['why'] in ('', 'recursion') else 'calls a function without summary'
                return d
        d['callees'] = callees
        d['D'] = 1 + max([self.info[g]['D'] for g in callees] or [0])
        d['K'] = n + max([self.info[g]['K'] for g in callees] or [0])
        d['ok'] = True
        return d

    def order(self):
        """the functions with a summary, callees first"""
        out, seen = [], set()

        def go(f):
            if f in seen:
                return
            seen.add(f)
            for g in self.info[f]['callees']:
                go(g)
            out.append(f)
        for f in sorted(self.info):
            if self.info[f]['ok']:
                go(f)
        return out

    def stackfree(self, f, K=None):
        """Lean commands for the summaries of function `f`:

          f.sx         the frame-resolved equation (stores into the frame still there)
          f.callsx     the same under a call site's continuation (if somebody calls f)
          f.stackfree  the view outside [sp - K, sp)   (K: at least the deepest frame chain)"""
        ml = self.ml
        fl = ml.lifters[f]
        d = self.info[f]
        if not d['ok']:
            return None, d['why']
        F = fl.F
        params = ml.entry_params(f, fuel=True)
        ev = ml.entry_vars(f)
        sp = self.sp
        eqs = [F + '.eq_succ'] + [name for name, _, _, _, _ in fl.eqs if name.endswith('.eq') and '.n' in name]
        eqs += ['↓f%d.callsx' % g for g in d['callees']]
        lhs = '%s host (fuel + %d)%s' % (F, d['D'], ev)
        opt = 'set_option maxHeartbeats %d in' % HEARTBEATS
        if sp is None:
            hyps, around, lo, hi = '', '', '0', '0'
        else:
            K = max(d['K'], K or 0)
            g = 'g%d' % sp
            lo, hi = '(%s.toNat - %d)' % (g, K), '%s.toNat' % g
            hyps = ' (hsp : %d ≤ %s.toNat) (hmem : %s.toNat ≤ mem.size)' % (K, g, g)
            around = ' around %s %s %s' % (g, lo, hi)
        out = [opt, 'w2l_summary %s.sx %s%s :\n    %s%s := by\n  w2l_sf [%s]' % (F, params, hyps, lhs, around, ', '.join(eqs))]
        if f in self.callers:
            ps, rs = self.m.func_type(f)
            rts = '[' + ', '.join('.' + t for t in rs) + ']'
            gts = '[' + ', '.join('.' + t for t in ml.gtys) + ']'
            # the continuation with the product types that call sites write (what `Tuple` computes to)
            prod = lambda ts: ' × '.join([LEAN_TY[t] for t in ts] + ['Unit'])
            out += [opt, 'w2l_summary %s.callsx {α : Type} %s (k : %s → Mem → %s → World σ → α) (t : Store σ → α) '
                         '(x : BitVec 32 → Store σ → α) (o i u : α)%s :\n'
                         '    callRetK %s %s (%s) k t x o i u%s := by\n  w2l_call [%s.sx]' % (
                             F, params, prod(rs), prod(ml.gtys), hyps, rts, gts, lhs, around, F)]
        out += [opt, 'w2l_summary %s.stackfree %s%s :\n    FRes.view %s %s (%s)%s%s := by\n  w2l_view [%s.sx]' % (
            F, params, hyps, lo, hi, lhs, around, ' avoiding g%d' % sp if sp is not None else '', F)]
        return out, ''

    def file(self, funcs, imports):
        """(text, {function: (first line, last line)} of the summaries, {function: reason not attempted})"""
        ml = self.ml
        lines = ['import Wasm2Lean'] + ['import %s' % i for i in imports]
        lines += ml.OPTIONS + ['namespace %s\n' % ml.name]
        # call sites write the continuation with the product types that `Tuple` computes to;
        # the rewriting has to see that the two are the same (in this file only)
        lines += ['set_option allowUnsafeReducibility true in',
                  'attribute [local reducible] Wasm2Lean.Tuple Wasm2Lean.ValType.denote\n']
        spans, skipped = {}, {}
        for f in funcs:
            if not self.info[f]['ok']:
                skipped[f] = self.info[f]['why']
        for f in self.order():
            if f not in funcs:
                continue
            cmds, why = self.stackfree(f)
            a = sum(x.count('\n') + 1 for x in lines) + 1
            lines += cmds
            b = sum(x.count('\n') + 1 for x in lines)
            spans[f] = (a, b)
            lines.append('')
        lines.append('end %s' % ml.name)
        return '\n'.join(lines) + '\n', spans, skipped


ERR = re.compile(r'^[^\n:]*:(\d+):\d+: error', re.M)


SEP = re.compile(r'w2l_summary (f\d+)\.stackfree: (\d+) separation hypotheses')


def run_stackfree(ml, outdir, jobs=1, timeout=1800, mutate=None):
    """lift + check the module, then attempt the stack-free summary of every function.

    mutate: a function applied to the text of the commands before Lean sees it.
    Returns dict(check=…, functions={f: 'proved' | 'proved (separation)' | 'not proved' |
                 'skipped: reason'}, frame={f: bytes}, hyps={f: number of separation hypotheses},
                 wall=seconds, out=Lean output)"""
    ck = C.check(ml, outdir, jobs=jobs, timeout=timeout, split=True)
    P = Props(ml)
    nimp = ml.m.n_imported_funcs
    funcs = list(range(nimp, nimp + len(ml.m.funcs)))
    res = {'check': ck, 'functions': {}, 'frame': {}, 'hyps': {}, 'wall': 0.0, 'out': '', 'sp': P.sp}
    for f in funcs:
        res['frame'][f] = P.info[f]['K'] if P.info[f]['ok'] else P.info[f]['frame']
    text, spans, skipped = P.file(funcs, [ml.name])
    for f, why in skipped.items():
        res['functions'][f] = 'skipped: ' + why
    if not spans:
        return res
    if not (ck['ok'] and not ck['bad']):
        for f in spans:
            res['functions'][f] = 'not proved'
        return res
    if mutate:
        text = mutate(text)      # negative controls tamper with the commands here
    path = os.path.join(ml.name, 'Props.lean')
    with open(os.path.join(outdir, path), 'w') as fh:
        fh.write(text)
    t0 = time.time()
    r = C.run_lean(['-o', path[:-5] + '.olean', path], outdir, C.LIB + os.pathsep + outdir, timeout)
    res['wall'] = time.time() - t0
    res['out'] = r['out']
    bad_lines = [int(x) for x in ERR.findall(r['out'])]
    hyps = {int(a[1:]): int(b) for a, b in SEP.findall(r['out'])}
    for f, (a, b) in spans.items():
        if any(a <= ln <= b for ln in bad_lines) or r['timed_out'] or f not in hyps:
            res['functions'][f] = 'not proved'
        else:
            res['hyps'][f] = hyps[f]
            res['functions'][f] = 'proved (separation)' if hyps[f] else 'proved'
    return res


def main():
    ap = argparse.ArgumentParser(prog='wasm2lean.props')
    ap.add_argument('cmd', choices=['stackfree'])
    ap.add_argument('wasm')
    ap.add_argument('-n', '--name', default=None)
    ap.add_argument('-d', '--dir', default=os.path.join(C.LEAN_DIR, 'Generated'))
    ap.add_argument('-j', '--jobs', type=int, default=2)
    ap.add_argument('--report', default=None)
    ap.add_argument('--emit', default=None, metavar='FILE',
                    help='only write the summary commands to FILE (to be checked with the lifted module)')
    ap.add_argument('--import', dest='imp', default=None, metavar='MODULE',
                    help='with --emit: the Lean module that holds the lifted output (default: the namespace)')
    a = ap.parse_args()
    data = open(a.wasm, 'rb').read()
    name = a.name or re.sub(r'[^A-Za-z0-9_]', '_', os.path.basename(a.wasm).rsplit('.', 1)[0])
    name = name[0].upper() + name[1:] if name[0].isalpha() else 'M_' + name
    ml = ModuleLifter(data, name)
    if a.emit:
        ml.build()
        P = Props(ml)
        nimp = ml.m.n_imported_funcs
        text, spans, skipped = P.file(list(range(nimp, nimp + len(ml.m.funcs))), [a.imp or name])
        with open(a.emit, 'w') as fh:
            fh.write(text)
        print('%s: summaries for %d functions, %d not attempted' % (a.emit, len(spans), len(skipped)))
        return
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
                   'frame': {str(k): v for k, v in res['frame'].items()},
                   'hyps': {str(k): v for k, v in res['hyps'].items()}, 'wall': res['wall']}, open(a.report, 'w'), indent=1)
    if pr < at:
        for line in res['out'].split('\n'):
            if 'error' in line:
                print('  ' + line[:240])
                break


if __name__ == '__main__':
    main()
