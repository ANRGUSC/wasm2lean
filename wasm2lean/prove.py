"""Push-button properties of lifted functions.

This module is untrusted, like the lifter: it only writes Lean commands and reads what
Lean answers.  A property counts only if Lean added the theorem; what the theorem says
is computed by Lean (`w2l_summary`, see lean/Wasm2Lean/Summary.lean and Props.lean),
not written here.

For a function without loops whose callees have none either, the node equations of the
lifter substitute into one finite tree.  From it Lean derives

  fN.sx       the tree itself, frame traffic resolved         fN host (fuel + D) … = <tree>
  fN.trapsx   the exact trap condition                        FRes.isTrap (fN …) = <test>
  fN.oofx     the exact out-of-fuel condition                 FRes.isOof (fN …) = <test>
  fN.obsx     what a caller observes                          FRes.obs (fN …) = <tree>

`<test>` is `false` when the function never traps (never runs out of fuel with `D` units:
`D` is the termination bound).  When it is not `false` the equation still holds: the
test is the residual, the exact condition under which the function traps.

Two builds are equivalent on a function when their observations are equal for the same
arguments, memory, host and stack pointer:

  eqvK        (FRes.obs (A.fN …) = FRes.obs (B.fM …)) = True        and  eqvK.holds

Functions with loops, recursion, calls to imports or indirect calls are not attempted
by these commands and are reported with the reason; their frame contracts (`fN.frame`,
see lean/Wasm2Lean/Frame.lean) hold all the same.

  python3 -m wasm2lean prove no-trap|terminates|frame|all FUNC module.wasm
  python3 -m wasm2lean equiv a.wasm b.wasm [--func NAME]
"""
import argparse, json, os, re, sys, time

from .lift import ModuleLifter, LEAN_TY
from . import check as C
from .props import Props, HEARTBEATS, walk

RESULT = re.compile(r'w2l_result ([\w.]+): (.*?)\nw2l_hyps (\d+)(.*?)\nw2l_end', re.S)
AXIOMS = re.compile(r"'([\w.]+)' (?:depends on axioms: \[(.*?)\]|does not depend on any axioms)", re.S)
DONE = re.compile(r'w2l_summary ([\w.]+): (\d+) separation hypotheses(?:; uses \[(.*?)\])?')
ERR = re.compile(r'^[^\n:]*:(\d+):\d+: error', re.M)
STD = set(C.STD_AXIOMS)


def axioms_ok(axioms):
    """a theorem counts only if its axioms were reported and are the three standard ones plus,
    at most, what `bv_decide` adds (its native-evaluation axioms; such a theorem is reported
    as not kernel-only).  Anything else (`sorryAx`, an axiom of the file) disqualifies it."""
    if axioms is None:
        return False
    return all(a in STD or a.startswith('_native.bv_decide.') or a in ('Lean.ofReduceBool', 'Lean.trustCompiler')
               for a in axioms)


def parse(out):
    """what Lean said: ({name: (rhs, [separation hypotheses], [named hypotheses kept], [notes])}, {name: [axioms]},
    {name: number of separation hypotheses})"""
    res = {}
    notes = {}
    for name, rhs, _, tail in RESULT.findall(out):
        parts = tail.split('\nw2l_note ')
        hs = [' '.join(h.split()) for h in parts[0].split('\nw2l_hyp ')[1:]]
        res[name] = (rhs.strip(), hs)
        notes[name] = parts[1:]
    ax = {}
    for name, lst in AXIOMS.findall(out):
        ax[name] = sorted(a.strip() for a in lst.replace('\n', ' ').split(',') if a.strip())
    done, named = {}, {}
    for name, n, uses in DONE.findall(out):
        done[name] = int(n)
        named[name] = [u.strip() for u in uses.split(',') if u.strip()]
    for name in res:        # the named hypotheses that the theorem kept, before the separation hypotheses
        res[name] = (res[name][0], res[name][1], named.get(name, []), notes.get(name, []))
    return res, ax, done


def lean_name(path):
    name = re.sub(r'[^A-Za-z0-9_]', '_', os.path.basename(path).rsplit('.', 1)[0])
    return name[0].upper() + name[1:] if name[0].isalpha() else 'M_' + name


class Prover(Props):
    """the property commands of a module's functions"""

    def __init__(self, ml):
        Props.__init__(self, ml)
        self.loops = {}
        nimp = self.m.n_imported_funcs
        for f in range(nimp, nimp + len(self.m.funcs)):
            self.looping(f, ())

    def looping(self, f, stack):
        """does running `f` involve a loop or a recursion (in `f` or in a function it calls directly)?"""
        if f in self.loops:
            return self.loops[f]
        nimp = self.m.n_imported_funcs
        if f < nimp:
            return False
        if f in stack:
            return True
        r = False
        for ins in walk(self.m.funcs[f - nimp][2]):
            if ins[0] == 'loop':
                r = True
            elif ins[0] == 'call' and self.looping(ins[1], stack + (f,)):
                r = True
            if r:
                break
        self.loops[f] = r
        return r

    def kind(self, f):
        """'loop-free' or 'looping' (a loop or a recursion in the function or in a function it calls)"""
        return 'looping' if self.loops.get(f) else 'loop-free'

    def mem_min(self):
        """bytes of the memory as declared (its initial size: a memory never shrinks)"""
        m = self.m
        for mod, name, d in m.imports:
            if d[0] == 'mem':
                return d[1][0] * 65536
        return m.mems[0][0] * 65536 if m.mems else 0

    def frame_hyps(self, spv, K, mem_min=None):
        """(hypotheses offered, clauses) of a statement: the frame of K bytes below the stack
        pointer variable is inside the memory; the memory is at least as large as declared.
        `pruning`: the theorem keeps the hypotheses its proof uses."""
        mn = self.mem_min() if mem_min is None else mem_min
        hyps = ' (hmin : %d ≤ mem.size)' % mn if mn else ''
        if spv is None or K == 0:
            return hyps, ' pruning'
        return (' (hsp : %d ≤ %s.toNat) (hmem : %s.toNat ≤ mem.size)%s' % (K, spv, spv, hyps),
                ' around %s (%s.toNat - %d) %s.toNat pruning' % (spv, spv, K, spv))

    def commands(self, f):
        """[(kind, Lean command)] for function `f` (which has a plan)"""
        ml = self.ml
        fl = ml.lifters[f]
        d = self.info[f]
        F = fl.F
        params = ml.entry_params(f, fuel=True)
        lhs = '%s host (fuel + %d)%s' % (F, d['D'], ml.entry_vars(f))
        hyps, around = self.frame_hyps('g%d' % self.sp if self.sp is not None else None, d['K'])
        eqs = [F + '.eq_succ'] + [name for name, _, _, _, _ in fl.eqs if name.endswith('.eq') and '.n' in name]
        eqs += ['↓f%d.callsx' % g for g in d['callees']]
        opt = 'set_option maxHeartbeats %d in\n' % HEARTBEATS
        out = [('sx', opt + 'w2l_summary %s.sx %s%s :\n    %s%s := by\n  w2l_sfx [%s]' % (
            F, params, hyps, lhs, around, ', '.join(eqs)))]
        if f in self.callers:
            ps, rs = self.m.func_type(f)
            rts = '[' + ', '.join('.' + t for t in rs) + ']'
            gts = '[' + ', '.join('.' + t for t in ml.gtys) + ']'
            prod = lambda ts: ' × '.join([LEAN_TY[t] for t in ts] + ['Unit'])
            out.append(('callsx', opt + 'w2l_summary %s.callsx {α : Type} %s (k : %s → Mem → %s → World σ → α) '
                        '(t : Store σ → α) (x : BitVec 32 → Store σ → α) (o i u : α)%s :\n'
                        '    callRetK %s %s (%s) k t x o i u%s := by\n  w2l_call [%s.sx]' % (
                            F, params, prod(rs), prod(ml.gtys), hyps, rts, gts, lhs, around, F)))
        for kind, obs, tac in (('trapsx', 'FRes.isTrap', 'w2l_testx'), ('oofx', 'FRes.isOof', 'w2l_testx'),
                               ('obsx', 'FRes.obs', 'w2l_obsx')):
            out.append((kind, opt + 'w2l_summary %s.%s %s%s :\n    %s (%s)%s := by\n  %s [%s.sx]' % (
                F, kind, params, hyps, obs, lhs, around, tac, F)))
        out.append(('axioms', '#print axioms %s.trapsx\n#print axioms %s.oofx' % (F, F)))
        return out

    def file(self, funcs, imports):
        """(text, {function: {kind: (first line, last line)}}, {function: reason not attempted})"""
        ml = self.ml
        lines = ['import Wasm2Lean'] + ['import %s' % i for i in imports]
        lines += ml.OPTIONS + ['namespace %s\n' % ml.name]
        lines += ['set_option allowUnsafeReducibility true in',
                  'attribute [local reducible] Wasm2Lean.Tuple Wasm2Lean.ValType.denote\n']
        spans, skipped = {}, {}
        for f in funcs:
            if not self.info[f]['ok']:
                skipped[f] = self.info[f]['why']
        n = sum(x.count('\n') + 1 for x in lines)
        for f in self.order():
            if f not in funcs:
                continue
            spans[f] = {}
            for kind, cmd in self.commands(f):
                k = cmd.count('\n') + 1
                spans[f][kind] = (n + 1, n + k)
                lines.append(cmd)
                n += k
            lines.append('')
            n += 1
        lines.append('end %s' % ml.name)
        return '\n'.join(lines) + '\n', spans, skipped


def verdict(F, kind, lit, res, ax, failed):
    """the outcome of one test summary"""
    name = '%s.%s' % (F, kind)
    if failed or name not in res:
        return {'status': 'failed'}
    rhs, hyps, named, _ = res[name]
    axioms = None
    for k, v in ax.items():
        if k == name or k.endswith('.' + name):
            axioms = v
    if not axioms_ok(axioms):
        return {'status': 'failed', 'why': 'axioms not reported or not allowed: %s' % axioms, 'axioms': axioms}
    v = {'status': 'proved' if rhs == lit else 'residual', 'hyps': hyps, 'named': named, 'axioms': axioms,
         'kernel_only': set(axioms) <= STD}
    if rhs != lit:
        v['residual'] = rhs
    return v


def run_module(ml, outdir, jobs=1, timeout=1800, mutate=None, only=None, check=None):
    """lift + check the module, then derive the properties of every function with a plan.

    Returns dict(check, sp, functions={f: {...}}, wall, out).  For a function:
      name, kind ('loop-free' | 'looping'), attempted, why (when not attempted), frame, fuel,
      tree (the summary `fN.sx` was derived), no_trap / terminates (see `verdict`), obs."""
    ck = check or C.check(ml, outdir, jobs=jobs, timeout=timeout, split=True, only=only, olean=True)
    P = Prover(ml)
    nimp = ml.m.n_imported_funcs
    funcs = [f for f in range(nimp, nimp + len(ml.m.funcs)) if only is None or f in only]
    names = ml.m.func_names
    exports = {}
    for n, k, i in ml.m.exports:
        if k == 0:
            exports.setdefault(i, n.decode('utf8', 'replace'))
    rep = {'check': ck, 'sp': P.sp, 'functions': {}, 'wall': 0.0, 'out': '', 'certified': bool(ck['ok'] and not ck['bad'])}
    for f in funcs:
        d = P.info[f]
        rep['functions'][f] = {'name': exports.get(f) or names.get(f, ''), 'kind': P.kind(f), 'attempted': d['ok'],
                               'why': d['why'], 'frame': d['K'] if d['ok'] else d['frame'], 'fuel': d['D'],
                               'type': [list(x) for x in ml.m.func_type(f)]}
    text, spans, _ = P.file(funcs, [ml.name])
    rep['prover'] = P
    if not spans:
        return rep
    if not rep['certified']:
        for f in spans:
            rep['functions'][f].update(tree=False, no_trap={'status': 'failed'}, terminates={'status': 'failed'}, obs=False)
        return rep
    if mutate:
        text = mutate(text)
    path = os.path.join(ml.name, 'Prove.lean')
    os.makedirs(os.path.join(outdir, ml.name), exist_ok=True)
    with open(os.path.join(outdir, path), 'w') as fh:
        fh.write(text)
    t0 = time.time()
    r = C.run_lean(['-o', path[:-5] + '.olean', path], outdir, C.LIB + os.pathsep + outdir, timeout)
    rep['wall'] = time.time() - t0
    rep['out'] = r['out']
    rep['timed_out'] = r['timed_out']
    bad = [int(x) for x in ERR.findall(r['out'])]
    res, ax, done = parse(r['out'])
    for f, sp in spans.items():
        F = ml.lifters[f].F

        def failed(kind):
            a, b = sp[kind]
            return r['timed_out'] or any(a <= ln <= b for ln in bad) or ('%s.%s' % (F, kind)) not in done
        e = rep['functions'][f]
        e['tree'] = not failed('sx')
        e['no_trap'] = verdict(F, 'trapsx', 'false', res, ax, failed('trapsx'))
        e['terminates'] = verdict(F, 'oofx', 'false', res, ax, failed('oofx'))
        e['obs'] = not failed('obsx')
        e['sep'] = done.get(F + '.sx', 0)
    return rep


# ---------------------------------------------------------------------------------------------
# equivalence of two builds

def match_exports(mA, mB):
    """[(export name, function index in A, function index in B)] for the functions both export"""
    ea = {n.decode('utf8', 'replace'): i for n, k, i in mA.exports if k == 0}
    eb = {n.decode('utf8', 'replace'): i for n, k, i in mB.exports if k == 0}
    return [(n, ea[n], eb[n]) for n in sorted(ea) if n in eb]


def equiv_command(PA, PB, idx, label, fa, fb):
    """(Lean command, '') for one pair, or (None, reason not attempted)"""
    A, B = PA.ml, PB.ml
    da, db = PA.info[fa], PB.info[fb]
    if A.m.func_type(fa) != B.m.func_type(fb):
        return None, 'the two functions have different types'
    for side, P, f, d in (('first', PA, fa, da), ('second', PB, fb, db)):
        if not d['ok']:
            return None, '%s build: %s' % (side, d['why'])
    ps, _ = A.m.func_type(fa)
    ga = ['g%d' % i for i in range(len(A.gtys))]
    gb = ['h%d' % i for i in range(len(B.gtys))]
    binders = ['{σ : Type} (host : Host σ) (fuel fuel\' : Nat) (mem : Mem) (w : World σ)']
    binders += ['(%s : %s)' % (v, LEAN_TY[t]) for v, t in zip(ga, A.gtys)]
    ka, kb = da['K'], db['K']
    spv = None
    if ka > 0 and kb > 0:
        gb[PB.sp] = ga[PA.sp]            # both frames hang below the same stack pointer
        spv = ga[PA.sp]
    elif ka > 0:
        spv = ga[PA.sp]
    elif kb > 0:
        spv = gb[PB.sp]
    binders += ['(%s : %s)' % (v, LEAN_TY[t]) for i, (v, t) in enumerate(zip(gb, B.gtys)) if not (ka > 0 and kb > 0 and i == PB.sp)]
    binders += ['(a%d : %s)' % (i, LEAN_TY[t]) for i, t in enumerate(ps)]
    args = ''.join(' a%d' % i for i in range(len(ps)))
    hyps, around = PA.frame_hyps(spv, max(ka, kb), max(PA.mem_min(), PB.mem_min()))
    la = '%s.%s host (fuel + %d) mem w%s%s' % (A.name, A.lifters[fa].F, da['D'], ''.join(' ' + v for v in ga), args)
    lb = '%s.%s host (fuel\' + %d) mem w%s%s' % (B.name, B.lifters[fb].F, db['D'], ''.join(' ' + v for v in gb), args)
    cmd = ('-- `%s`: function %d of the first build and function %d of the second\n' % (label.replace('\n', ' '), fa, fb) +
           'set_option maxHeartbeats %d in\n' % HEARTBEATS +
           'w2l_summary eqv%d %s%s :\n    (FRes.obs (%s) = FRes.obs (%s))%s := by\n  w2l_eqx [%s.%s.obsx, %s.%s.obsx]\n'
           '#print axioms eqv%d' % (idx, ' '.join(binders), hyps, la, lb, around,
                                    A.name, A.lifters[fa].F, B.name, B.lifters[fb].F, idx))
    return cmd, ''


def equiv_file(PA, PB, pairs, name):
    """pairs: [(label, function of A, function of B)].
    Returns (text, {index: (first line, last line)}, {index: reason not attempted})."""
    A, B = PA.ml, PB.ml
    lines = ['import Wasm2Lean', 'import %s.Prove' % A.name, 'import %s.Prove' % B.name] + A.OPTIONS
    lines += ['namespace %s\n' % name]
    spans, skipped = {}, {}
    n = sum(x.count('\n') + 1 for x in lines)
    for idx, (label, fa, fb) in enumerate(pairs):
        cmd, why = equiv_command(PA, PB, idx, label, fa, fb)
        if cmd is None:
            skipped[idx] = why
            continue
        k = cmd.count('\n') + 1
        spans[idx] = (n + 1, n + k)
        lines += [cmd, '']
        n += k + 1
    lines.append('end %s' % name)
    return '\n'.join(lines) + '\n', spans, skipped


def run_equiv(repA, repB, pairs, outdir, timeout=1800, mutate=None, name=None):
    """repA, repB: results of `run_module` (their `Prove` files are compiled in `outdir`).

    Returns dict(pairs=[{label, a, b, kind, status, ...}], wall, out).  status:
      'proved' (with hyps, axioms, kernel_only) | 'residual' (what is left of the statement) |
      'failed' | 'not attempted' (with why)."""
    PA, PB = repA['prover'], repB['prover']
    A, B = PA.ml, PB.ml
    name = name or 'Equiv_%s__%s' % (A.name, B.name)
    text, spans, skipped = equiv_file(PA, PB, pairs, name)
    out = {'pairs': [], 'wall': 0.0, 'out': '', 'file': name + '.lean'}
    res, ax, done, bad, timed_out = {}, {}, {}, [], False
    usable = repA['certified'] and repB['certified']
    if spans and usable:
        if mutate:
            text = mutate(text)
        with open(os.path.join(outdir, name + '.lean'), 'w') as fh:
            fh.write(text)
        t0 = time.time()
        r = C.run_lean([name + '.lean'], outdir, C.LIB + os.pathsep + outdir, timeout)
        out['wall'] = time.time() - t0
        out['out'] = r['out']
        timed_out = r['timed_out']
        bad = [int(x) for x in ERR.findall(r['out'])]
        res, ax, done = parse(r['out'])
    for idx, (label, fa, fb) in enumerate(pairs):
        e = {'label': label, 'a': fa, 'b': fb,
             'kind': 'looping' if (PA.loops.get(fa) or PB.loops.get(fb)) else 'loop-free'}
        if idx in skipped:
            e.update(status='not attempted', why=skipped[idx])
        else:
            a, b = spans[idx]
            nm = 'eqv%d' % idx
            if not usable or timed_out or any(a <= ln <= b for ln in bad) or nm not in done or nm not in res:
                e['status'] = 'failed'
            else:
                rhs, hyps, named, notes = res[nm]
                axioms = None
                for k, v in ax.items():
                    if k.endswith('.' + nm):
                        axioms = v
                if not axioms_ok(axioms):
                    e.update(status='failed', why='axioms not reported or not allowed: %s' % axioms, axioms=axioms)
                else:
                    e.update(status='proved' if rhs == 'True' else 'residual', hyps=hyps, named=named, axioms=axioms,
                             kernel_only=set(axioms) <= STD, theorem='%s.%s' % (name, nm))
                    if rhs != 'True':
                        e['residual'] = rhs
                        if notes:
                            e['open_case'] = notes[0]
        out['pairs'].append(e)
    return out


# ---------------------------------------------------------------------------------------------
# command line

def find_function(m, key):
    byname = {n.decode('utf8', 'replace'): i for n, k, i in m.exports if k == 0}
    for k, v in m.func_names.items():
        byname.setdefault(v, k)
    if key in byname:
        return byname[key]
    if key.isdigit():
        return int(key)
    sys.exit('wasm2lean: no function named %r (exports: %s)' % (key, ', '.join(sorted(byname))))


def closure(m, root):
    nimp = m.n_imported_funcs
    seen, todo = set(), [root]
    while todo:
        g = todo.pop()
        if g in seen or g < nimp:
            continue
        seen.add(g)
        for ins in walk(m.funcs[g - nimp][2]):
            if ins[0] == 'call':
                todo.append(ins[1])
    return seen


def say_axioms(v):
    ax = v.get('axioms')
    if ax is None:
        return 'axioms: not reported'
    if set(ax) <= STD:
        return 'axioms: %s (kernel only)' % (', '.join(ax) or 'none')
    nat = [a for a in ax if a.startswith('_native.')]
    rest = [a for a in ax if not a.startswith('_native.')]
    return 'axioms: %s (NOT kernel only: `bv_decide` was needed, %d native-evaluation axiom%s)' % (
        ', '.join(rest), len(nat), '' if len(nat) == 1 else 's')


def say_hyps(v, spv, K, mn, indent='    '):
    """the hypotheses of a theorem, the named ones with what they mean"""
    named = {'hsp': ('%d ≤ %s.toNat' % (K, spv), 'the stack pointer leaves room for the %d-byte frame' % K),
             'hmem': ('%s.toNat ≤ mem.size' % spv, 'the stack pointer is inside the memory'),
             'hmin': ('%d ≤ mem.size' % mn, 'the memory is at least as large as the module declares')}
    lines = ['%s%-28s (%s)' % ((indent,) + named[h]) for h in v.get('named', []) if h in named]
    lines += ['%s%s' % (indent, h) for h in v.get('hyps', [])]
    return lines


EFFECT_DOC = ('holds for every host%s, every fuel, all arguments and every store,\n'
              '  and of the store a trap or an exit stops in as of the store of a return')


def describe_frame(ml, f):
    """the frame contract of function `f` in words (the theorem `fN.frame` is part of the lifted module)"""
    rep = ml.frame_report
    top, wr, gr, gs, imp = rep['effects'][str(f)]
    names = []
    i = 0
    for mod, name, d in ml.m.imports:
        if d[0] == 'func':
            names.append('%s.%s' % (bytes(mod).decode('utf8', 'replace'), bytes(name).decode('utf8', 'replace')))
            i += 1
    calls = [names[i] for i in range(len(names)) if imp >> i & 1]
    lines = []
    if top:
        lines.append('  memory and globals: no restriction is claimed (the function may reach an import, and')
        lines.append('    nothing is assumed about what an import does to the store)')
    else:
        lines.append('  memory:  %s, %s' % ('bytes may change' if wr else 'no byte changes',
                                          'may grow' if gr else 'the size does not change'))
        sets = [i for i in range(len(ml.gtys)) if gs >> i & 1]
        lines.append('  globals: %s' % ('only %s may change' % ', '.join('g%d' % i for i in sets) if sets else 'none changes'))
    lines.append('  host:    %s' % ('may call ' + ', '.join(calls) if calls else 'no import is called; the trace is unchanged'))
    return lines


def main_prove(argv):
    ap = argparse.ArgumentParser(prog='wasm2lean prove',
                                 description='Derive a property of one function and have Lean check it')
    ap.add_argument('prop', choices=['no-trap', 'terminates', 'frame', 'all'])
    ap.add_argument('func', help='export name, name-section name or index')
    ap.add_argument('wasm')
    ap.add_argument('-n', '--name', default=None, help='Lean namespace (default: derived from the file name)')
    ap.add_argument('-d', '--dir', default=os.path.join(C.LEAN_DIR, 'Generated'), help='where the Lean files go')
    ap.add_argument('-j', '--jobs', type=int, default=2)
    ap.add_argument('--timeout', type=int, default=1800)
    ap.add_argument('--report', default=None, help='write a JSON report here')
    a = ap.parse_args(argv)
    ml = ModuleLifter(open(a.wasm, 'rb').read(), a.name or lean_name(a.wasm))
    f = find_function(ml.m, a.func)
    nimp = ml.m.n_imported_funcs
    if not nimp <= f < nimp + len(ml.m.funcs):
        sys.exit('wasm2lean: function %d is an import or does not exist' % f)
    only = closure(ml.m, f)
    rep = run_module(ml, os.path.abspath(a.dir), jobs=a.jobs, timeout=a.timeout, only=only)
    e = rep['functions'][f]
    F = '%s.f%d' % (ml.name, f)
    shown = e['name'] or 'function %d' % f
    print('function %d `%s` of %s (%s)' % (f, e['name'], a.wasm, e['kind']))
    if not rep['certified']:
        print('NOT PROVED: the lifted module was not certified, nothing is claimed')
        sys.exit(1)
    ok = True
    props = ['no-trap', 'terminates', 'frame'] if a.prop == 'all' else [a.prop]
    for prop in props:
        if prop == 'frame':
            host = ' (whatever its imports do)' if nimp else ''
            print('PROVED  frame contract of `%s`, theorem %s.frame:' % (shown, F))
            for line in describe_frame(ml, f):
                print(line)
            print('  ' + EFFECT_DOC % host)
            print('  axioms: propext, Classical.choice, Quot.sound (kernel only; checked by `#w2l_audit`)')
            continue
        key, thm, what, never = (('no_trap', 'trapsx', 'FRes.isTrap', 'never traps') if prop == 'no-trap' else
                                 ('terminates', 'oofx', 'FRes.isOof', 'returns, traps or exits within %d unit%s of fuel'
                                  % (e['fuel'], '' if e['fuel'] == 1 else 's')))
        if not e['attempted']:
            ok = False
            print('NOT ATTEMPTED  %s of `%s`: %s' % (prop, shown, e['why']))
            if e['kind'] == 'looping':
                print('  a function with a loop needs an invariant%s; the lifted equations %s.n*.eq_succ are the place to start'
                      % (' and a measure' if prop == 'terminates' else '', F))
            continue
        v = e[key]
        if v['status'] == 'failed':
            ok = False
            print('NOT PROVED  %s of `%s`: Lean did not derive the summary' % (prop, shown))
            for line in rep['out'].split('\n'):
                if ': error' in line:
                    print('  ' + line[:300])
                    break
            continue
        stmt = '%s (%s host (fuel + %d) …)' % (what, F, e['fuel'])
        if v['status'] == 'proved':
            print('PROVED  `%s` %s.' % (shown, never))
            print('  theorem %s.%s : %s = false' % (F, thm, stmt))
        else:
            ok = False
            print('NOT PROVED  `%s` %s for some inputs. Exactly when (theorem %s.%s):' % (
                shown, 'traps' if prop == 'no-trap' else 'runs out of fuel', F, thm))
            print('  %s =\n    %s' % (stmt, v['residual'].replace('\n', '\n    ')))
        hl = say_hyps(v, 'g%s' % rep['sp'], e['frame'], rep['prover'].mem_min())
        if hl:
            print('  for every host, fuel, memory, globals and arguments such that')
            print('\n'.join(hl))
        else:
            print('  for every host, fuel, memory, globals and arguments')
        print('  ' + say_axioms(v))
    print('Lean files: %s' % os.path.join(os.path.abspath(a.dir), ml.name))
    if a.report:
        json.dump({'function': f, 'module': a.wasm, **{k: v for k, v in e.items()}}, open(a.report, 'w'), indent=1)
    sys.exit(0 if ok else 1)


def main_equiv(argv):
    ap = argparse.ArgumentParser(prog='wasm2lean equiv',
                                 description='Prove two builds equivalent, function by function')
    ap.add_argument('a')
    ap.add_argument('b')
    ap.add_argument('--func', action='append', default=[], help='only this export; repeatable')
    ap.add_argument('-d', '--dir', default=os.path.join(C.LEAN_DIR, 'Generated'), help='where the Lean files go')
    ap.add_argument('-j', '--jobs', type=int, default=2)
    ap.add_argument('--timeout', type=int, default=1800)
    ap.add_argument('--report', default=None, help='write a JSON report here')
    a = ap.parse_args(argv)
    outdir = os.path.abspath(a.dir)
    na, nb = lean_name(a.a), lean_name(a.b)
    if na == nb:
        na, nb = na + '_A', nb + '_B'
    mls = [ModuleLifter(open(p, 'rb').read(), n) for p, n in ((a.a, na), (a.b, nb))]
    pairs = match_exports(mls[0].m, mls[1].m)
    if a.func:
        missing = [n for n in a.func if n not in [p[0] for p in pairs]]
        if missing:
            sys.exit('wasm2lean: not exported by both modules: %s' % ', '.join(missing))
        pairs = [p for p in pairs if p[0] in a.func]
    if not pairs:
        sys.exit('wasm2lean: the two modules export no function under the same name')
    reps = []
    for ml, col in zip(mls, (1, 2)):
        only = set()
        for p in pairs:
            only |= closure(ml.m, p[col])
        reps.append(run_module(ml, outdir, jobs=a.jobs, timeout=a.timeout, only=only))
    for rep, path in zip(reps, (a.a, a.b)):
        if not rep['certified']:
            print('NOT PROVED: the lifted module of %s was not certified, nothing is claimed' % path)
            sys.exit(1)
    r = run_equiv(reps[0], reps[1], pairs, outdir, timeout=a.timeout)
    print('%s  against  %s' % (a.a, a.b))
    n = {'proved': 0, 'residual': 0, 'failed': 0, 'not attempted': 0}
    for e in r['pairs']:
        n[e['status']] += 1
        if e['status'] == 'proved':
            nh = len(e['hyps']) + len(e['named'])
            print('  PROVED         %-24s %s; %s' % (e['label'], 'no hypothesis' if not nh else
                                                    '%d hypothes%s (%s)' % (nh, 'is' if nh == 1 else 'es', ', '.join(
                                                        e['named'] + (['%d of separation' % len(e['hyps'])] if e['hyps'] else []))),
                                                    say_axioms(e)))
        elif e['status'] == 'residual':
            if e.get('open_case'):
                print('  NOT PROVED     %-24s %s' % (e['label'], e['open_case'][:3000].replace('\n', '\n      ')))
            else:
                print('  NOT PROVED     %-24s what is left of the statement (theorem %s):' % (e['label'], e['theorem']))
                print('      ' + e['residual'][:1500].replace('\n', '\n      '))
        elif e['status'] == 'failed':
            print('  NOT PROVED     %-24s Lean did not finish the comparison' % e['label'])
        else:
            print('  NOT ATTEMPTED  %-24s %s (%s)' % (e['label'], e['why'], e['kind']))
    lf = [e for e in r['pairs'] if e['kind'] == 'loop-free']
    print('%d exported functions in common: %d proved equivalent, %d not proved, %d not attempted; '
          'without loops: %d of %d proved' % (len(r['pairs']), n['proved'], n['residual'] + n['failed'], n['not attempted'],
                                              sum(1 for e in lf if e['status'] == 'proved'), len(lf)))
    print('statement: for the same arguments, memory, host state and stack pointer, the two functions give the same')
    print('  results, trap or exit code, and host trace (`FRes.obs`); the final memory and globals are not compared')
    print('Lean file: %s' % os.path.join(outdir, r['file']))
    if a.report:
        json.dump({'a': a.a, 'b': a.b, 'pairs': r['pairs']}, open(a.report, 'w'), indent=1)
    sys.exit(0 if n['proved'] == len(r['pairs']) else 1)
