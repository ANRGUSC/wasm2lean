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
from .tables import uses_tables
from .simd import vector_op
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
        Props.__init__(self, ml, indirect=True)
        self.loops = {}
        nimp = self.m.n_imported_funcs
        for f in range(nimp, nimp + len(self.m.funcs)):
            self.looping(f, ())
        self.linfo = {}
        for f in range(nimp, nimp + len(self.m.funcs)):
            d = self.loop_plan(f)
            if d is not None:
                self.linfo[f] = d
                if d['ok']:
                    for g in d['callees']:       # their summaries are needed under a call site's continuation
                        self.callers.setdefault(g, set()).add(f)

    MEMOPS = ('load', 'store', 'memory.size', 'memory.grow', 'memory.copy', 'memory.fill')

    def memfree(self, f):
        """no memory instruction in `f` or in a function it reaches by direct calls"""
        nimp = self.m.n_imported_funcs
        seen, todo = set(), [f]
        while todo:
            g = todo.pop()
            if g in seen or g < nimp:
                continue
            seen.add(g)
            if uses_tables(self.m, self.m.funcs[g - nimp][2]):
                return False
            for ins in walk(self.m.funcs[g - nimp][2]):
                if ins[0] in self.MEMOPS or (vector_op(ins) or ('',))[0] in ('load', 'loadLane', 'store', 'storeLane'):
                    return False
                if ins[0] == 'call':
                    todo.append(ins[1])
        return True

    def loop_plan(self, f):
        """the plan for the trap-freedom of a function with loops of its own (None: `f` has no loop
        of its own, or was not lifted completely): dict(ok, why, D, callees, headers).

        Attempted: loops that are not nested, in a function that does not use the memory and
        calls only functions with a summary (so without loops) that do not use it either."""
        base = self.info[f]
        fl = self.ml.lifters.get(f)
        if base['ok'] or base['why'] != 'loop' or fl is None:
            return None
        nimp = self.m.n_imported_funcs
        d = {'ok': False, 'why': '', 'D': 1, 'callees': [], 'headers': []}
        hdrs = sorted([nd for nd in fl.nodes.values() if nd.kind == 'hdr'], key=lambda nd: -nd.L.id)
        if any(nd.frame.d > 0 for nd in hdrs):
            d['why'] = 'nested loops'
            return d
        callees, mem = [], False
        if uses_tables(self.m, self.m.funcs[f - nimp][2]):
            d['why'] = 'instruction on tables or segments'
            return d
        for ins in walk(self.m.funcs[f - nimp][2]):
            if ins[0] == 'call_indirect':
                d['why'] = 'indirect call'
                return d
            if ins[0] == 'call':
                if ins[1] < nimp:
                    d['why'] = 'call to an import'
                    return d
                if ins[1] not in callees:
                    callees.append(ins[1])
            elif ins[0] in self.MEMOPS:
                mem = True
        for g in callees:
            dg = self.info[g]
            if g == f or dg['why'] == 'recursion':
                d['why'] = 'recursion'
                return d
            if not dg['ok']:
                d['why'] = 'calls a function with a loop' if self.loops.get(g) else 'calls a function without summary'
                return d
        if mem or not all(self.memfree(g) for g in callees):
            d['why'] = 'loop in a function that uses the memory'
            return d
        d.update(ok=True, callees=callees, headers=[nd.name for nd in hdrs],
                 D=1 + max([self.info[g]['D'] for g in callees] or [0]))
        return d

    def loop_commands(self, f):
        """[(kind, Lean command)] for the trap-freedom of function `f`, which has loops (see `loop_plan`).

        Per loop header `h`, later loops first:
          h.trap1   the trap test of one iteration, computed by Lean on the assumption that the
                    next iteration and the later loops trap as their own tests say.  Only its
                    result is used, as the candidate invariant `h.trap1.rhs`.
          h.nt      by induction on the loop fuel: where the candidate is false at the header,
                    no trap follows.  This is the theorem; nothing in it rests on `h.trap1`.
        Then for the function: `f.trap0` (the test at entry), `f.loop_nt` (no trap where that
        test is false) and `f.never_traps` (no trap at all, when the test came out `false`)."""
        ml = self.ml
        fl = ml.lifters[f]
        d = self.linfo[f]
        F = fl.F
        dm = d['D'] - 1
        FU = 'fuel' if dm == 0 else '(fuel + %d)' % dm
        hdrs = sorted([nd for nd in fl.nodes.values() if nd.kind == 'hdr'], key=lambda nd: -nd.L.id)
        plain = [name for name, _, _, _, _ in fl.eqs if name.endswith('.eq') and '.n' in name]
        plain += ['↓f%d.callsx' % g for g in d['callees']]
        opt = 'set_option maxHeartbeats %d in\n' % HEARTBEATS
        base = '{σ : Type} (host : Host σ) (fuel : Nat)'
        out, done = [], []

        def later():
            return ''.join(' (IH%d : ∀ (lf : Nat)%s, FRes.isTrap (%s host %s lf%s) = %s.trap1.rhs host fuel lf%s)'
                           % (i, sp, h, FU, sv, h, sv) for i, (h, sp, sv) in enumerate(done))

        def later_names():
            return ['IH%d' % i for i in range(len(done))] + ['%s.trap1.rhs' % h for h, _, _ in done]
        for nd in hdrs:
            h = nd.name
            sp, sv = fl.state_params(nd.stack_types), fl.state_vars(nd.stack_types)
            out.append(('trap1:' + h, opt + 'w2l_summary %s.trap1 %s (lf0 : Nat)%s\n'
                        '    (IH : ∀%s, FRes.isTrap (%s host %s lf0%s) = false)%s :\n'
                        '    FRes.isTrap (%s host %s (lf0 + 1)%s) := by\n  w2l_looptest [%s]' % (
                            h, base, sp, sp, h, FU, sv, later(), h, FU, sv,
                            ', '.join([h + '.eq_succ'] + plain + ['IH'] + later_names()))))
            out.append(('nt:' + h, opt + 'theorem %s.nt %s : ∀ (lf0 : Nat)%s,\n'
                        '    %s.trap1.rhs host fuel lf0%s = false → FRes.isTrap (%s host %s lf0%s) = false := by\n'
                        '  intro lf0\n  induction lf0 with\n'
                        '  | zero => intros; simp only [%s.eq_zero, w2l_obs]\n'
                        '  | succ n ih =>\n    intro%s hP\n'
                        '    simp (config := { failIfUnchanged := false }) only [%s.trap1.rhs] at hP\n'
                        '    all_goals (\n      rw [%s.eq_succ]\n      w2l_trap_tree [%s]\n      w2l_loop_cases [%s] [%s])' % (
                            h, base, sp, h, sv, h, FU, sv, h, sv, h, h, ', '.join(plain),
                            ', '.join(['ih'] + ['%s.nt host fuel' % x for x, _, _ in done]),
                            ', '.join(['%s.trap1.rhs' % x for x in [h] + [y for y, _, _ in done]]))))
            done.append((h, sp, sv))
        params = ml.entry_params(f, fuel=True)
        ev = ml.entry_vars(f)
        lhs = 'FRes.isTrap (%s host (fuel + %d)%s)' % (F, d['D'], ev)
        out.append(('trap0', opt + 'w2l_summary %s.trap0 %s%s :\n    %s := by\n  w2l_looptest [%s]' % (
            F, params, later(), lhs, ', '.join([F + '.eq_succ'] + plain + later_names()))))
        out.append(('loop_nt', opt + 'theorem %s.loop_nt %s (hP : %s.trap0.rhs host fuel%s = false) :\n    %s = false := by\n'
                    '  simp (config := { failIfUnchanged := false }) only [%s.trap0.rhs] at hP\n'
                    '  all_goals (\n    w2l_trap_tree [%s]\n    w2l_loop_cases [%s] [%s])' % (
                        F, params, F, ev, lhs, F, ', '.join([F + '.eq_succ'] + plain),
                        ', '.join('%s.nt host fuel' % x for x, _, _ in done),
                        ', '.join('%s.trap1.rhs' % x for x, _, _ in done))))
        out.append(('never', 'w2l_summary %s.never_traps %s :\n    (%s = false) pruning := by\n  first\n'
                    '    | (refine Hold.of_eq (b := True) (eq_true ?_)\n'
                    '       exact %s.loop_nt host fuel%s (by simp only [%s.trap0.rhs]))\n'
                    '    | exact Hold.intro _' % (F, params, lhs, F, ev, F)))
        out.append(('axioms', '#print axioms %s.loop_nt' % F))
        out.append(('axioms2', '#print axioms %s.never_traps.holds' % F))
        return out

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
        if d.get('hp'):
            hyps = ' (hp : host.indirect = none)' + hyps
        eqs = [F + '.eq_succ'] + [name for name, _, _, _, _ in fl.eqs if name.endswith('.eq') and '.n' in name]
        eqs += ['ci%d' % ti for ti in d.get('ind', [])]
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
                        '    callRetK %s %s (%s) k t x o i u%s := by\n  w2l_callc [%s.sx]' % (
                            F, params, prod(rs), prod(ml.gtys), hyps, rts, gts, lhs, around, F)))
        for kind, obs, tac in (('trapsx', 'FRes.isTrap', 'w2l_testx'), ('oofx', 'FRes.isOof', 'w2l_testx'),
                               ('obsx', 'FRes.obs', 'w2l_obsx')):
            out.append((kind, opt + 'w2l_summary %s.%s %s%s :\n    %s (%s)%s := by\n  %s [%s.sx]' % (
                F, kind, params, hyps, obs, lhs, around, tac, F)))
        out.append(('axioms', '\n'.join('#print axioms %s.%s' % (F, k)
                                         for k in ('sx', 'obsx', 'trapsx', 'oofx'))))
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
        n0 = sum(x.count('\n') + 1 for x in lines)
        lines += self.table_lemmas()
        n = sum(x.count('\n') + 1 for x in lines)
        # the lemmas about the table: an error there fails every function that calls through it
        self.tables_span = (n0 + 1, n)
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
        for f in sorted(self.linfo):
            if f not in funcs or not self.linfo[f]['ok']:
                continue
            spans[f] = {}
            for kind, cmd in self.loop_commands(f):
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


MSG = re.compile(r'^[^\n:]*\.lean:(\d+):\d+: (error|warning|info)?', re.M)


def first_error(out, spans):
    """the first error message of Lean inside one of the line ranges `spans`"""
    marks = list(MSG.finditer(out))
    for i, mm in enumerate(marks):
        ln = int(mm.group(1))
        if mm.group(2) == 'error' and any(a <= ln <= b for a, b in spans):
            end = marks[i + 1].start() if i + 1 < len(marks) else len(out)
            return out[mm.start():end].strip()[:1500]
    return ''


def loop_verdict(F, res, ax, failed, out, spans):
    """the outcome for a function with loops:
      proved        `F.never_traps.holds`: no trap for any input
      conditional   `F.loop_nt`: no trap where the computed test (`residual`) is false; the
                    test is sufficient, it is not claimed to be exact
      failed        neither was derived"""
    def axioms(name):
        for k, v in ax.items():
            if k == name or k.endswith('.' + name):
                return v
        return None
    never, t0 = res.get(F + '.never_traps'), res.get(F + '.trap0')
    a1, a2 = axioms(F + '.loop_nt'), axioms(F + '.never_traps.holds')
    if never and never[0] == 'True' and not failed('never') and not failed('loop_nt') and axioms_ok(a2):
        return {'status': 'proved', 'axioms': a2, 'kernel_only': set(a2) <= STD, 'hyps': [], 'named': [],
                'theorem': F + '.never_traps.holds'}
    if t0 and t0[0] not in ('false', 'true') and not failed('loop_nt') and axioms_ok(a1):
        return {'status': 'conditional', 'axioms': a1, 'kernel_only': set(a1) <= STD, 'hyps': [], 'named': [],
                'residual': t0[0], 'theorem': F + '.loop_nt'}
    v = {'status': 'failed', 'why': first_error(out, [ab for k, ab in spans.items() if not k.startswith('axioms')])}
    if t0:
        v['candidate'] = t0[0]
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
    rep = {'check': ck, 'sp': P.sp, 'functions': {}, 'wall': 0.0, 'out': '',
           'certified': bool(ck['ok'] and not ck['bad'] and C.audit_clean(ck['audit']))}
    for f in funcs:
        d = P.info[f]
        rep['functions'][f] = {'name': exports.get(f) or names.get(f, ''), 'kind': P.kind(f), 'attempted': d['ok'],
                               'why': d['why'], 'frame': d['K'] if d['ok'] else d['frame'], 'fuel': d['D'],
                               'type': [list(x) for x in ml.m.func_type(f)]}
        if f in P.linfo:
            ld = P.linfo[f]
            rep['functions'][f]['loop'] = {'attempted': ld['ok'], 'why': ld['why'], 'fuel': ld['D'],
                                           'headers': len(ld['headers'])}
    text, spans, _ = P.file(funcs, [ml.name])
    rep['prover'] = P
    if not spans:
        return rep
    if not rep['certified']:
        for f in spans:
            if 'loop_nt' in spans[f]:
                rep['functions'][f]['loop']['no_trap'] = {'status': 'failed', 'why': 'the lifted module was not certified'}
            else:
                rep['functions'][f].update(tree=False, no_trap={'status': 'failed'}, terminates={'status': 'failed'}, obs=False)
        return rep
    if mutate:
        text = mutate(text)
    path = os.path.join(ml.name, 'Prove.lean')
    os.makedirs(os.path.join(outdir, ml.name), exist_ok=True)
    with open(os.path.join(outdir, path), 'w') as fh:
        fh.write(text)
    # Lean writes no .olean for a file with errors: one left by an earlier run must not be imported
    # by the comparisons of builds instead
    stale = os.path.join(outdir, path[:-5] + '.olean')
    if os.path.exists(stale):
        os.remove(stale)
    t0 = time.time()
    r = C.run_lean(['-o', path[:-5] + '.olean', path], outdir, C.LIB + os.pathsep + outdir, timeout)
    rep['wall'] = time.time() - t0
    rep['out'] = r['out']
    rep['timed_out'] = r['timed_out']
    rep['rc'] = r['rc']
    # A process stopped by the memory watchdog may already have printed some
    # verdicts. Do not promote a prefix of the file to completed checks.
    interrupted = r['timed_out'] or r['rc'] < 0
    bad = [int(x) for x in ERR.findall(r['out'])]
    res, ax, done = parse(r['out'])
    ta, tb = P.tables_span
    tbad = any(ta <= ln <= tb for ln in bad)
    for f, sp in spans.items():
        F = ml.lifters[f].F

        def failed(kind, f=f, sp=sp, F=F):
            a, b = sp[kind]
            return (interrupted or any(a <= ln <= b for ln in bad) or ('%s.%s' % (F, kind)) not in done
                    or (tbad and bool(P.info.get(f, {}).get('hp'))))
        e = rep['functions'][f]
        if 'loop_nt' in sp:
            def lfailed(kind, sp=sp):
                a, b = sp[kind]
                return interrupted or any(a <= ln <= b for ln in bad)
            e['loop']['no_trap'] = loop_verdict(F, res, ax, lfailed, r['out'], sp)
            continue
        e['tree'] = not failed('sx') and axioms_ok(ax.get(ml.name + '.' + F + '.sx'))
        e['no_trap'] = verdict(F, 'trapsx', 'false', res, ax, failed('trapsx'))
        e['terminates'] = verdict(F, 'oofx', 'false', res, ax, failed('oofx'))
        e['obs'] = not failed('obsx') and axioms_ok(ax.get(ml.name + '.' + F + '.obsx'))
        e['sep'] = done.get(F + '.sx', 0)
    # Lean writes no .olean for a file with an error, so one function whose proof failed (a
    # `simp` out of steps, say) would leave the comparisons of builds without any summary of
    # the module.  The file is compiled once more without the functions whose proofs failed
    # and the functions that use their summaries (callers, transitively).  The verdicts above
    # stand as they are: this second file only gives the comparisons something to import, and
    # a comparison that names a function left out fails in its own lines.
    if bad and not interrupted and not tbad:
        drop = set(f for f, sp in spans.items() if any(a <= ln <= b for a, b in sp.values() for ln in bad))
        todo = list(drop)
        while todo:
            for g in P.callers.get(todo.pop(), ()):
                if g not in drop:
                    drop.add(g)
                    todo.append(g)
        text2, spans2, _ = P.file([f for f in funcs if f not in drop], [ml.name])
        if mutate:
            text2 = mutate(text2)
        with open(os.path.join(outdir, path), 'w') as fh:
            fh.write(text2)
        t1 = time.time()
        r2 = C.run_lean(['-o', path[:-5] + '.olean', path], outdir, C.LIB + os.pathsep + outdir, timeout)
        rep['again'] = {'left_out': sorted(drop), 'wall': time.time() - t1, 'timed_out': r2['timed_out'],
                        'olean': os.path.exists(stale), 'errors': len(ERR.findall(r2['out'])), 'rc': r2['rc']}
        # the file of the first attempt stays next to it, for the error messages
        with open(os.path.join(outdir, ml.name, 'Prove.first.lean'), 'w') as fh:
            fh.write(text)
        P.file(funcs, [ml.name])      # tables_span and the plan as for the first file
    return rep


# ---------------------------------------------------------------------------------------------
# equivalence of two builds

def match_exports(mA, mB):
    """[(export name, function index in A, function index in B)] for the functions both export"""
    ea = {n.decode('utf8', 'replace'): i for n, k, i in mA.exports if k == 0}
    eb = {n.decode('utf8', 'replace'): i for n, k, i in mB.exports if k == 0}
    return [(n, ea[n], eb[n]) for n in sorted(ea) if n in eb]


DATA_MAX = 65536          # bytes of one data segment offered as a hypothesis


def const_segments(m, mem_min):
    """[(address, bytes)] for the data segments of `m` whose place is a constant and inside the
    memory as declared, or None when two of them overlap (then the later one wins at start-up
    and the earlier one is not what the memory holds)"""
    out = []
    for mode, bs in m.datas:
        if mode[0] != 'active' or mode[1] != 0 or not bs or len(bs) > DATA_MAX:
            continue
        off = mode[2]
        if len(off) != 1 or off[0][0] != 'i32.const':
            continue
        a = off[0][1] & 0xFFFFFFFF
        if a + len(bs) > mem_min:
            continue
        out.append((a, bs))
    cells = {}
    for a, bs in out:
        for i in range(len(bs)):
            if a + i in cells:
                return None
            cells[a + i] = bs[i]
    return out


def data_hyps(PA, PB):
    """(Lean binders, {hypothesis name: (build, address, length)}): the data segments of the two
    builds as hypotheses on the one memory both functions start from.  Offered only when the
    segments of the two builds agree wherever they overlap: otherwise no memory satisfies both
    and the statement would hold for no reason."""
    mn = max(PA.mem_min(), PB.mem_min())
    sa, sb = const_segments(PA.m, min(mn, PA.mem_min())), const_segments(PB.m, min(mn, PB.mem_min()))
    if sa is None or sb is None:
        return '', {}
    cells = {}
    for a, bs in sa:
        for i, b in enumerate(bs):
            cells[a + i] = b
    for a, bs in sb:
        for i, b in enumerate(bs):
            if cells.get(a + i, b) != b:
                return '', {}
    binders, names, seen = '', {}, set()
    for side, segs in (('first', sa), ('second', sb)):
        for a, bs in segs:
            if (a, bs) in seen:
                continue
            seen.add((a, bs))
            nm = 'hdat%d' % len(names)
            names[nm] = (side, a, len(bs))
            binders += ' (%s : mem.hasData %d %d 0x%x)' % (nm, a, len(bs), int.from_bytes(bs, 'little'))
    return binders, names


def equiv_command(PA, PB, idx, label, fa, fb, *, memory=False):
    """(Lean command, '') for one pair, or (None, reason not attempted)"""
    A, B = PA.ml, PB.ml
    da, db = PA.info[fa], PB.info[fb]
    if A.m.func_type(fa) != B.m.func_type(fb):
        return None, 'the two functions have different types'
    for side, P, f, d in (('first', PA, fa, da), ('second', PB, fb, db)):
        if not d['ok']:
            return None, '%s build: %s' % (side, d['why'])
    ps, rs = A.m.func_type(fa)
    ga = ['g%d' % i for i in range(len(A.gtys))]
    gb = ['h%d' % i for i in range(len(B.gtys))]
    binders = ['{σ : Type} (host : Host σ) (fuel fuel\' : Nat) (mem : Mem) (w : World σ)']
    binders += ['(%s : %s)' % (v, LEAN_TY[t]) for v, t in zip(ga, A.gtys)]
    ka, kb = da['K'], db['K']
    if memory:
        # Preserve the branching structure of the .sx trees, before .obsx
        # simplifies them. Prove equal memory and observations while selecting
        # NO output globals. Both sets of inputs remain universally quantified.
        # No extra premises (even data or minimum memory) are offered here.
        if ka or kb or not any(t in ('f32', 'f64') for t in (*ps, *rs)):
            return None, 'memory projection targets frameless floating-point signatures'
        binders += ['(%s : %s)' % (v, LEAN_TY[t]) for v, t in zip(gb, B.gtys)]
        binders += ['(a%d : %s)' % (i, LEAN_TY[t]) for i, t in enumerate(ps)]
        args = ['a%d' % i for i in range(len(ps))]

        def side(ml, f, fuel, depth, gs):
            fn = f'{ml.name}.{ml.lifters[f].F}'
            call = ' '.join([fn, 'host', f'({fuel} + {depth})', 'mem', 'w', *gs, *args])
            return f'FRes.state 0 0 [] [] ({call})', fn + '.sx'

        a, sa = side(A, fa, 'fuel', da['D'], ga)
        b, sb = side(B, fb, "fuel'", db['D'], gb)
        return (f'set_option maxHeartbeats {HEARTBEATS} in\n'
                f'w2l_summary eqmem{idx} {" ".join(binders)} :\n'
                f'    ({a} = {b}) := by\n  w2l_eqs [{sa}, {sb}]\n'
                f'#print axioms eqmem{idx}'), ''
    if ka > 0 and kb > 0:
        gb[PB.sp] = ga[PA.sp]            # both frames hang below the same stack pointer
    # the globals that correspond start equal (the stack pointer as above, the others as
    # `global_match` pairs them); recorded, so that the results can say which proofs use it
    gm, _ = global_match(PA, PB, fa, fb, sets=False)
    tied = []
    if gm:
        ra, rb = global_sets(A.m, fa, 'global.get'), global_sets(B.m, fb, 'global.get')
        for x, y in gm:
            if gb[y] == ga[x] or (x not in ra and y not in rb):
                continue
            gb[y] = ga[x]
            tied.append((x, y))
    # the stack pointers, tied here when only one build has a frame, are reported apart
    tied_sp = [(x, y) for x, y in tied if x == PA.sp and y == PB.sp]
    tied = [t for t in tied if t not in tied_sp]
    spv = ga[PA.sp] if ka > 0 else gb[PB.sp] if kb > 0 else None
    binders += ['(%s : %s)' % (v, LEAN_TY[t]) for v, t in zip(gb, B.gtys) if v.startswith('h')]
    binders += ['(a%d : %s)' % (i, LEAN_TY[t]) for i, t in enumerate(ps)]
    args = ''.join(' a%d' % i for i in range(len(ps)))
    hyps, around = PA.frame_hyps(spv, max(ka, kb), max(PA.mem_min(), PB.mem_min()))
    if da.get('hp') or db.get('hp'):
        hyps = ' (hp : host.indirect = none)' + hyps
    hyps += data_hyps(PA, PB)[0]
    la = '%s.%s host (fuel + %d) mem w%s%s' % (A.name, A.lifters[fa].F, da['D'], ''.join(' ' + v for v in ga), args)
    lb = '%s.%s host (fuel\' + %d) mem w%s%s' % (B.name, B.lifters[fb].F, db['D'], ''.join(' ' + v for v in gb), args)
    cmd = ('-- `%s`: function %d of the first build and function %d of the second\n' % (label.replace('\n', ' '), fa, fb) +
           'set_option maxHeartbeats %d in\n' % HEARTBEATS +
           'w2l_summary eqv%d %s%s :\n    (FRes.obs (%s) = FRes.obs (%s))%s := by\n  w2l_eqx [%s.%s.obsx, %s.%s.obsx]\n'
           '#print axioms eqv%d' % (idx, ' '.join(binders), hyps, la, lb, around,
                                    A.name, A.lifters[fa].F, B.name, B.lifters[fb].F, idx))
    if tied:
        cmd = '-- globals that start equal besides the stack pointer (first build, second build): %s\n' % tied + cmd
    if tied_sp:
        cmd = '-- the stack pointers start equal, one build has no frame: %s\n' % tied_sp + cmd
    return cmd, ''


def global_sets(m, f, op='global.set'):
    """the globals that function `f` or a function it reaches by direct calls (or through the
    table) may set (`op` 'global.get': may read)"""
    nimp = m.n_imported_funcs
    seen, todo, out = set(), [f], set()
    table = sorted(set(x for _, fs in m.elems for x in fs if x is not None))
    while todo:
        g = todo.pop()
        if g in seen or g < nimp:
            continue
        seen.add(g)
        for ins in walk(m.funcs[g - nimp][2]):
            if ins[0] == op:
                out.add(ins[1])
            elif ins[0] == 'call':
                todo.append(ins[1])
            elif ins[0] == 'call_indirect':
                todo += table
    return out


def global_match(PA, PB, fa, fb, sets=True):
    """([(global of A, global of B)], note) the globals that correspond in the two builds: the
    stack pointer, the globals exported under the same name, and the other globals in order when
    the two builds have the same number of them, of the same types.  None (with the reason) when
    a global that has no counterpart is set by the function (checked when `sets`)."""
    A, B = PA.m, PB.m
    ta, tb = A.global_types, B.global_types
    pairs = []
    if PA.sp is not None and PB.sp is not None:
        pairs.append((PA.sp, PB.sp))
    ea = {n: i for n, k, i in A.exports if k == 3}
    eb = {n: i for n, k, i in B.exports if k == 3}
    for n in sorted(ea):
        if n in eb and ta[ea[n]] == tb[eb[n]] and all(ea[n] != x and eb[n] != y for x, y in pairs):
            pairs.append((ea[n], eb[n]))
    ra = [i for i in range(len(ta)) if all(i != x for x, _ in pairs) and i != PA.sp]
    rb = [i for i in range(len(tb)) if all(i != y for _, y in pairs) and i != PB.sp]
    if len(ra) == len(rb) and [ta[i] for i in ra] == [tb[i] for i in rb]:
        pairs += list(zip(ra, rb))
        ra, rb = [], []
    sa, sb = (global_sets(A, fa), global_sets(B, fb)) if sets else (set(), set())
    for side, rest, gs in (('first', ra, sa), ('second', rb, sb)):
        for i in rest:
            if i in gs:
                return None, 'global %d of the %s build has no counterpart in the other and is set' % (i, side)
    pairs.sort()
    note = ''
    if (PA.sp is None) != (PB.sp is None):
        note = 'the stack pointer of the one build that has one is not compared'
    return pairs, note


def state_command(PA, PB, idx, label, fa, fb):
    """(Lean command, '') for the equivalence of one pair on the whole state, or (None, reason not
    attempted).  Stronger than `equiv_command`: the memory outside the dead stack frames and the
    globals that correspond in the two builds (`global_match`) are compared too, after a return,
    a trap and an exit (`FRes.state`).  The corresponding globals start from the same values."""
    A, B = PA.ml, PB.ml
    da, db = PA.info[fa], PB.info[fb]
    if A.m.func_type(fa) != B.m.func_type(fb):
        return None, 'the two functions have different types'
    for side, P, f, d in (('first', PA, fa, da), ('second', PB, fb, db)):
        if not d['ok']:
            return None, '%s build: %s' % (side, d['why'])
    gm, why = global_match(PA, PB, fa, fb)
    if gm is None:
        return None, why
    ps, _ = A.m.func_type(fa)
    ga = ['g%d' % i for i in range(len(A.gtys))]
    gb = ['h%d' % i for i in range(len(B.gtys))]
    for x, y in gm:
        gb[y] = ga[x]
    binders = ['{σ : Type} (host : Host σ) (fuel fuel\' : Nat) (mem : Mem) (w : World σ)']
    binders += ['(%s : %s)' % (v, LEAN_TY[t]) for v, t in zip(ga, A.gtys)]
    binders += ['(%s : %s)' % (v, LEAN_TY[t]) for v, t in zip(gb, B.gtys) if v.startswith('h')]
    binders += ['(a%d : %s)' % (i, LEAN_TY[t]) for i, t in enumerate(ps)]
    args = ''.join(' a%d' % i for i in range(len(ps)))
    ka, kb = da['K'], db['K']
    K = max(ka, kb)
    spv = None
    if K > 0:
        spv = ga[PA.sp] if ka > 0 or PB.sp is None else gb[PB.sp]
        if ka > 0 and kb > 0 and ga[PA.sp] != gb[PB.sp]:
            return None, 'the stack pointers of the two builds do not correspond'
    lo, hi = ('(%s.toNat - %d)' % (spv, K), '%s.toNat' % spv) if spv else ('0', '0')
    hyps, around = PA.frame_hyps(spv, K, max(PA.mem_min(), PB.mem_min()))
    if da.get('hp') or db.get('hp'):
        hyps = ' (hp : host.indirect = none)' + hyps
    hyps += data_hyps(PA, PB)[0]
    la = '%s.%s host (fuel + %d) mem w%s%s' % (A.name, A.lifters[fa].F, da['D'], ''.join(' ' + v for v in ga), args)
    lb = '%s.%s host (fuel\' + %d) mem w%s%s' % (B.name, B.lifters[fb].F, db['D'], ''.join(' ' + v for v in gb), args)
    lst = lambda xs: '[' + ', '.join(str(x) for x in xs) + ']'
    # on a trap or an exit a frame may be left allocated: the stack pointer is compared there
    # only when neither build may set it
    ssp = (PA.sp is not None and PA.sp in global_sets(A.m, fa)) or (PB.sp is not None and PB.sp in global_sets(B.m, fb))
    tra = [x for x, y in gm if not (ssp and x == PA.sp)]
    trb = [y for x, y in gm if not (ssp and y == PB.sp)]
    sa = 'FRes.state %s %s %s %s' % (lo, hi, lst([x for x, _ in gm]), lst(tra))
    sb = 'FRes.state %s %s %s %s' % (lo, hi, lst([y for _, y in gm]), lst(trb))
    cmd = ('-- `%s`, the whole state; globals compared (first build, second build): %s%s\n' % (
               label.replace('\n', ' '), gm, '; ' + why if why else '') +
           'set_option maxHeartbeats %d in\n' % HEARTBEATS +
           'w2l_summary eqs%d %s%s :\n    (%s (%s) = %s (%s))%s := by\n  w2l_eqs [%s.%s.sx, %s.%s.sx]\n'
           '#print axioms eqs%d' % (idx, ' '.join(binders), hyps, sa, la, sb, lb, around,
                                    A.name, A.lifters[fa].F, B.name, B.lifters[fb].F, idx))
    return cmd, ''


def equiv_file(PA, PB, pairs, name, state=True):
    """pairs: [(label, function of A, function of B)].
    Returns text, spans, skipped reasons and the two maps of tied globals. The key of the
    equivalence of observations of pair i is i, that of the whole state ('state', i)."""
    A, B = PA.ml, PB.ml
    lines = ['import Wasm2Lean', 'import %s.Prove' % A.name, 'import %s.Prove' % B.name] + A.OPTIONS
    lines += ['namespace %s\n' % name]
    spans, skipped = {}, {}
    n = sum(x.count('\n') + 1 for x in lines)
    tied, tied_sp = {}, {}
    for idx, (label, fa, fb) in enumerate(pairs):
        args = (PA, PB, idx, label, fa, fb)
        attempts = [(idx, equiv_command(*args))]
        if state:
            attempts += [(('state', idx), state_command(*args)),
                         (('memory', idx), equiv_command(*args, memory=True))]
        for key, (cmd, why) in attempts:
            memory = key == ('memory', idx)
            if cmd is None:
                skipped[key] = why
                continue
            m = re.search(r'^-- globals that start equal besides the stack pointer \(first build, second build\): (.*)$', cmd, re.M)
            if m:
                tied[key] = m.group(1)
            if key == ('state', idx):
                m = re.search(r'globals compared \(first build, second build\): (\[.*?\])', cmd)
                if m and m.group(1) != '[]':
                    tied[key] = m.group(1)
            m = re.search(r'^-- the stack pointers start equal, one build has no frame: (.*)$', cmd, re.M)
            if m:
                tied_sp[key] = m.group(1)
            k = cmd.count('\n') + 1
            spans[key] = (n + 1, n + k)
            lines += [cmd, '']
            n += k + 1
            if key == ('state', idx) or memory:
                # An optional, separately audited theorem. Do not let a projection
                # failure affect the original whole-state verdict.
                check, source, target = ('project_mem', 'eqmem', 'eqmobs') if memory else ('project', 'eqs', 'eqobs')
                spans[check, idx] = (n + 1, n + 1)
                lines += [f'w2l_project_obs {source}{idx} as {target}{idx}', '']
                n += 2
    lines.append('end %s' % name)
    # Each comparison runs in its own worker. Never share the hypotheses of
    # concurrent comparisons via attributes on the function object.
    return '\n'.join(lines) + '\n', spans, skipped, tied, tied_sp


def promote_observation(direct, whole_state, theorem, axioms, *, route='whole-state projection'):
    """Keep the two proof routes visible; never silently drop state assumptions."""
    if whole_state.get('status') != 'proved' or not axioms_ok(axioms):
        return direct
    projected = {
        'status': 'proved', 'derivation': route,
        'theorem': theorem, 'axioms': axioms, 'kernel_only': set(axioms) <= STD,
        **{k: whole_state.get(k) or [] for k in ('hyps', 'named', 'data')},
        **{k: whole_state[k] for k in ('tied', 'tied_sp') if whole_state.get(k)},
    }
    # In this narrowly safe case the whole-state proof has no extra constraint
    # or tied initial globals, so the projection can replace the direct verdict.
    # Otherwise provide the valid conditional theorem alongside the original result.
    scope_fields = ('hyps', 'named', 'data', 'tied', 'tied_sp')
    if direct.get('status') != 'proved' and all(not projected.get(k) for k in scope_fields):
        return {**projected, 'direct': direct}
    return {**direct, 'projection': projected}


def run_equiv(repA, repB, pairs, outdir, timeout=1800, mutate=None, name=None, state=True):
    """repA, repB: results of `run_module` (their `Prove` files are compiled in `outdir`).

    Returns dict(pairs=[{label, a, b, kind, status, ..., state}], wall, out).  status:
      'proved' (with hyps, axioms, kernel_only) | 'residual' (what is left of the statement) |
      'failed' | 'not attempted' (with why).  `status` is about the observations (`FRes.obs`);
    `state` is the same kind of verdict about the whole state (`FRes.state`), when `state`."""
    PA, PB = repA['prover'], repB['prover']
    A, B = PA.ml, PB.ml
    name = name or 'Equiv_%s__%s' % (A.name, B.name)
    text, spans, skipped, tied, tied_sp = equiv_file(PA, PB, pairs, name, state=state)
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
        out.update(rc=r['rc'], timed_out=r['timed_out'])
        timed_out = r['timed_out'] or r['rc'] < 0
        bad = [int(x) for x in ERR.findall(r['out'])]
        res, ax, done = parse(r['out'])
    def one(key, nm):
        """the verdict on one statement of the file"""
        e = {}
        if key in skipped:
            e.update(status='not attempted', why=skipped[key])
            return e
        a, b = spans[key]
        if not usable or timed_out or any(a <= ln <= b for ln in bad) or nm not in done or nm not in res:
            e['status'] = 'failed'
            return e
        rhs, hyps, named, notes = res[nm]
        axioms = None
        for k, v in ax.items():
            if k.endswith('.' + nm):
                axioms = v
        if not axioms_ok(axioms):
            e.update(status='failed', why='axioms not reported or not allowed: %s' % axioms, axioms=axioms)
            return e
        e.update(status='proved' if rhs == 'True' else 'residual', hyps=hyps, named=named, axioms=axioms,
                 kernel_only=set(axioms) <= STD, theorem='%s.%s' % (name, nm))
        dn = data_hyps(PA, PB)[1]
        e['data'] = [dn[h] for h in named if h in dn]
        if key in tied:
            e['tied'] = tied[key]
        if key in tied_sp:
            e['tied_sp'] = tied_sp[key]
        if rhs != 'True':
            e['residual'] = rhs
            if notes:
                e['open_case'] = notes[0]
        return e
    for idx, (label, fa, fb) in enumerate(pairs):
        e = {'label': label, 'a': fa, 'b': fb,
             'kind': 'looping' if (PA.loops.get(fa) or PB.loops.get(fb)) else 'loop-free'}
        direct = one(idx, 'eqv%d' % idx)
        if state:
            st = one(('state', idx), 'eqs%d' % idx)
            scope = spans.get(('project_mem', idx))
            if (scope and direct['status'] == 'residual'
                    and not any(scope[0] <= ln <= scope[1] for ln in bad)):
                mem = one(('memory', idx), f'eqmem{idx}')
                theorem = f'{name}.eqmobs{idx}'
                direct = promote_observation(direct, mem, theorem, ax.get(theorem),
                                             route='independent-globals memory projection')
            scope = spans.get(('project', idx))
            theorem = f'{name}.eqobs{idx}'
            axioms = ax.get(theorem)
            if (scope and usable and not timed_out and not any(scope[0] <= ln <= scope[1] for ln in bad)
                    and axioms is not None):
                direct = promote_observation(direct, st, theorem, axioms)
            e['state'] = st
        e.update(direct)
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
    """the functions `root` may reach: by direct calls, and by calls through the table (all of
    its entries)"""
    nimp = m.n_imported_funcs
    table = sorted(set(x for _, fs in m.elems for x in fs if x is not None))
    seen, todo = set(), [root]
    while todo:
        g = todo.pop()
        if g in seen or g < nimp:
            continue
        seen.add(g)
        for ins in walk(m.funcs[g - nimp][2]):
            if ins[0] == 'call':
                todo.append(ins[1])
            elif ins[0] == 'call_indirect':
                todo += table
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
             'hmin': ('%d ≤ mem.size' % mn, 'the memory is at least as large as the module declares'),
             'hp': ('host.indirect = none', 'the host does not manage the table: the module is not linked')}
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


def kern(v):
    """' (bv_decide)' when the proof is not kernel only"""
    ax = v.get('axioms')
    return '' if ax is not None and set(ax) <= STD else ' (bv_decide)'


def say_function(a, ml, rep, f, props):
    """print what was derived for function `f`; returns (everything asked for is proved, row of the table)"""
    nimp = ml.m.n_imported_funcs
    cells = {}
    e = rep['functions'][f]
    F = '%s.f%d' % (ml.name, f)
    shown = e['name'] or 'function %d' % f
    print('function %d `%s` of %s (%s)' % (f, e['name'], a.wasm, e['kind']))
    ok = True
    for prop in props:
        if prop == 'frame':
            host = ' (whatever its imports do)' if nimp else ''
            print('PROVED  frame contract of `%s`, theorem %s.frame:' % (shown, F))
            top, wr, gr, gs, imp = ml.frame_report['effects'][str(f)]
            cells[prop] = ('no restriction' if top else
                           ' + '.join(x for x, on in (('writes', wr), ('grows', gr), ('globals', gs), ('imports', imp)) if on) or 'changes nothing')
            for line in describe_frame(ml, f):
                print(line)
            print('  ' + EFFECT_DOC % host)
            print('  axioms: propext, Classical.choice, Quot.sound (kernel only; checked by `#w2l_audit`)')
            continue
        key, thm, what, never = (('no_trap', 'trapsx', 'FRes.isTrap', 'never traps') if prop == 'no-trap' else
                                 ('terminates', 'oofx', 'FRes.isOof', 'returns, traps or exits within %d unit%s of fuel'
                                  % (e['fuel'], '' if e['fuel'] == 1 else 's')))
        lp = e.get('loop')
        if prop == 'no-trap' and lp and lp['attempted']:
            v = lp['no_trap']
            stmt = 'FRes.isTrap (%s host (fuel + %d) …)' % (F, lp['fuel'])
            cells[prop] = {'proved': 'proved' + kern(v), 'conditional': 'under a condition'}.get(v['status'], 'not proved')
            if v['status'] == 'proved':
                print('PROVED  `%s` never traps (it has %d loop%s: this says nothing about termination).' % (
                    shown, lp['headers'], '' if lp['headers'] == 1 else 's'))
                print('  theorem %s.never_traps.holds : %s = false' % (F, stmt))
                print('  for every host, fuel, memory, globals and arguments')
                print('  by induction on the loop fuel; the invariant is the trap test of one iteration, computed by Lean')
                print('  ' + say_axioms(v))
            elif v['status'] == 'conditional':
                ok = False
                print('PROVED UNDER A CONDITION  `%s` does not trap when this test is false (theorem %s.loop_nt):' % (shown, F))
                print('    ' + v['residual'].replace('\n', '\n    '))
                print('  the test is sufficient, it is not claimed to be exact; nothing is claimed where it is true')
                print('  ' + say_axioms(v))
            else:
                ok = False
                print('NOT PROVED  no-trap of `%s`: the trap test of one iteration is not an invariant of the loop' % shown)
                if v.get('candidate'):
                    print('  test at entry: ' + v['candidate'][:600].replace('\n', '\n    '))
                if v.get('why'):
                    print('  ' + v['why'][:1200].replace('\n', '\n  '))
            continue
        if prop == 'terminates' and e.get(key, {}).get('derivation') == 'call-depth':
            from .depth import describe
            describe(shown, e[key])
            cells[prop] = 'proved'
            continue
        if not e['attempted']:
            ok = False
            cells[prop] = 'not attempted'
            why = lp['why'] if lp and prop == 'no-trap' and lp['why'] else e['why']
            if lp and lp['attempted']:
                why = 'loop (only trap-freedom is attempted for loops)'
            print('NOT ATTEMPTED  %s of `%s`: %s' % (prop, shown, why))
            if e['kind'] == 'looping':
                print('  a function with a loop needs an invariant%s; the lifted equations %s.n*.eq_succ are the place to start'
                      % (' and a measure' if prop == 'terminates' else '', F))
            continue
        v = e[key]
        if v['status'] == 'failed':
            ok = False
            cells[prop] = 'not proved'
            print('NOT PROVED  %s of `%s`: Lean did not derive the summary' % (prop, shown))
            for line in rep['out'].split('\n'):
                if ': error' in line:
                    print('  ' + line[:300])
                    break
            continue
        stmt = '%s (%s host (fuel + %d) …)' % (what, F, e['fuel'])
        if v['status'] == 'proved':
            cells[prop] = 'proved' + kern(v)
            print('PROVED  `%s` %s.' % (shown, never))
            print('  theorem %s.%s : %s = false' % (F, thm, stmt))
        else:
            ok = False
            cells[prop] = 'traps for some inputs' if prop == 'no-trap' else 'may run out of fuel'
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
    return ok, (shown, cells)


def main_prove(argv):
    ap = argparse.ArgumentParser(prog='wasm2lean prove',
                                 description='Derive a property of a function and have Lean check it',
                                 epilog='exit status: 0 when everything asked for is proved, 1 when something is not '
                                        '(the output says what and why), 2 for a usage error')
    ap.add_argument('prop', choices=['no-trap', 'terminates', 'frame', 'all'])
    ap.add_argument('func', nargs='?', default=None,
                    help='export name, name-section name or index; several separated by commas')
    ap.add_argument('wasm')
    ap.add_argument('--exports', action='store_true', help='every exported function (leave FUNC out)')
    ap.add_argument('-n', '--name', default=None, help='Lean namespace (default: derived from the file name)')
    ap.add_argument('-d', '--dir', default=os.path.join(C.LEAN_DIR, 'Generated'), help='where the Lean files go')
    ap.add_argument('-j', '--jobs', type=int, default=2)
    ap.add_argument('--timeout', type=int, default=1800)
    ap.add_argument('--managed-table', action='store_true',
                    help='terminates only. Assume the host handles indirect calls without returning .oof')
    ap.add_argument('--report', default=None, help='write a JSON report here')
    a = ap.parse_args(argv)
    if a.managed_table and a.prop != 'terminates':
        ap.error('--managed-table requires terminates')
    if not os.path.exists(a.wasm):
        ap.error('no such file: %s' % a.wasm)
    if (a.func is None) != bool(a.exports):
        ap.error('name a function, or give --exports for every exported function')
    from . import depth
    cls = depth.DepthLifter if a.prop in ('terminates', 'all') else ModuleLifter
    with open(a.wasm, 'rb') as stream:
        kwargs = {'managed_table': True} if a.managed_table else {}
        ml = cls(stream.read(), a.name or lean_name(a.wasm), **kwargs)
    nimp = ml.m.n_imported_funcs
    if a.exports:
        fs = sorted(set(i for n, k, i in ml.m.exports if k == 0 and i >= nimp))
        if not fs:
            sys.exit('wasm2lean: %s exports no function of its own' % a.wasm)
    else:
        fs = [find_function(ml.m, key) for key in a.func.split(',')]
    for f in fs:
        if not nimp <= f < nimp + len(ml.m.funcs):
            sys.exit('wasm2lean: function %d is an import or does not exist' % f)
    from .runtime import require_library
    require_library()
    if isinstance(ml, depth.DepthLifter):
        ml.candidates = depth.select(ml.candidates, fs)
        if a.managed_table and not all(f in ml.candidates for f in fs):
            sys.exit('NOT PROVED: managed table bounds require acyclic direct calls without loops or imports')
        if a.prop == 'terminates' and all(f in ml.candidates for f in fs):
            report, ok = depth.cli(ml, fs, os.path.abspath(a.dir), a.jobs, a.timeout)
            if a.report:
                with open(a.report, 'w') as stream:
                    json.dump(dict(report, module=a.wasm), stream, indent=1)
            sys.exit(0 if ok else 1)
    only = set()
    for f in fs:
        only |= closure(ml.m, f)
    rep = run_module(ml, os.path.abspath(a.dir), jobs=a.jobs, timeout=a.timeout, only=only)
    if not rep['certified']:
        print('NOT PROVED: the lifted module was not certified, nothing is claimed')
        sys.exit(1)
    if isinstance(ml, depth.DepthLifter):
        for f, bound in depth.verdicts(ml, rep['check']).items():
            row = rep['functions'][f]
            row['symbolic_termination'] = row.get('terminates', {'status': 'not attempted'})
            row['terminates'] = bound
            row['fuel'] = bound['fuel']
    props = ['no-trap', 'terminates', 'frame'] if a.prop == 'all' else [a.prop]
    allok, table = True, []
    for f in fs:
        ok, row = say_function(a, ml, rep, f, props)
        allok &= ok
        table.append(row)
    if len(fs) > 1:
        print()
        print('%-24s %s' % ('function', '  '.join('%-22s' % p for p in props)))
        for name, cells in table:
            print('%-24s %s' % (name[:24], '  '.join('%-22s' % cells[p] for p in props)))
        for p in props:
            if p != 'frame':
                n = sum(1 for _, cells in table if cells[p].startswith('proved'))
                print('%s: proved for %d of %d functions' % (p, n, len(table)))
    print('Lean files: %s' % os.path.join(os.path.abspath(a.dir), ml.name))
    if a.report:
        json.dump({'module': a.wasm, 'functions': [dict(rep['functions'][f], function=f) for f in fs]}, open(a.report, 'w'), indent=1)
    sys.exit(0 if allok else 1)


def report_equiv(pairs):
    """Report the two independent proof attempts. Exit status uses observations."""
    for e in pairs:
        print('  %s' % e['label'])
        rows = [('Observations', e), ('Whole state', e.get('state'))]
        if e['status'] != 'proved':
            rows.append(('Observation projection (whole-state assumptions)', e.get('projection')))
        for label, v in rows:
            if not v:
                continue
            status = v['status']
            if status == 'proved':
                route = ' via ' + v['derivation'] if v.get('derivation') else ''
                print('    %s: PROVED%s; %s' % (label, route, say_axioms(v)))
            elif status == 'not attempted':
                print('    %s: NOT ATTEMPTED (%s)' % (label, v['why']))
                continue
            elif status == 'failed':
                print('    %s: NOT PROVED (%s)' % (label, v.get('why', 'Lean did not finish the comparison')))
                continue
            else:
                print('    %s: NOT PROVED (residual of %s)' % (label, v['theorem']))
                print('      ' + (v.get('open_case') or v['residual'])[:3000].replace('\n', '\n      '))
            if v['named']:
                print('      Required hypotheses: ' + ', '.join(v['named']))
            for h in v['hyps']:
                print('      Separation: %s' % h)
            for side, addr, ln in v.get('data', []):
                print('      Requires %d bytes at %d from the %s build data segment' % (ln, addr, side))
            if v.get('tied'):
                print('      Initially equal globals (first, second): %s' % v['tied'])
            if v.get('tied_sp'):
                print('      Initially equal stack pointers (first, second): %s' % v['tied_sp'])
    print('%d exported functions in common' % len(pairs))
    for label, rows in [('Observations', pairs), ('Whole state', [e['state'] for e in pairs if e.get('state')])]:
        if not rows:
            continue
        count = sum(v['status'] == 'proved' for v in rows)
        skipped = sum(v['status'] == 'not attempted' for v in rows)
        print('%s: %d of %d proved, %d not proved, %d not attempted' %
              (label, count, len(rows), len(rows) - count - skipped, skipped))
    lf = [e for e in pairs if e['kind'] == 'loop-free']
    print('Loop-free observations: %d of %d proved' % (sum(e['status'] == 'proved' for e in lf), len(lf)))
    return sum(e['status'] == 'proved' for e in pairs)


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
    from .runtime import require_library
    require_library()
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
    proved = report_equiv(r['pairs'])
    print('statement: for the same arguments, memory, host state, stack pointer and values of the globals that')
    print('  correspond (the stack pointer, globals exported under one name, the others in order), the two functions')
    print('  give the same results, trap or exit code, and host trace (`FRes.obs`); "on the whole state"')
    print('  (`FRes.state`): also the same memory outside the stack frames and the same values of the globals that')
    print('  correspond, after a return, a trap or an exit; on a trap or an exit the stack pointer is left out when a')
    print('  build may set it (a build with a stack frame stops with it allocated)')
    print('Lean file: %s' % os.path.join(outdir, r['file']))
    if a.report:
        json.dump({'a': a.a, 'b': a.b, 'pairs': r['pairs']}, open(a.report, 'w'), indent=1)
    sys.exit(0 if proved == len(r['pairs']) else 1)
