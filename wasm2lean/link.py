"""Link certificates: several lifted modules as one program.

  wasm2lean link NAME=FILE.wasm ... [-o DIR] [--name NS] [--no-check [--import-prefix P.]]

The modules are those of a program in the order of instantiation, each under the name
other modules import it by (lean/Wasm2Lean/Link.lean has the semantics).  Every module
is lifted once, on its own, exactly as `wasm2lean lift` does; its equations hold for
every host.  The link file then states, for the kernel to decide,

  linked      `Link.link program = .ok layout`: the layout written here (what every
              import is bound to, the addresses of memories, globals and tables, which
              instances keep a table of their own) is the one the linking semantics
              computes from the module literals;
  iK.impF     one equation per function import: inside the program, calling import F
              of instance K is `invoke` on the module of the instance it is bound to
              (or a call to the outside), so the equations of the two modules compose;
  iK.priv     for an instance whose table no other instance sees: its host has no
              `indirect` hook, which is what its frame contracts ask for.

Nothing here is trusted.  `layout` below mirrors `Link.link` in Python only to write the
file; a wrong layout is a rejected `linked`.
"""
import os, re, sys, time
from . import wasmparse, check
from .lift import ModuleLifter
from .tables import uses_tables

VT = {'i32': '.i32', 'i64': '.i64', 'f32': '.f32', 'f64': '.f64', 'funcref': '.funcref', 'externref': '.externref'}


class LinkError(Exception):
    pass


def _limits_ok(have, want):
    if want[0] > have[0]:
        return False
    if want[1] is None:
        return True
    return have[1] is not None and have[1] <= want[1]


def _static_table(m):
    if any(uses_tables(m, f[2]) for f in m.funcs):
        return False
    if any(d[0] == 'table' for (_, _, d) in m.imports):
        return False
    for mode, _ in m.elems:
        if mode[0] == 'active':
            off = mode[2]
            if mode[1] != 0 or not (len(off) == 1 and off[0][0] == 'i32.const'):
                return False
    return True


def _global_decls(m):
    return [(d[1], d[2]) for (_, _, d) in m.imports if d[0] == 'global'] + [(g[0], g[1]) for g in m.globals]


def _table_decls(m):
    return [(d[1], d[2]) for (_, _, d) in m.imports if d[0] == 'table'] + list(m.tables)


def layout(mods, static_table=None):
    """mods: [(name: bytes, wasmparse.Module)].  Returns dict(insts, mems, globals, tables);
    an instance is dict(funcs: [('inst', j, g) | ('ext',)], mem, globals, tables, priv, merged)."""
    static_table = static_table or _static_table
    done, lmems, lglobals, ltables = [], [], [], []
    for i, (name, m) in enumerate(mods):
        funcs, mem, gl, tb = [], None, [], []
        for k, (imod, iname, d) in enumerate(m.imports):
            js = [j for j, (n, _) in enumerate(mods[:i]) if n == imod]
            if not js:
                if d[0] == 'func':
                    funcs.append(('ext',))
                elif d[0] == 'mem':
                    mem = len(lmems)
                    lmems.append(d[1])
                elif d[0] == 'global':
                    gl.append(len(lglobals))
                    lglobals.append(d[1])
                else:
                    tb.append(len(ltables))
                    ltables.append(d[2])
                continue
            j = js[-1]
            jm, jt = mods[j][1], done[j]
            kind = {'func': 0, 'table': 1, 'mem': 2, 'global': 3}[d[0]]
            idx = next((x for (n, kd, x) in jm.exports if kd == kind and n == iname), None)
            bad = LinkError('module %d, import %d (%s.%s): no matching export' % (
                i, k, imod.decode('utf8', 'replace'), iname.decode('utf8', 'replace')))
            if idx is None:
                raise bad
            if d[0] == 'func':
                if d[1] >= len(m.types) or m.types[d[1]] != jm.func_type(idx):
                    raise bad
                funcs.append(('inst', j, idx))
            elif d[0] == 'mem':
                if idx != 0 or jt['mem'] is None or not _limits_ok(lmems[jt['mem']], d[1]):
                    raise bad
                mem = jt['mem']
            elif d[0] == 'global':
                if _global_decls(jm)[idx] != (d[1], d[2]):
                    raise bad
                gl.append(jt['globals'][idx])
            else:
                rt, _ = _table_decls(jm)[idx]
                addr = jt['tables'][idx]
                if rt != d[1] or not _limits_ok(ltables[addr], d[2]):
                    raise bad
                tb.append(addr)
        if len(m.mems) + (1 if mem is not None else 0) > 1:
            raise LinkError('module %d: more than one memory' % i)
        if mem is None and m.mems:
            mem = len(lmems)
            lmems.append(m.mems[0])
        gl += [len(lglobals) + x for x in range(len(m.globals))]
        lglobals += [g[0] for g in m.globals]
        tb += [len(ltables) + x for x in range(len(m.tables))]
        ltables += [t[1] for t in m.tables]
        decls = _global_decls(m)
        merged = any(gl.index(a) != g and decls[g][1] for g, a in enumerate(gl))
        done.append(dict(funcs=funcs, mem=mem, globals=gl, tables=tb, merged=merged,
                         priv=not any(d[0] == 'table' for (_, _, d) in m.imports) and static_table(m)))
    for i, it in enumerate(done):
        if it['priv'] and it['tables'] and any(j != i and it['tables'][0] in jt['tables'] for j, jt in enumerate(done)):
            it['priv'] = False
    return dict(insts=done, mems=lmems, globals=lglobals, tables=ltables)


def _nats(b):
    return '[' + ', '.join(str(x) for x in b) + ']'


def _lim(l):
    return '⟨%d, %s⟩' % (l[0], 'none' if l[1] is None else 'some %d' % l[1])


def _target(t):
    return '.ext' if t[0] == 'ext' else '.inst %d %d' % (t[1], t[2])


def emit(ns, names, spaces, mods, lay, import_prefix=''):
    """the text of the link file.  names: [bytes]; spaces: the namespace of every lifted module."""
    L = ['/- generated by wasm2lean link — do not edit',
         '   the program: ' + ', '.join('%s (%s)' % (n.decode('utf8', 'replace'), s) for n, s in zip(names, spaces)) + ' -/',
         'import Wasm2Lean'] + ['import %s%s' % (import_prefix, s) for s in dict.fromkeys(spaces)] + [
         'open Wasm2Lean', 'set_option maxRecDepth 1000000', 'set_option maxHeartbeats 0', 'set_option linter.all false',
         'set_option autoImplicit false', 'namespace %s' % ns, '',
         '/-- The program: its modules under their names, in the order of instantiation. -/',
         'def program : Link.Program := ⟨[%s]⟩' % ', '.join('(%s, %s.module)' % (_nats(n), s) for n, s in zip(names, spaces)), '']
    for k, it in enumerate(lay['insts']):
        mod = '%s.module' % spaces[k]
        if it['merged']:
            mod = 'Link.mergeGlobals %s %s' % (mod, _nats(it['globals']))
        L.append('/-- instance %d: `%s` -/' % (k, names[k].decode('utf8', 'replace')))
        L.append('def i%d : Link.Inst := ⟨%s, [%s], %s, %s, %s, %s⟩' % (
            k, mod, ', '.join(_target(t) for t in it['funcs']), 'none' if it['mem'] is None else 'some %d' % it['mem'],
            _nats(it['globals']), _nats(it['tables']), 'true' if it['priv'] else 'false'))
    n = len(lay['insts'])
    L += ['def insts : List Link.Inst := [%s]' % ', '.join('i%d' % k for k in range(n)),
          'def layout : Link.Layout := ⟨insts, [%s], [%s], [%s]⟩' % (
              ', '.join(_lim(l) for l in lay['mems']), ', '.join(VT[t] for t in lay['globals']),
              ', '.join(_lim(l) for l in lay['tables'])), '',
          '/-- **The link certificate.**  The kernel runs `Link.link` on the module literals and',
          '    finds this layout. -/',
          'theorem linked : Link.link program = .ok layout := krfl%', '']
    for k, it in enumerate(lay['insts']):
        m = mods[k]
        fimps = [(a, b) for (a, b, d) in m.imports if d[0] == 'func']
        for f, t in enumerate(it['funcs']):
            what = '%s.%s' % (fimps[f][0].decode('utf8', 'replace'), fimps[f][1].decode('utf8', 'replace'))
            head = ('theorem i%d.imp%d {σ : Type} (ext : Nat → Host σ) (n : Nat) (args : List Value) (mem : Mem) '
                    '(globals : List Value) (ps : Link.PState σ) :\n    (Link.host insts ext (n + 1) %d).call %d args mem globals ps =\n' % (k, f, k, f))
            if t[0] == 'inst':
                j, g = t[1], t[2]
                callee = 'i%d.mod' % j if lay['insts'][j]['merged'] else '%s.module' % spaces[j]
                L.append('/-- import %d of `%s` (%s) is function %d of `%s` -/' % (
                    f, names[k].decode('utf8', 'replace'), what, g, names[j].decode('utf8', 'replace')))
                L.append(head + '      Link.back i%d i%d (invoke (Link.host insts ext n %d) n %s %d args (Link.enter i%d i%d mem globals ps)) :=\n'
                         '  Link.host_call_inst insts ext n %d %d %d %d i%d i%d krfl%% krfl%% krfl%% args mem globals ps' % (
                             j, k, j, callee, g, k, j, k, f, j, g, k, j))
            else:
                L.append('/-- import %d of `%s` (%s) is a call to the outside -/' % (f, names[k].decode('utf8', 'replace'), what))
                L.append(head + '      Link.outside %d %d args ps ((ext %d).call %d args mem globals ps.hs) :=\n'
                         '  Link.host_call_ext insts ext n %d %d i%d krfl%% krfl%% args mem globals ps' % (k, f, k, f, k, f, k))
        if it['priv']:
            L.append('/-- no other instance sees the table of `%s`: calls through it stay inside its module -/' % names[k].decode('utf8', 'replace'))
            L.append('theorem i%d.priv {σ : Type} (ext : Nat → Host σ) (n : Nat) : (Link.host insts ext n %d).indirect = none :=\n'
                     '  Link.host_indirect_priv insts ext n %d i%d krfl%% krfl%%' % (k, k, k, k))
    L += ['', '#w2l_audit %s' % ns, 'end %s' % ns, '']
    return '\n'.join(L)


def write_only(mods, outdir, ns, import_prefix=''):
    """lift every module and write the link file, without running Lean (for a directory that
    a Lean library builds, such as lean/Showcase)"""
    os.makedirs(outdir, exist_ok=True)
    names = [n.encode('utf8') for n, _ in mods]
    parsed = [wasmparse.parse(open(f, 'rb').read()) for _, f in mods]
    spaces = ['%s_%s' % (ns, re.sub(r'\W', '_', n)) for n, _ in mods]
    for (n, f), sp in zip(mods, spaces):
        open(os.path.join(outdir, sp + '.lean'), 'w').write(ModuleLifter(open(f, 'rb').read(), sp).lift())
    lay = layout(list(zip(names, parsed)))
    open(os.path.join(outdir, ns + '.lean'), 'w').write(emit(ns, names, spaces, parsed, lay, import_prefix))
    return [os.path.join(outdir, x + '.lean') for x in spaces + [ns]]


def link_and_check(mods, outdir, ns, jobs=1, timeout=3600, tamper=None, static_table=None, spaces=None, lift=True, layout_of=None):
    """mods: [(name: str, wasm path)].  Lifts and checks every module (unless `lift` is False:
    then `spaces` names modules already checked into `outdir`), writes and checks the link file.

    Returns dict(modules: [per-module dict], link: dict(ok, out, wall, audit, error), layout)."""
    os.makedirs(outdir, exist_ok=True)
    names = [n.encode('utf8') for n, _ in mods]
    parsed = [wasmparse.parse(open(f, 'rb').read()) for _, f in mods]
    if spaces is None:
        # the namespace of a module: the program's, then the module's name when that is an identifier
        ok = all(re.fullmatch(r'[A-Za-z]\w*', n) for n, _ in mods) and len(set(n for n, _ in mods)) == len(mods)
        spaces = ['%s_%s' % (ns, n if ok else 'm%d' % i) for i, (n, _) in enumerate(mods)]
    res = {'modules': [], 'link': {'ok': False}, 'layout': None}
    if lift:
        for (n, f), sp in zip(mods, spaces):
            ml = ModuleLifter(open(f, 'rb').read(), sp)
            ck = check.check(ml, outdir, jobs=jobs, timeout=timeout, olean=True)
            rep = ml.report
            badf, decode_ok, other = check.classify(ck['bad'])
            partial = [k for k, v in rep['functions'].items() if v['partial']]
            lifted = not partial and not rep['skipped']
            cert = lifted and decode_ok and not other and not ck['timed_out'] and check.audit_clean(ck['audit']) and not badf
            res['modules'].append(dict(name=n, ns=sp, lifted=lifted, cert=cert, functions=len(rep['functions']) + len(rep['skipped']),
                                       partial=len(partial), skipped=len(rep['skipped']), equations=rep['equations'],
                                       wall=ck['wall'], cpu=ck['cpu'], rss_mb=ck['rss_mb'], bytes=len(ml.data),
                                       frame=rep.get('frame'), out=ck['out'], olean=ck['ok']))
    try:
        # `layout_of` and `tamper` are for the negative controls: a layout that `Link.link` does not compute
        lay = layout_of() if layout_of is not None else layout(list(zip(names, parsed)), static_table)
    except LinkError as e:
        res['link'] = {'ok': False, 'error': str(e)}
        return res
    if tamper is not None:
        tamper(lay)
    res['layout'] = lay
    text = emit(ns, names, spaces, parsed, lay)
    path = ns + '.lean'
    with open(os.path.join(outdir, path), 'w') as f:
        f.write(text)
    r = check.run_lean(['-o', path[:-5] + '.olean', path], outdir, check.LIB + os.pathsep + outdir, timeout)
    am = check.AUDIT_RE.search(r['out'])
    audit = None
    if am:
        audit = dict(theorems=int(am.group(1)), axioms=sorted(a.strip() for a in am.group(2).split(',') if a.strip()),
                     decode_axioms=sorted(a.strip() for a in am.group(3).split(',') if a.strip()))
    bad = check.decl_errors(text, r['out'])
    res['link'] = dict(ok=r['rc'] == 0 and not bad and not r['timed_out'] and check.audit_clean(audit), out=r['out'], wall=r['wall'],
                       cpu=r['cpu'], rss_mb=r['rss_mb'], audit=audit, bad=bad, merged=[k for k, it in enumerate(lay['insts']) if it['merged']],
                       theorems=text.count('\ntheorem '), lean_bytes=len(text))
    return res


def prove_valid(ns, n, closed, out, timeout):
    """`ns.valid`: every instance runs a valid module; `ns.typed`: the layout fits their types; `ns.sound`
    and `ns.call_sound`: neither instantiation nor a well-typed call ever gives `invalid`.  Returns
    'proved' or why not."""
    from . import check as C, replay
    L = ns + '.layout'
    ks = range(n)
    pre = ('{σ : Type} (ext : Nat → Host σ)' if closed else
           '{σ : Type} {J : σ → Prop} {ext : Nat → Host σ} (he : Link.ExtTyped %s J ext)' % L)
    J = '(fun _ => True)' if closed else 'J'
    he = '(Link.ExtTyped.of_closed (by kernel_rfl))' if closed else 'he'
    src = 'import %s\nopen Wasm2Lean\nset_option maxRecDepth 1000000\n\n' % ns
    for k in ks:
        src += 'theorem %s.i%d_valid : validate %s.i%d.mod = .ok () := by kernel_rfl\n' % (ns, k, ns, k)
    src += ('\n/-- every instance runs a valid module -/\ntheorem %s.valid : ∀ it ∈ %s.insts, validate it.mod = .ok () := by\n  intro it h\n'
            '  simp only [%s, %s.insts, List.mem_cons, List.not_mem_nil, or_false] at h\n  rcases h with %s\n%s\n' % (
                ns, L, L, ns, ' | '.join(['rfl'] * n), ''.join('  · exact %s.i%d_valid\n' % (ns, k) for k in ks)))
    src += ('/-- imports are bound to functions of their types, and globals have the declared types -/\n'
            'theorem %s.typed : Link.typed %s = true := by kernel_rfl\n\n' % (ns, L))
    src += ('/-- Instantiating the program never gives `invalid`%s. -/\n'
            'theorem %s.sound %s (fuel : Nat) (hs : σ)%s : Link.PGood %s %s [] (Link.instantiate %s ext fuel hs) :=\n'
            '  Link.instantiate_sound %s.typed %s.valid %s fuel hs %s\n\n' % (
                '' if closed else ', if the outside answers with values of the declared types',
                ns, pre, '' if closed else ' (hj : J hs)', L, J, L, ns, ns, he, 'trivial' if closed else 'hj'))
    src += ('/-- Nor does a call with arguments of its types, from the state instantiation or an earlier call left. -/\n'
            'theorem %s.call_sound %s (fuel i f : Nat) {it : Link.Inst} (hi : %s.insts[i]? = some it) {ft : FuncType}\n'
            '    (hf : it.mod.funcType f = some ft) {args : List Value} (ha : args.map Sound.tyOf = ft.params) {ps : Link.PState σ}\n'
            '    (hp : Link.PInv %s %s ps) : Link.PGood %s %s ft.results (Link.call %s.insts ext fuel i f args ps) :=\n'
            '  Link.call_sound %s.typed %s.valid %s fuel i f hi hf ha hp\n' % (ns, pre, L, L, J, L, J, L, ns, ns, he))
    with open(os.path.join(out, ns + '_valid.lean'), 'w', encoding='utf-8') as f:
        f.write(src)
    r = replay.check_theorems(src.encode('utf-8'), [ns + x for x in ('.valid', '.typed', '.sound', '.call_sound')],
                              C.LIB + os.pathsep + os.path.abspath(out), timeout)
    if r['timed_out']:
        return 'Lean was stopped after %d s' % timeout
    return 'proved' if r['rc'] == 0 and ': error' not in r['out'] else 'Lean did not accept it: ' + r['out'][:600]


def main(argv):
    import argparse
    ap = argparse.ArgumentParser(prog='wasm2lean link', description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('modules', nargs='+', metavar='NAME=FILE.wasm')
    ap.add_argument('-o', '--out', default='lean/Generated')
    ap.add_argument('--name', default=None, help='namespace of the link file (default: Link_<last module name>)')
    ap.add_argument('-j', '--jobs', type=int, default=2)
    ap.add_argument('--timeout', type=int, default=3600)
    ap.add_argument('--valid', action='store_true', help='also prove that every module is valid and that the program '
                    'therefore never reaches the outcome `invalid` (NAME.valid, NAME.sound, NAME.call_sound)')
    ap.add_argument('--no-check', action='store_true', help='only write the Lean files')
    ap.add_argument('--import-prefix', default='', help="with --no-check: prefix of the Lean module names of the lifted files, "
                    "when the output directory is inside a Lean library (`Showcase.` for lean/Showcase)")
    a = ap.parse_args(argv)
    mods = []
    for s in a.modules:
        if '=' not in s:
            ap.error('expected NAME=FILE.wasm, got ' + s)
        n, f = s.split('=', 1)
        mods.append((n, f))
    ns = a.name or 'Link_' + re.sub(r'\W', '_', mods[-1][0])
    t0 = time.time()
    if a.no_check:
        for f in write_only(mods, a.out, ns, a.import_prefix):
            print('wrote', f)
        return 0
    from .runtime import require_library
    require_library()
    res = link_and_check(mods, a.out, ns, jobs=a.jobs, timeout=a.timeout)
    for m in res['modules']:
        print('module %-12s %s: %d functions, %d equations, %s (%.0f s)' % (
            m['name'], m['ns'], m['functions'], m['equations'],
            'lifted and certified' if m['cert'] else 'lifted, NOT certified' if m['lifted'] else 'partly lifted', m['wall']))
    lk = res['link']
    if 'error' in lk:
        print('link error: ' + lk['error'])
        return 1
    lay = res['layout']
    for k, it in enumerate(lay['insts']):
        print('instance %d %-10s memory %s, globals %s, tables %s%s%s' % (
            k, mods[k][0], it['mem'], it['globals'], it['tables'], ', own table' if it['priv'] else '',
            ', runs its module with aliased globals merged (its lifted equations do not apply)' if it['merged'] else ''))
        for f, t in enumerate(it['funcs']):
            print('    import %d -> %s' % (f, 'outside' if t[0] == 'ext' else '%s.func[%d]' % (mods[t[1]][0], t[2])))
    if lk['ok']:
        print('link certificate %s: checked by the kernel, %d theorems, axioms %s (%.0f s in all)' % (
            os.path.join(a.out, ns + '.lean'), lk['theorems'], lk['audit']['axioms'], time.time() - t0))
        ok = all(m['cert'] for m in res['modules'])
        if a.valid:
            closed = all(t[0] != 'ext' for it in lay['insts'] for t in it['funcs'])
            v = prove_valid(ns, len(lay['insts']), closed, a.out, a.timeout)
            print('validation: ' + ('%s.valid, %s.sound and %s.call_sound proved: never `invalid`%s (%s_valid.lean)' % (
                ns, ns, ns, '' if closed else ', given a well-typed outside', ns) if v == 'proved' else 'NOT proved: ' + v))
            ok = ok and v == 'proved'
        return 0 if ok else 1
    print('link certificate REJECTED')
    print(lk['out'][-2000:])
    return 1


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
