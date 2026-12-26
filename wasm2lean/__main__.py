"""wasm2lean command line.

  wasm2lean setup                                    build the pinned Lean project for this installation
  wasm2lean quickstart [-d NEW_DIR]                 check the bundled example and prove Answer.returns42
  wasm2lean lift  module.wasm -o Module.lean        one Lean file
  wasm2lean lift  module.wasm -o DIR --split        several files, checkable in parallel
  wasm2lean check module.wasm [-d DIR] [-j N]       lift, then let Lean check everything
  wasm2lean link  NAME=a.wasm NAME=b.wasm ...       several modules as one program: lift each
                                                    once, write and check the link certificate
  wasm2lean wasi-run prog.wasm [-- ARGS...]         run a WASI preview 1 program on the reference
                                                    semantics and the WASI model
  wasm2lean prove no-trap|terminates|frame|all FUNC module.wasm
                                                    derive a property of a function, checked by Lean
                                                    (FUNC,FUNC,... or --exports: several, with a table)
  wasm2lean prove contract module.wasm CONTRACT_DIR prove a contract that you wrote about an exported
                                                    function, without help (docs/CONTRACTS.md)
  wasm2lean equiv a.wasm b.wasm [--func NAME]       prove two builds equivalent, function by function
  wasm2lean lean  MyTheorems.lean                   check a Lean file of your own against the lifted
                                                    modules and say which axioms each theorem uses
  wasm2lean --version

Exit status of every command: 0 when all that was asked for holds (certified, proved, agreed),
1 when something does not (the output says what and why), 2 for a usage error.  `wasi-run` is the
exception: its exit status is the program's.

`lift` only writes Lean text.  `check` also runs Lean on it and reports whether the
decode certificate and every equation were accepted by the kernel and which axioms
they use. A skipped or partial function in the requested set makes the check fail.

Common options: -n NAMESPACE, --func NAME_OR_INDEX (repeatable), --no-callees,
--strip-custom | --keep-custom, --report report.json, --expect-input-sha256 HEX,
--expect-claim-sha256 HEX (pin the exact lifting scope and generated Lean sources).

`wasi-run` executes the compiled reference interpreter (not Lean's kernel): the program's
standard output and error are those of the command, its exit status is the program's
(134 for a trap).  Options: --stdin FILE, --env K=V, --dir DIR (preopened directory),
--out-dir DIR (files left behind), --strict (a pointer out of bounds traps, as in
wasmtime, instead of returning an error number, as in Node), --calls (print the host
calls per import and the number of pointers out of bounds), --then EXPORT (call an
export on the store the program left, also after a trap or an exit), --report FILE.

`python3 -m wasm2lean module.wasm -o Module.lean` (no subcommand) is `lift`.
"""
import sys, json, argparse, os, re
from pathlib import Path
from .lift import ModuleLifter, Unsupported
from .wasmparse import ParseError
from . import replay


def callees(m, roots):
    nimp = m.n_imported_funcs
    table = set()
    for mode, fs in m.elems:
        table |= set(x for x in fs if x is not None)
    seen, todo = set(), list(roots)
    while todo:
        g = todo.pop()
        if g in seen or g < nimp:
            continue
        seen.add(g)

        def walk(instrs):
            for ins in instrs:
                if ins[0] in ('block', 'loop'):
                    walk(ins[2])
                elif ins[0] == 'if':
                    walk(ins[2]); walk(ins[3])
                elif ins[0] == 'call':
                    todo.append(ins[1])
                elif ins[0] == 'call_indirect':
                    todo.extend(table)
        walk(m.funcs[g - nimp][2])
    return seen


def common(ap):
    ap.add_argument('wasm')
    ap.add_argument('-n', '--name', help='Lean namespace (default: derived from the file name)')
    ap.add_argument('--func', action='append', default=[],
                    help='lift only this function (export name, name-section name or index); repeatable')
    ap.add_argument('--no-callees', action='store_true', help='with --func: do not lift the functions it calls')
    g = ap.add_mutually_exclusive_group()
    g.add_argument('--strip-custom', action='store_true', help='certify the module without its custom sections')
    g.add_argument('--keep-custom', action='store_true', help='certify the file byte for byte, whatever its size')
    ap.add_argument('--report', help='write a JSON report here')
    ap.add_argument('--expect-input-sha256', metavar='HEX', type=replay.digest_arg,
                    help='refuse a different raw input before checking or generating proofs')
    ap.add_argument('--expect-claim-sha256', metavar='HEX', type=replay.digest_arg,
                    help='require the exact lifting claim from a prior report (claim_sha256)')
    s = ap.add_mutually_exclusive_group()
    s.add_argument('--split', dest='split', action='store_true', default=None,
                   help='write several files (default for modules over 32 KB)')
    s.add_argument('--single', dest='split', action='store_false', help='write one file')


def load(a):
    if not os.path.isfile(a.wasm):
        sys.exit('wasm2lean: no such file: %s' % a.wasm)
    data = Path(a.wasm).read_bytes()
    if a.expect_input_sha256:
        expected = a.expect_input_sha256
        actual = replay.sha256(data)
        if actual != expected:
            # Never leave a successful report at the requested path for a mismatched input.
            replay.write_report(a.report, {'check': {'certified': False, 'status': 'input-mismatch'},
                                           'input_sha256': actual, 'expected_input_sha256': expected})
            sys.exit('wasm2lean: input SHA-256 mismatch; no certificate was checked')
    name = a.name or re.sub(r'[^A-Za-z0-9_]', '_', a.wasm.split('/')[-1].rsplit('.', 1)[0])
    if not re.fullmatch(r"\w[\w']*(?:\.\w[\w']*)*", name):
        sys.exit('wasm2lean: expected a Lean namespace')
    if not name[0].isalpha():
        name = 'M_' + name
    name = name[0].upper() + name[1:]
    strip = True if a.strip_custom else False if a.keep_custom else None
    ml = ModuleLifter(data, name, strip_custom=strip)
    only = None
    a.roots = set()
    if a.func:
        m = ml.m
        byname = {n.decode('utf8', 'replace'): i for n, k, i in m.exports if k == 0}
        byname.update({v: k for k, v in m.func_names.items() if v not in byname})
        roots = a.roots
        for f in a.func:
            if f in byname:
                roots.add(byname[f])
            elif f.isdigit():
                roots.add(int(f))
            else:
                sys.exit('wasm2lean: no function named %r (exports: %s)' % (f, ', '.join(sorted(byname))))
        for f in roots:
            if not m.n_imported_funcs <= f < m.n_imported_funcs + len(m.funcs):
                sys.exit('wasm2lean: function %d is an import or does not exist' % f)
        only = roots if a.no_callees else callees(m, roots)
    return ml, only


def summary(ml, a):
    replay.write_report(a.report, ml.report)
    rep = ml.report
    partial = [k for k, v in rep['functions'].items() if v['partial']]
    print('namespace %s: %d functions lifted (%d reach an instruction without semantics), %d skipped, %d equations'
          % (ml.name, len(rep['functions']), len(partial), len(rep['skipped']), rep['equations']))
    for k, why in rep['skipped'].items():
        print('  skipped f%s: %s' % (k, why))


def cmd_lift(argv):
    ap = argparse.ArgumentParser(prog='wasm2lean lift', description='Lift a .wasm module to Lean 4 with certificates')
    common(ap)
    ap.add_argument('-o', '--out', required=True, help='output .lean file, or a directory with --split')
    a = ap.parse_args(argv)
    replay.start_reports(ap, a)
    ml, only = load(a)
    if a.split:
        files, levels = ml.lift_files(only=only)
        replay.bind_claim(ml, a, only, files)
        for path in files:
            if replay.overlaps(os.path.join(a.out, path), [a.wasm, a.report]):
                ap.error('generated files cannot replace the Wasm input or report')
        for path, text in files.items():
            full = os.path.join(a.out, path)
            os.makedirs(os.path.dirname(full), exist_ok=True)
            with open(full, 'w', encoding='utf-8', newline='\n') as f:
                f.write(text)
        print('%d files in %s; check them level by level:' % (len(files), a.out))
        for lv in levels:
            print('  ' + ' '.join(lv) if len(lv) <= 4 else '  %s … %s (%d files, any order)' % (lv[0], lv[-1], len(lv)))
    else:
        source = ml.lift(only=only)
        replay.bind_claim(ml, a, only, {ml.name + '.lean': source})
        Path(a.out).write_bytes(source.encode('utf-8'))
    summary(ml, a)


def soundness(name, m):
    """Lean text of `name.sound`, what validity says about running the module (Wasm2Lean/Soundness.lean):
    without a hypothesis on the host when the module imports no function or only WASI ones"""
    imports = [i for i in m.imports if i[2][0] == 'func']
    M = name + '.module'
    who = ('(fuel f : Nat) (ft : FuncType) (args : List Value)\n    (hf : %s.funcType f = some ft) (ha : args.map Sound.tyOf = ft.params) :\n    ' % M)
    if not imports:
        return ('/-- Called from its initial store with arguments of its types, no function of the module ever\n'
                '    reaches the outcome `invalid`; what it returns has its result types. -/\n'
                'theorem %s.sound {σ : Type} (host : Host σ) (hp : host.indirect = none) (hs : σ) %s'
                'Sound.FGood %s (fun _ => True) ft.results (invoke host fuel %s f args (%s.initStore hs)) :=\n'
                '  validate_sound_fresh %s.valid (by kernel_rfl) hp hs fuel f ft args hf ha\n' % (name, who, M, M, M, name))
    if all(bytes(i[0]) == b'wasi_snapshot_preview1' for i in imports):
        return ('/-- On the WASI model, called from its initial store with arguments of its types, no function\n'
                '    of the module ever reaches the outcome `invalid`; what it returns has its result types. -/\n'
                'theorem %s.sound (nan : NanChoice) (strict : Bool) (s : Wasi.State) %s'
                'Sound.FGood %s (fun _ => True) ft.results (invoke (Wasi.host %s nan strict) fuel %s f args (%s.initStore s)) :=\n'
                '  Wasi.wasi_sound %s.valid (by kernel_rfl) nan strict s fuel f ft args hf ha\n' % (name, who, M, M, M, M, name))
    return ('/-- On a host that answers with values of the declared types (`Sound.HostTyped`), called with arguments\n'
            '    of its types from a well-typed store, no function of the module ever reaches `invalid`. -/\n'
            'theorem %s.sound {σ : Type} {I : σ → Prop} {host : Host σ} (hh : Sound.HostTyped %s I host) (st : Store σ)\n'
            '    (hs : Sound.StoreOK %s I st) %sSound.FGood %s I ft.results (invoke host fuel %s f args st) :=\n'
            '  validate_sound %s.valid hh fuel f ft args st hf ha hs\n' % (name, M, M, who, M, M, name))


def prove_valid(name, module, out, timeout):
    """`name.valid : validate name.module = .ok ()`, by evaluation in the kernel, and `name.sound`:
    'proved', or why not"""
    from . import check as C
    thms = [name + '.valid', name + '.sound']
    source = ('import %s\nopen Wasm2Lean\nset_option maxRecDepth 1000000\n\n/-- the decoded module passes the validation rules -/\n'
              'theorem %s : validate %s.module = .ok () := by kernel_rfl\n\n%s' % (name, thms[0], name, soundness(name, module)))
    path = Path(out) / (name.replace('.', '_') + '_valid.lean')
    path.write_text(source, encoding='utf-8')
    lean_path = C.LIB + os.pathsep + out
    r = replay.check_theorems(source.encode('utf-8'), thms, lean_path, timeout)
    if r['timed_out']:
        return 'Lean was stopped after %d s' % timeout
    if r['rc'] == 0 and ': error' not in r['out']:
        return 'proved'
    # compiled evaluation says which rule fails; it proves nothing
    q = Path(out) / (name.replace('.', '_') + '_why.lean')
    q.write_text('import %s\n#eval IO.println (Wasm2Lean.validity %s.module)\n' % (name, name), encoding='utf-8')
    try:
        why = C.run_lean([str(q)], C.LEAN_DIR, lean_path, timeout=timeout)['out'].strip()
    finally:
        q.unlink()
    return why if why.startswith(('invalid', 'unknown')) else 'the kernel did not accept it'


def cmd_check(argv):
    from . import check as C
    from .runtime import require_library
    ap = argparse.ArgumentParser(prog='wasm2lean check',
                                 description='Lift a .wasm module and have Lean check every certificate')
    common(ap)
    ap.add_argument('-d', '--dir', default=None, help='where to write the Lean files (default: lean/Generated)')
    ap.add_argument('-j', '--jobs', type=int, default=max(1, min(4, (os.cpu_count() or 2) - 1)),
                    help='Lean processes in parallel')
    ap.add_argument('--timeout', type=int, default=0, help='seconds (default: none)')
    ap.add_argument('--valid', action='store_true',
                    help='also prove in the kernel that the module passes validation (NAMESPACE.valid) and '
                         'therefore never reaches the outcome `invalid` (NAMESPACE.sound)')
    ap.add_argument('--ready-schedule', action='store_true',
                    help='schedule split files as their actual dependencies finish (experimental)')
    ap.add_argument('--profile', metavar='PATH', help='write per-file check durations and incomplete work as JSON')
    a = ap.parse_args(argv)
    replay.start_reports(ap, a)
    if a.jobs < 1 or a.timeout < 0:
        ap.error('--jobs must be positive and --timeout must be nonnegative')
    ml, only = load(a)
    out = a.dir or os.path.join(C.LEAN_DIR, 'Generated')
    out = os.path.abspath(out)
    # Retain an importable root even for a small, single-file module.
    # A failed earlier split level must not leave an old root available for import.
    root = os.path.join(out, ml.name + '.olean')
    reserved = [a.wasm, a.report, a.profile]
    if replay.overlaps(root, reserved):
        ap.error('the generated root cannot replace the Wasm input, report or profile')
    if os.path.isfile(root):
        os.remove(root)
    if not a.expect_claim_sha256:
        require_library()

    def before_write(files):
        replay.bind_claim(ml, a, only, files)
        for path in files:
            full = os.path.join(out, path)
            if replay.overlaps(full, reserved) or replay.overlaps(full[:-5] + '.olean', reserved):
                ap.error('generated files cannot replace the Wasm input, report or profile')
        if a.expect_claim_sha256:
            require_library()

    ck = C.check(ml, out, jobs=a.jobs, timeout=a.timeout or None, split=a.split, only=only, olean=True,
                 ready_schedule=a.ready_schedule, before_write=before_write)
    partial = [k for k, info in ml.report['functions'].items() if info['partial']]
    complete = not partial and not ml.report['skipped']
    ok = ck['ok'] and complete
    if not ok and os.path.isfile(root):
        os.remove(root)
    ml.report['check'] = dict(certified=ok, audit=ck['audit'], partial=partial,
                              timed_out=ck['timed_out'], errors=ck['bad'],
                              scope='module' if only is None else sorted(only))
    if a.profile:
        fields = ('files', 'wall', 'cpu', 'rss_mb', 't_lift', 'per_file', 'unstarted', 'timed_out', 'audit')
        replay.write_report(a.profile, {**{k: ck[k] for k in fields}, 'certified': ok,
                                        'input_identity': ml.report['input_identity'],
                                        'claim_sha256': ml.report['claim_sha256'],
                                        'scheduler': 'ready' if a.ready_schedule and ck['split'] else 'layers'})
    summary(ml, a)
    _, decode_ok, other = C.classify(ck['bad'])
    au = ck['audit']
    print('%d Lean files (%d bytes) in %s' % (len(ck['files']), ck['lean_bytes'], out))
    print('checked in %.1f s (%.1f CPU-seconds, largest process %.0f MB)' % (ck['wall'], ck['cpu'], ck['rss_mb']))
    print('decode certificate: %s' % ('accepted by the kernel' if decode_ok and not other and au
                                      and not ck['timed_out'] else 'NOT confirmed'))
    nf = len(ml.report['functions'])
    if ck['ok']:
        print('equations: %d of %d functions fully accepted' % (nf - len(partial), nf + len(ml.report['skipped'])))
    else:
        print('equations: certification incomplete')
    if au:
        print('audit: %d theorems; axioms of the equations: %s; of the decode certificate: %s' % (
            au['theorems'], ', '.join(sorted(au['axioms'])) or 'none', ', '.join(sorted(au['decode_axioms'])) or 'none'))
    else:
        print('audit: missing')
    if not complete:
        print('coverage: partial or skipped function in the requested set')
    if not ok:
        for line in ck['out'].split('\n'):
            if 'error' in line:
                print('  ' + line[:300])
                break
    if a.valid and ok:
        verdict = prove_valid(ml.name, ml.m, out, a.timeout or None)
        ml.report['check']['valid'] = verdict
        replay.write_report(a.report, ml.report)
        ok = verdict == 'proved'
        print('validation: %s' % ('%s.valid proved in the kernel, and %s.sound: never `invalid` at run time (%s_valid.lean)' % (ml.name, ml.name, ml.name) if ok else 'NOT proved: ' + verdict))
    if only is not None:
        print('scope: selected functions only (%d)' % len(only))
    print('RESULT: %s' % ('certified' if ok else 'certified, validity NOT proved' if ml.report['check'].get('valid') else 'NOT certified'))
    if not ok:
        sys.exit(1)


def cmd_link(argv):
    from . import link
    return link.main(argv)


def cmd_wasi_run(argv):
    import subprocess, resource, tempfile
    from . import check as C
    if '--' in argv:
        i = argv.index('--')
        argv, prog_args = argv[:i], argv[i + 1:]
    else:
        prog_args = []
    ap = argparse.ArgumentParser(prog='wasm2lean wasi-run',
                                 description='Run a WASI preview 1 program on the reference semantics and the WASI model',
                                 epilog='arguments of the program follow `--`')
    ap.add_argument('wasm')
    ap.add_argument('--stdin', help='file with the standard input of the program (default: empty)')
    ap.add_argument('--env', action='append', default=[], metavar='K=V', help='an environment variable; repeatable')
    ap.add_argument('--dir', help='its files become the preopened directory "/"')
    ap.add_argument('--out-dir', help='write the files the program leaves behind here')
    ap.add_argument('--argv0', default=None)
    ap.add_argument('--strict', action='store_true',
                    help='a pointer out of bounds or a value outside an enumeration traps (wasmtime) instead of returning an error number (Node)')
    mode = ap.add_mutually_exclusive_group()
    mode.add_argument('--cps', action='store_true', help='run the continuation-passing semantics itself (slow)')
    mode.add_argument('--indexed', action='store_true',
                      help='use the proved equivalent indexed direct runner for profiling')
    ap.add_argument('--fuel', type=int, default=None, help='bound on calls and loop iterations')
    ap.add_argument('--then', action='append', default=[], metavar='EXPORT',
                    help='afterwards call this export on the store that was left, also after a trap or an exit; repeatable')
    ap.add_argument('--calls', action='store_true', help='print the host calls per import and the pointers out of bounds')
    ap.add_argument('--report', help='write a JSON report here')
    a = ap.parse_args(argv)
    exe = os.path.join(C.LEAN_DIR, '.lake', 'build', 'bin', 'w2lwasi')
    if not os.path.exists(exe):
        sys.exit('wasm2lean: the runner is not built; run `wasm2lean setup` or build w2lwasi in %s' % C.LEAN_DIR)
    if not os.path.exists(a.wasm):
        sys.exit('wasm2lean: no such file: %s' % a.wasm)
    tmp = None
    report = a.report
    if (a.calls or a.then) and not report:
        tmp = tempfile.NamedTemporaryFile(suffix='.json', delete=False)
        tmp.close()
        report = tmp.name
    cmd = [exe]
    for flag, val in (('--stdin', a.stdin), ('--dir', a.dir), ('--out-dir', a.out_dir), ('--argv0', a.argv0),
                      ('--report', report), ('--fuel', a.fuel)):
        if val is not None:
            cmd += [flag, str(val)]
    for kv in a.env:
        cmd += ['--env', kv]
    for e in a.then:
        cmd += ['--then', e]
    cmd += (['--strict'] if a.strict else []) + (['--cps'] if a.cps else []) + (['--indexed'] if a.indexed else []) + ['--', a.wasm] + prog_args

    def big_stack():        # the native stack of the interpreter is as deep as the Wasm call stack
        try:
            resource.setrlimit(resource.RLIMIT_STACK, (1 << 30, 1 << 30))
        except Exception:
            pass
    rc = subprocess.run(cmd, preexec_fn=big_stack).returncode
    if report and os.path.exists(report) and (a.calls or a.then):
        rep = json.load(open(report))
        err = sys.stderr
        if a.then:
            for e, r in zip(a.then, rep.get('then', [])):
                print('wasm2lean: then %s: %s' % (e, r), file=err)
        if a.calls:
            print('wasm2lean: %s (status %d), %d host calls, %d given a pointer out of bounds' % (
                rep['status'] if rep['status'] != 'exit' else 'exit %d' % rep['code'], rc, rep['host_calls'], rep['faults']), file=err)
            for name, n in sorted(rep.get('calls', {}).items(), key=lambda kv: (-kv[1], kv[0])):
                print('  %8d  %s' % (n, name), file=err)
            for name in rep.get('imports_without_model', []):
                print('  import without a model: %s' % name, file=err)
    if tmp:
        os.unlink(tmp.name)
    sys.exit(rc if rc >= 0 else 128 - rc)


def cmd_prove(argv):
    if argv[:1] == ['contract']:
        from . import contract
        return contract.main(argv[1:])
    from . import prove
    return prove.main_prove(argv)


def cmd_equiv(argv):
    from . import prove
    return prove.main_equiv(argv)


def cmd_lean(argv):
    """run Lean on a file of the user's own theorems about a lifted module"""
    import tempfile
    from . import check as C
    from .runtime import require_library
    ap = argparse.ArgumentParser(prog='wasm2lean lean',
                                 description='Check a Lean file of your own against the library and the lifted modules; '
                                             'every `#print axioms` in it is classified',
                                 epilog='exit status: 0 when Lean reports no error and no theorem rests on `sorry`, 1 otherwise')
    ap.add_argument('file')
    ap.add_argument('-d', '--dir', default=os.path.join(C.LEAN_DIR, 'Generated'),
                    help='where the lifted modules are (default: lean/Generated)')
    ap.add_argument('--timeout', type=int, default=0, help='seconds (default: none)')
    ap.add_argument('--expect-source-sha256', type=replay.digest_arg, metavar='HEX',
                    help='check only this exact Lean source file')
    ap.add_argument('--require-kernel', action='append', default=[], metavar='NAME',
                    help='require a theorem declared in this file with standard axioms only (repeatable)')
    a = ap.parse_args(argv)
    if not os.path.isfile(a.file):
        ap.error('no such file: %s' % a.file)
    if a.timeout < 0:
        ap.error('--timeout must be nonnegative')
    lean_path = C.LIB + os.pathsep + os.path.abspath(a.dir)
    if any(not re.fullmatch(r"\w[\w']*(?:\.\w[\w']*)*", n) for n in a.require_kernel):
        ap.error('--require-kernel expects a fully qualified Lean name with simple components')
    if a.expect_source_sha256 or a.require_kernel:
        source = Path(a.file).read_bytes()
        if a.expect_source_sha256 and replay.sha256(source) != a.expect_source_sha256:
            sys.exit('wasm2lean: Lean source SHA-256 mismatch; no theorem was checked')
    require_library()
    if a.require_kernel:
        r = replay.check_theorems(source, a.require_kernel, lean_path, a.timeout or None)
    elif a.expect_source_sha256:
        # Compile a snapshot of the exact bytes that were hashed.
        with tempfile.TemporaryDirectory() as tmp:
            snapshot = Path(tmp) / Path(a.file).name
            snapshot.write_bytes(source)
            r = C.run_lean([str(snapshot)], C.LEAN_DIR, lean_path, timeout=a.timeout or None)
    else:
        r = C.run_lean([os.path.abspath(a.file)], C.LEAN_DIR, lean_path, timeout=a.timeout or None)
    out = r['out']
    bad = r['rc'] != 0 or r['timed_out'] or ': error' in out or 'declaration uses `sorry`' in out
    if r['timed_out']:
        print('wasm2lean: Lean was stopped after %d s' % a.timeout)
    if a.require_kernel:
        # Script messages are diagnostics only. Never promote a printed line
        # to a verdict in the explicit theorem-check mode.
        if out.strip():
            print(out.rstrip())
        if not bad:
            print('wasm2lean: checked kernel-only theorems in this file: ' + ', '.join(a.require_kernel))
        if bad:
            sys.exit(1)
        return
    DEP = r"^'(.+)' depends on axioms: \[([^\]]*)\]"
    NODEP = r"^'(.+)' does not depend on any axioms"
    shown = re.sub('(?:%s|%s)\n?' % (DEP, NODEP), '', out, flags=re.M)
    if shown.strip():
        print(shown.rstrip())
    for name, axs in re.findall(DEP, out, flags=re.M):
        ax = [x.strip() for x in axs.replace('\n', ' ').split(',') if x.strip()]
        extra = [x for x in ax if x not in C.STD_AXIOMS]
        if 'sorryAx' in ax:
            bad = True
            print('%s: NOT PROVED (rests on `sorry`)' % name)
        elif not extra:
            print('%s: proved, kernel only (axioms: %s)' % (name, ', '.join(ax)))
        elif all('._native.' in x for x in extra):
            print('%s: proved, NOT kernel only (%d native-evaluation axiom%s of `bv_decide` or `native_decide`)' % (
                name, len(extra), '' if len(extra) == 1 else 's'))
        else:
            print('%s: proved from further axioms: %s' % (name, ', '.join(extra)))
    for name in re.findall(NODEP, out, flags=re.M):
        print('%s: proved, kernel only (no axioms)' % name)
    sys.exit(1 if bad else 0)


def version():
    """the version of the package, and the commit when run from a checkout"""
    import subprocess
    from . import __version__
    top = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    try:
        if not os.path.exists(os.path.join(top, '.git')):
            return 'wasm2lean ' + __version__
        rev = subprocess.run(['git', '-C', top, 'rev-parse', '--short', 'HEAD'], capture_output=True, text=True, timeout=10).stdout.strip()
    except Exception:
        rev = ''
    return 'wasm2lean %s%s' % (__version__, ' (%s)' % rev if rev else '')

def cmd_setup(argv):
    from subprocess import CalledProcessError
    from .runtime import check_setup, setup
    ap = argparse.ArgumentParser(prog='wasm2lean setup',
                                 description='Prepare and build the pinned Lean project for the CLI')
    mode = ap.add_mutually_exclusive_group()
    mode.add_argument('--source-only', action='store_true', help='stage the Lean sources without compiling them')
    mode.add_argument('--check', action='store_true',
                      help='check the installed library, runners and active Lean version, and print JSON')
    a = ap.parse_args(argv)
    try:
        if a.check:
            print(json.dumps(check_setup(), indent=2))
            return
        project = setup(source_only=a.source_only)
    except (RuntimeError, OSError, CalledProcessError) as e:
        sys.exit(f'wasm2lean: setup failed: {e}')
    print(f'Lean project: {project}')


def cmd_quickstart(argv):
    """Run the same two checks as a user would, retaining every input and report."""
    import tempfile
    from .runtime import require_library
    ap = argparse.ArgumentParser(prog='wasm2lean quickstart',
                                 description='Check a bundled Wasm module and prove Answer.returns42')
    ap.add_argument('-d', '--dir', type=Path, help='new directory for the example (default: fresh temporary directory)')
    a = ap.parse_args(argv)
    require_library()
    package = Path(__file__).resolve().parent
    source = package / '_example' / 'Answer.lean'
    if not source.is_file() and not (package / '_lean').exists():
        source = package.parent / 'docs' / 'tutorial' / 'Answer.lean'
    proof = source.read_bytes()
    if a.dir is None:
        work = Path(tempfile.mkdtemp(prefix='wasm2lean-'))
    else:
        work = a.dir.resolve()
        work.mkdir(parents=True, exist_ok=False)
    print(f'Checking the example in {work}')
    # (module (func (export "answer") (result i32) i32.const 42))
    module = work / 'example.wasm'
    module.write_bytes(bytes.fromhex(
        '0061736d01000000 0105016000017f 03020100 070a0106616e737765720000 0a06010400412a0b'))
    theorem = work / 'Answer.lean'
    theorem.write_bytes(proof)
    cert = str(work / 'cert')
    report = work / 'lift.json'
    cmd_check([str(module), '--keep-custom', '-d', cert, '--report', str(report)])
    lift = json.loads(report.read_text(encoding='utf-8'))
    if (lift['check']['certified'] is not True or lift['exports'] != {'answer': 0}
            or lift['check']['scope'] != 'module' or lift['stripped_custom']):
        sys.exit('wasm2lean: unexpected certificate scope')
    cmd_lean([str(theorem), '-d', cert, '--expect-source-sha256', replay.sha256(proof),
              '--require-kernel', 'Answer.returns42'])
    print('Verified Answer.returns42 for', lift['input_identity']['raw_sha256'])
    print('Inspect the proof and report in', work)


COMMANDS = {'lift': cmd_lift, 'check': cmd_check, 'link': cmd_link, 'wasi-run': cmd_wasi_run,
            'prove': cmd_prove, 'equiv': cmd_equiv, 'lean': cmd_lean, 'setup': cmd_setup,
            'quickstart': cmd_quickstart}


def main():
    try:
        return dispatch()
    except (ParseError, Unsupported) as e:
        sys.exit(f'wasm2lean: invalid or unsupported WebAssembly: {e}')
    except OSError as e:
        sys.exit(f'wasm2lean: {e}')


def dispatch():
    argv = sys.argv[1:]
    if argv and argv[0] in COMMANDS:
        return COMMANDS[argv[0]](argv[1:])
    if not argv or argv[0] in ('-h', '--help', 'help'):
        print(__doc__)
        return
    if argv[0] in ('--version', 'version'):
        print(version())
        return
    return cmd_lift(argv)


if __name__ == '__main__':
    sys.exit(main())
