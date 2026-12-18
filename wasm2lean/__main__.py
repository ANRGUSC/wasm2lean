"""wasm2lean command line.

  wasm2lean lift  module.wasm -o Module.lean        one Lean file
  wasm2lean lift  module.wasm -o DIR --split        several files, checkable in parallel
  wasm2lean check module.wasm [-d DIR] [-j N]       lift, then let Lean check everything
  wasm2lean link  NAME=a.wasm NAME=b.wasm ...       several modules as one program: lift each
                                                    once, write and check the link certificate

`lift` only writes Lean text.  `check` also runs Lean on it and reports whether the
decode certificate and every equation were accepted by the kernel and which axioms
they use; its exit status is 0 only for a fully certified module.

Common options: -n NAMESPACE, --func NAME_OR_INDEX (repeatable), --no-callees,
--strip-custom | --keep-custom, --report report.json.

`python3 -m wasm2lean module.wasm -o Module.lean` (no subcommand) is `lift`.
"""
import sys, json, argparse, os, re
from .lift import ModuleLifter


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
    s = ap.add_mutually_exclusive_group()
    s.add_argument('--split', dest='split', action='store_true', default=None,
                   help='write several files (default for modules over 32 KB)')
    s.add_argument('--single', dest='split', action='store_false', help='write one file')


def load(a):
    data = open(a.wasm, 'rb').read()
    name = a.name or re.sub(r'[^A-Za-z0-9_]', '_', a.wasm.split('/')[-1].rsplit('.', 1)[0])
    if not name[0].isalpha():
        name = 'M_' + name
    name = name[0].upper() + name[1:]
    strip = True if a.strip_custom else False if a.keep_custom else None
    ml = ModuleLifter(data, name, strip_custom=strip)
    only = None
    if a.func:
        m = ml.m
        byname = {n.decode('utf8', 'replace'): i for n, k, i in m.exports if k == 0}
        byname.update({v: k for k, v in m.func_names.items() if v not in byname})
        roots = set()
        for f in a.func:
            if f in byname:
                roots.add(byname[f])
            elif f.isdigit():
                roots.add(int(f))
            else:
                sys.exit('wasm2lean: no function named %r (exports: %s)' % (f, ', '.join(sorted(byname))))
        only = roots if a.no_callees else callees(m, roots)
    return ml, only


def summary(ml, a):
    if a.report:
        json.dump(ml.report, open(a.report, 'w'), indent=1)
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
    ml, only = load(a)
    if a.split:
        files, levels = ml.lift_files(only=only)
        for path, text in files.items():
            full = os.path.join(a.out, path)
            os.makedirs(os.path.dirname(full), exist_ok=True)
            with open(full, 'w') as f:
                f.write(text)
        print('%d files in %s; check them level by level:' % (len(files), a.out))
        for lv in levels:
            print('  ' + ' '.join(lv) if len(lv) <= 4 else '  %s … %s (%d files, any order)' % (lv[0], lv[-1], len(lv)))
    else:
        with open(a.out, 'w') as f:
            f.write(ml.lift(only=only))
    summary(ml, a)


def cmd_check(argv):
    from . import check as C
    ap = argparse.ArgumentParser(prog='wasm2lean check',
                                 description='Lift a .wasm module and have Lean check every certificate')
    common(ap)
    ap.add_argument('-d', '--dir', default=None, help='where to write the Lean files (default: lean/Generated)')
    ap.add_argument('-j', '--jobs', type=int, default=max(1, min(4, (os.cpu_count() or 2) - 1)),
                    help='Lean processes in parallel')
    ap.add_argument('--timeout', type=int, default=0, help='seconds (default: none)')
    a = ap.parse_args(argv)
    ml, only = load(a)
    out = a.dir or os.path.join(C.LEAN_DIR, 'Generated')
    out = os.path.abspath(out)
    ck = C.check(ml, out, jobs=a.jobs, timeout=a.timeout or None, split=a.split, only=only)
    summary(ml, a)
    bad_funcs, decode_ok, other = C.classify(ck['bad'])
    au = ck['audit']
    print('%d Lean files (%d bytes) in %s' % (len(ck['files']), ck['lean_bytes'], out))
    print('checked in %.1f s (%.1f CPU-seconds, largest process %.0f MB)' % (ck['wall'], ck['cpu'], ck['rss_mb']))
    print('decode certificate: %s' % ('accepted by the kernel' if decode_ok and not ck['timed_out'] else 'NOT accepted'))
    nf = len(ml.report['functions'])
    print('equations: %d of %d functions fully accepted' % (nf - len(bad_funcs), nf))
    if au:
        print('audit: %d theorems; axioms of the equations: %s; of the decode certificate: %s' % (
            au['theorems'], ', '.join(sorted(au['axioms'])) or 'none', ', '.join(sorted(au['decode_axioms'])) or 'none'))
    else:
        print('audit: missing')
    ok = ck['ok'] and not ck['bad'] and C.audit_clean(au)
    if not ok:
        for line in ck['out'].split('\n'):
            if 'error' in line:
                print('  ' + line[:300])
                break
    print('RESULT: %s' % ('certified' if ok else 'NOT certified'))
    sys.exit(0 if ok else 1)


def cmd_link(argv):
    from . import link
    return link.main(argv)


COMMANDS = {'lift': cmd_lift, 'check': cmd_check, 'link': cmd_link}


def main():
    argv = sys.argv[1:]
    if argv and argv[0] in COMMANDS:
        return COMMANDS[argv[0]](argv[1:])
    if not argv or argv[0] in ('-h', '--help'):
        print(__doc__)
        return
    return cmd_lift(argv)


if __name__ == '__main__':
    sys.exit(main())
