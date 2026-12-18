"""wasm2lean command line.

  python3 -m wasm2lean module.wasm -o Module.lean [-n Namespace]
                       [--func NAME_OR_INDEX ...] [--no-callees]
                       [--strip-custom | --keep-custom] [--report report.json]
"""
import sys, json, argparse, re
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


def main():
    ap = argparse.ArgumentParser(prog='wasm2lean', description='Lift a .wasm module to certified Lean 4 summaries')
    ap.add_argument('wasm')
    ap.add_argument('-o', '--out', required=True, help='output .lean file')
    ap.add_argument('-n', '--name', help='Lean namespace (default: derived from the file name)')
    ap.add_argument('--func', action='append', default=[],
                    help='lift only this function (export name, name-section name or index); repeatable')
    ap.add_argument('--no-callees', action='store_true', help='with --func: do not lift the functions it calls')
    g = ap.add_mutually_exclusive_group()
    g.add_argument('--strip-custom', action='store_true', help='certify the module without its custom sections')
    g.add_argument('--keep-custom', action='store_true', help='certify the file byte for byte, whatever its size')
    ap.add_argument('--report', help='write a JSON report here')
    a = ap.parse_args()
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
    src = ml.lift(only=only)
    open(a.out, 'w').write(src)
    if a.report:
        json.dump(ml.report, open(a.report, 'w'), indent=1)
    rep = ml.report
    partial = [k for k, v in rep['functions'].items() if v['partial']]
    print('namespace %s: %d functions lifted (%d reach an instruction without semantics), %d skipped, %d equations'
          % (name, len(rep['functions']), len(partial), len(rep['skipped']), rep['equations']))
    for k, why in rep['skipped'].items():
        print('  skipped f%s: %s' % (k, why))
    if rep['stripped_custom']:
        print('  note: certificate covers the module without its custom sections (%d bytes)' % rep['certified_bytes'])


if __name__ == '__main__':
    main()
