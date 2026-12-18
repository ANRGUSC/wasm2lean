import sys, json, argparse, re
from .lift import ModuleLifter


def main():
    ap = argparse.ArgumentParser(prog='wasm2lean', description='Lift a .wasm module to certified Lean 4 summaries')
    ap.add_argument('wasm')
    ap.add_argument('-o', '--out', required=True, help='output .lean file')
    ap.add_argument('-n', '--name', help='Lean namespace (default: derived from file name)')
    ap.add_argument('--report', help='write a JSON report here')
    a = ap.parse_args()
    data = open(a.wasm, 'rb').read()
    name = a.name or re.sub(r'[^A-Za-z0-9_]', '_', a.wasm.split('/')[-1].rsplit('.', 1)[0])
    if not name[0].isalpha():
        name = 'M_' + name
    name = name[0].upper() + name[1:]
    ml = ModuleLifter(data, name)
    src = ml.lift()
    open(a.out, 'w').write(src)
    if a.report:
        json.dump(ml.report, open(a.report, 'w'), indent=1)
    print(json.dumps({'namespace': name, 'equations': ml.report['equations'],
                      'skipped': ml.report['skipped']}))


if __name__ == '__main__':
    main()
