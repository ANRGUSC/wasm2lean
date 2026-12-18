#!/usr/bin/env python3
"""Stack-free summaries over a split of the corpus (workstream D).

  python3 bench/props_run.py --split dev [--track T] [--filter RE] [--name RUN] [-j N]

For every module: lift, certify, then ask Lean for the stack-free summary of every
function (wasm2lean/props.py).  A summary counts only if Lean accepted the theorem.
Writes bench/results/<run>/{results.json,summary.txt}.
"""
import argparse, json, os, re, sys, time
from concurrent.futures import ThreadPoolExecutor

ROOT = os.path.dirname(os.path.abspath(__file__))
TOP = os.path.dirname(ROOT)
sys.path.insert(0, TOP)
from wasm2lean.lift import ModuleLifter      # noqa: E402
from wasm2lean import props, check           # noqa: E402

GEN = os.path.join(TOP, 'lean', 'Generated')


def ns_of(mid):
    return 'P_' + re.sub(r'[^A-Za-z0-9]', '_', mid)


def eval_module(mod, timeout):
    data = open(os.path.join(ROOT, mod['wasm']), 'rb').read()
    out = {'id': mod['id'], 'family': mod['family'], 'cfg': mod['cfg'], 'prog': mod['prog'], 'functions': {},
           'frame': {}, 'hyps': {}, 'wall': 0.0, 'error': ''}
    try:
        ml = ModuleLifter(data, ns_of(mod['id']))
        r = props.run_stackfree(ml, GEN, jobs=1, timeout=timeout)
    except Exception as e:      # noqa
        out['error'] = '%s: %s' % (type(e).__name__, e)
        return out
    out['functions'] = {str(k): v for k, v in r['functions'].items()}
    out['frame'] = {str(k): v for k, v in r['frame'].items()}
    out['hyps'] = {str(k): v for k, v in r['hyps'].items()}
    out['wall'] = r['wall']
    out['sp'] = r['sp']
    out['certified'] = bool(r['check']['ok'] and not r['check']['bad'])
    errs = [ln for ln in r['out'].split('\n') if ': error' in ln]
    out['first_error'] = errs[0][:300] if errs else ''
    return out


def summarize(results, label):
    rows = {}
    for r in results:
        key = '%s %s' % (r['family'], r['cfg'])
        d = rows.setdefault(key, {'modules': 0, 'functions': 0, 'stack': 0, 'proved': 0, 'sep': 0, 'notproved': 0,
                                  'stack_proved': 0, 'skip': {}, 'wall': 0.0})
        d['modules'] += 1
        d['wall'] += r['wall']
        for f, st in r['functions'].items():
            d['functions'] += 1
            fr = r['frame'].get(f, 0)
            d['stack'] += fr > 0
            if st.startswith('proved'):
                d['proved'] += 1
                d['sep'] += st != 'proved'
                d['stack_proved'] += fr > 0
            elif st.startswith('skipped: '):
                why = st[9:]
                d['skip'][why] = d['skip'].get(why, 0) + 1
            else:
                d['notproved'] += 1
    lines = ['stack-free summaries: ' + label, '',
             '%-18s %7s %9s %8s %7s %8s %9s  %s' % ('build', 'modules', 'functions', 'summary', 'of it:', 'not', 'frame>0', 'not attempted'),
             '%-18s %7s %9s %8s %7s %8s %9s' % ('', '', '', 'proved', 'sep.', 'proved', 'proved')]
    tot = {'modules': 0, 'functions': 0, 'stack': 0, 'proved': 0, 'sep': 0, 'notproved': 0, 'stack_proved': 0}
    skips = {}
    for key in sorted(rows):
        d = rows[key]
        for k in tot:
            tot[k] += d[k]
        for k, v in d['skip'].items():
            skips[k] = skips.get(k, 0) + v
        lines.append('%-18s %7d %9d %8d %7d %8d %4d/%-4d  %s' % (
            key, d['modules'], d['functions'], d['proved'], d['sep'], d['notproved'], d['stack_proved'], d['stack'],
            ', '.join('%s %d' % kv for kv in sorted(d['skip'].items()))))
    lines.append('%-18s %7d %9d %8d %7d %8d %4d/%-4d  %s' % (
        'all', tot['modules'], tot['functions'], tot['proved'], tot['sep'], tot['notproved'], tot['stack_proved'],
        tot['stack'], ', '.join('%s %d' % kv for kv in sorted(skips.items()))))
    errs = [r for r in results if r['error']]
    for r in errs:
        lines.append('ERROR %s: %s' % (r['id'], r['error'][:200]))
    return '\n'.join(lines)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--split', required=True, choices=['dev', 'heldout', 'ood'])
    ap.add_argument('--track', default=None)
    ap.add_argument('--filter', default=None)
    ap.add_argument('--name', default=None)
    ap.add_argument('-j', type=int, default=2)
    ap.add_argument('--timeout', type=int, default=1200)
    a = ap.parse_args()
    man = json.load(open(os.path.join(ROOT, 'tracks', a.track, 'manifest.json') if a.track else os.path.join(ROOT, 'manifest.json')))
    mods = [m for m in man['modules'] if m['split'] == a.split]
    if a.filter:
        mods = [m for m in mods if re.search(a.filter, m['id'])]
    name = a.name or ('props-' + a.split + '-' + time.strftime('%Y%m%d-%H%M%S'))
    outdir = os.path.join(ROOT, 'results', name)
    os.makedirs(outdir, exist_ok=True)
    os.makedirs(GEN, exist_ok=True)
    if a.split == 'heldout':
        import subprocess
        log = os.path.join(ROOT, 'results', 'HELDOUT_TOUCHES.log')
        rev = subprocess.run(['git', 'rev-parse', 'HEAD'], capture_output=True, text=True, cwd=TOP).stdout.strip()
        dirty = subprocess.run(['git', 'status', '--porcelain', 'wasm2lean', 'lean/Wasm2Lean'], capture_output=True, text=True, cwd=TOP).stdout.strip()
        with open(log, 'a') as f:
            f.write('%s run=%s commit=%s dirty=%s filter=%s modules=%d%s kind=summaries\n' % (
                time.strftime('%Y-%m-%d %H:%M:%S'), name, rev, 'yes' if dirty else 'no', a.filter, len(mods),
                ' track=' + a.track if a.track else ''))
    t0 = time.time()
    done = [0]

    def work(m):
        r = eval_module(m, a.timeout)
        done[0] += 1
        np_ = [f for f, st in r['functions'].items() if st == 'not proved']
        if r['error'] or np_:
            print('[%d/%d] %s  not proved: %s  %s %s' % (done[0], len(mods), r['id'], np_[:6], r['error'][:160],
                                                         r.get('first_error', '')[:200]), flush=True)
        elif done[0] % 20 == 0:
            print('[%d/%d] ... %.0fs' % (done[0], len(mods), time.time() - t0), flush=True)
        return r
    with ThreadPoolExecutor(max_workers=a.j) as ex:
        results = list(ex.map(work, mods))
    text = summarize(results, '%s split%s, run %s' % (a.split, ' of track ' + a.track if a.track else '', name))
    text += '\nwall time: %.0fs' % (time.time() - t0)
    print(text)
    json.dump({'run': name, 'split': a.split, 'track': a.track, 'results': results}, open(os.path.join(outdir, 'results.json'), 'w'), indent=1)
    open(os.path.join(outdir, 'summary.txt'), 'w').write(text + '\n')


if __name__ == '__main__':
    main()
