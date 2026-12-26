#!/usr/bin/env python3
"""Search for a certificate on every open pair of a cohort, and have Lean check each one.

    python3 -m bench.campaign8.sweep --cohort dev --kinds looping --shard 0/8

The rows come from the frozen reports. A row counts as proved only when Lean accepted its file,
its theorem `agree` was audited, and the audit names no axiom outside the three standard ones.
Every row prints one line `W3ROW {json}`; `bench/campaign8/collect.py` recounts them.
"""
import argparse
import collections
from hashlib import sha256
import json
import multiprocessing
import os
from pathlib import Path
import re
import signal
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
sys.setrecursionlimit(20000)
from bench.campaign8 import emit, frames, search, step  # noqa: E402
from wasm2lean import check  # noqa: E402
from wasm2lean.lift import ModuleLifter  # noqa: E402
from wasm2lean.wasmparse import parse  # noqa: E402

BENCH = ROOT / 'bench'
REPORTS = {'orig': 'full-50593723134-props-%s', 'rust': 'c2-H-rust-props-%s'}
MANIFESTS = {'orig': 'manifest.json', 'rust': 'tracks/rust/manifest.json'}
AXIOMS = re.compile(r"'([\w.]+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)")


def exported(m, label):
    x = [i for n, k, i in m.exports if k == 0 and n.decode() == label]
    return x[0] if len(x) == 1 else None


def namespace(key):
    return 'M_' + re.sub(r'\W', '_', key.replace('/', '__'))


def load(source, split):
    report = json.loads((BENCH / 'results' / (REPORTS[source] % split) / 'results.json').read_text())
    pins = {k: v for s in report.get('shards', []) if isinstance(s, dict) for k, v in s.get('sha256', {}).items()}
    paths = {x['id']: BENCH / x['wasm'] for x in json.loads((BENCH / MANIFESTS[source]).read_text())['modules']
             if x['split'] == split}
    return report, pins, paths


class Alarm(Exception):
    pass


def ring(*_):
    raise search.Budget('time')


def limited(seconds, run):
    signal.signal(signal.SIGALRM, ring)
    signal.setitimer(signal.ITIMER_REAL, 4 * seconds)
    try:
        return run()
    except search.Fail as e:
        return None, None, None, {'any': str(e)}
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)


def rank(key):
    """0 for a build at -O0, 1 for Binaryen's version of one, 2 for the other builds"""
    c = key.rsplit('/', 1)[-1]
    return 0 if c.endswith('-O0') else 1 if c == 'wopt-O3' else 2


def certificate(a, b, mods, label, name, seconds):
    """the strongest class that the search finds: (fields of the row, Lean text)

    S2: both results are equal. S3: equal outside the stack frame of the less optimised build.
    S4: the same, unless the build with overflow checks does not return."""
    why = {}
    P, order, cuts, w = limited(seconds, lambda: search.prove_pair(mods[a], mods[b], *(exported(mods[k].m, label) for k in (a, b)), seconds))
    if P is not None:
        text = emit.theorem(P, order, cuts, namespace(a), namespace(b), name, label)
        if text is not None:
            return dict(cls='S2', mode=P.mode, own_table=P.priv, cuts=len(cuts), pairs=len(order)), text
        w = {P.mode: 'initial globals are not constants'}
    why['S2'] = w
    x, y = sorted((a, b), key=rank)
    debug = x.startswith('rust/') and rank(x) < 2
    for dbg in (False, True)[:1 + debug]:
        P, order, cuts, w = limited(seconds, lambda: frames.prove_frame(
            mods[x], mods[y], *(exported(mods[k].m, label) for k in (x, y)), seconds, dbg=dbg))
        if P is not None:
            text = emit.frame_theorem(P, cuts, namespace(x), namespace(y), name, label)
            if text is not None:
                cls = 'S4' if dbg else 'S3' if P.K or P.mode != 'any' else 'S2'
                return dict(cls=cls, mode=P.mode, own_table=P.priv, cuts=len(cuts), pairs=len(order), frame=P.K, framed=x), text
            w = {P.mode: 'initial globals are not constants'}
        why['S4' if dbg else 'S3'] = w
    return dict(reason=why), None


def lean_file(modules, theorems):
    out = ['import Wasm2Lean', 'import Wasm2Lean.Sim.Frames', 'set_option linter.all false']
    for key, data in sorted(modules.items()):
        out.append(ModuleLifter(data, namespace(key)).lift(only=set()).replace('import Wasm2Lean\n', '', 1))
    out += ['open Wasm2Lean Wasm2Lean.Sim', 'set_option maxRecDepth 1000000', 'set_option maxHeartbeats 5000000']
    return '\n'.join(out + theorems) + '\n'


def audit(output):
    """axioms of each printed theorem"""
    return {n: {a.strip() for a in ax.split(',') if a.strip()} for n, ax in AXIOMS.findall(output)}


def group(source, prog, rows, paths, pins, seconds, timeout, keep):
    data, mods, results, texts, used = {}, {}, [], {}, set()
    for a, b, *_ in rows:
        for k in (a, b):
            if k not in data:
                data[k] = paths[k].read_bytes()
                if k in pins and sha256(data[k]).hexdigest() != pins[k]:
                    raise SystemExit('digest mismatch: ' + k)
                mods[k] = step.Mod(parse(data[k]), k)
    for n, (a, b, label, kind, before) in enumerate(rows):
        r = dict(source=source, a=a, b=b, label=label, kind=kind, before=before, status='open')
        results.append(r)
        t0 = time.time()
        try:
            name = 'P%04d' % n
            row, text = certificate(a, b, mods, label, name, seconds)
            r.update(row)
            if text is not None:
                r.update(chars=len(text), name=name)
                texts[name] = text
                used |= {a, b}
        except (KeyError, IndexError, ValueError, TypeError, RecursionError) as e:
            r['reason'] = {'error': '%s %s' % (type(e).__name__, str(e)[:120])}
        r['search_s'] = round(time.time() - t0, 2)
    if texts:
        text = lean_file({k: data[k] for k in used}, list(texts.values()))
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / 'Pairs.lean'
            path.write_text(text)
            res = check.run_lean([path.name], tmp, check.LIB, timeout=timeout)
        if keep:
            Path(keep).mkdir(parents=True, exist_ok=True)
            (Path(keep) / (re.sub(r'\W', '_', source + '_' + prog) + '.lean')).write_text(text)
        errors = check.decl_errors(text, res['out']) if res['rc'] else set()
        axioms, digest = audit(res['out']), sha256(text.encode()).hexdigest()
        decodes = check.AUDIT_RE.findall(res['out'])
        clean = len(decodes) == len(used) and all(set(map(str.strip, x.split(','))) <= check.STD_AXIOMS for _, *y in decodes for x in y)
        print('FILE', source, prog, 'pairs', len(texts), 'modules', len(used), 'rc', res['rc'], 'timeout', res['timed_out'],
              'wall %.0f rss %.0f' % (res['wall'], res['rss_mb']), 'decodes ok' if clean else 'DECODE AUDIT FAILED', flush=True)
        if res['rc']:
            print(res['out'][:3000], flush=True)
        for r in results:
            if 'name' not in r:
                continue
            names = [n for n in axioms if ('.' + n).endswith('.%s.agree' % r['name'])]
            ok = len(names) == 1 and axioms[names[0]] <= check.STD_AXIOMS and clean and not res['timed_out']
            r.update(status='proved' if ok else 'rejected', file=digest)
            if not ok and errors:
                r['reason'] = {'lean': 'errors in this file'}
    return results


def work(job):
    return group(*job)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--cohort', default='dev', choices=['dev', 'heldout'])
    ap.add_argument('--request', default='', help='a JSON file that names the cohort and the kinds of rows')
    ap.add_argument('--sources', default='orig,rust')
    ap.add_argument('--kinds', default='looping')
    ap.add_argument('--shard', default='0/1')
    ap.add_argument('--programs', default='')
    ap.add_argument('--seconds', type=float, default=6)
    ap.add_argument('--timeout', type=float, default=1500)
    ap.add_argument('--keep', default='')
    ap.add_argument('--workers', type=int, default=1, help='programs to work on at a time')
    ap.add_argument('--stride', type=int, default=1, help='take every n-th program, for a quick look')
    o = ap.parse_args()
    if o.request:
        for key, v in json.loads(Path(o.request).read_text()).items():
            if key in ('cohort', 'kinds'):
                setattr(o, key, v)
    k, n = map(int, o.shard.split('/'))
    groups, info = collections.OrderedDict(), {}
    for source in o.sources.split(','):
        report, pins, paths = load(source, o.cohort)
        info[source] = paths, pins
        for t in report['pairs']:
            for p in t['pairs']:
                if p['kind'] in o.kinds.split(',') and (source == 'rust' or p['kind'] == 'looping'):
                    prog = t['a'].rsplit('/', 1)[0]
                    groups.setdefault((source, prog), []).append((t['a'], t['b'], p['label'], p['kind'], p.get('status')))
    keys = sorted(groups, key=lambda x: (-len(groups[x]), x))[::o.stride]
    if o.programs:
        keys = [x for x in keys if x[1].split('/')[-1] in o.programs.split(',')]
    mine = keys[k::n]
    print('SWEEP', json.dumps(dict(cohort=o.cohort, kinds=o.kinds, shard=o.shard, groups=len(keys),
                                   rows=sum(len(groups[x]) for x in keys), mine=sum(len(groups[x]) for x in mine))), flush=True)
    c = collections.Counter()
    jobs = [(*x, groups[x], *info[x[0]], o.seconds, o.timeout, o.keep) for x in mine]
    with multiprocessing.Pool(o.workers, maxtasksperchild=4) as pool:
        for rows in pool.imap_unordered(work, jobs):
            for r in rows:
                print('W3ROW ' + json.dumps(r, sort_keys=True), flush=True)
                c[r['source'], r['status'], r.get('cls', ''), r.get('mode', '')] += 1
    for key, v in sorted(c.items()):
        print('COUNT', *key, v)


if __name__ == '__main__':
    main()
