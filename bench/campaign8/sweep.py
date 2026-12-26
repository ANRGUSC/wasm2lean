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
from bench.campaign8 import cohort, emit, frames, search, stack, step  # noqa: E402
from wasm2lean import check  # noqa: E402
from wasm2lean.lift import ModuleLifter  # noqa: E402
from wasm2lean.wasmparse import parse  # noqa: E402

BENCH = ROOT / 'bench'
AXIOMS = re.compile(r"'([\w.]+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)")


def exported(m, label):
    x = [i for n, k, i in m.exports if k == 0 and n.decode() == label]
    return x[0] if len(x) == 1 else None


def namespace(key):
    return 'M_' + re.sub(r'\W', '_', key.replace('/', '__'))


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
    f, g = (exported(mods[k].m, label) for k in (x, y))
    for dbg in (False, True)[:1 + debug]:
        cls = 'S4' if dbg else 'S3'
        P, order, cuts, w = limited(seconds, lambda: frames.prove_frame(mods[x], mods[y], f, g, seconds, dbg=dbg))
        if P is not None:
            text = emit.frame_theorem(P, cuts, namespace(x), namespace(y), name, label)
            if text is not None:
                cls = cls if dbg or P.K or P.mode != 'any' else 'S2'
                return dict(cls=cls, mode=P.mode, own_table=P.priv, cuts=len(cuts), pairs=len(order), frame=P.K, framed=x), text
            w = {P.mode: 'initial globals are not constants'}
        why[cls] = w
        P, order, cuts, w = limited(seconds, lambda: stack.prove_stack(mods[x], mods[y], f, g, seconds, dbg=dbg))
        if P is not None:
            text = emit.stack_theorem(P, order, cuts, namespace(x), namespace(y), name, label)
            if text is not None:
                return dict(cls=cls, mode=P.mode, own_table=P.priv, cuts=len(cuts), pairs=len(order), frame=P.K, framed='both',
                            slots=[len(l) for l in P.lay], calls=len(order) - 1, stack_room=1 + P.rb if len(order) > 1 else 0), text
            w = {P.mode: 'initial globals are not constants'}
        why[cls + ' both'] = w
    return dict(reason=why), None


def lean_file(modules, theorems):
    out = ['import Wasm2Lean', 'import Wasm2Lean.Sim.Stack', 'set_option linter.all false']
    for key, data in sorted(modules.items()):
        out.append(ModuleLifter(data, namespace(key)).lift(only=set()).replace('import Wasm2Lean\n', '', 1))
    out += ['open Wasm2Lean Wasm2Lean.Sim', 'set_option maxRecDepth 1000000', 'set_option maxHeartbeats 5000000']
    return '\n'.join(out + theorems) + '\n'


def audit(output):
    """axioms of each printed theorem"""
    return {n: {a.strip() for a in ax.split(',') if a.strip()} for n, ax in AXIOMS.findall(output)}


def group(source, prog, rows, paths, pins, seconds, timeout, keep):
    data, mods, results, texts = {}, {}, [], {}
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
        except (KeyError, IndexError, ValueError, TypeError, RecursionError) as e:
            r['reason'] = {'error': '%s %s' % (type(e).__name__, str(e)[:120])}
        r['search_s'] = round(time.time() - t0, 2)
    for k, x in sorted(data.items()):
        print('MODULE', k, sha256(x).hexdigest(), flush=True)
    named = {r['name']: r for r in results if 'name' in r}
    # a file counts only if Lean accepts all of it; the certificates that it refuses are taken out once
    for _ in range(2):
        if not texts:
            break
        used = {k for n in texts for k in (named[n]['a'], named[n]['b'])}
        ok, text = accept(source, prog, texts, {k: data[k] for k in used}, timeout, keep)
        good = set(texts) if ok is None else ok
        for n in list(texts):
            if n not in good:
                named[n].update(status='rejected', reason={'lean': 'not accepted'})
                del texts[n]
        if ok is None:
            for n in texts:
                named[n].update(status='proved', file=sha256(text.encode()).hexdigest())
            texts = {}
    for n in texts:
        named[n].update(status='rejected', reason={'lean': 'the file was not accepted'})
    return results


def accept(source, prog, texts, modules, timeout, keep):
    """None if Lean accepts the whole file, or else the names of the certificates without an error"""
    text = lean_file(modules, list(texts.values()))
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / 'Pairs.lean'
        path.write_text(text)
        res = check.run_lean([path.name], tmp, check.LIB, timeout=timeout)
    if keep:
        Path(keep).mkdir(parents=True, exist_ok=True)
        (Path(keep) / (re.sub(r'\W', '_', source + '_' + prog) + '.lean')).write_text(text)
    axioms, decodes = audit(res['out']), check.AUDIT_RE.findall(res['out'])
    clean = len(decodes) == len(modules) and all(set(map(str.strip, x.split(','))) <= check.STD_AXIOMS for _, *y in decodes for x in y)
    good = {n for n in texts if all(
        [axioms[x] <= check.STD_AXIOMS for x in axioms if ('.' + x).endswith('.%s.%s' % (n, y))] == [True] for y in ('agree', 'decoded'))}
    print('FILE', source, prog, 'pairs', len(texts), 'accepted', len(good), 'modules', len(modules), 'rc', res['rc'], 'timeout', res['timed_out'],
          'wall %.0f rss %.0f' % (res['wall'], res['rss_mb']), 'decodes ok' if clean else 'DECODE AUDIT FAILED', flush=True)
    if res['rc']:
        print(res['out'][:3000], flush=True)
    if not clean:
        return set(), text
    return None if res['rc'] == 0 and not res['timed_out'] and len(good) == len(texts) else good, text


def work(job):
    return group(*job)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--cohort', default='dev', choices=cohort.COHORTS)
    ap.add_argument('--request', default='', help='a JSON file that names the cohort and the kinds of rows')
    ap.add_argument('--sources', default='orig,rust')
    ap.add_argument('--kinds', default='looping')
    ap.add_argument('--shard', default='0/1')
    ap.add_argument('--programs', default='')
    ap.add_argument('--seconds', type=float, default=6)
    ap.add_argument('--timeout', type=float, default=1500)
    ap.add_argument('--pins', help='another pin file in place of the one of holdout8, for a test')
    ap.add_argument('--builds', help='the binaries that go with --pins')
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
        rows, pins, paths = cohort.load(source, o.cohort, o.pins, o.builds)
        info[source] = paths, pins
        for r in rows:
            if r[3] in o.kinds.split(','):
                groups.setdefault((source, r[0].rsplit('/', 1)[0]), []).append(r)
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
