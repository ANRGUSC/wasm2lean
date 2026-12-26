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
import multiprocessing.connection
import os
from pathlib import Path
import re
import resource
import signal
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
sys.setrecursionlimit(20000)
from bench.campaign8 import cohort, emit, frames, premise, search, stack, step  # noqa: E402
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


ROW = 45                # seconds for one row, over all classes and modes
GRACE = 30              # after these seconds more, the process of the search is killed
MEMORY = 4 << 30        # bytes for that process
CLOCK = search.Clock


def limited(run):
    try:
        return run()
    except search.Fail as e:
        return None, None, None, {'any': str(e)}
    finally:
        CLOCK.mode = float('inf')


def written(run):
    """the Lean text, or the reason why there is none"""
    try:
        text = run()
        return text, None if text else 'initial globals are not constants'
    except search.Fail as e:
        return None, str(e)


def premises(P, mods, own, calls=False):
    """a few concrete runs: do any of them meet the premises about the stack?"""
    if not P.K and not calls:
        return None
    A, B = mods
    return dict(zip(('runs', 'met', 'laps'), premise.meets(A, B, *P.root, P.K, own, calls, getattr(P, 'rb', False), P.mode == 'any')))


EMPTY = 'no run meets the premises'


def empty(runs):
    """runs finished, and none met the premises: the theorem may say nothing, so the row does not count"""
    return bool(runs) and runs['runs'] > 0 and runs['met'] == 0


def rank(key):
    """0 for a build at -O0, 1 for Binaryen's version of one, 2 for the other builds"""
    c = key.rsplit('/', 1)[-1]
    return 0 if c.endswith('-O0') else 1 if c == 'wopt-O3' else 2


def certificate(a, b, mods, label, name, seconds):
    """the strongest class that the search finds: (fields of the row, Lean text)

    S2: both results are equal. S3: equal outside the stack frame of the less optimised build.
    S4: the same, unless the build with overflow checks does not return."""
    why = {}
    CLOCK.row = time.time() + ROW

    def found():
        CLOCK.row = time.time() + 15        # to write the certificate down and to test its premises
    P, order, cuts, w = limited(lambda: search.prove_pair(mods[a], mods[b], *(exported(mods[k].m, label) for k in (a, b)), seconds))
    if P is not None:
        found()
        text, no = written(lambda: emit.theorem(P, order, cuts, namespace(a), namespace(b), name, label))
        if no is None:
            return dict(cls='S2', mode=P.mode, own_table=P.priv, cuts=len(cuts), pairs=len(order)), text
        w = {P.mode: no}
    why['S2'] = w
    x, y = sorted((a, b), key=rank)
    debug = x.startswith('rust/') and rank(x) < 2
    f, g = (exported(mods[k].m, label) for k in (x, y))
    for dbg in (False, True)[:1 + debug]:
        cls = 'S4' if dbg else 'S3'
        P, order, cuts, w = limited(lambda: frames.prove_frame(mods[x], mods[y], f, g, seconds, dbg=dbg))
        if P is not None:
            found()
            text, no = written(lambda: emit.frame_theorem(P, cuts, namespace(x), namespace(y), name, label))
            runs = None if no else premises(P, (mods[x], mods[y]), (None, ()))
            if no is None and not empty(runs):
                cls = cls if dbg or P.K or P.mode != 'any' else 'S2'
                return dict(cls=cls, mode=P.mode, own_table=P.priv, cuts=len(cuts), pairs=len(order), frame=P.K, framed=x, premises=runs), text
            w = {P.mode: no or EMPTY}
        why[cls] = w
        P, order, cuts, w = limited(lambda: stack.prove_stack(mods[x], mods[y], f, g, seconds, dbg=dbg))
        if P is not None:
            found()
            text, no = written(lambda: emit.stack_theorem(P, order, cuts, namespace(x), namespace(y), name, label))
            runs = None if no else premises(P, (mods[x], mods[y]), P.own, len(order) > 1)
            if no is None and not empty(runs):
                return dict(cls=cls, mode=P.mode, own_table=P.priv, cuts=len(cuts), pairs=len(order), frame=P.K, framed='both',
                            slots=[len(l) for l in P.lay], calls=len(order) - 1, stack_room=1 + P.rb if len(order) > 1 else 0, premises=runs), text
            w = {P.mode: no or EMPTY}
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


def search_rows(pipe, rows, mods, seconds, first):
    """in a process of its own: search the rows from number `first` on, and send each result"""
    signal.signal(signal.SIGALRM, CLOCK.ring)
    resource.setrlimit(resource.RLIMIT_AS, (MEMORY, MEMORY))
    for n, (a, b, label, *_) in list(enumerate(rows))[first:]:
        t0, text = time.time(), None
        # the timer repeats, so an alarm that lands where nothing can stop is not the last one
        signal.setitimer(signal.ITIMER_REAL, 0.5, 0.5)
        try:
            row, text = certificate(a, b, mods, label, 'P%04d' % n, seconds)
        except search.Stop:
            row = {'reason': {'row': 'time'}}
        except search.Fail as e:
            row = {'reason': {'row': str(e)}}
        except MemoryError:
            row = {'reason': {'row': 'memory'}}
        except (KeyError, IndexError, ValueError, TypeError, AttributeError, RecursionError) as e:
            row = {'reason': {'error': '%s %s' % (type(e).__name__, str(e)[:120])}}
        finally:
            signal.setitimer(signal.ITIMER_REAL, 0)
        search.restart()
        pipe.send((n, dict(row, search_s=round(time.time() - t0, 2)), text))
    pipe.close()


def searched(rows, mods, seconds, target=search_rows, limit=ROW + GRACE):
    """the results of `search_rows`. A process that is silent for too long is killed; its row is
    reported as `time`, and a new process goes on with the next one"""
    out = {}
    while len(out) < len(rows):
        here, there = multiprocessing.Pipe(duplex=False)
        p = multiprocessing.Process(target=target, args=(there, rows, mods, seconds, len(out)), daemon=True)
        p.start()
        there.close()
        why = None
        while len(out) < len(rows) and why is None:
            try:
                if here.poll(limit):
                    n, row, text = here.recv()
                    out[n] = row, text
                else:
                    why = 'time'
            except EOFError:
                why = 'the search stopped'
        p.kill()
        p.join()
        here.close()
        if why:
            print('KILLED', *rows[len(out)][:3], why, flush=True)
            out[len(out)] = {'reason': {'row': why}, 'search_s': limit}, None
    return out


def group(source, prog, rows, paths, seconds, timeout, keep):
    data, mods, results, texts = {}, {}, [], {}
    for a, b, *_ in rows:
        for k in (a, b):
            if k not in data:
                data[k] = paths[k].read_bytes()
                mods[k] = step.Mod(parse(data[k]), k)
    got = searched(rows, mods, seconds)
    for n, (a, b, label, kind, before) in enumerate(rows):
        row, text = got[n]
        r = dict(source=source, a=a, b=b, label=label, kind=kind, before=before, status='open', **row)
        results.append(r)
        if text is not None:
            r.update(chars=len(text), name='P%04d' % n)
            texts[r['name']] = text
    for k, x in sorted(data.items()):
        print('MODULE', k, sha256(x).hexdigest(), flush=True)
    named = {r['name']: r for r in results if 'name' in r}
    if not timeout:
        for r in named.values():
            r['status'] = 'found'
        return results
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


def work(pipe, job):
    pipe.send(group(*job))
    pipe.close()


def programs(jobs, workers):
    """the rows of each program, as they come; a program whose process dies still reports its rows, as open"""
    jobs, running = list(jobs), {}
    while jobs or running:
        while jobs and len(running) < workers:
            job = jobs.pop(0)
            here, there = multiprocessing.Pipe(duplex=False)
            p = multiprocessing.Process(target=work, args=(there, job))
            p.start()
            there.close()
            running[here] = p, job
        for here in multiprocessing.connection.wait(list(running)):
            p, (source, prog, rows, paths, *_) = running.pop(here)
            try:
                out = here.recv()
            except EOFError:
                print('LOST', source, prog, flush=True)
                for k in sorted({k for r in rows for k in r[:2]}):
                    print('MODULE', k, sha256(paths[k].read_bytes()).hexdigest(), flush=True)
                out = [dict(source=source, a=a, b=b, label=l, kind=k, before=z, status='open', reason={'row': 'the program stopped'})
                       for a, b, l, k, z in rows]
            here.close()
            p.join()
            yield out


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--cohort', default='dev', choices=cohort.COHORTS)
    ap.add_argument('--request', default='', help='a JSON file that names the cohort and the kinds of rows')
    ap.add_argument('--sources', default='orig,rust')
    ap.add_argument('--kinds', default='looping')
    ap.add_argument('--shard', default='0/1')
    ap.add_argument('--programs', default='')
    ap.add_argument('--search-only', action='store_true', help='do not ask Lean: for a look at the search')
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
    for source, prog in mine:
        paths, pins = info[source]
        for k in sorted({k for r in groups[source, prog] for k in r[:2]}):
            if k in pins and sha256(paths[k].read_bytes()).hexdigest() != pins[k]:
                raise SystemExit('digest mismatch: ' + k)
    c = collections.Counter()
    jobs = [(*x, groups[x], info[x[0]][0], o.seconds, 0 if o.search_only else o.timeout, o.keep) for x in mine]
    for rows in programs(jobs, o.workers):
        for r in rows:
            print('W3ROW ' + json.dumps(r, sort_keys=True), flush=True)
            c[r['source'], r['status'], r.get('cls', ''), r.get('mode', '')] += 1
    for key, v in sorted(c.items()):
        print('COUNT', *key, v)


if __name__ == '__main__':
    main()
