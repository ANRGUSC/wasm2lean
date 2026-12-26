#!/usr/bin/env python3
"""Check one large Lean export with Nanoda in pieces that fit an ordinary machine.

  python3 bench/nanoda_shards.py check EXPORT OUT [--part I/N] [--jobs J] [--shards S]
  python3 bench/nanoda_shards.py finish EXPORT NAMESPACE RESULT.json [RESULT.json ...]

`check` cuts EXPORT into shards (bench/split_export.py), has each one verified against
EXPORT (bench/verify_shards.py) and then checked by the unmodified `nanoda_bin`. The
only axioms Nanoda is allowed in a shard are Lean's three standard ones and the theorems
the verifier found to be stated there without proof. A shard that goes over its time or
memory limit is cut into smaller ones; a single declaration that still does not fit is
checked alone at the end, with the whole machine. With --part, only every N-th shard is
done, so that N machines can share the work.

`finish` reads EXPORT again and requires that the accepted shards of all parts together
check every declaration of it. docs/ADOPTION.md has the argument why that is enough.
"""
import argparse
import gc
import json
import multiprocessing
import multiprocessing.connection
from pathlib import Path
import signal
import sys
from tempfile import TemporaryDirectory
import time

if __package__ in (None, ''):
    sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from bench import nanoda, split_export, verify_shards  # noqa: E402

SHARDS = 768                                # small ones: Nanoda needs seconds and little memory for most
JOBS = 4
LIMITS = dict(rss_limit_mib=2700, timeout=1500)
ALONE = dict(rss_limit_mib=14000, timeout=4 * 3600)
EXPORT = INDEX = OUT = None                 # shared with the forked workers


def replay(lo, hi, keep, limits):
    """Write, verify and check one shard. Only a verified file reaches Nanoda."""
    t0 = time.time()
    with TemporaryDirectory(dir=OUT) as tmp:
        path = Path(tmp) / 'shard.export'
        EXPORT.write(range(lo, hi), path, (lambda d: True) if keep else (lambda d: False))
        t1 = time.time()
        verdict = verify_shards.check(INDEX, path)
        assumed = verdict.pop('assumed')
        t2 = time.time()
        row = nanoda.check_export(path, dict(module='shard', sharded=True, export_bytes=path.stat().st_size),
                                  1, tmp, stack_mib=4096, progress_seconds=600, assumed=assumed, **limits)
    row.update(range=[lo, hi], keep_proofs=keep, **{k: v for k, v in verdict.items() if k != 'declarations'},
               verified_declarations=verdict['declarations'],
               t_split=round(t1 - t0, 1), t_verify=round(t2 - t1, 1))
    if row['ok'] and row['declarations'] != verdict['declarations']:
        row.update(ok=False, error='Nanoda reported a different number of declarations')
    return row


def deliver(pipe, *task):
    """In a worker process. If it fails, the pipe closes without a result."""
    pipe.send(replay(*task))
    pipe.close()


def pieces(lo, hi, count):
    """Cut a range of several declarations that did not fit into 2 to `count` ranges, by size."""
    cost = [EXPORT.weight[i] + 200 for i in range(lo, hi)]
    out, acc = [lo], 0
    for i, c in enumerate(cost[:-1]):
        acc += c
        if acc * count >= sum(cost) * len(out) and len(out) < count:
            out.append(lo + i + 1)
    if len(out) == 1:                       # nearly all the size is in the last declaration
        out.append(hi - 1)
    return list(zip(out, out[1:] + [hi]))


def describe(row):
    lo, hi = row['range']
    state = 'ok' if row['ok'] else row.get('stopped') or 'refused'
    if 't_check' not in row:
        return f'{lo}-{hi} {state}: the worker was killed'
    return (f"{lo}-{hi} {state}: {row['verified_declarations']} declarations, {row['stubs']} assumed, "
            f"{row['expressions']} expressions, {row['export_bytes'] >> 20} MiB; split {row['t_split']} s, "
            f"verify {row['t_verify']} s, Nanoda {row['t_check']} s, peak {row.get('peak_mib', 0)} MiB"
            + (' (all proofs kept)' if row['keep_proofs'] else ''))


def load(path):
    global EXPORT, INDEX
    t0 = time.time()
    EXPORT = split_export.Export(path)
    t1 = time.time()
    INDEX = verify_shards.Index(path)
    print(f'{len(INDEX.decls)} declarations, {INDEX.expressions} expressions, sha256 {INDEX.sha256}; '
          f'read in {t1 - t0:.0f} s, hashed in {time.time() - t1:.0f} s', flush=True)


def check(path, out, part, jobs=JOBS, shards=SHARDS, only=None, limits=LIMITS, last=ALONE):
    """Returns (accepted rows, failed rows)."""
    global OUT
    load(path)
    OUT = out
    ranges = EXPORT.plan(shards)
    if only:
        ranges = [r for r in ranges if r[1] > only[0] and r[0] < only[1]]
    todo = [(lo, hi, False) for lo, hi in ranges[part[0] - 1::part[1]]]
    accepted, failed, alone = [], [], []
    context = multiprocessing.get_context('fork')
    gc.collect()
    gc.freeze()                             # keep the tables shared with the workers

    def round_(tasks, limits, jobs):
        """At most `jobs` shards at a time. `settle` may answer a result with more tasks.

        This process has a single thread, so forking a worker for each task is safe."""
        waiting, running = list(reversed(tasks)), {}
        while waiting or running:
            while waiting and len(running) < jobs:
                receive, send = context.Pipe(duplex=False)
                task = waiting.pop()
                worker = context.Process(target=deliver, args=(send, *task, limits))
                worker.start()
                send.close()
                running[receive] = worker, task
            for receive in multiprocessing.connection.wait(running):
                worker, (lo, hi, keep) = running.pop(receive)
                try:
                    row = receive.recv()
                except EOFError:
                    row = None
                worker.join()
                receive.close()
                if row is None:
                    if worker.exitcode != -signal.SIGKILL:
                        raise RuntimeError(f'the worker for shard {lo}-{hi} failed')
                    # The system ran out of memory. That is a limit like the others.
                    row = dict(range=[lo, hi], keep_proofs=keep, ok=False, stopped='memory')
                print(describe(row), flush=True)
                waiting.extend(reversed(settle(row)))

    def settle(row):
        lo, hi = row['range']
        if row['ok']:
            accepted.append(row)
            return []
        if not row.get('stopped'):
            print(row.get('error') or row['output'][-400:], flush=True)
        if hi - lo > 1:
            return [(a, b, False) for a, b in pieces(lo, hi, 4)]
        print(f'  single {EXPORT.decls[lo][0]} {EXPORT.title(lo)} ({EXPORT.weight[lo]} new expressions)', flush=True)
        if not row.get('stopped') and not row['keep_proofs']:
            return [(lo, hi, True)]         # its check may need to unfold a theorem
        alone.append((lo, hi, row['keep_proofs']))
        return []

    round_(todo, limits, jobs)
    todo = alone[:]
    alone.clear()
    if todo:
        print(f'{len(todo)} declarations need a machine of their own', flush=True)
        if last['timeout'] > 0:
            round_(todo, last, 1)
        else:
            alone.extend(todo)
        failed = [EXPORT.title(lo) for lo, _, _ in alone]
    return accepted, failed


def finish(index, rows, namespace):
    """One verdict from the accepted shards. Raises unless every declaration was checked."""
    for row in rows:
        if not (row.get('ok') is True and type(row.get('rc')) is int and row['rc'] == 0 and 'stopped' not in row
                and type(row.get('declarations')) is int
                and row['declarations'] == row.get('verified_declarations')):
            raise ValueError(f"shard {row.get('range')} was not accepted")
    records = verify_shards.cover(index, rows)
    keep = ('range', 'shard_sha256', 'export_bytes', 'declarations', 'stubs', 'rc', 'ok', 't_check')
    return dict(module=namespace, ok=True, rc=0, sharded=True, export_sha256=index.sha256,
                declarations=sum(d['size'] for d in index.decls), records=records,
                namespace_theorems={namespace: index.theorems(namespace)},
                shards=[{k: row[k] for k in keep} for row in sorted(rows, key=lambda r: r['range'])])


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = parser.add_subparsers(dest='mode', required=True)
    one = sub.add_parser('check')
    one.add_argument('export', type=Path)
    one.add_argument('out', type=Path)
    one.add_argument('--part', default='1/1')
    one.add_argument('--jobs', type=int, default=JOBS)
    one.add_argument('--shards', type=int, default=SHARDS)
    one.add_argument('--only', help='LO-HI, for investigating a part of the export')
    one.add_argument('--timeout', type=int, default=LIMITS['timeout'], help='seconds for each shard')
    one.add_argument('--last-timeout', type=int, default=ALONE['timeout'],
                     help='seconds for a declaration that needs the whole machine (0: do not try)')
    end = sub.add_parser('finish')
    end.add_argument('export', type=Path)
    end.add_argument('namespace', help='count the theorems of this namespace')
    end.add_argument('results', type=Path, nargs='+')
    args = parser.parse_args()
    if args.mode == 'finish':
        rows = [row for f in args.results for row in json.loads(f.read_text())]
        done = finish(verify_shards.Index(args.export), rows, args.namespace)
        print(f"{len(done['shards'])} shards check all {done['declarations']} declarations {done['records']}")
        return
    part = tuple(int(x) for x in args.part.split('/'))
    if not 1 <= part[0] <= part[1]:
        parser.error('--part must be I/N with 1 <= I <= N')
    args.out.mkdir(parents=True, exist_ok=True)
    only = tuple(int(x) for x in args.only.split('-')) if args.only else None
    accepted, failed = check(args.export, args.out.resolve(), part, args.jobs, args.shards, only,
                             dict(LIMITS, timeout=args.timeout), dict(ALONE, timeout=args.last_timeout))
    (args.out / f'shards-{part[0]}.json').write_text(json.dumps(accepted))
    print(f'{len(accepted)} shards accepted, {len(failed)} declarations not checked {failed[:20]}')
    sys.exit(1 if failed else 0)


if __name__ == '__main__':
    main()
