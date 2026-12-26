#!/usr/bin/env python3
"""Random programs of file-system calls: the WASI model against Node and wasmtime.

  python3 bench/wasi_fuzz.py [--programs 300] [--calls 40] [--seed 1] [--name RUN] [-j 4] [--show 5]

Every program makes a sequence of random calls on a handful of names below the preopened
directory (create, open, read, write, seek, close, resize, rename, link, symbolic link,
unlink, make and remove directories, status, times) and records for each call the error
number and what it returned.  The record is written to standard output at the end; the
files left behind are compared too.

Reference runtimes differ from each other in places (docs/WASI_SEMANTICS.md).  After a call
on which they differ their files may differ as well, so the programs are read like this:

  common     the calls before the first one on which Node and wasmtime differ: here the
             model has to give the answer they both give
  wasmtime   the calls before the first one on which the model and wasmtime differ; they may
             only differ at a path that ends with a slash, where wasmtime does not do what
             Linux does (it removes no directory `d/`, but finds a file under `a/`)

The exit status is 1 when the model misses a common call, or differs from wasmtime elsewhere.
"""
import argparse, json, os, random, subprocess, sys, tempfile, time
from collections import Counter
from concurrent.futures import ThreadPoolExecutor

ROOT = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, ROOT)
import live                                                          # noqa: E402
import wasi                                                          # noqa: E402

REC = 32                     # bytes recorded per call: the error number, then what it returned
NAMES = ['a', 'b', 'c', 'd', 'd/a', 'd/b', 'd/e', 'd/e/a', 'c/a', 'a/b', 'd/', 'a/', './b', 'd/./a', 'd//b', 'd/../a', 'd/e/../b', '.', '..', '../a']
WEIGHTS = [80, 80, 80, 80, 60, 60, 50, 40, 40, 30, 20, 20, 10, 10, 10, 10, 4, 10, 2, 2]
SLOTS = 4                    # descriptors a program keeps
# uvwasi opens a file for writing when any right that needs it is asked for, so those go together
RIGHTS = sum(1 << b for b in (2, 3, 4, 5, 7, 21, 23, 27))
WRITE_RIGHTS = sum(1 << b for b in (0, 6, 8, 22))
DIR_RIGHTS = sum(1 << b for b in (9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 23, 24, 25, 26))

IMPORTS = {
    'path_open': 'i32 i32 i32 i32 i32 i64 i64 i32 i32', 'fd_close': 'i32', 'fd_read': 'i32 i32 i32 i32', 'fd_write': 'i32 i32 i32 i32',
    'fd_seek': 'i32 i64 i32 i32', 'fd_filestat_get': 'i32 i32', 'path_filestat_get': 'i32 i32 i32 i32 i32',
    'fd_filestat_set_size': 'i32 i64', 'fd_filestat_set_times': 'i32 i64 i64 i32', 'path_filestat_set_times': 'i32 i32 i32 i32 i64 i64 i32',
    'path_create_directory': 'i32 i32 i32', 'path_remove_directory': 'i32 i32 i32', 'path_unlink_file': 'i32 i32 i32',
    'path_rename': 'i32 i32 i32 i32 i32 i32', 'path_link': 'i32 i32 i32 i32 i32 i32 i32', 'path_symlink': 'i32 i32 i32 i32 i32',
    'path_readlink': 'i32 i32 i32 i32 i32 i32',
}
OUT, STAT, IOV, SLOT, STR = 8192, 256, 128, 64, 1024      # addresses


def program(rng, ncalls):
    strings, data = {}, []

    def s(text):
        if text not in strings:
            strings[text] = (STR + sum(len(x) for x in data), len(text))
            data.append(text)
        return '(i32.const %d) (i32.const %d)' % strings[text]

    name = lambda: rng.choices(NAMES, WEIGHTS)[0]
    slot = lambda: '(i32.load (i32.const %d))' % (SLOT + 4 * rng.randrange(SLOTS))
    c = lambda n: '(i32.const %d)' % n
    q = lambda n: '(i64.const %d)' % n
    body, log = [], []
    stat = ['(call $stat)']
    for i in range(ncalls):
        op = rng.choices(['open', 'close', 'read', 'write', 'seek', 'fstat', 'stat', 'resize', 'fdtimes', 'times', 'mkdir', 'rmdir', 'unlink',
                          'rename', 'link', 'symlink', 'readlink'],
                         [14, 3, 5, 8, 3, 4, 9, 2, 1, 2, 8, 4, 6, 9, 6, 7, 4])[0]
        after = []
        if op == 'open':
            n, fl, of = name(), rng.randrange(2), rng.choice([0, 0, 1, 1, 1, 5, 8, 9, 2, 2])
            rd, wr = (1, 0) if of & 2 else (1, 1) if of or rng.randrange(8) else rng.choice([(1, 0), (0, 1)])
            r = (DIR_RIGHTS if of & 2 else RIGHTS) | rd << 1 | (WRITE_RIGHTS if wr else 0)
            app = rng.randrange(4) == 0
            call = 'path_open', [c(3), c(fl), s(n), c(of), q(r), q(RIGHTS | WRITE_RIGHTS | DIR_RIGHTS | 2), c(int(app)), c(SLOT + 4 * rng.randrange(SLOTS))]
            what = 'open %s follow=%d oflags=%d read=%d write=%d append=%d' % (n, fl, of, rd, wr, app)
        elif op == 'close':
            k = SLOT + 4 * rng.randrange(SLOTS)       # a closed number is not used again: which free number the next open gives differs
            call, what = ('fd_close', ['(i32.load (i32.const %d))' % k]), 'close'
            after = ['(i32.store (i32.const %d) (i32.const 99))' % k]
        elif op in ('read', 'write'):
            ln = rng.randrange(1, 9)
            body.append('(i32.store (i32.const %d) (i32.const %d)) (i32.store (i32.const %d) (i32.const %d))' % (
                IOV, STAT + 8 if op == 'read' else STR - 64 + rng.randrange(20), IOV + 4, ln))
            if op == 'read':
                body.append('(memory.fill (i32.const %d) (i32.const 0) (i32.const 16))' % STAT)
                after = ['(memory.copy (i32.add (global.get $o) (i32.const 1)) (i32.const %d) (i32.const 16))' % STAT]
            else:
                after = ['(i32.store (i32.add (global.get $o) (i32.const 1)) (i32.load (i32.const %d)))' % STAT]
            call, what = ('fd_' + op, [slot(), c(IOV), c(1), c(STAT)]), '%s %d' % (op, ln)
        elif op == 'seek':
            off, wh = rng.choice([0, 0, 1, 3, 20, -1, -2]), rng.randrange(3)
            call, what = ('fd_seek', [slot(), q(off), c(wh), c(STAT)]), 'seek %d %d' % (off, wh)
            after = ['(i64.store (i32.add (global.get $o) (i32.const 1)) (i64.load (i32.const %d)))' % STAT]
        elif op == 'fstat':
            call, what, after = ('fd_filestat_get', [slot(), c(STAT)]), 'fstat', stat
        elif op == 'stat':
            n, fl = name(), rng.randrange(2)
            call, what, after = ('path_filestat_get', [c(3), c(fl), s(n), c(STAT)]), 'stat %s follow=%d' % (n, fl), stat
        elif op == 'resize':
            n = rng.choice([0, 1, 5, 12])
            call, what = ('fd_filestat_set_size', [slot(), q(n)]), 'resize %d' % n
        elif op == 'fdtimes':
            f = rng.choice([5, 5, 1, 4, 3, 12, 15])
            call, what = ('fd_filestat_set_times', [slot(), q(10**18 + 1000 * i), q(10**18 + 1000 * i + 500), c(f)]), 'fdtimes %d' % f
        elif op == 'times':
            # not 3 and 12: uvwasi refuses them without giving its lock back, and Node hangs in the next call
            n, fl, f = name(), rng.randrange(2), rng.choice([5, 5, 5, 1, 4, 10])
            call, what = ('path_filestat_set_times', [c(3), c(fl), s(n), q(10**18 + 1000 * i), q(10**18 + 1000 * i + 500), c(f)]), 'times %s follow=%d %d' % (n, fl, f)
        elif op in ('mkdir', 'rmdir', 'unlink'):
            n = name()
            fn = {'mkdir': 'path_create_directory', 'rmdir': 'path_remove_directory', 'unlink': 'path_unlink_file'}[op]
            call, what = (fn, [c(3), s(n)]), '%s %s' % (op, n)
        elif op == 'rename':
            n, m = name(), name()
            call, what = ('path_rename', [c(3), s(n), c(3), s(m)]), 'rename %s -> %s' % (n, m)
        elif op == 'link':
            n, m = name(), name()
            call, what = ('path_link', [c(3), c(0), s(n), c(3), s(m)]), 'link %s <- %s' % (n, m)
        elif op == 'symlink':
            n, m = rng.choice(['a', 'b', 'c', 'd', 'e', 'd/a', 'd/e', '../a', '../d', '.', 'nowhere']), name()
            call, what = ('path_symlink', [s(n), c(3), s(m)]), 'symlink %s <- %s' % (n, m)
        else:
            n = name()
            body.append('(memory.fill (i32.const %d) (i32.const 0) (i32.const 32))' % STAT)
            call, what = ('path_readlink', [c(3), s(n), c(STAT + 4), c(12), c(STAT)]), 'readlink %s' % n
            after = ['(memory.copy (i32.add (global.get $o) (i32.const 1)) (i32.const %d) (i32.const 16))' % STAT]
        body.append('(local.set $e (call $%s %s))\n    (i32.store8 (global.get $o) (local.get $e))' % (call[0], ' '.join(call[1])))
        if after:
            body.append('(if (i32.eqz (local.get $e)) (then %s))' % ' '.join(after))
        body.append('(global.set $o (i32.add (global.get $o) (i32.const %d)))' % REC)
        log.append(what)
    wat = '(module\n' + ''.join('  (import "wasi_snapshot_preview1" "%s" (func $%s (param %s) (result i32)))\n' % (f, f, t) for f, t in IMPORTS.items())
    wat += '''  (memory (export "memory") 2)
  (global $o (mut i32) (i32.const %d))
  (data (i32.const %d) "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdef")
%s  (func $stat          ;; type, number of names, size; nothing but the type for a directory
    (i32.store8 (i32.add (global.get $o) (i32.const 1)) (i32.load8_u (i32.const %d)))
    (if (i32.ne (i32.load8_u (i32.const %d)) (i32.const 3)) (then
      (i32.store (i32.add (global.get $o) (i32.const 2)) (i32.load (i32.const %d)))
      (i64.store (i32.add (global.get $o) (i32.const 6)) (i64.load (i32.const %d))))))
  (func (export "_start") (local $e i32)
    %s
    %s
    (i32.store (i32.const %d) (i32.const %d)) (i32.store (i32.const %d) (i32.const %d))
    (drop (call $fd_write (i32.const 1) (i32.const %d) (i32.const 1) (i32.const %d)))))
''' % (OUT, STR - 64, ''.join('  (data (i32.const %d) "%s")\n' % (strings[x][0], x) for x in data), STAT + 16, STAT + 16, STAT + 24, STAT + 32,
       ' '.join('(i32.store (i32.const %d) (i32.const 99))' % (SLOT + 4 * k) for k in range(SLOTS)), '\n    '.join(body),
       IOV, OUT, IOV + 4, REC * ncalls, IOV, STAT)
    return wat, log


def records(r):
    b = bytes.fromhex(r['stdout'])
    return [b[i:i + REC] for i in range(0, len(b), REC)]


def show(rec):
    return 'errno %d%s' % (rec[0], ' ' + rec[1:].rstrip(b'\0').hex() if rec[1:].strip(b'\0') else '') if rec else 'nothing'


def one(seed, ncalls, work):
    wat, log = program(random.Random(seed), ncalls)
    d = os.path.join(work, str(seed))
    os.makedirs(d)
    wasm = live.wat2wasm(wat, os.path.join(d, 'p.wasm'))
    case = {'name': 'default'}
    rs = {'model': wasi.run_model(wasm, case, d, 15), 'node': wasi.run_node(wasm, case, d, 15), 'wasmtime': wasi.run_wasmtime(wasm, case, d, 15)}
    rec = {k: records(r) for k, r in rs.items()}
    out = {'seed': seed, 'status': {k: r['status'] for k, r in rs.items()}, 'common': 0, 'miss': None, 'refs_differ': None, 'other': None}
    if any(r['status'] != 'exit' or len(rec[k]) != ncalls for k, r in rs.items()):
        out['miss'] = {'call': -1, 'what': 'did not finish', 'answers': {k: (r['status'], r.get('raw_stderr', '')[-200:]) for k, r in rs.items()}}
        return out
    for i in range(ncalls):
        m, n, w = rec['model'][i], rec['node'][i], rec['wasmtime'][i]
        if n != w:
            out['refs_differ'] = {'call': i, 'what': log[i], 'node': show(n), 'wasmtime': show(w), 'model': show(m)}
            break
        out['common'] += 1
        if m != n:
            out['miss'] = {'call': i, 'what': log[i], 'answers': {'both': show(n), 'model': show(m)}, 'before': log[max(0, i - 12):i]}
            break
    else:
        if rs['node']['files'] == rs['wasmtime']['files'] != rs['model']['files']:
            out['miss'] = {'call': ncalls, 'what': 'files left', 'answers': {'both': rs['node']['files'], 'model': rs['model']['files']}, 'before': log[-12:]}
    for i in range(ncalls):
        if rec['model'][i] != rec['wasmtime'][i]:
            out['other'] = {'call': i, 'what': log[i], 'wasmtime': show(rec['wasmtime'][i]), 'model': show(rec['model'][i]), 'before': log[max(0, i - 12):i]}
            break
    else:
        if rs['model']['files'] != rs['wasmtime']['files']:
            out['other'] = {'call': ncalls, 'what': 'files left', 'wasmtime': rs['wasmtime']['files'], 'model': rs['model']['files'], 'before': log[-12:]}
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--programs', type=int, default=300)
    ap.add_argument('--calls', type=int, default=40)
    ap.add_argument('--seed', type=int, default=1)
    ap.add_argument('--name', default=None)
    ap.add_argument('-j', type=int, default=4)
    ap.add_argument('--show', type=int, default=5)
    a = ap.parse_args()
    t0 = time.time()
    with tempfile.TemporaryDirectory() as work, ThreadPoolExecutor(a.j) as ex:
        rows = list(ex.map(lambda k: one(a.seed * 1000000 + k, a.calls, work), range(a.programs)))
    misses = [r for r in rows if r['miss']]
    others = [r for r in rows if r['other']]
    verb = lambda x: ' '.join(x['what'].split()[:1])
    for r in misses[:a.show]:
        print('MISS seed %d call %d: %s\n     %s\n     before: %s' % (r['seed'], r['miss']['call'], r['miss']['what'], r['miss']['answers'], r['miss'].get('before')))
    slash = lambda r: any(w.endswith('/') for w in r['other']['what'].split())
    elsewhere = [r for r in others if not slash(r)]
    for r in elsewhere[:a.show]:
        print('differs from wasmtime: seed %d call %d: %s\n     wasmtime %s   model %s\n     before: %s' % (
            r['seed'], r['other']['call'], r['other']['what'], r['other']['wasmtime'], r['other']['model'], r['other']['before']))
    print('first call on which Node and wasmtime differ, by kind: ' + ', '.join(
        '%s %d' % kv for kv in Counter(verb(r['refs_differ']) for r in rows if r['refs_differ']).most_common()))
    kinds = Counter((r['refs_differ']['what'].split()[0], r['refs_differ']['node'].split(' ')[1], r['refs_differ']['wasmtime'].split(' ')[1],
                     r['refs_differ']['model'].split(' ')[1]) for r in rows if r['refs_differ'])
    for (what, n, w, m), k in kinds.most_common(12):
        print('  %4d  %-9s errno: node %s, wasmtime %s, model %s' % (k, what, n, w, m))
    print('first call on which the model differs from wasmtime:')
    for (what, w, m), k in Counter((r['other']['what'], str(r['other']['wasmtime'])[:40], str(r['other']['model'])[:40]) for r in others).most_common(40):
        print('  %4d  %-44s wasmtime %s, model %s' % (k, what, w, m))
    print('programs %d  calls %d  common calls %d  missed by the model %d  programs that agree with wasmtime throughout %d, differ at a final slash %d, elsewhere %d   (%.0fs)' % (
        len(rows), len(rows) * a.calls, sum(r['common'] for r in rows), len(misses), len(rows) - len(others),
        len(others) - len(elsewhere), len(elsewhere), time.time() - t0))
    if a.name:
        out = os.path.join(ROOT, 'results', a.name)
        os.makedirs(out, exist_ok=True)
        rev = subprocess.run(['git', 'rev-parse', 'HEAD'], cwd=os.path.dirname(ROOT), capture_output=True, text=True).stdout.strip()
        json.dump({'run': a.name, 'commit': rev, 'programs': len(rows), 'calls': a.calls, 'seed': a.seed, 'rows': rows},
                  open(os.path.join(out, 'wasi_fuzz.json'), 'w'), indent=1)
    sys.exit(1 if misses or elsewhere else 0)


if __name__ == '__main__':
    main()
