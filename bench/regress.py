#!/usr/bin/env python3
"""The full regression, one step after the other, with the time and the memory of every step.

  python3 bench/regress.py --name PREFIX [--steps a,b,...] [--list] [--recheck]

Without --steps: the steps of one module (`QUICK`).  `--steps link` stands for the steps
of the linking semantics (`LINK`), `--steps rust` for the Rust tracks (`RUST`), `--steps simd`
for the vector instructions (`SIMD`).

Each step is one of the runners of this directory under the run name PREFIX-STEP (its own
results go to bench/results/PREFIX-STEP/ as always).  This script adds what the runners do
not record: wall time, CPU time and the largest resident set of any single process of the
step (Lean, the interpreters, Node, wasmtime), and collects one table:

  bench/results/PREFIX-regression/regression.json     everything, including the tail of each log
  bench/results/PREFIX-regression/REGRESSION.md       the table

Steps run in the order given; a later invocation with other steps adds to the same table.
A step fails when its runner exits with a status other than 0, or when its summary shows a
number below 100% where the invariants of the campaign demand 100% (see `verdict`).

Nothing is skipped silently: a step that cannot run (a tool is missing) is in the table as
failed, with the reason in its log.
"""
import argparse, json, os, re, resource, subprocess, sys, time

ROOT = os.path.dirname(os.path.abspath(__file__))
TOP = os.path.dirname(ROOT)

# step -> (command with {n} for the run name, what it is)
STEPS = {
    'controls':          ('python3 bench/controls.py --name {n}', 'negative controls and stress cases'),
    'trap-store':        ('python3 bench/trap_store.py --name {n}', 'stores after traps and exits, live instances, against Node and wasmtime'),
    'inplace':           ('python3 bench/inplace.py --name {n}', 'stores on a memory of 257 pages are written in place (time and memory)'),
    'spec':              ('python3 bench/spec.py run --name {n}', 'official core suite, direct-style interpreter'),
    'spec-cps':          ('python3 bench/spec.py run --cps --name {n}', 'official core suite, the semantics itself (CPS)'),
    'dev':               ('python3 -u bench/run.py eval --split dev --name {n} -j 2', 'campaign-1 corpus, dev split'),
    'heldout':           ('python3 -u bench/run.py eval --split heldout --name {n} -j 2', 'campaign-1 corpus, held-out split (regression set)'),
    'fuzz':              ('python3 -u bench/run.py eval --split fuzz --name {n} -j 2', 'generated programs'),
    'wild':              ('python3 -u bench/wild.py --name {n}', 'third-party binaries'),
    'floats-dev':        ('python3 -u bench/run.py eval --split dev --track floats --name {n} -j 2', 'floats track, dev split'),
    'floats-heldout':    ('python3 -u bench/run.py eval --split heldout --track floats --name {n} -j 2', 'floats track, held-out split (touched before)'),
    'floats-ood':        ('python3 -u bench/wild.py --dir bench/build/ood-floats --prefix F_ --name {n}', 'floats, out of distribution (touched before)'),
    'simd-ops':          ('python3 -u bench/simd_ops.py --name {n}', 'every fixed-width SIMD instruction on random operands, against V8 and wasmtime'),
    'table-ops':         ('python3 -u bench/table_ops.py --name {n}', 'random programs of table and segment instructions on two instances, against V8 and wasmtime'),
    'simd-dev':          ('python3 -u bench/run.py eval --split dev --track simd --name {n} -j 2', 'SIMD track, dev split'),
    'simd-heldout':      ('python3 -u bench/run.py eval --split heldout --track simd --name {n} -j 2', 'SIMD track, held-out split (touched before)'),
    'validate-fuzz':     ('python3 -u bench/validate_fuzz.py --mutants 20000 --name {n}', 'the validator against wasm-tools on mutated binaries'),
    'summaries-dev':     ('python3 -u bench/props_run.py --split dev --name {n}', 'stack-free summaries, dev split'),
    'summaries-heldout': ('python3 -u bench/props_run.py --split heldout --name {n}', 'stack-free summaries, held-out split (touched before)'),
    'props-dev':         ('python3 -u bench/prove_run.py --split dev --name {n} -j 2 --resume', 'push-button properties and build equivalence, dev split'),
    'props-heldout':     ('python3 -u bench/prove_run.py --split heldout --name {n} -j 2 --resume', 'push-button properties and build equivalence, held-out split'),
    'large-dev':         ('python3 -u bench/run.py eval --split dev --track large --name {n} -j 1 --lean-jobs 3 --timeout 7000 --resume', 'large modules, dev split'),
    'wasi-dev':          ('python3 -u bench/wasi.py eval --split dev --name {n} -j 2 --lean-jobs 1 --resume', 'WASI track, dev split'),
    'wasi-heldout':      ('python3 -u bench/wasi.py eval --split heldout --name {n} -j 2 --lean-jobs 1 --resume', 'WASI track, held-out split'),
    'wasi-ood':          ('python3 -u bench/wasi.py eval --dir bench/build/ood-wasi --name {n} -j 2 --lean-jobs 1 --resume', 'WASI, the official wasi-testsuite (out of distribution)'),
    'wasi-divergent':    ('python3 -u bench/wasi.py divergent --name {n}', 'WASI programs on which the reference runtimes disagree'),
    'wasi-suite':        ('python3 -I bench/wasi_fetch.py && python3 -u bench/wasi.py eval --dir bench/build/ood-wasi --no-lift --name {n} -j 4',
                          'the official wasi-testsuite, runs only: all 46 functions against Node and wasmtime'),
    'wasi-suite-base':   ('python3 -I bench/wasi_fetch.py && python3 -u bench/wasi.py eval --dir bench/build/ood-wasi --no-lift --base --name {n} -j 4',
                          'the same on the model of 34 functions that theorems about commands name'),
    'wasi-fuzz':         ('python3 -u bench/wasi_fuzz.py --programs 300 --calls 40 --name {n}',
                          'random programs of file-system calls, against Node and wasmtime'),
    'trap-mutants':      ('python3 bench/trap_mutants.py --name {n}', 'wrong semantics of traps, each to be caught by the trap regression'),
    'spec-link':         ('python3 bench/spec.py run --link --name {n}', 'official core suite on the linking semantics, direct-style interpreter'),
    'spec-link-cps':     ('python3 bench/spec.py run --link --cps --name {n}', 'official core suite on the linking semantics, CPS'),
    'multi-dev':         ('python3 -u bench/link.py eval --split dev --name {n} -j 2', 'programs of several modules, dev split'),
    'multi-heldout':     ('python3 -u bench/link.py eval --split heldout --name {n} -j 2', 'programs of several modules, held-out split (touched before)'),
    'fuzz-link':         ('python3 -u bench/link.py eval --manifest bench/fuzz_link_manifest.json --name {n} -j 2', 'generated programs of several modules'),
    'rust-dev':          ('python3 -u bench/run.py eval --split dev --track rust --name {n} -j 2', 'Rust track, dev split'),
    'rust-heldout':      ('python3 -u bench/run.py eval --split heldout --track rust --name {n} -j 2', 'Rust track, held-out split (touched before)'),
    'rustwasi-dev':      ('python3 -u bench/wasi.py eval --split dev --track rustwasi --name {n} -j 2 --lean-jobs 1 --resume', 'Rust WASI track, dev split (120 s per run)'),
    'rustwasi-heldout':  ('python3 -u bench/wasi.py eval --split heldout --track rustwasi --name {n} -j 2 --lean-jobs 1 --resume', 'Rust WASI track, held-out split (touched before)'),
}
SIMD = ['simd-ops', 'simd-dev', 'simd-heldout']
RUST = ['rust-dev', 'rust-heldout', 'rustwasi-dev', 'rustwasi-heldout']
LINK = ['trap-mutants', 'spec-link', 'spec-link-cps', 'multi-heldout', 'multi-dev', 'fuzz-link']
QUICK = ['controls', 'trap-store', 'inplace', 'spec', 'spec-cps', 'validate-fuzz', 'table-ops', 'heldout', 'dev', 'fuzz', 'floats-dev', 'floats-heldout', 'wild',
         'summaries-dev', 'summaries-heldout']

HEAD = re.compile(r'ALL THREE|^\d+ programs, \d+ disagreements with the runtime of the same kind|^modules \d+ +functions |all as expected|agree and every|FAILED|^total|^all +\d|^TOTAL|pass.*fail.*skip|not as expected|^\d+ disagreements$|(?:vectors|exports) \d+ +disagreements|functions fully|agree with both|mutants, \d+ killed|proved equivalent: \d+ of \d+ \(\d|trap condition \(fN.trapsx\)', re.M)


def one(cmd, log):
    """run cmd, tee to log, print a JSON line with time and memory"""
    t0 = time.time()
    with open(log, 'w') as f:
        p = subprocess.Popen(cmd, shell=True, cwd=TOP, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, errors='replace')
        for line in p.stdout:
            f.write(line)
            f.flush()
        rc = p.wait()
    ru = resource.getrusage(resource.RUSAGE_CHILDREN)
    print(json.dumps({'rc': rc, 'wall': round(time.time() - t0, 1), 'cpu': round(ru.ru_utime + ru.ru_stime, 1),
                      'peak_rss_mb': round(ru.ru_maxrss / 1024.0, 1)}))


# Frozen denominators and lower bounds. Keep the 100% gate even for the
# known WASI held-out miss. A successful process alone is never a score.
# Raised after campaigns 3 to 7 (full regression 51901224467):
#   fuzz-link  4,029 runs, 3,942 before: 87 reached an instruction without semantics and were
#              skipped; it has one now. On the two misses Node and wasmtime disagree about NaN bits.
#   multi-dev  258, 253 before: `bulk_shared` has a semantics. The three left are `global_chain`.
#   wasi-ood   59, 40 before: all tests on which Node and wasmtime agree.
#   wild, floats-ood: no function is left uncertified.
# rustwasi-dev reached 408 there, but one case needs most of its 120 s, so its floor stays.
ITEMS = {
    'dev': (1133, 1133), 'heldout': (228, 228), 'fuzz': (1348, 1348),
    'floats-dev': (1049, 1049), 'floats-heldout': (266, 266),
    'simd-dev': (356, 356), 'simd-heldout': (97, 97),
    'rust-dev': (995, 995), 'rust-heldout': (230, 230),
    'rustwasi-dev': (407, 408), 'rustwasi-heldout': (105, 105),
    'wasi-dev': (292, 292), 'wasi-heldout': (62, 62), 'wasi-ood': (59, 72),
    'multi-dev': (258, 261), 'multi-heldout': (73, 73), 'fuzz-link': (4027, 4029),
    'large-dev': (15586, 15586),
}


# (agree with both runtimes, meet the expectation the test states)
WASI_SUITE = {'wasi-suite': (59, 71), 'wasi-suite-base': (50, 51)}


def verdict(step, rc, text):
    """Reject absent totals, smaller runs and regressions against recorded results."""
    if rc != 0 or not text.strip():
        return False
    if step == 'controls':
        return (len(re.findall(r'^ok +control ', text, re.M)) >= 132
                and len(re.findall(r'^ok +stress ', text, re.M)) >= 4
                and 'controls and stress cases: all as expected' in text)
    if step == 'trap-store':
        return bool(re.search(r'^28 cases .*165 steps: all of direct, cps, link, link-cps, node, wasmtime '
                              r'agree and every stated expectation holds', text, re.M))
    if step == 'trap-mutants':
        return '16 mutants, 16 killed by bench/trap_store.py' in text and 'the unmodified copy passes' in text
    if step == 'inplace':
        return 'in-place writes on a memory of 257 pages, growth by 4096 pages: all as expected' in text
    if step == 'validate-fuzz':
        seeds = re.search(r'^ +(\d+)  seed: valid, wasm-tools valid$', text, re.M)
        both = [re.search(r'^ +(\d+)  mutant: %s$' % w, text, re.M) for w in ('valid, wasm-tools valid', 'invalid, wasm-tools rejected')]
        return bool(re.search(r'^0 disagreements$', text, re.M) and seeds and int(seeds[1]) > 0
                    and all(m and int(m[1]) >= 1000 for m in both))
    if step == 'table-ops':
        return bool(re.search(r'^programs 400 +steps 32000 \(\d{4,} traps\) +exports 41 +disagreements 0 ', text, re.M))
    if step == 'simd-ops':
        return bool(re.search(r'^instructions 235 +exports 372 +vectors [1-9]\d* +disagreements 0 ', text, re.M))
    if step == 'wasi-divergent':
        return '3 programs, 0 disagreements with the runtime of the same kind' in text
    if step == 'wasi-fuzz':
        return bool(re.search(r'^programs 300  calls 12000  common calls [1-9]\d{3,}  missed by the model 0  programs that agree with '
                              r'wasmtime throughout [1-9]\d+, differ at a final slash \d+, elsewhere 0 ', text, re.M))
    if step in WASI_SUITE:
        # 72 tests; Node and wasmtime agree with each other on 59 of them
        floors = WASI_SUITE[step]
        got = [re.search(p, text, re.M) for p in (r'^items \([^\n]+\): (72)$', r'^ +the two runtimes agree with each other on (59);',
                                                  r'^ +agree with both runtimes +(\d+) ', r'is met by: model (\d+), node 59, wasmtime 71  of 72$')]
        return all(got) and all(int(m[1]) >= f for m, f in zip(got[2:], floors))
    if step.startswith('spec'):
        # The linked subset is printed last. Its zero failures cannot excuse
        # failures in the full set of scripts.
        rows = re.findall(r'^files(?: that link instances)? (\d+) +commands (\d+) +pass (\d+) +fail (\d+) +skip (\d+)', text, re.M)
        linked = step.startswith('spec-link')
        expected = [(260, 65529, 59668 if linked else 54198)]
        if linked:
            expected.append((34, 6720, 5744))
        if len(rows) != len(expected):
            return False
        for row, (files, commands, minimum) in zip(rows, expected):
            n, total, passed, failed, skipped = map(int, row)
            if (n, total) != (files, commands) or failed or passed < minimum or passed + skipped != total:
                return False
        return True
    if step in ITEMS:
        floor, total = ITEMS[step]
        sizes = re.findall(r'^items \([^\n]+\): (\d+)', text, re.M)
        passed = re.findall(r'^ +ALL THREE +(\d+) +[\d.]+%', text, re.M)
        return sizes == [str(total)] and len(passed) == 1 and floor <= int(passed[0]) <= total
    if step in ('wild', 'floats-ood'):
        modules, funcs, floor = (27, 427, 427) if step == 'wild' else (10, 2543, 2543)
        m = re.search(r'^modules (\d+) +functions (\d+) +lifted (\d+) .*?certified (\d+) ', text, re.M)
        return bool(m and (int(m[1]), int(m[2])) == (modules, funcs) and floor <= int(m[4]) <= int(m[3]) <= funcs)
    if step.startswith('summaries-'):
        modules, funcs, floor = (355, 1251, 595) if step == 'summaries-dev' else (85, 235, 78)
        m = re.search(r'^all +(\d+) +(\d+) +(\d+)', text, re.M)
        return bool(m and (int(m[1]), int(m[2])) == (modules, funcs) and floor <= int(m[3]) <= funcs)
    if step.startswith('props-'):
        dev = step == 'props-dev'
        metrics = [
            (r'frame contract .*: ', (1250, 1251), (235, 235)),
            (r'trap condition \(fN.trapsx\): decided for ', (621, 621), (85, 85)),
            (r'fuel bound \(fN.oofx\): decided for ', (621, 621), (85, 85)),
            (r'proved equivalent: ', (1018, 1060), (126, 141)),
            (r'proved equivalent on the whole state .*: ', (761, 1060), (96, 141)),
        ]
        for pattern, d, h in metrics:
            floor, count = d if dev else h
            m = re.search(pattern + r'(\d+) of (\d+)', text)
            if not m or int(m[2]) != count or not floor <= int(m[1]) <= count:
                return False
        return not re.search(r'^ERROR ', text, re.M)
    return False


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--name', default='regress-' + time.strftime('%Y%m%d-%H%M%S'))
    ap.add_argument('--steps', default=','.join(QUICK))
    ap.add_argument('--list', action='store_true')
    ap.add_argument('--recheck', action='store_true', help='read the logs of the steps again and rewrite the table; runs nothing')
    ap.add_argument('--one', nargs=2, metavar=('CMD', 'LOG'), help=argparse.SUPPRESS)
    a = ap.parse_args()
    if a.one:
        return one(*a.one)
    if a.list:
        for k, (c, d) in STEPS.items():
            print('%-18s %-70s %s' % (k, d, c.format(n=a.name + '-' + k)))
        return
    out = os.path.join(ROOT, 'results', a.name + '-regression')
    os.makedirs(os.path.join(out, 'work'), exist_ok=True)
    jf = os.path.join(out, 'regression.json')
    doc = json.load(open(jf)) if os.path.exists(jf) else {'name': a.name, 'steps': {}}
    rev = subprocess.run(['git', 'rev-parse', 'HEAD'], cwd=TOP, capture_output=True, text=True).stdout.strip()
    dirty = bool(subprocess.run(['git', 'status', '--porcelain', '--untracked-files=no'], cwd=TOP, capture_output=True, text=True).stdout.strip())
    bad = 0
    todo = list(doc['steps']) if a.recheck else [x for s in a.steps.split(',') if s for x in (LINK if s == 'link' else RUST if s == 'rust' else SIMD if s == 'simd' else [s])]
    for step in todo:
        if step not in STEPS:
            sys.exit('no step %r; --list shows them' % step)
        cmd = STEPS[step][0].format(n=a.name + '-' + step)
        log = os.path.join(out, 'work', step + '.log')
        if a.recheck:
            old = doc['steps'][step]
            m = {k: old[k] for k in ('rc', 'wall', 'cpu', 'peak_rss_mb')}
            keep = {k: old[k] for k in ('commit', 'dirty', 'finished', 'command')}
        else:
            print('[%s] %s: %s' % (time.strftime('%H:%M:%S'), step, cmd), flush=True)
            r = subprocess.run([sys.executable, os.path.abspath(__file__), '--one', cmd, log], capture_output=True, text=True)
            try:
                m = json.loads(r.stdout.strip().split('\n')[-1])
            except Exception:
                m = {'rc': -1, 'wall': 0, 'cpu': 0, 'peak_rss_mb': 0}
            keep = dict(commit=rev, dirty=dirty, finished=time.strftime('%Y-%m-%d %H:%M:%S'), command=cmd)
        text = open(log, errors='replace').read() if os.path.exists(log) else ''
        heads = [l.strip() for l in text.split('\n') if HEAD.search(l)]
        if step.startswith('props'):
            # the first "proved equivalent" line is the loop-free one; the whole-state line follows it
            pick = [re.search(r'^\s*frame contract.*$', text, re.M), re.search(r'^\s*proved equivalent: \d+ of .*$', text, re.M),
                    re.search(r'^\s*proved equivalent on the whole state.*$', text, re.M)]
            heads = [x.group(0).strip() for x in pick if x] or heads
        ok = verdict(step, m['rc'], text)
        bad += not ok
        doc['steps'][step] = dict(m, ok=ok, what=STEPS[step][1], headline=heads[-3:],
                                  tail=[l for l in text.split('\n') if l.strip()][-15:], **keep)
        print('    %s  %.0f s wall, %.0f s CPU, largest process %.0f MB  %s' % (
            'ok  ' if ok else 'FAIL', m['wall'], m['cpu'], m['peak_rss_mb'], ' | '.join(heads[-2:])[:300]), flush=True)
        json.dump(doc, open(jf, 'w'), indent=1)
        L = ['# Regression `%s`' % a.name, '',
             'One row per step of `bench/regress.py`.  Wall and CPU time are those of the whole step;',
             '"largest process" is the largest resident set of any single process the step started.', '',
             '| step | what | result | wall s | CPU s | largest process MB | commit |', '|---|---|---|---:|---:|---:|---|']
        for k in STEPS:
            s = doc['steps'].get(k)
            if s:
                L.append('| %s | %s | %s %s | %.0f | %.0f | %.0f | `%s`%s |' % (
                    k, s['what'], 'ok:' if s['ok'] else '**FAILED:**', ' / '.join(s['headline'][-3:]).replace('|', '/')[:400] or '(see log)',
                    s['wall'], s['cpu'], s['peak_rss_mb'], s['commit'][:7], ' (uncommitted changes)' if s['dirty'] else ''))
        tw = sum(s['wall'] for s in doc['steps'].values())
        L += ['', 'Steps: %d, failed: %d.  Total wall time %.0f s (%.1f h), total CPU time %.0f s, largest process over all steps %.0f MB.' % (
            len(doc['steps']), sum(1 for s in doc['steps'].values() if not s['ok']), tw, tw / 3600.0,
            sum(s['cpu'] for s in doc['steps'].values()), max(s['peak_rss_mb'] for s in doc['steps'].values()))]
        open(os.path.join(out, 'REGRESSION.md'), 'w').write('\n'.join(L) + '\n')
    sys.exit(1 if bad else 0)


if __name__ == '__main__':
    main()
