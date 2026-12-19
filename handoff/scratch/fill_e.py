#!/usr/bin/env python3
"""Build the E section of bench/RESULTS.md from the summaries of the props runs.
   python3 fill_e.py DEVRUN HELDRUN COMMIT_DEV COMMIT_HELD > section.md   (run in the repo root)"""
import re, sys

dev, held, cdev, cheld = sys.argv[1:5]


def summ(run):
    return open('bench/results/%s/summary.txt' % run).read()


def grab(s, pat, n=1):
    m = re.search(pat, s, re.M)
    if not m:
        raise SystemExit('no match: %s' % pat)
    return m.groups() if n > 1 else m.group(1)


def nums(s):
    d = {}
    d['frame'] = grab(s, r'^frame contract .*?: (\d+) of (\d+) \(([\d.]+)%\)', 3)
    d['lf'] = grab(s, r'^loop-free functions: (\d+)\s+attempted: (\d+)', 2)
    m = re.search(r'^loop-free functions:.*\n\s+not attempted: (.*)$', s, re.M)
    d['lf_not'] = m.group(1) if m else None
    d['sx'] = grab(s, r'summary derived \(fN\.sx\): (\d+) of (\d+)', 2)
    d['trap'] = grab(s, r'trap condition \(fN\.trapsx\): decided for (\d+) of (\d+)', 2)
    t = s[s.index('trap condition (fN.trapsx)'):]
    d['nt'] = grab(t, r'proved `false` for all inputs: (\d+)\s+\(kernel only (\d+), with bv_decide (\d+)\)', 3)
    d['ct'] = grab(t, r'exact condition derived \(the function can trap\): (\d+)')
    d['trap_nd'] = grab(t, r'Lean did not derive it: (\d+)')
    f = s[s.index('fuel bound (fN.oofx)'):]
    d['fuel'] = grab(f, r'fuel bound \(fN\.oofx\): decided for (\d+) of (\d+)', 2)
    d['fuel_ok'] = grab(f, r'proved `false` for all inputs: (\d+)\s+\(kernel only (\d+), with bv_decide (\d+)\)', 3)
    d['loops'] = grab(s, r'trap-freedom attempted \(loops not nested, no memory access\): (\d+)')
    d['loop_ok'] = grab(s, r'proved for all inputs \(fN\.never_traps\.holds\): (\d+) of (\d+) \([\d.]+%\)\s+\(kernel only (\d+), with bv_decide (\d+)\)', 4)
    d['loop_cond'] = grab(s, r'proved where a computed test is false \(fN\.loop_nt.*?\): (\d+)')
    d['loop_no'] = grab(s, r'not proved \(the trap test of one iteration.*?\): (\d+)')
    b = s[s.index('loop-free in both builds'):s.index('looping in a build')]
    d['pairs'] = grab(s, r'^build pairs .*?: (\d+) in (\d+) pairs of modules', 2)
    d['lfp'] = grab(b, r'loop-free in both builds: (\d+)')
    d['eq'] = grab(b, r'proved equivalent: (\d+) of (\d+) \(([\d.]+)%\)\s+\(kernel only (\d+), with bv_decide (\d+)\)', 5)
    d['data'] = grab(b, r'a lookup table\): (\d+); without any such hypothesis: (\d+) of (\d+) \(([\d.]+)%\)', 4)
    d['tied'] = grab(b, r'corresponding global of the other build \(they start equal\): (\d+)')
    d['tied_sp'] = grab(b, r'the stack pointers tied although only one build has a frame: (\d+)')
    d['open'] = grab(b, r'attempted, not proved: (\d+)\s+\(a case left open (\d+), Lean did not finish (\d+)\)', 3)
    m = re.search(r'^\s+not attempted: (\d+)(?:\s+\((.*?)\))?\n', b, re.M)
    d['notatt'] = (m.group(1), m.group(2) or '')
    d['state'] = grab(b, r'proved equivalent on the whole state .*?: (\d+) of (\d+) \(([\d.]+)%\)\s+\(kernel only (\d+), with bv_decide (\d+); under a data-segment hypothesis (\d+)\)', 6)
    lp = s[s.index('looping in a build:'):]
    d['loopp'] = grab(lp, r'looping in a build: (\d+)')
    d['loopp_not'] = grab(lp, r'not attempted: (\d+)\s+\((.*?)\)\n', 2)
    rows = []
    tb = s[s.index('builds compared'):]
    for line in tb.split('\n')[1:]:
        if not line.strip():
            break
        m = re.match(r'(\S+) (\S+) / (\S+)\s+(\d+)\s+(\d+)\s+(\d+)\s+(\d+)\s+(\d+)$', line)
        if m:
            rows.append(m.groups())
    d['rows'] = rows
    d['wall'] = grab(s, r'^wall time: (\d+)s')
    d['mods'] = grab(s, r'^modules: (\d+) \((\d+) certified\)\s+functions: (\d+)', 3)
    return d


def fmt(n):
    return format(int(n), ',')


def commas(text):
    return re.sub(r'\b\d{4,}\b', lambda m: fmt(m.group(0)), text)


def tables(d, run, commit, title):
    L = []
    L.append('#### %s (`%s`, commit `%s`)\n' % (title, run, commit))
    L.append('Push-button properties on the %s modules (%s functions):\n' % (fmt(d['mods'][0]), fmt(d['mods'][2])))
    L.append('| property | result | kernel only | with `bv_decide` |')
    L.append('|---|---|---:|---:|')
    fr = d['frame']
    L.append('| frame contract (`fN.frame`) | %s of %s functions (%s%%) | all | 0 |' % (fmt(fr[0]), fmt(fr[1]), fr[2]))
    L.append('| loop-free functions attempted | %s of %s%s | | |' % (fmt(d['lf'][1]), fmt(d['lf'][0]), ' (not attempted: %s)' % d['lf_not'] if d['lf_not'] else ''))
    L.append('| summary (`fN.sx`) | %s of %s | | |' % (fmt(d['sx'][0]), fmt(d['sx'][1])))
    nt = d['nt']
    L.append('| exact trap condition (`fN.trapsx`) | decided for %s of %s: never traps %s, traps exactly when the stated test holds %s | %s of the %s | %s of the %s |' % (
        fmt(d['trap'][0]), fmt(d['trap'][1]), fmt(nt[0]), fmt(d['ct']), fmt(nt[1]), fmt(nt[0]), fmt(nt[2]), fmt(nt[0])))
    fo = d['fuel_ok']
    L.append('| termination bound (`fN.oofx = false`) | %s of %s | %s | %s |' % (fmt(fo[0]), fmt(d['fuel'][1]), fmt(fo[1]), fmt(fo[2])))
    lo = d['loop_ok']
    L.append('| trap-freedom of loops (not nested, no memory) | %s in scope: %s proved for all inputs, %s under a computed condition, %s not proved | %s | %s |' % (
        fmt(d['loops']), fmt(lo[0]), fmt(d['loop_cond']), fmt(d['loop_no']), fmt(int(lo[2]) + int(d['loop_cond'])), fmt(lo[3])))
    L.append('')
    eq, da, st = d['eq'], d['data'], d['state']
    L.append('Equivalence of builds: every function that two builds of one program export, compared '
             'across every pair of the program\'s builds (%s pairs of functions in %s pairs of modules):\n' % (fmt(d['pairs'][0]), fmt(d['pairs'][1])))
    L.append('| | pairs | proved equivalent (`FRes.obs`) | kernel only | with `bv_decide` | under a data-segment hypothesis | also on the whole state (`FRes.state`) |')
    L.append('|---|---:|---:|---:|---:|---:|---:|')
    L.append('| **loop-free in both builds** | %s | **%s (%s%%)** | %s | %s | %s (without: %s, %s%%) | %s (%s%%) |' % (
        fmt(d['lfp']), fmt(eq[0]), eq[2], fmt(eq[3]), fmt(eq[4]), fmt(da[0]), fmt(da[1]), da[3], fmt(st[0]), st[2]))
    L.append('| with a loop in a build | %s | 0 (not attempted: %s) | | | | |' % (fmt(d['loopp']), d['loopp_not'][1]))
    L.append('')
    op = d['open']
    L.append('Loop-free pairs not proved: %s attempted (an open case %s, Lean did not finish %s) and %s not attempted%s. '
             'Of the %s, %s read a global other than the stack pointer that the statement ties to the corresponding '
             'global of the other build, and %s tie the stack pointers where only one build has a frame.\n' % (
                 fmt(op[0]), fmt(op[1]), fmt(op[2]), fmt(d['notatt'][0]), ' (%s)' % d['notatt'][1] if d['notatt'][1] else '', fmt(eq[0]), fmt(d['tied']), fmt(d['tied_sp'])))
    L.append('Per pair of builds (loop-free pairs; `wopt-O3` is binaryen\'s `wasm-opt -O3` applied to the `clang-O0` '
             'build, so the row `clang-O0 / wopt-O3` is the optimiser\'s before and after):\n')
    L.append('| builds compared | loop-free pairs | proved | not proved | also on the whole state |')
    L.append('|---|---:|---:|---:|---:|')
    for lang, a, b, pairs, nl, pr, opn, stt in d['rows']:
        name = '`%s` / `%s`' % (a, b)
        if (a, b) == ('clang-O0', 'wopt-O3'):
            L.append('| **%s** (before / after `wasm-opt`) | %s | **%s** | %s | %s |' % (name, nl, pr, int(nl) - int(pr), stt))
        else:
            L.append('| %s | %s | %s | %s | %s |' % (name, nl, pr, int(nl) - int(pr), stt))
    L.append('')
    return '\n'.join(L)


D = nums(summ(dev))
H = nums(summ(held))
print(commas(tables(D, dev, cdev, 'Dev split')))
print(commas(tables(H, held, cheld, 'Held-out split, first touch')))
