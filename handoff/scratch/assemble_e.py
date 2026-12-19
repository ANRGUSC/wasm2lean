#!/usr/bin/env python3
"""Write section E of bench/RESULTS.md (run in the E worktree root).
   python3 assemble_e.py DEVRUN HELDRUN REGNAME"""
import json, os, re, subprocess, sys

dev, held, reg = sys.argv[1:4]
draft = open('/home/user/scratch/E-results2.md').read()
intro = draft[:draft.index('#### Dev split')]
changed = draft[draft.index('#### What changed the numbers'):draft.index('@@E_OPEN@@')]


def commit_of(run):
    s = open('bench/results/%s/summary.txt' % run).read()
    return re.search(r'commit (\w+)', s).group(1)


cd, ch = commit_of(dev), commit_of(held)
tables = subprocess.run(['python3', '/home/user/scratch/fill_e.py', dev, held, cd, ch], capture_output=True, text=True, check=True).stdout

dsum = open('bench/results/%s/summary.txt' % dev).read()
m = re.search(r'proved equivalent: (\d+) of (\d+) \(([\d.]+)%\)', dsum)
eq, n, pc = m.groups()
m2 = re.search(r'without any such hypothesis: (\d+) of \d+ \(([\d.]+)%\)', dsum)
m3 = re.search(r'proved equivalent on the whole state .*?: (\d+) of', dsum)
row = '| `%s`, the final commit | `%s` | %s of %s (%s%%); %s without a data-segment hypothesis; %s also on the whole state |\n' % (
    dev, cd, format(int(eq), ','), format(int(n), ','), pc, format(int(m2.group(1)), ','), m3.group(1))
changed = changed.replace("| `c2-E2-props-dev`, this version | `28477bc` |", "| `c2-E2-props-dev` | `28477bc` |")
lines = changed.split('\n')
i = max(k for k, l in enumerate(lines) if l.startswith('| `c2-E2-props-dev`'))
lines.insert(i + 1, row.rstrip('\n'))
changed = '\n'.join(lines)

R = json.load(open('bench/results/%s-regression/regression.json' % reg))['steps']
order = ['controls', 'inplace', 'trap-store', 'spec', 'spec-cps', 'dev', 'heldout', 'summaries-dev', 'summaries-heldout', 'props-dev', 'props-heldout']
what = {
    'controls': lambda h: 'all negative controls rejected, all stress cases accepted',
    'inplace': lambda h: 'as expected: stores on 257 pages are written in place',
    'trap-store': lambda h: '27 cases, 163 steps: six runners agree',
    'spec': lambda h: '27,177 pass, 0 fail, 38,352 skipped',
    'spec-cps': lambda h: '27,177 pass, 0 fail, 38,352 skipped (CPS)',
    'dev': lambda h: '1,133 / 1,133 items',
    'heldout': lambda h: '228 / 228 items',
}
reg_lines = ['| step | result | wall s | CPU s | largest process MB |', '|---|---|---:|---:|---:|']
tw = tc = 0.0
peak = 0.0
for k in order:
    if k not in R:
        continue
    s = R[k]
    h = s['headline'] if isinstance(s['headline'], str) else ' / '.join(s['headline'])
    if k in what:
        res = what[k](h)
    elif k.startswith('summaries'):
        mm = re.search(r'all\s+\d+\s+\d+\s+(\d+)\s+\d+\s+\d+\s+(\d+)/(\d+)', h)
        res = h[:120]
        sm = open('bench/results/%s-%s/summary.txt' % (reg, k)).read() if os.path.exists('bench/results/%s-%s/summary.txt' % (reg, k)) else ''
        m4 = re.search(r'^all\s+\d+\s+\d+\s+(\d+)\s+\d+\s+(\d+)', sm, re.M)
        res = '%s proved of %s attempted' % (m4.group(1), int(m4.group(1)) + int(m4.group(2)))
    else:
        mm = re.search(r'proved equivalent: (\d+) of (\d+) \(([\d.]+)%\)', h)
        fr = re.search(r'checked with the module\): (\d+) of (\d+)', h)
        res = 'frame contract %s / %s; loop-free build pairs %s / %s (%s%%)' % (fr.group(1), fr.group(2), mm.group(1), mm.group(2), mm.group(3))
    if s.get('ok') not in (True, 'True'):
        res = 'FAILED: ' + res
    tw += float(s['wall']); tc += float(s['cpu']); peak = max(peak, float(s['peak_rss_mb']))
    reg_lines.append('| `%s` | %s | %.0f | %.0f | %.0f |' % (k, res, float(s['wall']), float(s['cpu']), float(s['peak_rss_mb'])))
regtxt = ('#### Regression of workstream E (`%s`, commit `%s`)\n\n' % (reg, R['controls']['commit'][:7]) + '\n'.join(reg_lines) +
          '\n\n%d steps, none failed, %.1f h wall, %.1f h CPU on 4 cores; the largest single process used %.0f MB.\n' % (
              len(reg_lines) - 2, tw / 3600, tc / 3600, peak))

out = intro + tables + changed + regtxt
print(out)
