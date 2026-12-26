#!/usr/bin/env python3
"""Merge the logs of run.py and search.py to one scorecard row (format of the cohort's RESULTS.md).

python3 bench/contracts/results.py COHORT_DIR OUT.json --proofs run.log... --search search.log... [--base old_row.json]
`agree` is from agree.py (--agree), or from the old row.  Of several logs for one function the last one counts."""
import argparse, json, os, re, subprocess

ap = argparse.ArgumentParser()
ap.add_argument('cohort'); ap.add_argument('out'); ap.add_argument('--proofs', nargs='+'); ap.add_argument('--search', nargs='*', default=[]); ap.add_argument('--base')
ap.add_argument('--agree', help='json of agree.py'); ap.add_argument('--commit', help='the measured commit')
a = ap.parse_args()
base = json.load(open(a.base))['functions'] if a.base else {}
agree = json.load(open(a.agree)) if a.agree else {}
f = {}
for i in sorted(os.listdir(os.path.join(a.cohort, 'contracts', 'dev'))):
    f[i] = {'import': True, 'agree': agree.get(i, base.get(i, {}).get('agree')), 'admitted': 0, 'label': 'inconclusive', 'cause': 'not measured'}
for p in a.proofs:
    for l in open(p):
        g = re.match(r'(D\d+) (\w+) (\S+) ?(.*)', l)
        if g:
            i, label, sec, cause = g.groups()
            f[i].update(label=label, admitted=200 if label == 'unconditional' else 0, cause='' if label == 'unconditional' else cause[:120], seconds=None if sec == 'None' else float(sec))
for p in a.search:
    for l in open(p):
        g = re.match(r'(D\d+) (\{.*)', l)
        if g and f[g[1]]['label'] != 'unconditional':
            r = json.loads(g[2])
            if r['label'] == 'contradicted':
                f[g[1]].update(label='contradicted', admitted=0, cause='documented input breaks the contract: scalars %s regions %s' % (r['counterexample']['scalars'], r['counterexample']['regions']))
n = {}
for r in f.values():
    n[r['label']] = n.get(r['label'], 0) + 1
rev = a.commit or subprocess.run(['git', 'rev-parse', 'HEAD'], capture_output=True, text=True).stdout.strip()
json.dump({'scorecard': 1, 'tool': 'Wasm2Lean', 'profile': 'Wasm core 1.0', 'side': 'development', 'commit': rev,
           'command': 'python3 bench/contracts/run.py; python3 bench/contracts/search.py', 'functions': f}, open(a.out, 'w'), indent=1)
print(n)
