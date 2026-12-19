#!/usr/bin/env python3
"""Tables of the C section of RESULTS.md from the large-track runs.

  python3 fill_c.py WI_DIR  -> prints the dev, held-out, OOD tables and the scaling text
"""
import json, os, sys

W = sys.argv[1]
R = os.path.join(W, 'bench', 'results')


def load(run):
    p = os.path.join(R, run, 'results.json')
    if not os.path.exists(p):
        return {}
    return {x['id']: x for x in json.load(open(p))['results']}


def c(n):
    return '{:,}'.format(int(round(n)))


def items(x):
    it = x['items']
    tot = len(it)
    ok = sum(1 for v in it.values() if v['lift'] and v['cert'] and v['diff'])
    return ok, tot


def short(i):
    return i.split('/')[1].replace('large_', '')


before = load('c2-C2-large-dev')
after = load('c2-C3-large-dev')
held = load('c2-C2-large-heldout')

out = []
out.append('| module | bytes | instructions | functions | items: all three | equations | Lean files | Lean CPU s, before the fix | after the fix | ms per instruction, after | largest process MB |')
out.append('|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|')
T = dict(b=0, i=0, f=0, ok=0, tot=0, e=0, cb=0, ca=0)
for k in sorted(before, key=lambda k: before[k]['bytes']):
    b = before[k]
    a = after.get(k)
    ok, tot = items(b)
    if a:
        ok2, tot2 = items(a)
        assert (ok2, tot2) == (ok, tot), (k, ok, tot, ok2, tot2)
    out.append('| `%s` | %s | %s | %s | %s / %s | %s | %d | %s | %s | %s | %s |' % (
        short(k), c(b['bytes']), c(b['instrs']), c(b['functions']), c(ok), c(tot), c(b['equations']), b['files'],
        c(b['cpu_lean']), c(a['cpu_lean']) if a else 'not rerun', '%.2f' % (1000 * a['cpu_lean'] / a['instrs']) if a else '',
        c(max(b['rss_mb'], a['rss_mb'] if a else 0))))
    T['b'] += b['bytes']; T['i'] += b['instrs']; T['f'] += b['functions']; T['ok'] += ok; T['tot'] += tot
    T['e'] += b['equations']; T['cb'] += b['cpu_lean']; T['ca'] += a['cpu_lean'] if a else 0
out.append('| all | %s | %s | %s | **%s / %s** | %s | | %s | %s | | |' % (
    c(T['b']), c(T['i']), c(T['f']), c(T['ok']), c(T['tot']), c(T['e']), c(T['cb']), c(T['ca'])))
print('@@C_DEV@@')
print('\n'.join(out))

out = []
out.append('| module | bytes | instructions | functions | items: all three | equations | Lean files | Lean CPU s | ms per instruction | largest process MB |')
out.append('|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|')
for k in sorted(held, key=lambda k: held[k]['bytes']):
    b = held[k]
    ok, tot = items(b)
    out.append('| `%s` | %s | %s | %s | **%s / %s** | %s | %d | %s | %.2f | %s |' % (
        short(k), c(b['bytes']), c(b['instrs']), c(b['functions']), c(ok), c(tot), c(b['equations']), b['files'],
        c(b['cpu_lean']), 1000 * b['cpu_lean'] / b['instrs'], c(b['rss_mb'])))
print('@@C_HELDOUT@@')
print('\n'.join(out))

wp = os.path.join(R, 'c2-C2-large-ood', 'wild.json')
if os.path.exists(wp):
    rows = json.load(open(wp))
    man = {m['name']: m for m in json.load(open(os.path.join(W, 'bench', 'tracks', 'large', 'ood.json')))['modules']}
    out = []
    out.append('| module | package | bytes | functions | instructions | certified | equations | Lean files | Lean CPU s | largest process MB |')
    out.append('|---|---|---:|---:|---:|---:|---:|---:|---:|---:|')
    tf = tc = ti = 0
    for r in sorted(rows, key=lambda r: r['bytes']):
        n = r['module'].replace('.wasm', '')
        m = man.get(n, {})
        out.append('| `%s` | %s %s | %s | %s | %s | %s | %s | %s | %s | %s |' % (
            n, m.get('package', '?'), m.get('version', ''), c(r['bytes']), c(r.get('funcs', 0)), c(r.get('instrs', 0)),
            ('**%s**' if r.get('certified') == r.get('funcs') and r.get('audit_ok') else '%s') % c(r.get('certified', 0)),
            c(r.get('equations', 0)), r.get('files', ''), c(r.get('cpu_lean', 0)), c(r.get('rss_mb', 0))))
        tf += r.get('funcs', 0); tc += r.get('certified', 0); ti += r.get('instrs', 0)
    out.append('| all | | | %s | %s | %s | | | | |' % (c(tf), c(ti), c(tc)))
    print('@@C_OOD@@')
    print('\n'.join(out))
