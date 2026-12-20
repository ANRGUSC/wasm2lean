#!/usr/bin/env python3
"""Scaling report of the large-modules track: Lean time and memory against module size.

  python3 bench/scaling.py RUN[=LABEL] ... [--ood WILDRUN[=LABEL] ...] [--out DIR]
                           [--point RUN/PROGRAM=LABEL]

RUN is a run of `bench/run.py eval --track large` (its results.json, or the per-module files
in done/ while it is still running); WILDRUN a run of `bench/wild.py` over third-party
binaries.  LABEL names the series in the figure (default: generated C, third party); the
runs of the generated track are drawn as lines, third-party modules as points.
Use --point to distinguish measurements taken on different hardware.
Prints a markdown table of time per instruction and peak process size and writes
DIR/scaling.svg: two panels, CPU seconds per thousand instructions and the largest Lean
process, against the number of instructions (log scale).  No plotting library: the SVG is
written by hand.
"""
import argparse, glob, json, math, os, sys
from html import escape

ROOT = os.path.dirname(os.path.abspath(__file__))

SURFACE, INK, INK2, GRID = '#ffffff', '#191919', '#666666', '#e5e5e5'
SERIES = ['#697586', '#0060ab', '#078166', '#a54810']


def split_label(arg, default):
    run, _, label = arg.partition('=')
    return run, label or default


def load_track(arg):
    run, label = split_label(arg, 'generated C')
    d = os.path.join(ROOT, 'results', run)
    rows = []
    rj = os.path.join(d, 'results.json')
    if os.path.exists(rj):
        rs = json.load(open(rj))['results']
    else:
        rs = [json.load(open(p)) for p in sorted(glob.glob(os.path.join(d, 'done', '*.json')))]
    for r in rs:
        items = r.get('items') or {}
        ok = sum(1 for v in items.values() if isinstance(v, dict) and v.get('lift') and v.get('cert') and v.get('diff'))
        rows.append(dict(name=r['prog'], split=r['split'], bytes=r['bytes'], functions=r['functions'], instrs=r['instrs'],
                         items=len(items), passed=ok, errors=len(r.get('errors') or []), wall=r['t_lean'], cpu=r['cpu_lean'],
                         mb=r['rss_mb'], files=r.get('files'), equations=r.get('equations'), kind=label,
                         line=True, axioms=r.get('axioms'), run=run))
    return rows


def load_wild(arg):
    run, label = split_label(arg, 'third party')
    d = os.path.join(ROOT, 'results', run)
    out = []
    for r in json.load(open(os.path.join(d, 'wild.json'))):
        if not r.get('instrs') or not r.get('audit_ok') or not r.get('decode_ok') or r.get('lean_error'):
            print(f"{r['module']}: incomplete certification, excluded from timing plot", file=sys.stderr)
            continue
        out.append(dict(name=os.path.basename(r['module']).replace('.wasm', ''), split='third party', bytes=r['bytes'],
                        functions=r['funcs'], instrs=r['instrs'], items=r['funcs'], passed=r.get('certified', 0),
                        wall=r['t_lean'], cpu=r['cpu_lean'], mb=r['rss_mb'], files=r.get('files'),
                        equations=r.get('equations'), kind=label, line=False, run=run))
    return out


def table(rows):
    L = ['| module | set | bytes | functions | instructions | items | passed | Lean wall s | Lean CPU s | '
         'CPU ms per instruction | largest process MB |',
         '|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|']
    order = []
    for r in rows:
        if r['kind'] not in order:
            order.append(r['kind'])
    for r in sorted(rows, key=lambda r: (order.index(r['kind']), r['instrs'])):
        L.append('| %s | %s | %s | %s | %s | %s | %s | %.0f | %.0f | %.2f | %.0f |' % (
            r['name'], r['split'] + ('' if len(order) < 2 else ', ' + r['kind']), format(r['bytes'], ','), format(r['functions'], ','), format(r['instrs'], ','),
            format(r['items'], ','), format(r['passed'], ','), r['wall'], r['cpu'], 1000.0 * r['cpu'] / r['instrs'], r['mb']))
    return '\n'.join(L)


def svg(rows, path):
    W, H = 1010, 440
    panels = [('CPU seconds per thousand instructions', lambda r: 1000.0 * r['cpu'] / r['instrs']),
              ('largest Lean process, MB', lambda r: r['mb'])]
    kinds = []
    for r in rows:
        if r['kind'] not in kinds:
            kinds.append(r['kind'])
    xs = [r['instrs'] for r in rows]
    lo, hi = min(xs) / 1.18, max(xs) * 1.18
    if len(kinds) > len(SERIES):
        raise ValueError(f'up to {len(SERIES)} series per chart')
    out = ['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 %d %d" width="%d" height="%d" '
           'font-family="system-ui, -apple-system, Segoe UI, sans-serif" font-size="12">' % (W, H, W, H),
           '<title>Lean checking time and peak memory by Wasm instruction count</title>',
           '<rect width="%d" height="%d" fill="%s"/>' % (W, H, SURFACE),
           '<text x="24" y="28" font-size="15" fill="%s">Checking cost against module size (large-modules track)</text>' % INK]
    # legend, one row above the panels
    lx = 24
    for i, k in enumerate(kinds if len(kinds) > 1 else []):
        out.append('<circle cx="%d" cy="50" r="5" fill="%s"/>' % (lx + 5, SERIES[i]))
        out.append('<text x="%d" y="54" fill="%s">%s</text>' % (lx + 15, INK2, escape(k)))
        lx += 30 + 7 * len(k)
    if any(r.get('passed') != r.get('items') for r in rows):
        out.append('<circle cx="%d" cy="50" r="5" fill="%s" stroke="%s" stroke-width="2"/>' %
                   (lx + 5, SURFACE, INK2))
        out.append('<text x="%d" y="54" fill="%s">Partial coverage</text>' % (lx + 15, INK2))
    pw, ph, top = 400, 270, 110
    for p, (title, f) in enumerate(panels):
        x0 = 70 + p * (pw + 100)
        ys = [f(r) for r in rows]
        ymax = max(ys) * 1.15 or 1
        step = 10 ** math.floor(math.log10(ymax / 2)) if ymax > 0 else 1
        while ymax / step > 6:
            step *= 2
        X = lambda v: x0 + pw * (math.log10(v) - math.log10(lo)) / (math.log10(hi) - math.log10(lo))
        Y = lambda v: top + ph - ph * v / ymax
        out.append('<text x="%d" y="%d" fill="%s">%s</text>' % (x0, top - 10, INK, title))
        t = 0.0
        while t <= ymax:
            out.append('<line x1="%d" x2="%d" y1="%.1f" y2="%.1f" stroke="%s" stroke-width="1"/>' % (x0, x0 + pw, Y(t), Y(t), GRID))
            out.append('<text x="%d" y="%.1f" text-anchor="end" fill="%s">%s</text>' % (x0 - 6, Y(t) + 4, INK2, ('%g' % t)))
            t += step
        # For two decades of inputs, include 20k and 50k as well as 100k.
        factors = (1, 2, 5) if hi / lo < 1000 else (1,)
        ticks = [m * 10**p for p in range(math.floor(math.log10(lo)), math.ceil(math.log10(hi)) + 1)
                 for m in factors if lo <= m * 10**p <= hi]
        for d in ticks or [xs[0]]:
            out.append('<line x1="%.1f" x2="%.1f" y1="%d" y2="%d" stroke="%s" stroke-width="1"/>' % (X(d), X(d), top + ph, top + ph + 4, INK2))
            out.append('<text x="%.1f" y="%d" text-anchor="middle" fill="%s">%s</text>' % (
                X(d), top + ph + 18, INK2, '{:,}'.format(int(d))))
        out.append('<text x="%d" y="%d" text-anchor="middle" fill="%s">Wasm instructions in the module (log scale)</text>' % (
            x0 + pw / 2, top + ph + 38, INK2))
        for i, k in enumerate(kinds):
            pts = sorted((r['instrs'], f(r), r['name'], r.get('passed') == r.get('items'))
                         for r in rows if r['kind'] == k)
            if len(pts) > 1 and all(r['line'] for r in rows if r['kind'] == k):
                out.append('<polyline fill="none" stroke="%s" stroke-width="2" points="%s"/>' % (
                    SERIES[i], ' '.join('%.1f,%.1f' % (X(a), Y(b)) for a, b, _, _ in pts)))
            for a, b, nm, complete in pts:
                fill, stroke = (SERIES[i], SURFACE) if complete else (SURFACE, SERIES[i])
                out.append('<circle cx="%.1f" cy="%.1f" r="5" fill="%s" stroke="%s" stroke-width="2"><title>%s: %s instructions, %.2f</title></circle>' % (
                    X(a), Y(b), fill, stroke, escape(nm), '{:,}'.format(a), b))
    out.append('</svg>')
    with open(path, 'w') as dest:
        dest.write('\n'.join(out) + '\n')


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('runs', nargs='+')
    ap.add_argument('--ood', nargs='*', default=[])
    ap.add_argument('--point', action='append', default=[], metavar='RUN/PROGRAM=LABEL')
    ap.add_argument('--out', default=None)
    a = ap.parse_args()
    rows = [r for run in a.runs for r in load_track(run)] + [r for run in a.ood for r in load_wild(run)]
    if not rows:
        sys.exit('no modules')
    for arg in a.point:
        key, _, label = arg.partition('=')
        matches = [r for r in rows if r['run'] + '/' + r['name'] == key]
        if len(matches) != 1 or not label:
            ap.error(f'expected a single module and a label, got {arg!r}')
        matches[0].update(kind=label, line=False)
    print(table(rows))
    for k in dict.fromkeys(r['kind'] for r in rows if r['line']):
        gen = sorted((r for r in rows if r['kind'] == k), key=lambda r: r['instrs'])
        if len(gen) > 1:
            a0, a1 = gen[0], gen[-1]
            print('\n%s: CPU per instruction %.1f ms at %s instructions, %.1f ms at %s (x%.2f for x%.1f instructions)' % (
                k, 1000 * a0['cpu'] / a0['instrs'], format(a0['instrs'], ','), 1000 * a1['cpu'] / a1['instrs'],
                format(a1['instrs'], ','), (a1['cpu'] / a1['instrs']) / (a0['cpu'] / a0['instrs']), a1['instrs'] / a0['instrs']))
    out = a.out or os.path.join(ROOT, 'results', a.runs[0])
    os.makedirs(out, exist_ok=True)
    svg(rows, os.path.join(out, 'scaling.svg'))
    print('wrote %s' % os.path.join(out, 'scaling.svg'))


if __name__ == '__main__':
    main()
