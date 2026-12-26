#!/usr/bin/env python3
"""One verdict over the groups of .github/workflows/regression.yml.

  python3 bench/regression_verdict.py --show DIR            the results of one group, with the
                                                            end of the log of every failed step
  python3 bench/regression_verdict.py DIR --commit SHA --matrix RESULT

The second form reads every regression.json below DIR and requires each step of
bench/regress.py exactly once, passed, at the commit SHA.  Tracked files that a
build step rewrote are reported (`tracked_fixture_changes`) and are no failure.
"""
import argparse, json, os, sys
from pathlib import Path
from regress import STEPS


def show(folder):
    f = folder / 'regression.json'
    if not f.exists():
        sys.exit('no results: %s is missing' % f)
    for step, e in json.loads(f.read_text())['steps'].items():
        print('%s %s  %.0f s  %s' % ('ok  ' if e['ok'] else 'FAIL', step, e['wall'], ' | '.join(e['headline'])))
        if not e['ok']:
            log = folder / 'work' / (step + '.log')
            print(''.join('    ' + l for l in (log.read_text(errors='replace').splitlines(True)[-150:] if log.exists() else ['no log\n'])))


def audit(folder, commit, matrix):
    rows, duplicates = {}, set()
    for path in sorted(folder.rglob('regression.json')):
        for step, e in json.loads(path.read_text())['steps'].items():
            if step in rows:
                duplicates.add(step)
            rows[step] = e
    out = dict(commit=commit, matrix_result=matrix, total=len(STEPS),
               missing=sorted(set(STEPS) - set(rows)), unexpected=sorted(set(rows) - set(STEPS)),
               duplicate_steps=sorted(duplicates),
               revision_mismatch=sorted(s for s, e in rows.items() if e.get('commit') != commit),
               failed=sorted(s for s, e in rows.items() if e.get('ok') is not True or e.get('rc') != 0),
               tracked_fixture_changes=sorted(s for s, e in rows.items() if e.get('dirty')))
    bad = duplicates.union(out['revision_mismatch'], out['failed'])
    out['passed'] = len(set(STEPS) & set(rows) - bad)
    ok = out['passed'] == len(STEPS) and not out['unexpected'] and matrix == 'success'
    table = ['| step | result | wall s |', '|---|---|---:|']
    for s in STEPS:
        if s in rows:
            table.append('| %s | %s %s | %.0f |' % (s, 'FAILED:' if s in bad else 'ok:',
                                                   ' / '.join(rows[s]['headline']).replace('|', '/'), rows[s]['wall']))
        else:
            table.append('| %s | MISSING | |' % s)
    text = '## Full regression\n\n**%d of %d steps passed** at `%s`\n\n%s\n\n```json\n%s\n```\n' % (
        out['passed'], len(STEPS), commit, '\n'.join(table), json.dumps(out, indent=2))
    print(text)
    if os.environ.get('GITHUB_STEP_SUMMARY'):
        with open(os.environ['GITHUB_STEP_SUMMARY'], 'a', encoding='utf-8') as f:
            f.write(text)
    Path('full-regression-verdict.json').write_text(json.dumps(out, indent=2) + '\n')
    return ok


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('folder', type=Path)
    ap.add_argument('--show', action='store_true')
    ap.add_argument('--commit')
    ap.add_argument('--matrix', default='success')
    a = ap.parse_args()
    if a.show:
        show(a.folder)
    else:
        if not a.commit:
            ap.error('--commit is needed')
        sys.exit(0 if audit(a.folder, a.commit, a.matrix) else 1)
