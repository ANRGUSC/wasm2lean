"""Regression gates must catch missing, shortened and contradictory reports."""
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch
from xml.etree import ElementTree
import campaign_totals as totals
from collect_regression import collect
from regress import LINK, STEPS, verdict
from scaling import svg

RESULTS = Path(__file__).resolve().parent / 'results'


class RegressionGates(unittest.TestCase):
    def test_equal_totals_do_not_hide_new_losses(self):
        old = {('a', 'f'): (True, True, True), ('b', 'f'): (True, False, True)}
        new = {('a', 'f'): old['b', 'f'], ('b', 'f'): old['a', 'f']}
        self.assertEqual(totals.changes(old, new), ([('b', 'f', 'cert')], [('a', 'f', 'cert')]))
        self.assertEqual(totals.changes(old, old), ([], []))
        with self.assertRaisesRegex(ValueError, 'item or vector count'):
            totals.changes(old, {('c', 'f'): old['a', 'f'], ('b', 'f'): old['b', 'f']})

    def test_replay_requires_real_verdicts_and_consistent_evidence(self):
        with tempfile.TemporaryDirectory() as d, patch.object(totals, 'RESULTS', Path(d)):
            folder = Path(d, 'r')
            folder.mkdir()
            item = dict(lift=True, cert=True, diff=True, vectors=16)
            row = dict(id='a', prog='a', cfg='O1', family='c', split='dev', items={'f': item})
            doc = dict(run='r', results=[row], commit='a' * 7)

            def read():
                (folder / 'results.json').write_text(json.dumps(doc))
                return totals.read_items('r', 'dev', 1, 'a' * 40)[0]

            original = read()
            item['vectors'] = 1
            with self.assertRaisesRegex(ValueError, 'vector count'):
                totals.changes(original, read())
            item['cert'] = 1
            with self.assertRaisesRegex(ValueError, 'malformed'):
                read()
            item['cert'] = True
            doc['results'].append(row)
            with self.assertRaisesRegex(ValueError, 'duplicate'):
                read()
            doc['commit'] = 'b' * 7
            with self.assertRaisesRegex(ValueError, 'commit'):
                read()

    def test_reject_foreign_filtered_or_incomplete_group(self):
        with tempfile.TemporaryDirectory() as d:
            group = Path(d, 'regression-corpus')
            root = group / 'bench/results/test-regression'
            (root / 'work').mkdir(parents=True)
            sha = 'a' * 40
            step = dict(commit=sha, command=STEPS['heldout'][0].format(n='test-heldout'))
            report = dict(name='test', steps={'heldout': step})
            (root / 'regression.json').write_text(json.dumps(report))
            (root / 'work/heldout.log').write_text('example')
            for key, filt in [('dev', 'None'), ('heldout', 'partial'), ('rust-heldout', 'None')]:
                (group / 'touch.log').write_text(f'run=test-{key} commit={sha} filter={filt} modules=1')
                with self.assertRaisesRegex(ValueError, 'event'):
                    collect(Path(d), 'test')
            (group / 'touch.log').write_text(f'run=test-heldout commit={sha} filter=None modules=85')
            with self.assertRaisesRegex(ValueError, 'missing steps'):
                collect(Path(d), 'test')

    def test_last_lifter_error_survives_resume(self):
        with tempfile.TemporaryDirectory() as d:
            root = Path(d)
            cmd = [sys.executable, RESULTS.parent / 'wild.py', '--name', root / 'run', '--dir', root]
            self.assertEqual(subprocess.run(cmd, capture_output=True).returncode, 2)
            (root / 'broken.wasm').write_bytes(b'invalid')
            for args in ([], ['--resume']):
                p = subprocess.run(cmd + args, capture_output=True)
                self.assertEqual(p.returncode, 1, p.stderr)
                rows = json.loads((root / 'run/wild.json').read_text())
                self.assertEqual(len(rows), 1)
                self.assertIn('error', rows[0])
                self.assertEqual(rows[0]['certified'], 0)

    def test_plot_one_point_and_escape_names(self):
        with tempfile.TemporaryDirectory() as d:
            path = Path(d) / 'one.svg'
            svg([dict(name='x&y', kind='<a>', instrs=1000, cpu=0, mb=0, line=False)], path)
            root = ElementTree.parse(path)
            self.assertIn('x&y', ''.join(root.getroot().itertext()))

    def test_every_step_needs_a_report(self):
        for step in STEPS:
            self.assertFalse(verdict(step, 0, 'done'), step)
        self.assertFalse(verdict('controls', 0, 'controls and stress cases: all as expected'))
        self.assertFalse(verdict('trap-mutants', 0, '1 mutant, 1 killed by bench/trap_store.py'))

    def test_spec_link_needs_both_totals(self):
        all_rows = 'files 260  commands 65529  pass 59668  fail 0  skip 5861\n'
        subset = 'files that link instances 34  commands 6720  pass 5744  fail 0  skip 976\n'
        self.assertTrue(verdict('spec-link', 0, all_rows + subset))
        self.assertFalse(verdict('spec-link', 0, all_rows.replace('fail 0', 'fail 1') + subset))
        self.assertFalse(verdict('spec-link', 0, subset))

    def test_wasi_suite_needs_both_floors(self):
        text = ('items (module x case): 72\n  agree with both runtimes    %d  81.94%%\n'
                '    the two runtimes agree with each other on 59; the model agrees with Node on 59, with wasmtime on 70\n'
                '  the expectation the test states for itself (exit code, output) is met by: model %d, node 59, wasmtime 71  of 72\n')
        self.assertTrue(verdict('wasi-suite', 0, text % (59, 71)))
        self.assertTrue(verdict('wasi-suite-base', 0, text % (50, 51)))
        self.assertFalse(verdict('wasi-suite', 0, text % (58, 71)))
        self.assertFalse(verdict('wasi-suite', 0, text % (59, 70)))
        self.assertFalse(verdict('wasi-suite', 0, (text % (59, 71)).replace(': 72', ': 71')))

    def test_every_step_is_in_the_full_regression(self):
        script = (Path(__file__).parent / 'regression_group.sh').read_text()
        groups = set(re.findall(r'steps=([a-z][a-z,-]*)', script)) - {'props-dev', 'props-heldout'}
        run = {s for g in groups for s in g.split(',')} | {'props-dev', 'props-heldout', 'wasi-heldout',
                                                          'rustwasi-dev', 'rustwasi-heldout'}
        run = (run - {'link'}) | set(LINK)
        self.assertEqual(set(STEPS) - run, set())

    def test_full_counts_and_known_miss(self):
        for step, run in [('dev', 'c2-E3-dev'), ('heldout', 'c2-E3-heldout'),
                          ('floats-heldout', 'c2-B-floats-heldout'),
                          ('fuzz-link', 'full-51901224467-fuzz-link'), ('rustwasi-dev', 'c2-H-rustwasi-dev-01'),
                          ('wasi-dev', 'c2-F2-wasi-dev'),
                          ('props-dev', 'c2-E3-props-dev'), ('props-heldout', 'c2-E3-props-heldout'),
                          ('summaries-dev', 'c2-E3-summaries-dev')]:
            report = (RESULTS / run / 'summary.txt').read_text()
            self.assertTrue(verdict(step, 0, report), step)
            self.assertFalse(verdict(step, 1, report), step)
            self.assertFalse(verdict(step, 0, 'runner finished'), step)
        # What was enough in campaign 2 is a regression now.
        for step, run in [('multi-dev', 'c2-G3-multi-dev'), ('fuzz-link', 'c2-G3-fuzz-link'), ('wasi-ood', 'c2-F2-wasi-ood')]:
            self.assertFalse(verdict(step, 0, (RESULTS / run / 'summary.txt').read_text()), step)
        for step, passed, total in [('multi-dev', 258, 261), ('wasi-ood', 59, 72)]:
            text = 'items (x): %d\n  ALL THREE   %d  99%%\n'
            self.assertTrue(verdict(step, 0, text % (total, passed)), step)
            self.assertFalse(verdict(step, 0, text % (total, passed - 1)), step)
        self.assertFalse(verdict('dev', 0, 'items (exported functions): 1\n  ALL THREE   1   100.00%'))
        self.assertFalse(verdict('wasi-heldout', 0, (RESULTS / 'c2-F2-wasi-heldout/summary.txt').read_text()))

    def test_properties_cannot_drop_open_pairs(self):
        old = (RESULTS / 'c2-E3-props-dev/summary.txt').read_text()
        self.assertFalse(verdict('props-dev', 0, old.replace('1018 of 1060', '1018 of 1018')))
        self.assertFalse(verdict('props-dev', 0, old.replace('761 of 1060', '760 of 1060')))


if __name__ == '__main__':
    unittest.main()
