"""Runtime-only observations and checked WASI results must stay distinguishable."""
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

from bench import wasi


class WasiEvidence(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.module = self.root / 'guest.wasm'
        self.module.write_bytes(b'\0asm\1\0\0\0')
        self.fixture = self.root / 'fixture'
        self.fixture.mkdir()
        (self.fixture / 'data').write_text('input')
        self.case = {'name': 'sample', 'args': ['foo'], 'root': str(self.fixture)}
        self.mod = {'id': 'guest', 'wasm': str(self.module), 'cases': [self.case],
                    'family': 'sample', 'cfg': 'original', 'prog': 'guest'}

    def evaluate(self, indexed=False):
        result = dict(status='exit', code=0, stdout='', stderr='', files={})
        runs = dict.fromkeys(('model', 'node', 'wasmtime'), result)
        with patch.object(wasi, 'run_case', return_value=(runs, [])):
            return wasi.eval_module(self.mod, str(self.root), 10, 1, False, indexed=indexed)

    def test_differential_only_has_no_certificate_or_lift(self):
        row = self.evaluate()
        item = row['items']['sample']
        self.assertIsNone(item['lift'])
        self.assertIsNone(item['cert'])
        self.assertTrue(wasi.item_passes(item, False))
        self.assertFalse(wasi.item_passes(item, True))
        summary = wasi.summarize([row], 'example', lifted=False)
        self.assertIn('certification skipped', summary)
        self.assertNotIn('ALL THREE', summary)
        self.assertNotIn('FAIL', summary)

    def test_checker_failure_cannot_be_masked_by_clean_audit_output(self):
        result = dict(status='exit', code=0, stdout='', stderr='', files={})
        runs = dict.fromkeys(('model', 'node', 'wasmtime'), result)
        failed = dict(ok=False, bad=[], timed_out=False, audit=dict(theorems=1, axioms=[], decode_axioms=[]),
                      t_lift=0, wall=0, cpu=0, rss_mb=1, files=[], lean_bytes=0, out='')
        with patch.object(wasi, 'run_case', return_value=(runs, [])), \
                patch('wasm2lean.lift.ModuleLifter') as lifter, \
                patch('wasm2lean.check.check', return_value=failed):
            lifter.return_value.report = dict(functions={}, skipped=[], equations=0)
            row = wasi.eval_module(self.mod, str(self.root), 10, 1, True)
        self.assertTrue(row['items']['sample']['lift'])
        self.assertFalse(row['items']['sample']['cert'])
        self.assertTrue(row['errors'])

    def test_resume_binds_runner_budget_verification_and_module(self):
        for runner in ('direct', 'indexed'):
            with self.subTest(runner=runner):
                row = self.evaluate(runner == 'indexed')
                identity = dict(runner=runner, lift=False, run_timeout=120)
                wasi.validate_cached(row, self.mod, identity)
                for key, changed in [('runner', 'other'), ('run_timeout', 121),
                                     ('lift_requested', True), ('sha256', 'different'),
                                     ('id', 'other'), ('items', {})]:
                    with self.assertRaisesRegex(ValueError, 'mismatched'):
                        wasi.validate_cached({**row, key: changed}, self.mod, identity)

    def test_resume_rejects_changed_same_name_inputs(self):
        row = self.evaluate()
        identity = dict(runner='direct', lift=False, run_timeout=120)
        for changes in ({'args': ['bar']}, {'stdin_hex': '01'}, {'env': {'x': '3'}}):
            with self.subTest(changes=changes), self.assertRaisesRegex(ValueError, 'mismatched'):
                wasi.validate_cached(row, dict(self.mod, cases=[{**self.case, **changes}]), identity)
        (self.fixture / 'data').write_text('other')
        with self.assertRaisesRegex(ValueError, 'mismatched'):
            wasi.validate_cached(row, self.mod, identity)

    def test_missing_duplicate_or_empty_cases_are_not_default_cases(self):
        with self.assertRaises(FileNotFoundError):
            wasi.cases_of({'id': 'guest', 'cases_file': str(self.root / 'missing.json')})
        for cases in ([], [self.case, self.case], [{}, {'name': 'default'}]):
            with self.assertRaisesRegex(ValueError, 'empty or duplicate'):
                wasi.cases_of(dict(self.mod, cases=cases))
        self.assertEqual(wasi.cases_of({'id': 'guest'}), [{'name': 'default'}])


if __name__ == '__main__':
    unittest.main()
