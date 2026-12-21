"""A replay binds the raw bytes, lifting scope and exact generated sources."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
# One exported () -> () function named f with no callees.
MODULE = bytes.fromhex(
    '0061736d01000000 010401600000 03020100 07050101660000 0a040102000b')
EXTRA = b'\0\2\1z'  # a valid execution-neutral custom section


class InputIdentity(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.tmp = Path(tmp.name)
        self.module = self.tmp / 'm.wasm'
        self.module.write_bytes(MODULE)
        self.report = self.tmp / 'report.json'
        self.output = self.tmp / 'M.lean'
        self.check = ['check', self.module, '--report', self.report, '-d', self.tmp / 'cert']
        self.lift = ['lift', self.module, '--report', self.report, '-o', self.output]

    def cli(self, *args, code=0):
        run = subprocess.run([sys.executable, '-m', 'wasm2lean', *args], cwd=ROOT, text=True,
                             env={**os.environ, 'WASM2LEAN_LEAN_DIR': str(self.tmp / 'no-setup')},
                             capture_output=True)
        self.assertNotIn('Traceback', run.stderr)
        self.assertEqual(run.returncode, code, run.stderr)
        return run.stderr

    def test_changed_bytes_fail_and_replace_old_verdict(self):
        expected = hashlib.sha256(MODULE).hexdigest()
        self.module.write_bytes(MODULE + EXTRA)
        self.report.write_text('{"check":{"certified":true}}')
        self.assertIn('input SHA-256 mismatch', self.cli(*self.check, '--expect-input-sha256', expected, code=1))
        self.assertEqual(json.loads(self.report.read_text()), {
            'check': {'certified': False, 'status': 'input-mismatch'},
            'input_sha256': hashlib.sha256(MODULE + EXTRA).hexdigest(),
            'expected_input_sha256': expected,
        })
        self.module.write_bytes(MODULE)
        self.cli(*self.lift, '--expect-input-sha256', expected)
        self.assertEqual(json.loads(self.report.read_text())['input_identity']['certified_bytes_sha256'], expected)

    def test_same_exact_claim_across_name_and_index(self):
        self.cli(*self.lift, '--func', 'f')
        report = json.loads(self.report.read_text())
        pin = report['claim_sha256']
        self.assertEqual(pin, hashlib.sha256(json.dumps(
            report['claim'], sort_keys=True, separators=(',', ':')).encode()).hexdigest())
        self.assertEqual(report['claim']['lean_files'], {'M.lean': hashlib.sha256(self.output.read_bytes()).hexdigest()})
        self.assertEqual(report['claim']['scope'], [0])
        self.assertNotIn('check', report)  # generation alone is never a positive certificate
        self.cli(*self.lift, '--func', '0', '--keep-custom', '--expect-claim-sha256', pin.upper())
        self.assertEqual(report, json.loads(self.report.read_text()))

    def test_changed_claim_refused_before_lean(self):
        self.cli(*self.lift, '--func', 'f')
        pin = json.loads(self.report.read_text())['claim_sha256']
        # Same set of functions, different request. A no-callees replay must
        # be refused even when it generates exactly the same Lean text.
        for change in ([], ['--func', 'f', '--no-callees'], ['--func', 'f', '-n', 'Other'],
                       ['--func', 'f', '--strip-custom'], ['--func', 'f', '--split']):
            with self.subTest(change=change):
                self.assertIn('claim SHA-256 mismatch', self.cli(
                    *self.check, *change, '--expect-claim-sha256', pin, code=1))
                report = json.loads(self.report.read_text())
                self.assertEqual(report['check'], {'certified': False, 'status': 'claim-mismatch'})
                self.assertNotEqual(report['claim_sha256'], pin)
                self.assertFalse((self.tmp / 'cert').exists())
        # A changed raw input must also fail with only the claim pinned.
        self.module.write_bytes(MODULE + EXTRA)
        original = self.output.read_bytes()
        self.assertIn('claim SHA-256 mismatch', self.cli(
            *self.lift, '--func', 'f', '--expect-claim-sha256', pin, code=1))
        self.assertEqual(self.output.read_bytes(), original)

    def test_early_refusals_invalidate_reports_and_profiles(self):
        profile = self.tmp / 'profile.json'
        for data, args, message in ((MODULE, ['--func', 'other'], 'no function named'),
                                    (MODULE, [], 'wasm2lean setup'),
                                    (b'bad', [], 'bad magic/version')):
            self.module.write_bytes(data)
            self.report.write_text('{"check":{"certified":true}}')
            profile.write_text('{"certified":true}')
            self.assertIn(message, self.cli(*self.check, *args, '--profile', profile, code=1))
            self.assertFalse(json.loads(self.report.read_text())['check']['certified'])
            self.assertFalse(json.loads(profile.read_text())['certified'])

    def test_path_aliases_cannot_overwrite_input(self):
        hardlink = self.tmp / 'hardlink'
        os.link(self.module, hardlink)
        symlink = self.tmp / 'symlink'
        symlink.symlink_to(self.module)
        for path in (self.module, hardlink, symlink):
            for args in (['check', self.module, '--report', path], [*self.check, '--profile', path],
                         ['lift', self.module, '-o', path]):
                self.assertIn('cannot replace', self.cli(*args, code=2))
                self.assertEqual(self.module.read_bytes(), MODULE)

    def test_source_pin_and_invalid_digest_refused(self):
        self.output.write_text('theorem changed : True := trivial\n')
        self.assertIn('Lean source SHA-256 mismatch', self.cli(
            'lean', self.output, '--expect-source-sha256', 'a' * 64, code=1))
        for flag in ('--expect-input-sha256', '--expect-claim-sha256'):
            self.assertIn('64 hexadecimal', self.cli(*self.check, flag, '', code=2))


if __name__ == '__main__':
    unittest.main()
