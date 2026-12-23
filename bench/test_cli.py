"""Acceptance and refusal checks for the user-facing commands."""
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

import nanoda

ROOT = Path(__file__).resolve().parents[1]


class CommandLine(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.tmp = Path(directory.name)
        self.wasm = self.tmp / 'example.wasm'
        self.report = self.tmp / 'report.json'

    def cli(self, *args, code=0):
        p = subprocess.run([sys.executable, '-m', 'wasm2lean', *args], cwd=ROOT, text=True,
                           stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        self.assertNotIn('Traceback', p.stdout)
        self.assertEqual(p.returncode, code, p.stdout)
        return p.stdout

    def test_coverage(self):
        wat = self.wasm.with_suffix('.wat')
        wat.write_text('''(module (import "env" "external" (func))
          (memory 1) (data "a")
          (func (export "good") (result i32) i32.const 7)
          (func (export "unsupported") (result i32) return_call 1))''')
        subprocess.run(['node', ROOT / 'bench/wat2wasm.js', ROOT / 'tools/node_modules/wabt',
                        wat, self.wasm], check=True)
        args = ['check', self.wasm, '-d', self.tmp, '--report', self.report]
        for f in ('0', '3'):
            self.assertIn('import or does not exist', self.cli(*args, '--func', f, code=1))
        self.assertIn('scope: selected functions only', self.cli(*args, '--func', 'good'))
        check = json.loads(self.report.read_text())['check']
        self.assertEqual(check['scope'], [1])
        self.assertTrue(check['certified'])
        root = self.tmp / 'Example.olean'
        self.assertTrue(root.is_file())
        self.assertIn('RESULT: NOT certified', self.cli(*args, '--split', code=1))
        report = json.loads(self.report.read_text())
        self.assertTrue(report['check']['partial'] or report['skipped'])
        self.assertFalse(report['check']['certified'])
        self.assertFalse(root.exists(), 'the previous successful check left a stale import')

    def test_validity(self):
        """`check --valid`: a kernel theorem for a valid module; for one that is certified but not
        valid (two exports of one name) the rule it breaks, no theorem, and a failing exit code"""
        code = b'\x01\x05\x01\x60\x00\x01\x7f' b'\x03\x02\x01\x00' b'\x07%s' b'\x0a\x06\x01\x04\x00\x41\x2a\x0b'
        head = b'\x00asm\x01\x00\x00\x00'
        args = ['check', self.wasm, '-d', self.tmp, '--valid', '--report', self.report]
        self.wasm.write_bytes(head + code % b'\x05\x01\x01f\x00\x00')
        self.assertIn('Example.valid proved in the kernel', self.cli(*args))
        self.assertEqual(json.loads(self.report.read_text())['check']['valid'], 'proved')
        self.wasm.write_bytes(head + code % b'\x09\x02\x01f\x00\x00\x01f\x00\x00')
        self.assertIn('NOT proved: invalid duplicate export name', self.cli(*args, code=1))
        self.assertEqual(json.loads(self.report.read_text())['check']['valid'], 'invalid duplicate export name')

    def test_ready_schedule_preserves_exact_sources_and_verdict(self):
        wat = self.wasm.with_suffix('.wat')
        wat.write_text('(module (func (export "answer") (result i32) i32.const 42))')
        subprocess.run(['node', ROOT / 'bench/wat2wasm.js', ROOT / 'tools/node_modules/wabt',
                        wat, self.wasm], check=True)
        reports, lean_files = [], []
        for scheduler, options in [('layers', ()), ('ready', ('--ready-schedule',))]:
            out = self.tmp / scheduler
            profile = self.tmp / (scheduler + '.json')
            self.cli('check', self.wasm, '--split', '--keep-custom', '-d', out, '-j', '2',
                     '--profile', profile, '--report', self.report, *options,
                     *(['--expect-claim-sha256', reports[0]['claim_sha256']] if reports else []))
            reports.append(json.loads(self.report.read_text()))
            lean_files.append({p.relative_to(out): p.read_bytes() for p in out.rglob('*.lean')})
            measured = json.loads(profile.read_text())
            self.assertTrue(measured['certified'])
            self.assertEqual(measured['scheduler'], scheduler)
            self.assertEqual(measured['input_identity'], reports[-1]['input_identity'])
            self.assertEqual(measured['claim_sha256'], reports[-1]['claim_sha256'])
            self.assertEqual(reports[-1]['claim']['lean_files'],
                             {p.as_posix(): hashlib.sha256(data).hexdigest() for p, data in lean_files[-1].items()})
            self.assertFalse(measured['unstarted'])
            self.assertEqual(len(measured['per_file']), len(lean_files[-1]))
        self.assertEqual(reports[0], reports[1])
        self.assertEqual(lean_files[0], lean_files[1])
        proof = self.tmp / 'Rechecked.lean'
        proof.write_text('import Example\nopen Wasm2Lean\n'
                         'theorem Rechecked.exact : decode Example.bytes = some Example.module := Example.decode_eq\n')
        self.cli('lean', proof, '-d', out, '--require-kernel', 'Rechecked.exact',
                 '--expect-source-sha256', hashlib.sha256(proof.read_bytes()).hexdigest())
        original = self.wasm.read_bytes()
        self.assertIn('cannot replace the Wasm input', self.cli(
            'check', self.wasm, '--profile', self.wasm, code=2))
        self.assertEqual(self.wasm.read_bytes(), original)
        self.assertIn('input SHA-256 mismatch', self.cli(
            'check', self.wasm, '--profile', profile, '--report', self.report,
            '--expect-input-sha256', '0' * 64, code=1))
        self.assertFalse(json.loads(profile.read_text())['certified'])

    def test_unaudited_admission(self):
        snippet = self.tmp / 'Unproved.lean'
        snippet.write_text('theorem unproved : False := by sorry\n')
        self.assertIn('sorry', self.cli('lean', snippet, code=1))

    def test_exact_theorem_and_required_kernel_axioms(self):
        source = self.tmp / 'Facts.lean'
        source.write_text('theorem holdsTrue : True := trivial\n'
                          'axiom assumed : False\ntheorem needsAssumption : False := assumed\n'
                          'def ordinary : Nat := 5\n'
                          '#eval IO.println "\'missing\' does not depend on any axioms"\n')
        args = ['lean', source, '--expect-source-sha256', hashlib.sha256(source.read_bytes()).hexdigest(),
                '--require-kernel', 'holdsTrue']
        self.assertIn('checked kernel-only theorems in this file: holdsTrue', self.cli(*args))
        for name in ('missing', 'needsAssumption', 'ordinary', 'True.intro', 'Nat.add_comm'):
            self.assertIn('required kernel-only theorem check failed',
                          self.cli(*args, '--require-kernel', name, code=1))
        source.write_text('theorem holdsTrue : 0 = 0 := rfl\n#print axioms holdsTrue\n')
        self.assertIn('Lean source SHA-256 mismatch', self.cli(*args, code=1))

    def test_independent_refusal(self):
        controls = ROOT / 'bench/results/c2-C3-nanoda-controls/nanoda.json'
        for row in json.loads(controls.read_text()):
            self.assertTrue(nanoda.refused_as_expected(row))
            for change in (dict(rc=-9), dict(rc=1, output='another error'), dict(ok=True)):
                self.assertFalse(nanoda.refused_as_expected({**row, **change}))
            self.assertFalse(nanoda.refused_as_expected(
                dict(module=row['module'], ok=False, error='leanexport failed')))


if __name__ == '__main__':
    unittest.main()
