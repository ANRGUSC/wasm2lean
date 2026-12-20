"""The CLI rejects a changed Wasm input before reusing a previous check report."""
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]


class InputIdentity(unittest.TestCase):
    def test_changed_bytes_fail_and_replace_old_verdict(self):
        raw = b'\0asm\1\0\0\0'
        expected = hashlib.sha256(raw).hexdigest()
        with tempfile.TemporaryDirectory() as tmp:
            p = Path(tmp)
            module, report = p / 'empty.wasm', p / 'report.json'
            # A valid custom section changes identity without changing execution.
            modified = raw + b'\0\2\1z'
            module.write_bytes(modified)
            report.write_text('{"check":{"certified":true}}')
            run = subprocess.run([sys.executable, '-m', 'wasm2lean', 'check', module, '--report', report,
                                  '--expect-input-sha256', expected], cwd=ROOT, capture_output=True)
            self.assertEqual(run.returncode, 1)
            self.assertIn(b'input SHA-256 mismatch', run.stderr)
            self.assertEqual(json.loads(report.read_text()), {
                'check': {'certified': False, 'status': 'input-mismatch'},
                'input_sha256': hashlib.sha256(modified).hexdigest(),
                'expected_input_sha256': expected,
            })
            # The expected digest can be supplied for a non-kernel lift too.
            target = p / 'Empty.lean'
            module.write_bytes(raw)
            run = subprocess.run([sys.executable, '-m', 'wasm2lean', 'lift', module, '-o', target,
                                  '--report', report, '--expect-input-sha256', expected],
                                 cwd=ROOT, capture_output=True)
            self.assertEqual(run.returncode, 0, run.stderr.decode())
            self.assertEqual(json.loads(report.read_text())['input_identity']['certified_bytes_sha256'], expected)


if __name__ == '__main__':
    unittest.main()
