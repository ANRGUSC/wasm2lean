"""Check setup diagnostics without compiling or installing Lean."""
import os
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from wasm2lean import runtime


class SetupCheck(unittest.TestCase):
    def setUp(self):
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.project = Path(temp.name)
        env = patch.dict(os.environ, WASM2LEAN_LEAN_DIR=temp.name)
        env.start()
        self.addCleanup(env.stop)
        (self.project / 'lean-toolchain').write_text('leanprover/lean4:v4.37.1\n')
        build = self.project / '.lake/build'
        (build / 'lib/lean').mkdir(parents=True)
        (build / 'lib/lean/Wasm2Lean.olean').touch()
        (build / 'bin').mkdir()
        for name in runtime._TARGETS[1:]:
            (build / 'bin' / name).touch(mode=0o755)

    @patch('wasm2lean.check.run_lean')
    def test_wrong_version_or_unavailable(self, lean):
        for version in ('Lean (version 4.37.10, Linux)', 'unknown'):
            lean.return_value = dict(out=version, timed_out=False, rc=0)
            with self.subTest(output=version), self.assertRaises(RuntimeError):
                runtime.check_setup()
        lean.return_value = dict(out='Lean (version 4.37.1, Linux)', timed_out=True, rc=0)
        with self.assertRaises(RuntimeError):
            runtime.check_setup()
        lean.return_value.update(timed_out=False, rc=1)
        with self.assertRaises(RuntimeError):
            runtime.check_setup()

    @patch('wasm2lean.check.run_lean')
    def test_installed_runners_and_pin(self, lean):
        lean.return_value = dict(out='Lean (version 4.37.1, Linux)', timed_out=False, rc=0)
        info = runtime.check_setup()
        self.assertEqual(info['lean_version'], '4.37.1')
        self.assertEqual(info['runners'], ['w2lrun', 'w2lspec', 'w2lwasi', 'w2llink'])
        self.assertEqual(info['project_sha256'], runtime.lean_source_id())
        (self.project / '.lake/build/bin/w2lspec').chmod(0o644)
        with self.assertRaisesRegex(RuntimeError, 'w2lspec'):
            runtime.check_setup()
