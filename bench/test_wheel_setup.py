"""Smoke the user-facing wheel without the checkout on cwd or Python path."""
from pathlib import Path
import os
import subprocess
import sys
import tempfile
import unittest
import venv

ROOT = Path(__file__).resolve().parents[1]


class WheelSetup(unittest.TestCase):
    def test_isolated_install(self):
        with tempfile.TemporaryDirectory() as t:
            w = Path(t)
            wheelhouse = w / 'wheelhouse'
            subprocess.run([sys.executable, '-m', 'pip', 'wheel', '--no-deps',
                            '--no-build-isolation', '-w', wheelhouse, ROOT], check=True)
            wheels = list(wheelhouse.glob('*.whl'))
            self.assertEqual(len(wheels), 1)
            venv.EnvBuilder(with_pip=True).create(w / 'venv')
            python = w / 'venv/bin/python'
            cli = w / 'venv/bin/wasm2lean'
            env = os.environ.copy()
            env.pop('PYTHONPATH', None)
            env.update(XDG_CACHE_HOME=str(w / 'cache'), WASM2LEAN_LEAN_DIR=str(w / 'runtime'))
            subprocess.run([python, '-m', 'pip', 'install', '--no-index', '--no-deps', wheels[0]],
                           cwd=w, env=env, check=True)
            for _ in range(2):
                subprocess.run([cli, 'setup', '--source-only'], cwd=w, env=env, check=True)
            for file in ('lean-toolchain', 'lakefile.toml', 'lake-manifest.json', 'WasiMain.lean',
                         'Wasm2Lean/Wasi.lean', 'Wasm2Lean/LoopSimulation.lean'):
                self.assertEqual((w / 'runtime' / file).read_bytes(),
                                 (ROOT / 'lean' / file).read_bytes())
            unexpected = w / 'existing'
            unexpected.mkdir()
            (unexpected / 'keep').write_text('do not replace')
            result = subprocess.run([cli, 'setup', '--source-only'], cwd=w, capture_output=True,
                                    env={**env, 'WASM2LEAN_LEAN_DIR': str(unexpected)})
            self.assertNotEqual(result.returncode, 0)
            self.assertIn(b'already exists but is not a Lean project', result.stderr)
            self.assertEqual((unexpected / 'keep').read_text(), 'do not replace')

            (w / 'runtime/WasiMain.lean').write_text('modified')
            failed = subprocess.run([cli, 'setup', '--source-only'], cwd=w, capture_output=True, env=env)
            self.assertNotEqual(failed.returncode, 0)
            self.assertIn(b'does not match', failed.stderr)
            self.assertEqual((w / 'runtime/WasiMain.lean').read_text(), 'modified')


if __name__ == '__main__':
    unittest.main()
