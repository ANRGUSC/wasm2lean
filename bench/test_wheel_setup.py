"""Smoke the user-facing wheel without the checkout on cwd or Python path."""
from email.parser import BytesParser
import json
from pathlib import Path
import os
import subprocess
import sys
import tempfile
import unittest
import venv
from zipfile import ZipFile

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
            with ZipFile(wheels[0]) as wheel:
                dist = next(p.rsplit('/', 1)[0] for p in wheel.namelist() if p.endswith('.dist-info/METADATA'))
                metadata = BytesParser().parsebytes(wheel.read(dist + '/METADATA'))
                self.assertEqual(wheel.read('wasm2lean/_example/Answer.lean'),
                                 (ROOT / 'docs/tutorial/Answer.lean').read_bytes())
                self.assertEqual(metadata['License-Expression'], 'BSD-3-Clause')
                self.assertEqual(wheel.read(dist + '/licenses/LICENSE'), (ROOT / 'LICENSE').read_bytes())
                self.assertIn('Operating System :: POSIX', metadata.get_all('Classifier', []))
            venv.EnvBuilder(with_pip=True).create(w / 'venv')
            python = w / 'venv/bin/python'
            cli = w / 'venv/bin/wasm2lean'
            env = os.environ.copy()
            env.pop('PYTHONPATH', None)
            env.update(XDG_CACHE_HOME=str(w / 'cache'), WASM2LEAN_LEAN_DIR=str(w / 'runtime'))
            subprocess.run([python, '-m', 'pip', 'install', '--no-index', '--no-deps', wheels[0]],
                           cwd=w, env=env, check=True)
            version = subprocess.check_output([cli, '--version'], cwd=w, env=env, text=True).strip()
            self.assertEqual(version, 'wasm2lean ' + metadata['Version'])
            # A first check from an empty installation must not create an
            # incomplete project that then prevents setup from succeeding.
            module = w / 'empty.wasm'
            module.write_bytes(b'\0asm\1\0\0\0')
            report = w / 'report.json'
            result = subprocess.run([cli, 'check', module, '--report', report],
                                    cwd=w, capture_output=True, env=env)
            self.assertEqual(result.returncode, 1)
            self.assertIn(b'wasm2lean setup', result.stderr)
            self.assertFalse(json.loads(report.read_text())['check']['certified'])
            self.assertFalse((w / 'runtime').exists())
            example = w / 'quickstart'
            failed = subprocess.run([cli, 'quickstart', '-d', example], cwd=w, capture_output=True, env=env)
            self.assertEqual(failed.returncode, 1)
            self.assertIn(b'wasm2lean setup', failed.stderr)
            self.assertFalse(example.exists())
            # Exercise both the symbolic prover and the independent depth path.
            exported = w / 'example.wasm'
            exported.write_bytes(bytes.fromhex(
                '0061736d01000000 010401600000 03020100 07050101660000 0a040102000b'))
            for args in (['prove', 'all', '--exports', exported], ['prove', 'terminates', 'f', exported],
                         ['equiv', exported, exported], ['link', f'Example={exported}']):
                with self.subTest(command=args):
                    result = subprocess.run([cli, *args], cwd=w, capture_output=True, env=env)
                    self.assertEqual(result.returncode, 1, result.stderr)
                    self.assertIn(b'wasm2lean setup', result.stderr)
                    self.assertFalse((w / 'runtime').exists())
                    self.assertFalse((w / 'lean/Generated').exists())
            subprocess.run([cli, 'link', '--no-check', '-o', w / 'unchecked', f'Example={exported}'],
                           cwd=w, env=env, check=True)
            self.assertTrue((w / 'unchecked/Link_Example.lean').is_file())
            subprocess.run([cli, 'lift', module, '-o', w / 'Empty.lean', '--report', report],
                           cwd=w, env=env, check=True)
            pin = json.loads(report.read_text())['claim_sha256']
            for _ in range(2):
                subprocess.run([cli, 'setup', '--source-only'], cwd=w, env=env, check=True)
            subprocess.run([cli, 'lift', module, '-o', w / 'Empty.lean', '--expect-claim-sha256', pin],
                           cwd=w, env=env, check=True)
            failed = subprocess.run([cli, 'setup', '--check'], cwd=w, capture_output=True, env=env)
            self.assertEqual(failed.returncode, 1)
            self.assertIn(b'Lean library unavailable', failed.stderr)
            self.assertFalse((w / 'runtime/.lake').exists())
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
