"""Run with python3 -m unittest bench.test_release in a clean checkout."""
from hashlib import sha256
import io
import json
import os
from pathlib import Path
import tarfile
import tempfile
import unittest

from tools import build_release as builder


class PackageTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        cls.out = Path(tmp.name) / 'first'
        builder.build(cls.out)
        cls.report = json.loads((cls.out / 'build.json').read_text())
        cls.wheel, = cls.out.glob('*.whl')
        with tarfile.open(fileobj=io.BytesIO(builder.git('archive', 'HEAD', '--', *builder.INPUTS))) as tar:
            cls.sources = builder.read_tar(tar)

    def test_rebuild_across_umasks(self):
        second = self.out.parent / 'second'
        previous = os.umask(0o077)
        try:
            builder.build(second)
        finally:
            os.umask(previous)
        self.assertEqual(self.report['revision'], builder.git('rev-parse', 'HEAD').decode().strip())
        self.assertEqual(len(self.report['sha256']), 2)
        for filename, digest in self.report['sha256'].items():
            self.assertEqual(sha256((second / filename).read_bytes()).hexdigest(), digest)

    def test_changed_or_missing_payload_fails(self):
        for name in ('docs/tutorial/Answer.lean', 'wasm2lean/__main__.py',
                     'lean/lean-toolchain', 'lean/Wasm2Lean/Wasi.lean', 'LICENSE'):
            with self.subTest(source=name), self.assertRaisesRegex(ValueError, 'wheel changed'):
                builder.verify_wheel(self.wheel, {**self.sources, name: b'changed'})
        with self.assertRaisesRegex(ValueError, 'wheel file list'):
            builder.verify_wheel(self.wheel, {**self.sources, 'lean/Wasm2Lean/New.lean': b'missing'})
        sdist, = self.out.glob('*.tar.gz')
        with self.assertRaisesRegex(ValueError, 'sdist changed'):
            builder.canonical_sdist(sdist, {**self.sources, 'README.md': b'changed'}, 0)

    def test_no_reuse_of_artifact_directory(self):
        old = (self.out / 'build.json').read_bytes()
        with self.assertRaises(FileExistsError):
            builder.build(self.out)
        self.assertEqual((self.out / 'build.json').read_bytes(), old)
