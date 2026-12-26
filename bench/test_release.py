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


class ProductionGateTests(unittest.TestCase):
    def test_development_version_and_missing_evidence_block_release(self):
        from tools import check_release as check
        failures = check.prerequisites('0.3.0.dev0', None)
        self.assertTrue(any('final version' in item for item in failures))
        self.assertTrue(any('canonical Wasm' in item for item in failures))

    def test_rendered_proof_digest_binds_contract(self):
        from tools import check_release as check
        self.assertRegex(check.cat_source_digest(), r'^[0-9a-f]{64}$')
        self.assertNotEqual(check.cat_source_digest(), check.digest(check.ROOT / 'bench/adopt-cat/final-cat.lean.in'))

    def test_definitions_need_their_own_pin(self):
        from unittest.mock import patch
        from tools import check_release as check

        def unreviewed():
            return [x for x in check.prerequisites('0.3.0', None) if 'definitions behind' in x]
        blobs = check.definition_blobs()
        self.assertEqual(set(blobs), set(check.DEFINITION_FILES))
        wasi = 'lean/Wasm2Lean/Wasi.lean'
        self.assertEqual(blobs[wasi], builder.git('rev-parse', 'HEAD:' + wasi).decode().strip())
        with patch.object(check, 'REVIEWED_DEFINITIONS', blobs):
            self.assertEqual(unreviewed(), [])
        # Not pinned, one file edited since, one file never pinned, one file too many.
        for pin, named in ((None, wasi), ({**blobs, wasi: '0' * 40}, wasi),
                           ({k: v for k, v in blobs.items() if k != wasi}, wasi), ({**blobs, 'x': '0' * 40}, 'x')):
            with self.subTest(pin=pin), patch.object(check, 'REVIEWED_DEFINITIONS', pin):
                failure, = unreviewed()
                self.assertIn(named, failure)
                # A reviewed statement does not stand in for its definitions.
                with patch.object(check, 'REVIEWED_CAT_SOURCE', check.cat_source_digest()):
                    self.assertEqual(unreviewed(), [failure])
        with patch.object(check, 'DEFINITION_FILES', (*check.DEFINITION_FILES, 'lean/Gone.lean')), \
                self.assertRaisesRegex(ValueError, 'missing'):
            check.definition_blobs()

    def test_printed_pins_are_the_ones_the_gate_wants(self):
        import subprocess
        import sys
        from tools import check_release as check
        printed = {}
        exec(subprocess.check_output([sys.executable, '-m', 'tools.check_release', '--print-pins'],
                                     cwd=check.ROOT, text=True), printed)
        self.assertEqual(printed['REVIEWED_CAT_SOURCE'], check.cat_source_digest())
        self.assertEqual(printed['REVIEWED_DEFINITIONS'], check.definition_blobs())

    def test_guest_evidence(self):
        from copy import deepcopy
        from unittest.mock import patch
        from tools import check_release as check
        revision = 'a' * 40
        source = 'b' * 64
        receipt = dict(revision=revision, checker_revision=revision, proof_inputs_sha256='6' * 64, raw_sha256=check.CAT, whole_guest_proved=True,
                       kernel_whole_guest_proved=True, theorem=check.THEOREM,
                       source_sha256=source, candidate_sources={'CatCanonicalCat.lean': source},
                       lift_claim_sha256='f' * 64, prefix_receipt_sha256='1' * 64,
                       kernel={'theorems': 3, 'axioms': ['propext', 'Classical.choice', 'Quot.sound']},
                       export_sha256='2' * 64, export_manifest_sha256='3' * 64,
                       nanoda=[dict(module='CatCanonicalCat', ok=True, rc=0, declarations=1000,
                                    namespace_theorems={'CatCanonicalCat': 3}, sharded=True,
                                    export_sha256='2' * 64, records={'def': 300, 'inductive': 20, 'thm': 600},
                                    shards=[dict(ok=True, rc=0, shard_sha256='4' * 64, declarations=900, stubs=n, range=r)
                                            for n, r in ((300, [0, 500]), (400, [500, 920]))])])
        # A claimed verdict alone can never override an unreviewed proof.
        with patch.object(check, 'REVIEWED_CAT_SOURCE', None), self.assertRaises(ValueError):
            check.check_guest(receipt, revision, '6' * 64)
        with patch.object(check, 'REVIEWED_CAT_SOURCE', source):
            check.check_guest(receipt, revision, '6' * 64)
            for key, value in [('revision', 'c' * 40), ('checker_revision', 'c' * 40), ('checker_revision', None),
                               ('proof_inputs_sha256', '7' * 64), ('proof_inputs_sha256', None), ('raw_sha256', 'd' * 64),
                               ('whole_guest_proved', False), ('kernel_whole_guest_proved', False),
                               ('theorem', 'CatDefaultFlow.conditional_copy'),
                               ('source_sha256', 'e' * 64), ('nanoda', []),
                               ('candidate_sources', {}), ('lift_claim_sha256', 'not a digest'),
                               ('prefix_receipt_sha256', None),
                               ('kernel', {}), ('kernel', {'theorems': 3, 'axioms': ['sorryAx']}),
                               ('nanoda', receipt['nanoda'] * 2),
                               ('export_sha256', '5' * 64), ('export_sha256', None),
                               ('export_manifest_sha256', None)]:
                with self.subTest(field=key), self.assertRaises(ValueError):
                    check.check_guest({**receipt, key: value}, revision, '6' * 64)
            for key, value in [('ok', False), ('rc', False), ('declarations', 2),
                               ('module', 'Coreutils'), ('namespace_theorems', {'Coreutils': 200}),
                               ('sharded', None), ('export_sha256', None), ('export_sha256', '5' * 64),
                               ('records', None), ('records', {'thm': 2}), ('records', {'thm': 1001}),
                               ('records', {'thm': 3, 'def': -1}), ('shards', None), ('shards', []),
                               ('shards', receipt['nanoda'][0]['shards'][:1])]:
                changed = deepcopy(receipt)
                changed['nanoda'][0][key] = value
                with self.subTest(field=key), self.assertRaises(ValueError):
                    check.check_guest(changed, revision, '6' * 64)
            for key, value in [('ok', False), ('ok', 1), ('rc', 1), ('rc', None), ('shard_sha256', 'x'),
                               ('declarations', None), ('stubs', 900), ('stubs', None), ('stubs', -1),
                               # a gap, an overlap, a missing end, an end beyond the export, no range
                               ('range', [501, 920]), ('range', [499, 920]), ('range', [500, 919]),
                               ('range', [500, 921]), ('range', None)]:
                changed = deepcopy(receipt)
                changed['nanoda'][0]['shards'][1][key] = value
                with self.subTest(shard=key), self.assertRaises(ValueError):
                    check.check_guest(changed, revision, '6' * 64)

    def test_hosted_receipt_replaces_only_the_replay(self):
        from unittest.mock import patch
        from tools import check_release as check
        with tempfile.TemporaryDirectory() as tmp:
            work = Path(tmp)
            receipt = work / 'final-receipt.json'
            receipt.write_text('{"revision": "other"}')
            revision = builder.git('rev-parse', 'HEAD').decode().strip()

            def build(out):
                out.mkdir()
                (out / 'build.json').write_text(json.dumps(dict(version='0.3.0', revision=revision)))
            seen = []
            with patch.object(check, '__version__', '0.3.0'), patch.object(check, 'build', build), \
                    patch.object(check, 'install', lambda *a: {}), patch.object(check, 'prerequisites', lambda *a: []), \
                    patch.object(check, 'subprocess') as replay, \
                    patch.object(check, 'git', lambda *a: revision.encode() if a[0] == 'rev-parse' else b''):
                # The receipt has to pass the same check as one made here.
                with self.assertRaises(ValueError):
                    check.check(work / 'bad', False, work / 'cat.wasm', receipt)
                self.assertFalse((work / 'bad/checks.json').exists())
                with patch.object(check, 'check_guest', lambda *a: seen.append(a)):
                    check.check(work / 'good', False, work / 'cat.wasm', receipt)
                replay.run.assert_not_called()
            self.assertEqual(seen, [({'revision': 'other'}, revision, check.proof_inputs.digest(revision))])
            report = json.loads((work / 'good/checks.json').read_text())
            self.assertEqual((report['mode'], report['guest_replayed_here'], report['guest_receipt_sha256']),
                             ('production-preflight', False, check.digest(receipt)))
