"""The scoped exporter must retain every audited theorem and its dependencies."""
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from bench import nanoda


class Scope(unittest.TestCase):
    def test_stack_configuration_keeps_strict_replay(self):
        with TemporaryDirectory() as tmp, patch.object(nanoda, 'GEN', tmp):
            def run(cmd, **opts):
                if cmd[0] == 'lean':
                    self.assertEqual(cmd[-1], 'Bundle=2')
                    opts['stdout'].write(b'fixture export')
                    return subprocess.CompletedProcess(cmd, 0)
                config = json.loads(Path(cmd[1]).read_text())
                self.assertEqual(config['stack_size_bytes'], 4 << 30)
                self.assertEqual(config['num_threads'], 1)
                self.assertTrue(config['unpermitted_axiom_hard_error'])
                self.assertEqual(config['permitted_axioms'], nanoda.AXIOMS)
                return subprocess.CompletedProcess(cmd, -6, stdout=b'worker stack overflow')

            with patch.object(nanoda, 'tool', side_effect=lambda name: name), \
                    patch.object(nanoda.subprocess, 'run', side_effect=run):
                row = nanoda.check('Bundle', 1, tmp, {'Bundle': 2}, stack_mib=4096)
            self.assertFalse(row['ok'])
            self.assertEqual(row['rc'], -6)
            self.assertEqual(row['stack_size_bytes'], 4 << 30)

    def test_invalid_counts(self):
        self.assertEqual(nanoda.namespace_counts(['A=1', 'B=10']), {'A': 1, 'B': 10})
        for bad in ('A=2', 'B=0', 'A.B=1', 'B=1.0', '=1', 'B=-1', 'B'):
            with self.assertRaises(ValueError):
                nanoda.namespace_counts(['A=1', bad])

    @unittest.skipUnless(os.environ.get('LEAN_BIN'), 'requires pinned Lean tools')
    def test_scoped_closure(self):
        with TemporaryDirectory() as tmp, patch.object(nanoda, 'GEN', tmp):
            # The rejected theorem is not referenced by either accepted proof.
            # Its axiom is outside the replay namespace, so only a transitive
            # check catches the extra assumption.
            (Path(tmp) / 'Bundle.lean').write_text(
                'def Accepted.length : List Nat → Nat\n  | [] => 0\n  | _ :: xs => Accepted.length xs + 1\n'
                'axiom unsupported : False\n'
                'theorem Accepted.first : True := trivial\n'
                'theorem Accepted.second : True := Accepted.first\n'
                'theorem Rejected.other : False := unsupported\n')
            subprocess.run([nanoda.tool('lean'), '-o', 'Bundle.olean', 'Bundle.lean'],
                           cwd=tmp, check=True)
            # Export and check in distinct directories, matching the hosted
            # handoff. Check neither a regenerated proof nor a prior verdict.
            exported = Path(tmp) / 'Bundle.export'
            row = nanoda.export_module('Bundle', exported, {'Accepted': 2})
            self.assertNotIn('error', row)
            self.assertNotIn('ok', row)
            with TemporaryDirectory() as independent:
                good = nanoda.check_export(exported, row, 1, independent, stack_mib=4096)
                self.assertTrue(exported.exists())
                with self.assertRaisesRegex(ValueError, 'changed export size'):
                    nanoda.check_export(exported, dict(row, export_bytes=1), 1, independent)
            self.assertTrue(good['ok'], good)
            self.assertEqual(good['stack_size_bytes'], 4 << 30)
            for count in (1, 3):
                row = nanoda.check('Bundle', 1, tmp, {'Accepted': count})
                self.assertFalse(row['ok'])
                self.assertIn('found 2', row['error'])
            row = nanoda.check('Bundle', 1, tmp, {'Accepted': 2, 'Rejected': 1})
            self.assertFalse(row['ok'])
            self.assertGreater(row['rc'], 0)
            self.assertIn('unsupported', row['output'])


if __name__ == '__main__':
    unittest.main()
