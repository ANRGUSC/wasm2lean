"""The scoped exporter must retain every audited theorem and its dependencies."""
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from bench import nanoda


class Scope(unittest.TestCase):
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
            good = nanoda.check('Bundle', 1, tmp, {'Accepted': 2})
            self.assertTrue(good['ok'], good)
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
