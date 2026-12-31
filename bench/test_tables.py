#!/usr/bin/env python3
"""Contracts on functions that read constant tables at an index of many bits (bench/contracts/example-stages)."""
import os, re, shutil, sys, tempfile, unittest
ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..')
sys.path.insert(0, ROOT)
from wasm2lean import contract

EX = os.path.join(ROOT, 'bench', 'contracts', 'example-stages')
KIT = os.path.join(ROOT, 'bench', 'contracts', 'example', 'CC2Lean.lean')
CELLS, OPEN = os.path.join(EX, 'cells.wasm'), os.path.join(EX, 'open.wasm')


class Tables(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        contract.build_prover()

    def setUp(self):
        self.tmp = tempfile.mkdtemp(prefix='w2l-tables-')
        self.addCleanup(shutil.rmtree, self.tmp, ignore_errors=True)

    def prove(self, wasm=CELLS, id='Cell', change=None, limit=120, of='Cell'):
        """the row, and what the prover says about its steps; the contract is that of `of`, for the export `id`"""
        d = os.path.join(self.tmp, id)
        shutil.copytree(os.path.join(EX, of), d)
        for n in os.listdir(d):
            p = os.path.join(d, n)
            s = open(p).read()
            if change and n == 'Contract.lean':
                self.assertEqual(s.count(change[0]), 1)
                s = s.replace(*change)
            open(p, 'w').write(re.sub(r'\b%s\b' % of, id, s))
        out = os.path.join(self.tmp, 'out-' + id)
        r = contract.prove(wasm, d, KIT, out, limit, True)
        with open(os.path.join(out, 'lean.log')) as f:
            return r, f.read()

    def refused(self, row, log, why):
        """not proved, and for this reason: a run that only took too long says nothing"""
        self.assertEqual(row['label'], 'inconclusive', row)
        self.assertRegex(log, why)

    def test_stages(self):
        r, _ = self.prove()
        self.assertEqual(r['label'], 'start-data', r)
        self.assertEqual(len(r['premises']), 1)
        self.assertIn('data segments', r['premises'][0])

    # a table whose value does not reach the result: the theorem for any contents of it stays the one that is proved

    def test_label_value_dropped(self):
        # any key, and the table is read for 12 of them
        r, _ = self.prove(id='Touch', of='Touch')
        self.assertEqual(r['label'], 'unconditional', r)
        self.assertEqual(r['premises'], [])

    def test_label_value_steers(self):
        # a large table, a branch on the value, and an index that is bounded only by the other argument
        r, _ = self.prove(id='Near', of='Near')
        self.assertEqual(r['label'], 'unconditional', r)
        self.assertEqual(r['premises'], [])

    def test_wrong_contract(self):
        # the pond one column longer
        self.refused(*self.prove(change=('column < 90', 'column < 91'), limit=60), r'note tables: leaf open')

    def test_wrong_outside(self):
        # the value below the last line
        self.refused(*self.prove(change=('else 99', 'else 98'), limit=60), r'note tables: leaf open')

    def test_wrong_entry(self):
        text = open(os.path.join(EX, 'cells.h')).read()
        picture = bytes(int(x) for x in re.search(r' picture\[\d+\] = \{(.*?)\}', text, re.S).group(1).split(',') if x.strip())
        data = bytearray(open(CELLS, 'rb').read())
        self.assertEqual(bytes(data).count(picture), 1)
        # column 400 of one picture
        data[bytes(data).index(picture) + 5 * 520 + 400] ^= 1
        p = os.path.join(self.tmp, 'bad.wasm')
        open(p, 'wb').write(data)
        self.refused(*self.prove(p, limit=60), r'note tables: leaf open')

    def test_table_that_an_export_changes(self):
        # `dig` changes cells between two calls: true for the start data, and never `unconditional`
        r, _ = self.prove(OPEN)
        self.assertEqual(r['label'], 'start-data', r)
        self.assertIn('which an earlier call or the host can change', r['premises'][0])

    def test_table_that_the_function_changes(self):
        # the cell that it writes is that of place 5: the table is not taken for constant, and that place fails
        r, log = self.prove(OPEN, 'Pave', limit=60)
        self.refused(r, log, r'leaf open: Pave.contract.post \{ scalars := \[5#64\]')
        self.assertNotIn('constant tables under conditions', log)

    def test_index_past_the_table(self):
        self.refused(*self.prove(OPEN, 'Below', limit=60), r'note table index: at most 231, table to 191\n(.|\n)*note tables: path not excluded \(code 12')


if __name__ == '__main__':
    unittest.main()
