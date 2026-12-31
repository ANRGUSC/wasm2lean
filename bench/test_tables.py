#!/usr/bin/env python3
"""Contracts on functions that read constant tables at an index of many bits (bench/contracts/example-stages)."""
import os, re, shutil, sys, tempfile, unittest
ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..')
sys.path.insert(0, ROOT)
from wasm2lean import contract

EX = os.path.join(ROOT, 'bench', 'contracts', 'example-stages')
KIT = os.path.join(ROOT, 'bench', 'contracts', 'example', 'CC2Lean.lean')
BANDS, OPEN = os.path.join(EX, 'bands.wasm'), os.path.join(EX, 'open.wasm')


class Tables(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        contract.build_prover()

    def setUp(self):
        self.tmp = tempfile.mkdtemp(prefix='w2l-tables-')
        self.addCleanup(shutil.rmtree, self.tmp, ignore_errors=True)

    def prove(self, wasm=BANDS, id='Band', change=None, limit=120):
        """the row, and what the prover says about its steps"""
        d = os.path.join(self.tmp, id)
        shutil.copytree(os.path.join(EX, 'Band'), d)
        for n in os.listdir(d):
            p = os.path.join(d, n)
            s = open(p).read()
            if change and n == 'Contract.lean':
                self.assertEqual(s.count(change[0]), 1)
                s = s.replace(*change)
            open(p, 'w').write(re.sub(r'\bBand\b', id, s))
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

    def test_wrong_contract(self):
        # one code more in a calm stretch
        self.refused(*self.prove(change=('(700, 700)', '(700, 701)'), limit=60), r'note tables: leaf open')

    def test_wrong_outside(self):
        # the value past the last code
        self.refused(*self.prove(change=('if 24575 < code.toNat then 6', 'if 24575 < code.toNat then 5'), limit=60), r'note tables: leaf open')

    def test_wrong_entry(self):
        data = bytearray(open(BANDS, 'rb').read())
        # the record of band 5 is in use nowhere: put it into the second table once
        text = open(os.path.join(EX, 'bands.h')).read()
        second = [int(x) for x in re.search(r' second\[\d+\] = \{(.*?)\}', text, re.S).group(1).split(',') if x.strip()]
        self.assertNotIn(5, second)
        at = bytes(data).index(b''.join(x.to_bytes(2, 'little') for x in second)) + 2 * 3000
        data[at] = 5
        p = os.path.join(self.tmp, 'bad.wasm')
        open(p, 'wb').write(data)
        self.refused(*self.prove(p, limit=60), r'note tables: leaf open')

    def test_table_that_an_export_changes(self):
        # `poke` changes entries between two calls: true for the start data, and never `unconditional`
        r, _ = self.prove(OPEN)
        self.assertEqual(r['label'], 'start-data', r)
        self.assertIn('which an earlier call or the host can change', r['premises'][0])

    def test_table_that_the_function_changes(self):
        # the entry that it writes is that of code 5: the table is not taken for constant, and that code fails
        r, log = self.prove(OPEN, 'Late', limit=60)
        self.refused(r, log, r'leaf open: Late.contract.post \{ scalars := \[5#64\]')
        self.assertNotIn('constant tables under conditions', log)

    def test_index_past_the_table(self):
        self.refused(*self.prove(OPEN, 'Past', limit=60), r'note table index: at most 574, table to 526\n(.|\n)*note tables: path not excluded \(code 12')


if __name__ == '__main__':
    unittest.main()
