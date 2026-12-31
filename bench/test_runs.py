#!/usr/bin/env python3
"""Contracts that give a number by hundreds or thousands of sorted runs, on functions that read it from tables (bench/contracts/example-runs)."""
import os, shutil, sys, tempfile, unittest, unittest.mock
ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..')
sys.path.insert(0, ROOT)
from wasm2lean import contract

EX = os.path.join(ROOT, 'bench', 'contracts', 'example-runs')
KIT = os.path.join(ROOT, 'bench', 'contracts', 'example', 'CC2Lean.lean')
RUNS, OPEN = os.path.join(EX, 'runs.wasm'), os.path.join(EX, 'open.wasm')


class Runs(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        contract.build_prover()

    def setUp(self):
        self.tmp = tempfile.mkdtemp(prefix='w2l-runs-')
        self.addCleanup(shutil.rmtree, self.tmp, ignore_errors=True)

    def prove(self, id, wasm=RUNS, change=None, limit=150):
        """the row, and what the prover says about its steps"""
        d = os.path.join(self.tmp, id)
        shutil.copytree(os.path.join(EX, id), d)
        if change:
            p = os.path.join(d, 'Contract.lean')
            s = open(p).read()
            self.assertEqual(s.count(change[0]), 1)
            open(p, 'w').write(s.replace(*change))
        out = os.path.join(self.tmp, 'out-' + id)
        # what the prover says as it goes: a run that is stopped at its limit leaves no other output
        log = os.path.join(self.tmp, id + '.log')
        with unittest.mock.patch.dict(os.environ, W2L_LOG=log):
            r = contract.prove(wasm, d, KIT, out, limit, True)
        with open(log, errors='replace') as f:
            return r, f.read()

    def start_data(self, row):
        self.assertEqual(row['label'], 'start-data', row)
        self.assertEqual(len(row['premises']), 1)
        self.assertIn('data segments', row['premises'][0])

    def refused(self, row, log, why):
        """not proved, and the comparison with the tables ended and failed: a run that only took too long says nothing"""
        self.assertEqual(row['label'], 'inconclusive', row)
        self.assertRegex(log, why)

    def test_one_table(self):
        # 300 runs, looked for from the end of the list; the number is a field of a table entry
        self.start_data(self.prove('tier_small')[0])

    def test_two_tables(self):
        # 1,500 runs as a fold
        self.start_data(self.prove('tier_staged')[0])

    def test_result_made_from_the_number(self):
        # the output region and the answer are arithmetic on the number
        self.start_data(self.prove('core_drill')[0])

    def test_table_that_an_export_changes(self):
        r, _ = self.prove('tier_small', OPEN)
        self.start_data(r)
        self.assertIn('which an earlier call or the host can change', r['premises'][0])

    # the old ways of proof keep their labels

    def test_label_small_table(self):
        self.start_data(self.prove('ctl_small')[0])

    def test_runs_beyond_the_inputs(self):
        # the last runs start above every input that comes to the table: no step function of these inputs, and each run is compared as before
        self.start_data(self.prove('west_class')[0])

    def test_argument_of_the_runs_is_a_half(self):
        self.start_data(self.prove('seat_zone')[0])

    def test_label_masked_index(self):
        self.start_data(self.prove('ctl_mask')[0])

    # contracts that are false for some inputs

    def test_wrong_value(self):
        self.refused(*self.prove('tier_small', change=('(18706, 6)', '(18706, 7)'), limit=60), r'tt: runs: checked\n(.*\n)*cut: no value of a table equals')

    def test_wrong_start(self):
        # false for one input
        self.refused(*self.prove('tier_staged', change=('(162398, 12)', '(162399, 12)'), limit=60), r'tt: runs: checked\n(.*\n)*cut: the values are not equal')

    def test_wrong_outside(self):
        self.refused(*self.prove('core_drill', change=(') 3 else 3', ') 3 else 4'), limit=60), r'note tables: leaf open')

    # the stated limit: the low bits of the input are in the result beside the number that the table gives

    def test_input_beside_the_number(self):
        self.refused(*self.prove('valve_frame', limit=60), r'cut: no value of a table equals')


if __name__ == '__main__':
    unittest.main()
