"""Regression gates must catch missing, shortened and contradictory reports."""
from pathlib import Path
import unittest
from regress import verdict

RESULTS = Path(__file__).resolve().parent / 'results'


class RegressionGates(unittest.TestCase):
    def test_spec_link_needs_both_totals(self):
        all_rows = 'files 260  commands 65529  pass 27590  fail 0  skip 37939\n'
        subset = 'files that link instances 34  commands 6720  pass 761  fail 0  skip 5959\n'
        self.assertTrue(verdict('spec-link', 0, all_rows + subset))
        self.assertFalse(verdict('spec-link', 0, all_rows.replace('fail 0', 'fail 1') + subset))
        self.assertFalse(verdict('spec-link', 0, subset))

    def test_full_counts_and_known_miss(self):
        for step, run in [('dev', 'c2-E3-dev'), ('heldout', 'c2-E3-heldout'),
                          ('floats-heldout', 'c2-B-floats-heldout'), ('multi-dev', 'c2-G3-multi-dev'),
                          ('fuzz-link', 'c2-G3-fuzz-link'), ('rustwasi-dev', 'c2-H-rustwasi-dev-01'),
                          ('wasi-dev', 'c2-F2-wasi-dev'), ('wasi-ood', 'c2-F2-wasi-ood'),
                          ('props-dev', 'c2-E3-props-dev'), ('props-heldout', 'c2-E3-props-heldout'),
                          ('summaries-dev', 'c2-E3-summaries-dev')]:
            report = (RESULTS / run / 'summary.txt').read_text()
            self.assertTrue(verdict(step, 0, report), step)
            self.assertFalse(verdict(step, 1, report), step)
            self.assertFalse(verdict(step, 0, 'runner finished'), step)
        self.assertFalse(verdict('dev', 0, 'items (exported functions): 1\n  ALL THREE   1   100.00%'))
        self.assertFalse(verdict('wasi-heldout', 0, (RESULTS / 'c2-F2-wasi-heldout/summary.txt').read_text()))

    def test_properties_cannot_drop_open_pairs(self):
        old = (RESULTS / 'c2-E3-props-dev/summary.txt').read_text()
        self.assertFalse(verdict('props-dev', 0, old.replace('1018 of 1060', '1018 of 1018')))
        self.assertFalse(verdict('props-dev', 0, old.replace('761 of 1060', '760 of 1060')))


if __name__ == '__main__':
    unittest.main()
