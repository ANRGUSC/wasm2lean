"""Negative checks for the sharded Rust property reports. No Lean processes needed."""
from pathlib import Path
import tempfile
import unittest

import rust_report as report
import rust_shards as shards


class ReportChecks(unittest.TestCase):
    def test_no_admissions_or_misclassified_native_proofs(self):
        row = dict(status='proved', kernel_only=True, axioms=['propext'])
        report.validate(row)
        with self.assertRaises(ValueError):
            report.validate(dict(row, axioms=['sorryAx'], kernel_only=False))
        with self.assertRaises(ValueError):
            report.validate(dict(row, axioms=['bv_decide (native)']))
        with self.assertRaises(ValueError):
            report.validate(dict(row, axioms=['another.axiom'], status='conditional'))

    def test_empty_shard_collection_is_incomplete(self):
        modules = [dict(id=str(i), prog=str(i), split='dev', bytes=1)
                   for i in range(shards.COUNTS['dev'])]
        with tempfile.TemporaryDirectory() as root:
            with self.assertRaisesRegex(ValueError, 'incomplete shards'):
                shards.collect(modules, 'dev', Path(root), 'empty-test')

    def test_frozen_results_cannot_be_reused_for_a_shard(self):
        with self.assertRaisesRegex(ValueError, 'completed run'):
            shards.run([], 'dev', 0, 'c2-H-rust-props-dev')


if __name__ == '__main__':
    unittest.main()
