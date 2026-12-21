import copy
import json
import unittest

from bench.campaign3_compare import compare, comparison_status
from bench.campaign3_frozen import INPUTS, ROOT


class FrozenComparator(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.doc = json.loads((ROOT / INPUTS['rust-heldout'] / 'results.json').read_bytes())

    def test_same_frozen_scope_reports_no_changes(self):
        evaluated = compare(self.doc, self.doc)
        self.assertEqual(evaluated['looping/observation']['denominator'], 319)
        self.assertEqual(evaluated['loop-free/observation']['denominator'], 141)
        self.assertEqual(evaluated['loop-free/property']['before']['eligible'], 730)
        self.assertFalse(evaluated['loop-free/observation']['changes'])

    def test_dropped_comparison_rejected(self):
        modified = copy.deepcopy(self.doc)
        next(x['pairs'] for x in modified['pairs'] if x['pairs']).pop()
        with self.assertRaisesRegex(ValueError, 'comparison identity drift'):
            compare(self.doc, modified)

    def test_dropped_function_rejected(self):
        modified = copy.deepcopy(self.doc)
        next(x['functions'] for x in modified['modules'] if x['functions']).popitem()
        with self.assertRaisesRegex(ValueError, 'function identity drift'):
            compare(self.doc, modified)

    def test_verdicts_not_conflated(self):
        self.assertEqual(comparison_status({'status': 'residual'}), 'open:residual')
        self.assertEqual(comparison_status({'status': 'refuted'}), 'refuted')
        self.assertEqual(comparison_status({'status': 'proved', 'kernel_only': True}), 'proved:kernel')
        self.assertEqual(comparison_status({'status': 'proved', 'kernel_only': True,
                                            'named': ['host_assumption']}), 'conditional:kernel')
        self.assertEqual(comparison_status({'status': 'proved', 'kernel_only': False,
                                            'axioms': ['bv_decide (native)']}), 'proved:native')


if __name__ == '__main__':
    unittest.main()
