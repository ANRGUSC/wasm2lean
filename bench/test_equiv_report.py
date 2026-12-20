"""Regression tests for independent equivalence verdicts."""
import contextlib
import io
import unittest

from wasm2lean.prove import report_equiv


class EquivalenceReport(unittest.TestCase):
    def render(self, obs, state):
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            result = report_equiv([dict(obs, label='mix', kind='loop-free', state=state)])
        return result, out.getvalue()

    def test_only_state_proved(self):
        state = dict(status='proved', axioms=[], named=['hdat0'], hyps=['disjoint'],
                     data=[('first', 42, 8)], tied='[(0, 1)]')
        count, text = self.render(dict(status='failed'), state)
        self.assertEqual(count, 0)
        self.assertIn('Observations: 0 of 1 proved', text)
        self.assertIn('Whole state: 1 of 1 proved', text)
        self.assertNotIn('also', text)
        for term in ['hdat0', 'disjoint', '8 bytes at 42', '[(0, 1)]']:
            self.assertIn(term, text.split('Whole state: PROVED')[1])

    def test_only_observations_proved(self):
        obs = dict(status='proved', axioms=[], named=['hp'], hyps=[], tied_sp='[(0, 0)]')
        count, text = self.render(obs, dict(status='not attempted', why='unmatched globals'))
        self.assertEqual(count, 1)
        self.assertIn('Observations: 1 of 1 proved', text)
        self.assertIn('Whole state: 0 of 1 proved, 0 not proved, 1 not attempted', text)
        self.assertIn('[(0, 0)]', text)
        self.assertNotIn('hp', text.split('Whole state: NOT ATTEMPTED')[1])


if __name__ == '__main__':
    unittest.main()
