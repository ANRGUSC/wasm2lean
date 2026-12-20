"""Projected proofs may not discard different whole-state assumptions."""
import unittest

from wasm2lean.prove import promote_observation

NAME = 'EqTest.eqobs0'


class ProjectObservation(unittest.TestCase):
    def test_kernel_projection_can_close_unconstrained_pair(self):
        r = promote_observation({'status': 'residual'},
                                {'status': 'proved', 'hyps': [], 'named': [], 'data': []}, NAME, [])
        self.assertEqual(r['status'], 'proved')
        self.assertEqual(r['direct']['status'], 'residual')
        self.assertEqual(r['theorem'], NAME)

    def test_no_hypothesis_can_disappear(self):
        for field, value in [('hyps', ['hyp']), ('named', ['hsp']), ('data', [['first', 0, 1]]),
                             ('tied', '[(0, 0)]'), ('tied_sp', '[(0, 0)]')]:
            with self.subTest(field=field):
                r = promote_observation({'status': 'residual'},
                                        {'status': 'proved', field: value}, NAME, [])
                self.assertEqual(r['status'], 'residual')
                self.assertEqual(r['projection'][field], value)

    def test_bad_axioms_or_unproved_state_cannot_close(self):
        original = {'status': 'failed'}
        for state, ax in [('proved', None), ('proved', ['sorryAx']), ('residual', [])]:
            self.assertEqual(promote_observation(original, {'status': state}, NAME, ax), original)

    def test_direct_result_is_not_replaced(self):
        r = promote_observation({'status': 'proved', 'theorem': 'Direct'},
                                {'status': 'proved'}, NAME, ['Lean.trustCompiler'])
        self.assertEqual(r['theorem'], 'Direct')
        self.assertFalse(r['projection']['kernel_only'])


if __name__ == '__main__':
    unittest.main()
