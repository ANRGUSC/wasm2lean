"""Projected proofs may not discard different whole-state assumptions."""
import tempfile
import unittest
from pathlib import Path

from wasm2lean import prove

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


class IndependentGlobals(unittest.TestCase):
    def test_memory_proof_and_state_proof_have_different_scopes(self):
        from wasm2lean.prove import ModuleLifter, Prover, equiv_file

        # f32 identity with two i32 globals. The first is mutable.
        binary = bytes.fromhex("0061736d01000000 01060160017d017d 03020100 "
                               "060b027f0141000b7f0041010b 07050101660000 0a0601040020000b")

        def build(name):
            ml = ModuleLifter(binary, name)
            ml.lift()
            return Prover(ml)

        a, b = build('A'), build('B')
        src, spans, _, tied, _ = equiv_file(a, b, [('f', 0, 0)], 'Compare')
        lines = src.splitlines()
        lo, hi = spans['memory', 0]
        memory = '\n'.join(lines[lo - 1:hi])
        self.assertIn('mem w g0 g1 a0', memory)
        self.assertIn('mem w h0 h1 a0', memory)
        self.assertEqual(memory.count('FRes.state 0 0 [] []'), 2)
        self.assertEqual(lines[spans['project_mem', 0][0] - 1], 'w2l_project_obs eqmem0 as eqmobs0')
        self.assertNotIn(('memory', 0), tied)
        self.assertEqual(tied['state', 0], '[(0, 0), (1, 1)]')
        self.assertNotIn('eqmem', equiv_file(a, b, [('f', 0, 0)], 'Compare', state=False)[0])

    @unittest.skipUnless((Path(prove.C.LIB) / 'Wasm2Lean.olean').is_file(), 'requires built Lean library')
    def test_lean_keeps_global_dependent_results_conditional(self):
        # f returns its f32 argument. g reinterprets an i32 global as f32.
        # The tied-state proofs hold for both, but only f may be projected
        # from a memory proof with fully independent input globals.
        binary = bytes.fromhex("0061736d01000000 01060160017d017d 0303020000 "
                               "060b027f0141000b7f0041010b 0709020166000001670001 "
                               "0a0c02040020000b05002300be0b")
        with tempfile.TemporaryDirectory() as work:
            a, b = [prove.run_module(prove.ModuleLifter(binary, n), work, jobs=1)
                    for n in ('FPAlpha', 'FPBeta')]
            pairs = prove.match_exports(a['prover'].m, b['prover'].m)
            result = prove.run_equiv(a, b, pairs, work)
        self.assertEqual(result.get('rc'), 0, result['out'])
        rhs, axioms, _ = prove.parse(result['out'])
        self.assertEqual(rhs['eqmem0'][0], 'True')
        self.assertNotEqual(rhs['eqmem1'][0], 'True')
        self.assertTrue(prove.axioms_ok(axioms.get('Equiv_FPAlpha__FPBeta.eqmobs0')))
        self.assertNotIn('Equiv_FPAlpha__FPBeta.eqmobs1', axioms)
        self.assertEqual(result['pairs'][1]['tied_sp'], '[(0, 0)]')

    def test_probe_requires_clean_kernel_evidence(self):
        from bench.campaign3_projection_probe import unconditional
        row = dict(status='proved', theorem='A.eqmobs0', kernel_only=True,
                   axioms=['propext'], extra_assumptions={})
        self.assertTrue(unconditional(row))
        for changed in (dict(status='residual'), dict(theorem=None), dict(axioms=None),
                        dict(axioms=['sorryAx']), dict(kernel_only=False),
                        dict(extra_assumptions={'tied': '[(0, 0)]'})):
            self.assertFalse(unconditional({**row, **changed}))

    def test_probe_rejects_duplicate_rows(self):
        from bench.campaign3_projection_probe import items
        pair = dict(prog='s_num', a='A', b='B', pairs=[dict(label='f')])
        with self.assertRaisesRegex(SystemExit, 'duplicate'):
            items(dict(pairs=[pair, pair]))
