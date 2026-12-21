"""Proof and refusal controls for structural fuel certificates."""
from pathlib import Path
from types import SimpleNamespace
import tempfile
import unittest

from wasm2lean import depth


def graph(*bodies, imports=0):
    return SimpleNamespace(n_imported_funcs=imports, funcs=[(0, [], body) for body in bodies])


class CallDepth(unittest.TestCase):
    def test_no_call_tree_expansion(self):
        chain = graph([], *[[('call', i)] * 3 for i in range(1500)])
        plan = depth.plan(chain)
        self.assertEqual(plan[1500], depth.Candidate(1501, (1499,)))
        self.assertEqual(list(depth.select(plan, [2, 1])), [0, 1, 2])

    def test_recursion_indirect_imports_and_loops_block_callers(self):
        m = graph([('call', 2)], [('call', 1)], [('call', 0)], [('call_indirect', 0, 0)],
                  [('if', 0, [], [('block', 0, [('loop', 0, [])])])], [('call', 5)],
                  [('unreachable',)], [('if', 0, [('call', 7)], [('call', 2)])], imports=1)
        self.assertEqual(depth.plan(m), {7: depth.Candidate(1, ())})

    def test_counts_require_complete_audit(self):
        ml = SimpleNamespace(candidates={1: depth.Candidate(1, ())}, name='X')
        checked = dict(ok=True, timed_out=False, bad=[], unstarted=[], audit=dict(axioms=[], decode_axioms=[]),
                       out="'X.f1.depth' depends on axioms: [propext]")
        self.assertEqual(depth.verdicts(ml, checked)[1]['fuel'], 1)
        for change in (dict(ok=False), dict(bad=['error']), dict(unstarted=['tail']), dict(timed_out=True),
                       dict(audit=None), dict(out=''), dict(out=checked['out'] * 2),
                       dict(out=checked['out'].replace('propext', 'sorryAx'))):
            self.assertFalse(depth.verdicts(ml, {**checked, **change}))

    @unittest.skipUnless((Path(depth.C.LIB) / 'Wasm2Lean.olean').is_file(), 'build Wasm2Lean first')
    def test_kernel_rejects_missing_edge_and_underbudget(self):
        # f0 is a trapping leaf, f1 calls f0 twice. Repeated calls cost depth two.
        raw = bytes.fromhex('0061736d01000000 010401600000 0303020000 0a0c02 0300000b 0600100010000b')
        ml = depth.DepthLifter(raw, 'DepthTest')
        with tempfile.TemporaryDirectory() as tmp:
            checked, proofs = depth.check(ml, [1], tmp)
            self.assertEqual({f: v['fuel'] for f, v in proofs.items()}, {0: 1, 1: 2}, checked['out'])
            for candidate in (depth.Candidate(1, ()), depth.Candidate(1, (0,))):
                ml = depth.DepthLifter(raw, "DepthTest")
                ml.candidates[1] = candidate
                checked, proofs = depth.check(ml, [1], tmp)
                self.assertFalse(checked['ok'], checked['out'])
                self.assertFalse(proofs)
                self.assertFalse((Path(tmp) / 'DepthTest.olean').exists())


if __name__ == '__main__':
    unittest.main()
