#!/usr/bin/env python3
"""`wasm2lean prove contract` on loops whose lengths are inputs with thousands of values: proved for all lengths at once, by induction over
the iterations (`lean/Wasm2Lean/Contract/LoopTac.lean`), and refused where the rule does not fit or the contract is wrong.

python3 bench/test_loops.py        needs Lean

The functions are in contracts/example-lengths, lengths.c and scans.c."""
import json, os, re, sys, tempfile, unittest
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, ROOT)
from wasm2lean import contract

HERE = os.path.join(ROOT, 'bench', 'contracts')
WASM = os.path.join(HERE, 'example-lengths', 'lengths.wasm')
SCANS = os.path.join(HERE, 'example-lengths', 'scans.wasm')
KIT = os.path.join(HERE, 'example', 'CC2Lean.lean')
STD = {'propext', 'Classical.choice', 'Quot.sound'}

TEXT = '''import CC2Lean
open CC2Lean
namespace {id}
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [{sc}], [{rg}] => {pre}
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions, o.regions with
  | [{sc}], [{rg}], [{rg2}] => {post}
  | _, _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨{wit}, by decide⟩
end {id}
'''

# id: scalars with their kinds, regions, pre, post, a witness
RETURNS = {'Line': 'u32', 'Either': 'u32'}
IN_SCANS = ('Overlay', 'Line', 'Head', 'Apply', 'Title', 'Either')
CASES = {
    'Join': ([('na', 'u32'), ('nb', 'u32')], ['a', 'b', 'out'],
             'a.length == na.toNat && b.length == nb.toNat && out.length == na.toNat + nb.toNat && na.toNat ≤ 5000 && nb.toNat ≤ 5000',
             "a' == a && b' == b && out' == a ++ b", '⟨[1, 2], [[5], [6, 7], [0, 0, 0]]⟩'),
    'Lift': ([('n', 'u32')], ['p'], 'p.length == n.toNat && n.toNat ≤ 9000', "p' == p.map (· + 7)", '⟨[2], [[5, 250]]⟩'),
    'Pad': ([('used', 'u32'), ('n', 'u32'), ('v', 'u8')], ['p'], 'p.length == n.toNat && used.toNat ≤ n.toNat',
            "p' == p.take used.toNat ++ List.replicate (n.toNat - used.toNat) (v.setWidth 8)", '⟨[1, 2, 9], [[5, 6]]⟩'),
    'Trade': ([('n', 'u32')], ['p', 'q'], 'p.length == n.toNat && q.length == n.toNat && n.toNat ≤ 4000', "p' == q && q' == p", '⟨[1], [[5], [6]]⟩'),
    'Split': ([('n', 'u32')], ['s', 'lo', 'hi'], 's.length == n.toNat && lo.length == n.toNat && hi.length == n.toNat && n.toNat ≤ 7000',
              "s' == s && lo' == s.map (fun x : BitVec 8 => x &&& 15) && hi' == s.map (fun x : BitVec 8 => x >>> 4)", '⟨[1], [[0x35], [0], [0]]⟩'),
    'Skip': ([('n', 'u32')], ['p'], 'p.length == n.toNat && n.toNat ≤ 9000', "p' == List.replicate n.toNat 0", '⟨[2], [[0, 0]]⟩'),
    'Root': ([('n', 'u32')], ['p'], 'p.length == n.toNat && n.toNat ≤ 9000', "p'.length == p.length", '⟨[2], [[0, 0]]⟩'),
    'Call': ([('n', 'u32')], ['p'], 'p.length == n.toNat && n.toNat ≤ 9000', "p'.length == p.length", '⟨[2], [[0, 0]]⟩'),
    # these are in scans.c
    'Line': ([], ['p'], 'p.idxOf 10 < p.length', "p' == p && o.ret.toNat == p.idxOf 10", '⟨[], [[5, 10]]⟩'),
    'Head': ([], ['p', 'out'], 'p.idxOf 10 < p.length && out.length == p.length',
             "p' == p && out' == p.take (p.idxOf 10) ++ out.drop (p.idxOf 10)", '⟨[], [[5, 10], [1, 2]]⟩'),
    'Apply': ([('mode', 'u8'), ('n', 'u32')], ['p'], 'p.length == n.toNat && n.toNat ≤ 9000',
              "p' == if mode == 0 then List.replicate n.toNat 0xA5 else p.map (· + 3)", '⟨[1, 1], [[5]]⟩'),
    'Title': ([('n', 'u32')], ['p'], 'p.length == n.toNat && 5 ≤ n.toNat && n.toNat ≤ 9000',
              "p' == [0x54, 0x6F, 0x74, 0x61, 0x6C] ++ List.replicate (n.toNat - 5) 0x2D", '⟨[5], [[0, 0, 0, 0, 0]]⟩'),
    'Overlay': ([('n', 'u32'), ('k', 'u32')], ['p', 'q', 'out'],
                'p.length == n.toNat && q.length == k.toNat && out.length == n.toNat && k.toNat ≤ n.toNat && n.toNat ≤ 3000',
                "p' == p && q' == q && out' == q ++ p.drop k.toNat", '⟨[2, 1], [[5, 6], [7], [0, 0]]⟩'),
    'Either': ([], ['p'], 'p.idxOf 10 < p.length', "p' == p", '⟨[], [[10]]⟩'),
    'Over': ([('n', 'u32')], ['p'], 'p.length == n.toNat && n.toNat ≤ 9000', "p' == List.replicate n.toNat 9", '⟨[2], [[0, 0]]⟩'),
}


def write(d, i, **new):
    """the contract of a case, with changes, as a directory"""
    sc, rg, pre, post, wit = CASES[i]
    f = dict(id=i, sc=', '.join(n for n, _ in sc), rg=', '.join(rg), rg2=', '.join(r + "'" for r in rg), pre=pre, post=post, wit=wit)
    f.update(new)
    os.makedirs(d)
    open(os.path.join(d, 'Contract.lean'), 'w').write(TEXT.format(**f))
    ps = [{'name': n, 'kind': k} for n, k in sc] + [{'name': r, 'kind': 'region'} for r in rg]
    json.dump({'id': i, 'params': ps, 'returns': RETURNS.get(i, 'void')}, open(os.path.join(d, 'contract.json'), 'w'))
    return d


class Loops(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        contract.build_prover()

    def run1(self, i, timeout=150, **new):
        with tempfile.TemporaryDirectory() as t:
            out = os.path.join(t, 'out')
            r = contract.prove(SCANS if i in IN_SCANS else WASM, write(os.path.join(t, 'c'), i, **new), KIT, out, timeout=timeout, verbose=True)
            r['log'] = open(os.path.join(out, 'lean.log')).read() if os.path.exists(os.path.join(out, 'lean.log')) else ''
            print(i, {k: v for k, v in r.items() if k not in ('log', 'sha256')}, flush=True)
            return r

    def proved(self, i, least=1, label='unconditional'):
        r = self.run1(i)
        self.assertEqual(r['label'], label, r['cause'] + '\n' + r['log'][-3000:])
        self.assertEqual(set(r['axioms']) - STD, set())
        self.assertTrue(r['all_lengths'])
        self.assertGreaterEqual(int(re.search(r'loops: (\d+) summaries', r['log'])[1]), least)
        return r

    def refused(self, i, why=None, **new):
        r = self.run1(i, **new)
        self.assertEqual(r['label'], 'inconclusive')
        self.assertNotIn('does not compile', r['cause'])       # refused for its proof, not for a mistake in the contract's text
        self.assertFalse(r['all_lengths'])
        if why:
            self.assertRegex(r['log'], why)
        return r

    def test_two_lengths(self): self.proved('Join', 2)
    def test_in_place(self): self.proved('Lift', 1)
    def test_from_an_input_on(self): self.proved('Pad', 1)
    def test_static_buffer(self): self.proved('Trade', 3)
    def test_two_places(self): self.proved('Split', 1)

    def test_scan(self): self.proved('Line')
    def test_read_ahead(self): self.proved('Head')
    def test_overlay(self): self.proved('Overlay', 3)
    def test_table_call(self): self.proved('Apply', 2)
    def test_constant_text(self): self.proved('Title', label='start-data')

    def test_scan_wrong_result(self): self.refused('Line', None, post="p' == p && o.ret.toNat == p.idxOf 10 + 1")
    def test_scan_wrong_mark(self): self.refused('Line', None, pre='p.idxOf 9 < p.length', post="o.ret.toNat == p.idxOf 9", wit='⟨[], [[5, 9]]⟩')
    def test_scan_without_a_mark(self): self.refused('Line', None, pre='1 ≤ p.length', post="p' == p")
    def test_wrong_operation(self):
        self.refused('Apply', None, post="p' == if mode == 0 then p.map (· + 3) else List.replicate n.toNat 0xA5")
    def test_wrong_text(self): self.refused('Title', None, post="p' == [0x54, 0x6F, 0x74, 0x61, 0x6D] ++ List.replicate (n.toNat - 5) 0x2D")
    def test_two_marks(self): self.refused('Either')
    def test_wrong_value(self): self.refused('Lift', 'a byte of the result', post="p' == p.map (· + 8)")
    def test_wrong_order(self): self.refused('Join', None, post="a' == a && b' == b && out' == b ++ a")
    def test_wrong_place(self):
        self.refused('Pad', None, post="p' == p.take (used.toNat + 1) ++ List.replicate (n.toNat - used.toNat - 1) (v.setWidth 8)")
    def test_every_second_byte(self): self.refused('Skip', 'bytes are stored every')
    def test_exit_not_linear(self): self.refused('Root', 'no condition bounds')
    def test_call_in_the_body(self): self.refused('Call', 'a loop or a call')
    def test_behind_the_buffer(self): self.refused('Over')
    def test_buffer_too_short(self): self.refused('Lift', None, pre='p.length + 1 == n.toNat && n.toNat ≤ 9000', wit='⟨[2], [[5]]⟩')
    def test_no_bound_for_the_length(self):
        """a buffer of any length that fits into the memory"""
        r = self.run1('Lift', pre='p.length == n.toNat')
        self.assertEqual(r['label'], 'unconditional', r['cause'] + '\n' + r['log'][-3000:])


if __name__ == '__main__':
    unittest.main(verbosity=2)
