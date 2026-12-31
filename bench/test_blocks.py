#!/usr/bin/env python3
"""`wasm2lean prove contract` on functions that get space through a pointer installed at run time and copy a number of bytes that is the
smaller of two inputs: proved for all lengths at once (`lean/Wasm2Lean/Contract/LoopTac.lean`), and refused where the copy can leave its
source, where source and destination overlap, where the contract is wrong about the bytes, and where a call through the table reaches code
that the contract does not describe.

python3 bench/test_blocks.py        needs Lean
python3 bench/test_blocks.py Blocks.test_clip      one of them

The functions are in contracts/example-lengths/blocks.c."""
import json, os, re, sys, tempfile, unittest
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, ROOT)
from wasm2lean import contract

HERE = os.path.join(ROOT, 'bench', 'contracts')
WASM = os.path.join(HERE, 'example-lengths', 'blocks.wasm')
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

RETURNS = {'Clip': 'u32'}
# id: scalars with their kinds, regions, pre, post, a witness
CASES = {
    'Clip': ([('dry', 'u8'), ('n', 'u32'), ('room', 'u32')], ['msg', 'out'],
             'msg.length == n.toNat && out.length == room.toNat && n.toNat ≤ 4000 && room.toNat ≤ 4000',
             "msg' == msg && (let k := if n.toNat < room.toNat then n.toNat else room.toNat;"
             " if dry == 0 then out' == msg.take k ++ out.drop k && o.ret.toNat == k else out' == out && o.ret.toNat == 4294967295)",
             '⟨[0, 2, 1], [[5, 6], [9]]⟩'),
    'Frame': ([('n', 'u32')], ['msg', 'out'], 'msg.length == n.toNat && out.length == n.toNat + 2 && n.toNat ≤ 60000',
              "msg' == msg && out' == [BitVec.ofNat 8 n.toNat, BitVec.ofNat 8 (n.toNat / 256)] ++ msg", '⟨[1], [[5], [0, 0, 0]]⟩'),
    'Slide': ([('n', 'u32'), ('d', 'u32')], ['p'], 'p.length == d.toNat + n.toNat && n.toNat ≤ d.toNat && d.toNat ≤ 4000',
              "p' == p.take d.toNat ++ p.take n.toNat", '⟨[1, 1], [[5, 6]]⟩'),
    'Hook': ([('which', 'u8'), ('n', 'u32')], ['p'], 'p.length == n.toNat && n.toNat ≤ 9000 && which.toNat ≤ 1',
             "p' == if which == 0 then p else List.replicate n.toNat 0", '⟨[1, 1], [[5]]⟩'),
    'Run': ([('place', 'u32'), ('n', 'u32')], ['p'], 'p.length == n.toNat && n.toNat ≤ 9000', "p' == p", '⟨[1, 1], [[5]]⟩'),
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


class Blocks(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        contract.build_prover()

    def run1(self, i, timeout=200, **new):
        with tempfile.TemporaryDirectory() as t:
            out = os.path.join(t, 'out')
            r = contract.prove(WASM, write(os.path.join(t, 'c'), i, **new), KIT, out, timeout=timeout, verbose=True)
            r['log'] = open(os.path.join(out, 'lean.log')).read() if os.path.exists(os.path.join(out, 'lean.log')) else ''
            print(i, {k: v for k, v in r.items() if k not in ('log', 'sha256')}, flush=True)
            return r

    def proved(self, i, least=1, **new):
        r = self.run1(i, **new)
        self.assertEqual(r['label'], 'unconditional', r['cause'] + '\n' + r['log'][-3000:])
        self.assertEqual(set(r['axioms']) - STD, set())
        self.assertTrue(r['all_lengths'])
        self.assertGreaterEqual(int(re.search(r'loops: (\d+) summaries', r['log'])[1]), least)
        return r

    def refused(self, i, why=None, **new):
        r = self.run1(i, **new)
        self.assertEqual(r['label'], 'inconclusive')
        self.assertFalse(r['all_lengths'])
        if why:
            self.assertRegex(r['log'], why)
        return r

    # proved
    def test_clip(self): self.proved('Clip', 2)
    def test_length_kept_in_memory(self): self.proved('Frame', 1)
    def test_parts_apart(self): self.proved('Slide', 1)
    def test_two_of_three_ways(self): self.proved('Hook', 1)

    # a copy that can leave its source: the text may be shorter than the number of bytes copied
    def test_count_beyond_the_source(self):
        self.refused('Clip', None, pre='msg.length ≤ n.toNat && out.length == room.toNat && n.toNat ≤ 4000 && room.toNat ≤ 4000', wit='⟨[0, 2, 1], [[5], [9]]⟩')
    # a copy that can leave its destination
    def test_count_beyond_the_destination(self):
        self.refused('Clip', None, pre='msg.length == n.toNat && out.length + 1 == room.toNat && n.toNat ≤ 4000 && room.toNat ≤ 4000', wit='⟨[0, 2, 2], [[5, 6], [9]]⟩')
    # more than the pool holds
    def test_more_than_the_pool(self):
        self.refused('Clip', None, pre='msg.length == n.toNat && out.length == room.toNat && n.toNat ≤ 5000 && room.toNat ≤ 5000')
    # source and destination overlap: the bytes written first are read again
    def test_overlap(self):
        self.refused('Slide', None, pre='p.length == d.toNat + n.toNat && d.toNat ≤ 4000 && n.toNat ≤ 4000')
    # wrong about the bytes
    def test_one_byte_more(self):
        self.refused('Clip', None, post="msg' == msg && (let k := if n.toNat < room.toNat then n.toNat else room.toNat; if dry == 0 then out' == msg.take (k + 1) ++ out.drop (k + 1) else out' == out)")
    def test_wrong_number(self):
        self.refused('Clip', None, post="msg' == msg && (if dry == 0 then o.ret.toNat == n.toNat else o.ret.toNat == 4294967295)")
    def test_without_space(self):
        self.refused('Clip', None, post="msg' == msg && (let k := if n.toNat < room.toNat then n.toNat else room.toNat; out' == msg.take k ++ out.drop k)")
    def test_wrong_length_bytes(self):
        self.refused('Frame', None, post="msg' == msg && out' == [BitVec.ofNat 8 (n.toNat / 256), BitVec.ofNat 8 n.toNat] ++ msg")
    # a call through the table to a function that the contract does not describe
    def test_third_way(self):
        self.refused('Hook', None, pre='p.length == n.toNat && n.toNat ≤ 9000')
    # a call through the table at a place that is an input
    def test_any_place(self): self.refused('Run')


if __name__ == '__main__':
    unittest.main(verbosity=2)
