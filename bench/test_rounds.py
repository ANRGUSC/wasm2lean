#!/usr/bin/env python3
"""`wasm2lean prove contract` on loops that repeat a step until a test on the state succeeds, where only the precondition bounds the number of
rounds: proved round by round, with a name for every computed word (`lean/Wasm2Lean/Contract/Rounds.lean`), and refused where the contract is wrong.

python3 bench/test_rounds.py        needs Lean

The functions and their contracts in plain words were written by an agent that knew only a general description of the rule; the contracts below are
translations of those words.  The functions are in contracts/example-rounds, the words at the head of each case."""
import json, os, sys, tempfile, unittest
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, ROOT)
from wasm2lean import contract

HERE = os.path.join(ROOT, 'bench', 'contracts')
WASM = os.path.join(HERE, 'example-rounds', 'rounds.wasm')
KIT = os.path.join(HERE, 'example', 'CC2Lean.lean')
STD = {'propext', 'Classical.choice', 'Quot.sound'}

# the form that all share: a state, a step, a test, and a bound of the rounds
TEXT = '''import CC2Lean
open CC2Lean
namespace {id}
abbrev State := {state}
def step {params} : State → State := {step}
def done {params} : State → Bool := {done}
/-- the test succeeds after at most so many rounds -/
def stops {params} : Nat → State → Bool
  | 0, s => done {args} s
  | n + 1, s => done {args} s || stops {args} n (step {args} s)
/-- the state when it succeeds first -/
def final {params} : Nat → State → State
  | 0, s => s
  | n + 1, s => if done {args} s then s else final {args} n (step {args} s)
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [{sc}], [{rg}] => {extra}stops {vals} {within} {first}
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions, o.regions with
  | [{sc}], [{rg}], [{rg2}] => let f := {end}; {post}
  | _, _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨{wit}, by decide⟩
end {id}
'''
U32 = '% 2 ^ 32'
CASES = {
    # board game: redraw until the top three bits are below 6
    'dice_reroll': dict(sc=['seed'], state='Nat', step='fun s => (1664525 * s + 1013904223) % 2 ^ 32', done='fun s => decide (s / 2 ^ 29 < 6)', first='seed.toNat',
                        within='4', post='o.ret.toNat == f / 2 ^ 29 + 1', wit='⟨[5], []⟩'),
    # the largest square tile of a floor, by repeated subtraction
    'tile_square': dict(sc=['w', 'h'], state='Nat × Nat', step='fun s => if s.1 > s.2 then (s.1 - s.2, s.2) else (s.1, s.2 - s.1)', done='fun s => s.1 == s.2',
                        first='(w.toNat, h.toNat)', within='10', post='o.ret.toNat == f.1', wit='⟨[4, 6], []⟩'),
    # knitting: shift and xor until the pattern touches an edge
    'scarf_rows': dict(sc=['row'], kinds=['u64'], returns='u64', state='Nat', step='fun r => (2 * r % 2 ^ 64) ^^^ (r / 2)', done='fun r => r % 2 == 1 || decide (2 ^ 63 ≤ r)',
                       first='row.toNat', within='9', post='o.ret.toNat == f', wit='⟨[1], []⟩'),
    # a pond loses an eighth a day and gets rain; days are counted in memory
    'pond_days': dict(sc=['level', 'rain'], kinds=['u64', 'u32'], rg=['days'], returns='u64', state='Nat × Nat', params='(rain : Nat)', args='rain', vals='rain.toNat',
                      step='fun s => ((s.1 - s.1 / 8 + rain) % 2 ^ 64, (s.2 + 1) % 2 ^ 32)', done='fun s => decide (s.1 < 5000000000)', first='(level.toNat, le days)',
                      extra='days.length == 4 && ', within='6', post="o.ret.toNat == f.1 && days' == bytes 4 f.2", wit='⟨[7, 1], [[0, 0, 0, 0]]⟩'),
    # a ball over a cliff: height and upward speed in two's complement
    'ball_drop': dict(sc=['h', 'v'], state='Nat × Nat', step='fun s => ((s.1 + s.2 + (2 ^ 32 - 10)) % 2 ^ 32, (s.2 + (2 ^ 32 - 10)) % 2 ^ 32)', done='fun s => decide (2 ^ 31 ≤ s.1)',
                      first='(h.toNat, v.toNat)', within='7', post='o.ret.toNat == f.2', wit='⟨[0, 0], []⟩'),
    # an echo gets quieter: the result is the number of rounds
    'echo_count': dict(sc=['loud', 'gain', 'low'], state='Nat × Nat', params='(gain low : Nat)', args='gain low', vals='gain.toNat low.toNat',
                       step='fun s => (s.1 * gain % 2 ^ 32 / 256, s.2 + 1)', done='fun s => decide (s.1 < low)', first='(loud.toNat, 0)', within='5', post='o.ret.toNat == f.2',
                       wit='⟨[3, 1, 9], []⟩'),
    # controls: the cases manage these
    'ctl_peel': dict(sc=['x'], state='Nat', step='fun x => x / 2', done='fun x => x % 2 == 0', first='x.toNat', within='2', post='o.ret.toNat == f', wit='⟨[4], []⟩'),
    'ctl_coins': dict(sc=['paid', 'price'], state='Nat', params='(price : Nat)', args='price', vals='price.toNat', step='fun p => (p + 5) % 2 ^ 32',
                      done='fun p => decide (price ≤ p)', first='paid.toNat', within='3', post='o.ret.toNat == f', wit='⟨[5, 5], []⟩'),
}


class Rounds(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        contract.build_prover()

    def run1(self, i, timeout=150, **new):
        c = dict(CASES[i], **new)
        rg = c.get('rg', [])
        f = dict(id=i, params='', args='', vals='', extra='', rounds=c['within'])
        f.update({k: v for k, v in c.items() if isinstance(v, str)})
        f.update(sc=', '.join(c['sc']), rg=', '.join(rg), rg2=', '.join(r + "'" for r in rg))
        f.setdefault('end', 'final {vals} {rounds} {first}')
        text = TEXT
        for _ in range(2):
            for k, v in f.items():
                text = text.replace('{%s}' % k, v)
        with tempfile.TemporaryDirectory() as t:
            d, out = os.path.join(t, 'c'), os.path.join(t, 'out')
            os.makedirs(d)
            open(os.path.join(d, 'Contract.lean'), 'w').write(text)
            ps = [{'name': n, 'kind': k} for n, k in zip(c['sc'], c.get('kinds', ['u32'] * 9))] + [{'name': r, 'kind': 'region'} for r in rg]
            json.dump({'id': i, 'params': ps, 'returns': c.get('returns', 'u32')}, open(os.path.join(d, 'contract.json'), 'w'))
            r = contract.prove(WASM, d, KIT, out, timeout=timeout, verbose=True)
            log = os.path.join(out, 'lean.log')
            r['log'] = open(log).read() if os.path.exists(log) else ''
            r['by_rounds'] = 'proved by rounds' in r['log']
            print('row', i, {k: v for k, v in r.items() if k not in ('log', 'sha256')}, flush=True)
            return r

    def proved(self, i, **new):
        r = self.run1(i, **new)
        self.assertEqual(r['label'], 'unconditional', r['cause'] + '\n' + r['log'][-3000:])
        self.assertEqual(set(r['axioms']) - STD, set())
        return r

    def refused(self, i, **new):
        """refused for its proof: not for a mistake in the contract's text, and not because the time was over"""
        r = self.run1(i, **new)
        self.assertEqual(r['label'], 'inconclusive')
        self.assertNotRegex(r['cause'], 'does not compile|time limit')
        self.assertFalse(r['by_rounds'])
        return r

    def test_dice(self): self.proved('dice_reroll')
    def test_tile(self): self.proved('tile_square')
    def test_scarf(self): self.proved('scarf_rows')
    def test_pond(self): self.proved('pond_days')
    def test_ball(self): self.proved('ball_drop')
    def test_echo(self): self.proved('echo_count')
    def test_control_peel(self): self.assertFalse(self.proved('ctl_peel')['by_rounds'])
    def test_control_coins(self): self.assertFalse(self.proved('ctl_coins')['by_rounds'])
    def test_wrong_tile_bound(self): self.refused('tile_square', within='11', rounds='10')
    def test_wrong_pond_late(self): self.refused('pond_days', end='step {vals} (final {vals} {rounds} {first})')


if __name__ == '__main__':
    unittest.main(verbosity=2)
