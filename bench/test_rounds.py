#!/usr/bin/env python3
"""`wasm2lean prove contract` on loops that repeat a step on 64-bit words until a test succeeds, where only the precondition bounds the number of
rounds: proved round by round, with a name for every computed word (`lean/Wasm2Lean/Contract/Rounds.lean`), and refused where the contract is wrong or
gives no bound.

python3 bench/test_rounds.py        needs Lean

The functions are in contracts/example-rounds/rounds.c: a savings account, a clock and a tank, written for these tests."""
import json, os, sys, tempfile, unittest
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, ROOT)
from wasm2lean import contract

HERE = os.path.join(ROOT, 'bench', 'contracts')
WASM = os.path.join(HERE, 'example-rounds', 'rounds.wasm')
KIT = os.path.join(HERE, 'example', 'CC2Lean.lean')
STD = {'propext', 'Classical.choice', 'Quot.sound'}

YEARS = '''import CC2Lean
open CC2Lean
namespace Years
/-- a year: interest, rounded down, and the deposit; the balance is a 64-bit word -/
def year (deposit balance : Nat) : Nat := (balance + balance / {part} + balance / 512 + deposit) % 2 ^ 64
/-- (years, balance) when the goal is reached, within `limit` more years -/
def saved (deposit : Nat) : (limit past balance : Nat) → Option (Nat × Nat)
  | 0, _, _ => none
  | k + 1, past, balance =>
    let b := year deposit balance
    if b < 1000000000000000 then saved deposit k (past + 1) b else some (past + 1, b)
def pre (i : In) : Bool := match i.regions with
  | [b, d] => b.length == 8 && d.length == 8 && {bound}
  | _ => false
def post (i : In) (o : Out) : Bool := match i.regions, o.regions with
  | [b, d], [b', d'] => d' == d && match saved (le d) {limit} 0 (le b) with
    | some (n, x) => o.ret.toNat == n && b' == bytes 8 x
    | none => false
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[], [[255, 255, 255, 255, 255, 255, 255, 0], [0, 0, 0, 0, 0, 0, 0, 0]]⟩, by decide⟩
end Years
'''
TICKS = '''import CC2Lean
open CC2Lean
namespace Ticks
structure Time where
  frac : Nat
  sec : Nat
/-- one period later, seconds modulo 2^64 -/
def Time.after (t p : Time) : Time := ⟨(t.frac + p.frac) % 2 ^ 64, (t.sec + p.sec + (t.frac + p.frac) / {unit}) % 2 ^ 64⟩
def read (l : List (BitVec 8)) : Time := ⟨le (slice l 0 8), le (slice l 8 8)⟩
/-- the first of the next `k` ticks that is at the deadline or later, and the time then -/
def due (p : Time) : (k n : Nat) → Time → Option (Nat × Time)
  | 0, _, _ => none
  | k + 1, n, t => if 1700000000 ≤ (t.after p).sec then some (n + 1, t.after p) else due p k (n + 1) (t.after p)
def pre (i : In) : Bool := match i.regions with
  | [t, p] => t.length == 16 && p.length == 16 && (due (read p) 5 0 (read t)).isSome
  | _ => false
def post (i : In) (o : Out) : Bool := match i.regions, o.regions with
  | [t, p], [t', p'] => p' == p && match due (read p) 5 0 (read t) with
    | some (n, u) => o.ret.toNat == n && t' == bytes 8 u.frac ++ bytes 8 u.sec
    | none => false
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[], [[0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0], [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]⟩, by decide⟩
end Ticks
'''
TANK = '''import CC2Lean
open CC2Lean
namespace Tank
/-- the level after an hour -/
def hour (v : Nat) : Nat := v - (v / 8 + 77)
def level (v : Nat) : Nat → Nat
  | 0 => v
  | n + 1 => if v < {mark} then v else level (hour v) n
def sign : Nat → Nat
  | 0 => 101 | 1 => 98 | 2 => 100 | 3 => 108 | 4 => 109 | 5 => 104 | 6 => 103 | _ => 102
def pre (i : In) : Bool := match i.regions with
  | [p] => p.length == 8 && {bound}
  | _ => false
def post (i : In) (o : Out) : Bool := match i.regions, o.regions with
  | [p], [q] => q == bytes 8 (level (le p) {limit}) && o.ret.toNat == sign (level (le p) {limit} / 2 ^ 42)
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[], [[1, 0, 0, 0, 0, 0, 0, 0]]⟩, by decide⟩
end Tank
'''
CASES = {
    'Years': (YEARS, ['balance', 'deposit'], dict(part='128', bound='(saved (le d) 5 0 (le b)).isSome', limit='5')),
    'Ticks': (TICKS, ['now', 'period'], dict(unit='2 ^ 64')),
    'Tank': (TANK, ['level'], dict(mark='2 ^ 45', bound='decide (level (le p) 6 < 2 ^ 45)', limit='6')),
}


class Rounds(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        contract.build_prover()

    def run1(self, i, timeout=150, **new):
        text, rg, f = CASES[i]
        with tempfile.TemporaryDirectory() as t:
            d, out = os.path.join(t, 'c'), os.path.join(t, 'out')
            os.makedirs(d)
            for k, v in dict(f, **new).items():
                text = text.replace('{%s}' % k, v)
            open(os.path.join(d, 'Contract.lean'), 'w').write(text)
            json.dump({'id': i, 'params': [{'name': r, 'kind': 'region'} for r in rg], 'returns': 'u32'}, open(os.path.join(d, 'contract.json'), 'w'))
            r = contract.prove(WASM, d, KIT, out, timeout=timeout, verbose=True)
            log = os.path.join(out, 'lean.log')
            r['log'] = open(log).read() if os.path.exists(log) else ''
            r['by_rounds'] = 'proved by rounds' in r['log']
            print(i, {k: v for k, v in r.items() if k not in ('log', 'sha256')}, flush=True)
            return r

    def proved(self, i, label, **new):
        r = self.run1(i, **new)
        self.assertEqual(r['label'], label, r['cause'] + '\n' + r['log'][-3000:])
        self.assertEqual(set(r['axioms']) - STD, set())
        return r

    def refused(self, i, **new):
        r = self.run1(i, **new)
        self.assertEqual(r['label'], 'inconclusive')
        self.assertNotIn('does not compile', r['cause'])       # refused for its proof, not for a mistake in the contract's text
        self.assertFalse(r['by_rounds'])
        return r

    def test_account(self): self.assertTrue(self.proved('Years', 'unconditional')['by_rounds'])
    def test_clock_with_a_carry(self): self.proved('Ticks', 'unconditional')
    def test_table_at_the_end(self): self.assertTrue(self.proved('Tank', 'start-data')['by_rounds'])
    def test_another_rate(self): self.refused('Years', part='127')
    def test_one_year_more_than_the_contract_follows(self): self.refused('Years', limit='4')
    def test_carry_at_another_place(self): self.refused('Ticks', unit='2 ^ 63')
    def test_no_bound(self): self.refused('Years', bound='true')
    def test_another_mark(self): self.refused('Tank', mark='(2 ^ 45 - 1)')


if __name__ == '__main__':
    unittest.main(verbosity=2)
