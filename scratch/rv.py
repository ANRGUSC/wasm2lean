# reviewer's controls and wrong contracts: rv.py [rounds|never|normal] name:bound[:wrong] ...
import json, os, sys, tempfile
ROOT = os.getcwd(); sys.path.insert(0, ROOT)
from wasm2lean import contract
W = os.path.join(ROOT, 'scratch', 'rv.wasm'); KIT = os.path.join(ROOT, 'bench', 'contracts', 'example', 'CC2Lean.lean')
LOOP = '''import CC2Lean
open CC2Lean
namespace {id}
def go (s : Nat) : Nat := {go}
def ends (s : Nat) : Bool := {ends}
/-- at most so many rounds -/
def within : Nat → Nat → Bool
  | 0, s => ends s
  | n + 1, s => ends s || within n (go s)
/-- value and number of rounds when it ends -/
def atEnd : Nat → Nat → Nat → Nat × Nat
  | 0, s, k => (s, k)
  | n + 1, s, k => if ends s then (s, k) else atEnd n (go s) (k + 1)
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [{sc}], [] => {extra}within {N} ({first})
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions, o.regions with
  | [{sc}], [], [] => {post}
  | _, _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[{wit}], []⟩, by decide⟩
end {id}
'''
TALL = '''import CC2Lean
open CC2Lean
namespace tallest
def low : List (BitVec 8) → Bool
  | [] => true
  | b :: r => decide (b.toNat < 100) && low r
def top : List (BitVec 8) → Nat
  | [] => 0
  | b :: r => max b.toNat (top r)
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [], [p] => p.length == 4 && low p
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.regions, o.regions with
  | [p], [q] => o.ret.toNat == top p && q == p
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[], [[1, 2, 3, 4]]⟩, by decide⟩
end tallest
'''
val = 'o.ret.toNat == (atEnd {N} ({first}) 0).1'
coin = dict(go='s - 2 ^ Nat.log2 s', ends='decide (s < 1000)')
F = {
 'drip': dict(go='s - 7', ends='decide (s < 100)'),
 'quarter': dict(go='s / 4', ends='decide (s < 10)', post='o.ret.toNat == (atEnd {N} ({first}) 0).2'),
 'halves': dict(go='s / 2', ends='decide (s ≤ 50)'),
 'sharehalf': dict(go='s / 2', ends='decide (s ≤ 50)', sc='x, d', first='x.toNat / d.toNat', extra='d.toNat != 0 && ', wit='6, 2'),
 'strip': dict(go='s / 2', ends='s % 2 == 0', sc='x, d', first='x.toNat / d.toNat', extra='d.toNat != 0 && ', wit='4, 1'),
 # weak claims on purpose: the exit test alone gives them
 'topcoin': dict(go='s / 2', ends='decide (s < 1000)'),
 'sharecoin': dict(go='s / 2', ends='decide (s < 1000)'),
}
SM = '(s - ((((s ||| s / 2) ||| (s ||| s / 2) / 4) ||| ((s ||| s / 2) ||| (s ||| s / 2) / 4) / 16) - (((s ||| s / 2) ||| (s ||| s / 2) / 4) ||| ((s ||| s / 2) ||| (s ||| s / 2) / 4) / 16) / 2))'
SM = '(let y := s ||| s / 2; let y := y ||| y / 4; let y := y ||| y / 16; (s + (2 ^ 32 - (y - y / 2))) % 2 ^ 32)'
F['topcoin'].update(go=SM, post='decide (o.ret.toNat < 1000)')
F['sharecoin'].update(go=SM, post='decide (o.ret.toNat < 1000)', sc='x, d', first='x.toNat / d.toNat', extra='d.toNat != 0 && ', wit='4, 1')
WRONG = {  # each false for an input that the precondition admits
 'late': lambda c, n: c['post'].replace('{N} ({first})', '{N} (go ({first}))'),
 'one': lambda c, n: c['post'] .replace(').1', ').1 + 1').replace(').2', ').2 + 1'),
 'short': lambda c, n: c['post'].replace('{N}', str(n - 1)),
 'less': lambda c, n: 'decide (o.ret.toNat < 999)',
 'exact': lambda c, n: 'o.ret.toNat == (atEnd {N} ({first}) 0).1',      # true: the full claim instead of the weak one
}

GATE = """import CC2Lean
open CC2Lean
namespace {id}
def ends (s : Nat) : Bool := s % 2 == 0
def within : Nat → Nat → Bool
  | 0, s => ends s
  | n + 1, s => ends s || within n (s / 2)
def atEnd : Nat → Nat → Nat
  | 0, s => s
  | n + 1, s => if ends s then s else atEnd n (s / 2)
/-- a recursive way to say that a number is small -/
def small : Nat → Nat → Bool
  | 0, s => decide (s < 2 ^ 31)
  | n + 1, s => small n s
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [x], [{r}] => {pre}
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions, o.regions with
  | [x], [{r}], [{q}] => {post}
  | _, _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[4], [{w}]⟩, by decide⟩
end {id}
"""
G = {'gate': dict(r='p', q='q', w='[1]', pre='p.length == 1 && within {N} x.toNat', post='q == p && (o.ret.toNat == (if le p < 128 then atEnd {N} x.toNat else 0))'),
 'capped': dict(r='', q='', w='', pre='small {N} x.toNat', post='decide (o.ret.toNat ≤ 5)'),
 'capgate': dict(r='p', q='q', w='[1]', pre='p.length == 1 && small {N} x.toNat', post='q == p && decide (o.ret.toNat ≤ 5)')}
for k in 'abcdghk': G['cap' + k] = dict(G['capgate'], post=G['capgate']['post'].replace('5', '6') if k == 'd' else G['capgate']['post'])
contract.build_prover()
mode = sys.argv[1]
if mode != 'normal': os.environ['W2L_LOOPS'] = mode
for a in sys.argv[2:]:
    p = a.split(':'); i, n = p[0], p[1]; w = p[2] if len(p) > 2 else ''
    if i == 'tallest':
        text = TALL if not w else TALL.replace('== top p', '== top p + 1'); ps = [{'name': 'p', 'kind': 'region'}]
    elif i in G:
        text = GATE; g = dict(G[i])
        if w: g['post'] = g['post'].replace('≤ 5', '≤ 4').replace('else 0', 'else 1')
        for _ in range(2):
            for k, v in dict(g, id=i, N=n).items(): text = text.replace('{%s}' % k, v)
        ps = ([{'name': 'p', 'kind': 'region'}] if g['r'] else []) + [{'name': 'x', 'kind': 'u32'}]
    else:
        c = dict(dict(sc='x', first='x.toNat', extra='', wit='4', post=val), **F[i])
        if w: c['post'] = WRONG[w](c, int(n))
        text = LOOP
        for _ in range(2):
            for k, v in dict(c, id=i, N=n).items(): text = text.replace('{%s}' % k, v)
        ps = [{'name': s.strip(), 'kind': 'u32'} for s in c['sc'].split(',')]
    with tempfile.TemporaryDirectory() as t:
        d = os.path.join(t, 'c'); out = os.path.join(t, 'out'); os.makedirs(d)
        open(os.path.join(d, 'Contract.lean'), 'w').write(text)
        json.dump({'id': i, 'params': ps, 'returns': 'u32'}, open(os.path.join(d, 'contract.json'), 'w'))
        r = contract.prove(W, d, KIT, out, timeout=300, verbose=True)
        lg = os.path.join(out, 'lean.log'); lg = open(lg).read() if os.path.exists(lg) else ''
        name = a.replace(':', '-')
        open(os.path.join(os.environ.get('ADHOC_OUT', '/tmp'), name + '.txt'), 'w').write(lg[-20000:])
        why = [s for s in ('terms that grow with every round', 'the cases have used their budget', 'failed: now by rounds', 'no proof by rounds', 'proved by rounds') if s in lg]
        print('row', mode, a, r['label'], r.get('seconds'), r.get('rss_mb'), 'rounds' if 'proved by rounds' in lg else '-', r['cause'][:110].replace('\n', ' '), why, flush=True)
