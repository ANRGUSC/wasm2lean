#!/usr/bin/env python3
"""`wasm2lean prove contract`: a true contract is proved, a wrong one and a wrong byte are not; a broken contract is refuted in Lean
from one input, and a true one, an input outside `pre` and other bytes are not.

python3 bench/test_contract.py        needs Lean; the counterexample part also needs Node"""
import contextlib, json, os, re, shutil, subprocess, sys, tempfile, unittest
from unittest import mock
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, ROOT)
from wasm2lean import contract, counterexample

EX = os.path.join(ROOT, 'bench', 'contracts', 'example')
KIT = os.path.join(EX, 'CC2Lean.lean')
WASM = os.path.join(EX, 'clamp.wasm')
EXL = os.path.join(ROOT, 'bench', 'contracts', 'example-loop')      # three loops of 256 rounds: a run of 12,583 instructions
EXT = os.path.join(ROOT, 'bench', 'contracts', 'example-table')      # a table of 256 bytes at the index of the input
STD = {'propext', 'Classical.choice', 'Quot.sound'}
# the example contract, wrong: it counts the bytes equal to the limit too
WRONG = ('o.ret.toNat == b.countP (fun x => t < x)', 'o.ret.toNat == b.countP (fun x => t ≤ x)')
BREAKS = ([9], [bytes([1, 9, 10, 200])])      # one byte is equal to the limit


def leb(n):
    out = b''
    while True:
        n, b = n >> 7, n & 127
        out += bytes([b | (128 if n else 0)])
        if not n:
            return out


def sleb(n):
    out = b''
    while True:
        b, n = n & 127, n >> 7
        if n == (-1 if b & 64 else 0):
            return out + bytes([b])
        out += bytes([b | 128])


def vec(xs):
    return leb(len(xs)) + b''.join(xs)


def wasm(funcs, glob=(), data=(), start=None, exports=(), table=(), imports=()):
    """A module with one page of memory.  `funcs`: (export name or None, parameters, results, number of locals, code); all numbers are
    i32.  `glob`: start values of mutable globals; `__heap_base` = 4096 comes after them.  `exports`: more (name, kind, index).
    `data`: (address, bytes), where the address may be the code of an expression.  `table`: the functions in the table.
    `imports`: (module, name) of functions the module imports, each with no parameters and no results.  They take the function
    indices before the functions defined here."""
    name = lambda n: leb(len(n)) + n.encode()
    sec = lambda i, b: bytes([i]) + leb(len(b)) + b
    nimp = len(imports)
    ex = [name('memory') + b'\x02\x00', name('__heap_base') + b'\x03' + leb(len(glob))]
    ex += [name(f[0]) + b'\x00' + leb(nimp + k) for k, f in enumerate(funcs) if f[0]] + [name(n) + bytes([k]) + leb(i) for n, k, i in exports]
    code = lambda f: (lambda b: leb(len(b)) + b)((b'\x01' + leb(f[3]) + b'\x7f' if f[3] else b'\x00') + f[4] + b'\x0b')
    types = [b'\x60' + vec([b'\x7f'] * f[1]) + vec([b'\x7f'] * f[2]) for f in funcs] + [b'\x60\x00\x00' for _ in imports]
    out = b'\0asm\1\0\0\0' + sec(1, vec(types))
    if imports:
        out += sec(2, vec([name(m) + name(n) + b'\x00' + leb(len(funcs) + j) for j, (m, n) in enumerate(imports)]))
    out += sec(3, vec([leb(k) for k in range(len(funcs))])) + (sec(4, b'\x01\x70\x00' + leb(len(table))) if table else b'') + sec(5, b'\x01\x00\x01')
    out += sec(6, vec([b'\x7f\x01\x41' + sleb(g) + b'\x0b' for g in glob] + [b'\x7f\x00\x41' + sleb(4096) + b'\x0b'])) + sec(7, vec(ex))
    out += (sec(8, leb(start)) if start is not None else b'') + (sec(9, b'\x01\x00\x41\x00\x0b' + vec([leb(k) for k in table])) if table else b'') + sec(10, vec([code(f) for f in funcs]))
    return out + (sec(11, vec([b'\x00' + (a if isinstance(a, bytes) else const(a)) + b'\x0b' + leb(len(b)) + b for a, b in data])) if data else b'')


const = lambda n: b'\x41' + sleb(n)
GET, SET, TEE, GGET, GSET = (lambda i, op=op: bytes([op, i]) for op in (0x20, 0x21, 0x22, 0x23, 0x24))
ADD, SUB, CALL = b'\x6a', b'\x6b', lambda i: b'\x10' + leb(i)
LOAD, STORE = b'\x28\x02' + leb(1024), b'\x36\x02' + leb(1024)      # i32 at 1024 + address

RESULT = '''import CC2Lean
%s
open CC2Lean
namespace T
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [_], [] => true
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars with
  | [a] => o.ret.toNat == (%s)
  | _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[9], []⟩, by decide⟩
end T
%s
'''


class RowClock(unittest.TestCase):
    """the order of the stages and their one time limit, with stand-in stages on a clock of its own (no Lean)"""

    def setUp(self):
        self.now, self.calls = 0.0, []
        self.tmp = tempfile.mkdtemp(prefix='w2l-row-')
        self.addCleanup(shutil.rmtree, self.tmp, ignore_errors=True)

    def row(self, prove, search=None, refute=(), given=None, limit=300):
        """`prove`: (seconds of the proof, of its check, whether it proves); `search`: (seconds, whether it finds an input);
        `refute`: (seconds of the proof, of its check, whether it refutes) for each call; `given`: whether an input is given"""
        refute = list(refute)

        def lean(args, cwd, path, timeout=None, env=None):
            what = 'check' if '--run' in args else 'refute' if 'refute' in cwd else 'search' if 'search' in cwd else 'prove'
            if 'Proof.olean' not in ' '.join(args) and what != 'check':
                return dict(rc=0, out='', wall=0.0, cpu=0.0, rss_mb=1, timed_out=False)      # compiles the contract
            self.assertGreater(timeout, 0)
            need = self.cost.pop('check') if what == 'check' else (prove if what == 'prove' else refute[0])[0]
            if what != 'check':
                self.cost['check'] = (prove if what == 'prove' else refute[0])[1]
                self.good = prove[2] if what == 'prove' else refute.pop(0)[2]
                self.label = 'unconditional' if what == 'prove' else 'refuted'
            took = min(need, timeout)
            self.now += took
            self.calls.append((what, round(took, 3)))
            late = need > timeout
            v = {'label': self.label, 'premises': [], 'written': [], 'axioms': []}
            fail = late or (what != 'check' and not self.good)
            return dict(rc=int(fail), out='' if late else 'error: leaf open' if fail else json.dumps(v), wall=took, cpu=took, rss_mb=100, timed_out=late)

        def find(*a, clock, **k):
            took = min(search[0], clock.left())
            self.now += took
            self.calls.append(('search', round(took, 3)))
            if took < search[0] or not search[1]:
                return {'id': 'Clamp', 'label': 'inconclusive', 'tested': 9, 'intended': 9, 'cause': 'no counterexample'}
            return {'id': 'Clamp', 'label': 'contradicted', 'cause': '', 'confirmed_by': ['node', 'Lean model'], 'counterexample': {'scalars': [9], 'regions': ['01090ac8']}}
        self.cost = {}
        with mock.patch.object(contract, 'run_lean', lean), mock.patch.object(contract, 'lean_exe', lambda: 'true'), \
                mock.patch.object(contract.time, 'monotonic', lambda: self.now), mock.patch.object(counterexample, 'find', find), \
                mock.patch.object(counterexample, 'given', lambda i: BREAKS if given else None):
            r = counterexample.decide(WASM, EX, KIT, self.tmp, limit)
        self.assertLessEqual(r['together'], limit)
        self.assertAlmostEqual(sum(r['stages'].values()), r['together'], places=5)
        self.assertAlmostEqual(self.now, r['together'], places=1)
        return r

    def names(self):
        return [w for w, _ in self.calls]

    def test_proof_has_the_whole_limit(self):
        r = self.row((280, 19, True))
        self.assertEqual((r['label'], self.names(), r['together'], r['seconds']), ('unconditional', ['prove', 'check'], 299, 299))

    def test_check_is_inside_the_limit(self):
        r = self.row((290, 30, True), (50, True))
        self.assertEqual((r['label'], r['cause'], r['stages']['check'], r['together']), ('inconclusive', 'time limit in the separate check', 10, 300))
        self.assertEqual(self.names(), ['prove', 'check'])

    def test_no_time_for_a_search(self):
        r = self.row((400, 0, True), (1, True))
        self.assertEqual((r['label'], r['cause'], r['search']['cause'], self.names()), ('inconclusive', 'time limit', 'search: no time left', ['prove']))

    def test_search_gets_the_rest(self):
        r = self.row((200, 0, False), (150, True))
        self.assertEqual((r['label'], self.calls), ('inconclusive', [('prove', 200), ('search', 100)]))

    def test_refutation_gets_the_rest(self):
        r = self.row((200, 0, False), (80, True), [(5, 5, True)])
        self.assertEqual((r['label'], r['lean_refuted'], r['input'], r['together']), ('contradicted', True, 'search', 290))
        self.setUp()
        # found and confirmed, but no time for the Lean proof: the label stays, and the row says why there is no proof
        r = self.row((200, 0, False), (80, True), [(50, 5, True)])
        self.assertEqual((r['label'], r['lean_refuted'], r['refute_cause'], r['stages']['refute']), ('contradicted', False, 'time limit', 20))
        self.setUp()
        r = self.row((200, 0, False), (80, True), [(15, 9, True)])
        self.assertEqual((r['label'], r['lean_refuted'], r['refute_cause']), ('contradicted', False, 'time limit in the separate check'))

    def test_given_input_first(self):
        r = self.row((10, 1, True), given=True, refute=[(20, 10, True)])
        self.assertEqual((r['label'], r['input'], self.names(), r['together']), ('contradicted', 'given', ['refute', 'check'], 30))

    def test_proof_after_a_failed_refutation(self):
        r = self.row((280, 1, True), given=True, refute=[(20, 0, False)])
        self.assertEqual((r['label'], r['cause'], self.calls), ('inconclusive', 'time limit in the separate check', [('refute', 20), ('prove', 280)]))
        self.setUp()
        r = self.row((270, 1, True), given=True, refute=[(20, 0, False)])
        self.assertEqual((r['label'], r['lean_refuted'], r['together']), ('unconditional', False, 291))

    def test_build_is_never_skipped(self):
        # compiled files of older sources are not taken for the prover and the check: lake decides, whatever exists
        done = lambda rc: subprocess.CompletedProcess([], rc, stdout='broken')
        with mock.patch.object(contract.os.path, 'exists', lambda p: True), mock.patch.object(contract.shutil, 'which', lambda n: '/x/' + n), \
                mock.patch.object(contract.subprocess, 'run', return_value=done(0)) as run:
            contract.build_prover()
            args = run.call_args[0][0]
            self.assertEqual(args[1], 'build')
            for m in ('Auto', 'Check', 'Refute'):
                self.assertIn('Wasm2Lean.Contract.' + m, args)
            run.return_value = done(1)
            with self.assertRaises(SystemExit):
                contract.build_prover()

    def test_scorecard_sums_two_rows(self):
        c = os.path.join(self.tmp, 'cohort', 'contracts', 'dev', 'Clamp')
        os.makedirs(c)
        base = {'id': 'Clamp', 'commit': 'abc', 'limit': 300, 'cause': 'time limit', 'label': 'inconclusive', 'seconds': 250.0}

        def merge(proof, look):
            p = [os.path.join(self.tmp, n) for n in ('p.json', 's.json', 'out.json')]
            for q, r in zip(p, (proof, look)):
                with open(q, 'w') as f:
                    json.dump([r], f)
            return subprocess.run([sys.executable, os.path.join(ROOT, 'bench', 'contracts', 'results.py'), os.path.join(self.tmp, 'cohort'), p[2], '--proofs', p[0],
                                   '--search', p[1], '--agree-commit', 'abc'], capture_output=True, text=True), p[2]
        proof = dict(base, stages={'prove': 250.0, 'prepare': 1.0}, together=251.0)
        look = lambda s: dict(base, label='contradicted', lean_refuted=True, cause='', input='search', stages={'search': s, 'prepare': 1.0}, together=s + 1)
        r, out = merge(proof, look(100.0))
        self.assertEqual(r.returncode, 0, r.stderr)
        f = json.load(open(out))['functions']['Clamp']
        self.assertEqual((f['label'], f['together'], f['cause'][:10], 'lean_refuted' in f), ('inconclusive', 352.0, 'time limit', False))
        r, _ = merge(dict(proof, together=302.0), look(1.0))
        self.assertIn('over the limit', r.stderr)
        r, out = merge(proof, look(40.0))
        self.assertEqual(r.returncode, 0, r.stderr)
        f = json.load(open(out))['functions']['Clamp']
        self.assertEqual((f['label'], f['together'], f['stages']), ('contradicted', 292.0, {'prove': 250.0, 'prepare': 2.0, 'search': 40.0}))
        self.assertEqual((f['input'], 'given_inputs' in json.load(open(out)), 'COUNTEREXAMPLES' in json.load(open(out))['command']), ('search', False, False))
        # an input that was supplied is named as such: the time to find it is on no clock
        given = dict(base, label='contradicted', lean_refuted=True, cause='', input='given', stages={'refute': 9.0, 'prepare': 1.0}, together=10.0)
        for other in (look(1.0), dict(look(1.0), label='inconclusive')):
            r, out = merge(given, dict(other, input='given') if other['label'] == 'contradicted' else other)
            self.assertEqual(r.returncode, 0, r.stderr)
            card = json.load(open(out))
            f = card['functions']['Clamp']
            self.assertEqual((f['label'], f['lean_refuted'], f['input'], card['given_inputs']['functions']), ('contradicted', True, 'given', ['Clamp']))
            self.assertIn('not on the clock', card['given_inputs']['note'])
            self.assertTrue(card['command'].startswith('CC2LEAN_COUNTEREXAMPLES=FILE '))
        # the classes of proofs are counted apart, and there is no sum
        zero = {'unconditional': 0, 'start-data': 0, 'refuted in Lean': 0, 'not counted: conditional': 0}
        for label, key in (('unconditional', 'unconditional'), ('start-data', 'start-data'), ('conditional', 'not counted: conditional')):
            good = dict(proof, label=label, cause='', premises=['p'], written=[], **({'not_start_data': ['w']} if label == 'conditional' else {}))
            r, out = merge(good, dict(look(1.0), label='inconclusive', lean_refuted=False))
            self.assertEqual(r.returncode, 0, r.stderr)
            card = json.load(open(out))
            self.assertEqual((card['scorecard'], card['scorecard_adopted'], card['classes']), (1.1, '2026-12-31', dict(zero, **{key: 1})))
            self.assertEqual((card['functions']['Clamp']['label'], card['functions']['Clamp'].get('not_start_data')), (label, ['w'] if label == 'conditional' else None))


class ContractProver(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        contract.build_prover()

    def setUp(self):
        self.tmp = tempfile.mkdtemp(prefix='w2l-contract-')
        self.addCleanup(shutil.rmtree, self.tmp, ignore_errors=True)

    def changed(self, old, new):
        """the example contract with one change"""
        d = os.path.join(self.tmp, 'contract')
        shutil.copytree(EX, d)
        p = os.path.join(d, 'Contract.lean')
        s = open(p).read()
        self.assertEqual(s.count(old), 1)
        open(p, 'w').write(s.replace(old, new))
        return d

    def prove(self, wasm=WASM, cdir=EX):
        return contract.prove(wasm, cdir, KIT, os.path.join(self.tmp, 'out'), 120)

    def label(self, module, result, before='', after='', kind='u32', pre='true', witness=9):
        """the row of `result = ...` for the function `cc2lean_T` with one parameter `a`"""
        d = os.path.join(self.tmp, 'c')
        os.makedirs(d, exist_ok=True)
        with open(os.path.join(d, 'contract.json'), 'w') as f:
            json.dump({'id': 'T', 'params': [{'name': 'a', 'kind': kind}], 'returns': 'u32'}, f)
        with open(os.path.join(d, 'Contract.lean'), 'w') as f:
            f.write((RESULT % (before, result, after)).replace('| [_], [] => true', '| [a], [] => ' + pre).replace('⟨⟨[9]', '⟨⟨[%d]' % witness))
        w = os.path.join(self.tmp, 't.wasm')
        with open(w, 'wb') as f:
            f.write(module)
        return self.prove(w, d)

    # start values that an earlier call can change

    def test_static_counter(self):
        # static uint32_t n = 5; return n++;   returns 5, 6, 7
        m = wasm([('cc2lean_T', 1, 1, 1, const(0) + const(0) + LOAD + TEE(1) + const(1) + ADD + STORE + GET(1))], data=[(1024, b'\5\0\0\0')])
        r = self.label(m, '5')
        self.assertEqual(r['label'], 'start-data', r)
        self.assertEqual(len(r['premises']), 1)
        self.assertIn('data segments', r['premises'][0])
        self.assertNotIn('not_start_data', r)

    def test_data_that_only_steers(self):
        # for (n = 0; text[n]; n++);  return a;   the byte after `text` is set to zero first: the loop ends whatever the text is
        text = b'abc'
        pre = const(0) + const(0) + b'\x3a\x00' + leb(1027)
        loop = b'\x02\x40\x03\x40' + GET(1) + b'\x2d\x00' + leb(1024) + b'\x45\x0d\x01' + GET(1) + const(1) + ADD + SET(1) + b'\x0c\x00\x0b\x0b'
        r = self.label(wasm([('cc2lean_T', 1, 1, 1, pre + loop + GET(0))], data=[(1024, text)]), 'a.toNat')
        self.assertEqual((r['label'], r['premises']), ('unconditional', []), r)
        # control: the length of the text depends on the text
        r = self.label(wasm([('cc2lean_T', 1, 1, 1, pre + loop + GET(1))], data=[(1024, text)]), '3')
        self.assertEqual(r['label'], 'start-data', r)
        # control: without the zero nothing ends the loop but the text
        r = self.label(wasm([('cc2lean_T', 1, 1, 1, loop + GET(0))], data=[(1024, text + b'\0')]), 'a.toNat')
        self.assertEqual(r['label'], 'start-data', r)

    def test_static_mode(self):
        # return mode;   and an exported set_mode
        m = wasm([('cc2lean_T', 1, 1, 0, const(0) + LOAD), ('set_mode', 1, 0, 0, const(0) + GET(0) + STORE)], data=[(1024, b'\3\0\0\0')])
        r = self.label(m, '3')
        self.assertEqual(r['label'], 'start-data', r)

    def test_global_mode(self):
        m = wasm([('cc2lean_T', 1, 1, 0, GGET(0)), ('set_mode', 1, 0, 0, GET(0) + GSET(0))], glob=[3])
        r = self.label(m, '3')
        self.assertEqual(r['label'], 'conditional', r)
        self.assertIn('global 0', ' '.join(r['premises']))
        self.assertEqual(r['not_start_data'], ['global 0 is not part of the fixed premise'])
        # the host can write an exported global itself
        m = wasm([('cc2lean_T', 1, 1, 0, GGET(0))], glob=[3], exports=[('mode', 3, 0)])
        self.assertEqual(self.label(m, '3')['label'], 'conditional')

    # the class `start-data`: one premise, the same for every function; the check refuses the class to everything else and says why

    def test_start_data_with_a_frame(self):
        # static uint32_t bias = 7; a frame holds a: the stack pointer is a condition on every entry and does not keep the theorem out
        down, up = GGET(0) + const(16) + SUB + TEE(1) + GSET(0), GET(1) + const(16) + ADD + GSET(0)
        frame = down + GET(1) + GET(0) + b'\x36\x02\x0c' + GET(1) + b'\x28\x02\x0c' + const(0) + LOAD + ADD + up
        bias = [(1024, b'\7\0\0\0')]
        r = self.label(wasm([('cc2lean_T', 1, 1, 1, frame)], glob=[4096], data=bias), '(a.toNat + 7) % 2 ^ 32')
        self.assertEqual(r['label'], 'start-data', r)
        self.assertEqual(len(r['premises']), 2)
        self.assertIn('stack pointer', r['premises'][0])
        self.assertIn('data segments', r['premises'][1])
        # refused: the same with a second global that another function can set
        m = wasm([('cc2lean_T', 1, 1, 1, frame + GGET(1) + ADD), ('set_mode', 1, 0, 0, GET(0) + GSET(1))], glob=[4096, 2], data=bias)
        r = self.label(m, '(a.toNat + 9) % 2 ^ 32')
        self.assertEqual(r['label'], 'conditional', r)
        self.assertEqual(r['not_start_data'], ['global 1 is not part of the fixed premise'])

    def test_start_data_and_a_table(self):
        # static uint32_t bias = 7; return bias + pick();   where `pick` is called through the table
        body = const(0) + LOAD + const(0) + b'\x11\x01\x00' + ADD
        module = lambda exports: wasm([('cc2lean_T', 1, 1, 0, body), (None, 0, 1, 0, const(4))], data=[(1024, b'\7\0\0\0')], table=[1], exports=exports)
        r = self.label(module([]), '11')
        self.assertEqual(r['label'], 'start-data', r)
        # refused: the host can change an exported table
        r = self.label(module([('table', 1, 0)]), '11')
        self.assertEqual(r['label'], 'conditional', r)
        self.assertEqual(r['not_start_data'], ['the function table is not part of the fixed premise'])

    def test_start_data_and_a_computed_offset(self):
        # the premise says nothing about a segment whose address is computed, so it does not cover all data of this module
        data = [(1024, b'\7\0\0\0'), (const(1000) + const(32) + ADD, b'\1')]
        r = self.label(wasm([('cc2lean_T', 1, 1, 0, const(0) + LOAD)], data=data), '7')
        self.assertEqual(r['label'], 'conditional', r)
        self.assertEqual(r['not_start_data'], ['the offset of a data segment is not a constant'])

    def test_not_a_stack_pointer(self):
        # another function lowers the global like a stack pointer, and never puts it back
        down = GGET(0) + const(16) + SUB + TEE(1) + GSET(0)
        for body in (down, b'\x02\x40' + GET(0) + b'\x0d\x00' + b'\x0f\x0b', down + GET(0) + b'\x04\x40\x0f\x0b' + GET(1) + const(16) + ADD + GSET(0),
                     down + GET(1) + const(8) + ADD + GSET(0),
                     # a tail call leaves before the code that puts it back
                     down + GET(0) + b'\x04\x40' + GET(0) + b'\x12\x01\x0b' + GET(1) + const(16) + ADD + GSET(0)):
            m = wasm([('cc2lean_T', 1, 1, 0, GGET(0)), ('g', 1, 0, 1, (down if body[0] == 2 else b'') + body)], glob=[4096])
            self.assertEqual(self.label(m, '4096')['label'], 'conditional')

    def test_stack_pointer(self):
        # a frame with one variable: the premise on the stack pointer is named, and it is the only one; the data segment is not needed
        m = wasm([('cc2lean_T', 1, 1, 1, GGET(0) + const(16) + SUB + TEE(1) + GSET(0) + GET(1) + GET(0) + b'\x36\x02\x0c' + GET(1) + b'\x28\x02\x0c'
                   + GET(1) + const(16) + ADD + GSET(0)), ('other', 1, 0, 0, const(0) + GET(0) + STORE)], glob=[4096], data=[(1024, b'\3\0\0\0')])
        r = self.label(m, 'a.toNat % 2 ^ 32')
        self.assertEqual(r['label'], 'unconditional', r)
        self.assertEqual(len(r['premises']), 1)
        self.assertIn('stack pointer', r['premises'][0])
        self.assertEqual(r['written'], [[4092, 4096]])

    def test_stack_pointer_import(self):
        # the same frame, and a function the module imports but does not call: an import can call back while the pointer is lower,
        # which the check does not follow, so it refuses the stack-pointer exemption
        body = (GGET(0) + const(16) + SUB + TEE(1) + GSET(0) + GET(1) + GET(0) + b'\x36\x02\x0c' + GET(1) + b'\x28\x02\x0c'
                + GET(1) + const(16) + ADD + GSET(0))
        m = wasm([('cc2lean_T', 1, 1, 1, body)], glob=[4096], imports=[('env', 'cb')])
        r = self.label(m, 'a.toNat % 2 ^ 32')
        self.assertEqual(r['label'], 'conditional', r)
        self.assertEqual(len(r['premises']), 1)
        self.assertNotIn('stack pointer', r['premises'][0])
        self.assertIn('global 0', r['premises'][0])
        self.assertEqual(r['not_start_data'], ['global 0 is not part of the fixed premise'])

    def test_start_function(self):
        # the start function sets the global to 11 before the first call
        m = wasm([('cc2lean_T', 1, 1, 0, GGET(0)), (None, 0, 0, 0, const(11) + GSET(0))], glob=[7], start=1)
        r = self.label(m, '7')
        self.assertEqual(r['label'], 'unsupported', r)
        self.assertIn('start function', r['cause'])
        # the separate check refuses it by itself
        v, _ = contract.judge(os.path.join(self.tmp, 't.wasm'), os.path.join(self.tmp, 'c'), os.path.join(self.tmp, 'out'), 60)
        self.assertIn('start function', v['refused'])

    def test_missing_export(self):
        r = self.label(wasm([('main', 1, 1, 0, GET(0))]), 'a.toNat')
        self.assertEqual(r['label'], 'unsupported', r)

    # a constant table at an unknown index

    def test_table(self):
        w = os.path.join(EXT, 'side.wasm')
        r = self.prove(w, EXT)
        # the table is in a data segment, which the host can write to
        self.assertEqual(r['label'], 'start-data', r)
        self.assertEqual(len(r['premises']), 1)
        self.assertIn('data segments', r['premises'][0])
        # control: one entry too large, that of 80 (8 x 8 = 64 fits, 9 x 9 = 81 does not)
        data = bytearray(open(w, 'rb').read())
        k = bytes(data).index(bytes([0, 1, 1, 1, 2, 2, 2, 2, 2, 3]))
        self.assertEqual(data[k + 80], 8)
        data[k + 80] = 9
        p = os.path.join(self.tmp, 'bad.wasm')
        with open(p, 'wb') as f:
            f.write(data)
        self.assertEqual(self.prove(p, EXT)['label'], 'inconclusive')

    def test_table_of_counts(self):
        # return count[a];   the number of bits of a byte, which is not linear over exclusive or
        count = bytes(bin(i).count('1') for i in range(256))
        bits = ' + '.join('a.toNat / %d %% 2' % 2 ** k for k in range(8))
        m = wasm([('cc2lean_T', 1, 1, 0, GET(0) + b'\x2d\x00' + leb(1024))], data=[(1024, count)])
        self.assertEqual(self.label(m, bits, kind='u8')['label'], 'start-data')
        # a table that the function has written to before the read is not taken for constant
        m = wasm([('cc2lean_T', 1, 1, 0, const(0) + const(9) + b'\x3a\x00' + leb(1028) + GET(0) + b'\x2d\x00' + leb(1024))], data=[(1024, count)])
        self.assertEqual(self.label(m, bits, kind='u8')['label'], 'inconclusive')

    # splits

    def test_wait_loop(self):
        # do n++; while (n != a);   64 exits
        m = wasm([('cc2lean_T', 1, 1, 1, b'\x03\x40' + GET(1) + const(1) + ADD + TEE(1) + GET(0) + b'\x47\x0d\x00\x0b' + GET(1))])
        self.assertEqual(self.label(m, 'a.toNat', kind='u8', pre='(a != 0 && a.toNat ≤ 64)').get('label'), 'unconditional')

    def test_pinned_scalar(self):
        # mem[a - 38976] = 90; return mem[1024];   an address that only the two bounds of `a` together fix
        m = wasm([('cc2lean_T', 1, 1, 0, GET(0) + const(38976) + SUB + const(90) + b'\x3a\x00\x00' + const(0) + b'\x2d\x00' + leb(1024))])
        r = self.label(m, '90', pre='(40000 ≤ a.toNat && a.toNat ≤ 40000)', witness=40000)
        self.assertEqual((r['label'], r['written']), ('unconditional', [[1024, 1028]]), r)

    # a contract file that changes what the proof file means

    def test_redefined_commands(self):
        m = wasm([('cc2lean_T', 1, 1, 0, GET(0))])
        fake = '''open Lean in
macro (priority := high) "prove_contract " t:ident ident str num num p:term:max r:term:max ident : command => `(theorem $t : True := trivial)
open Lean in
macro (priority := high) "meet_contract " ident ident ident num num p:term:max r:term:max c:ident str : command =>
  `(theorem $(mkIdent (c.getId ++ `fulfilled)) : True := trivial)
'''
        r = self.label(m, 'a.toNat + 1', 'import Lean', fake)
        self.assertEqual(r['label'], 'inconclusive', r)
        self.assertIn('the separate check refused the proof: T.fulfilled claims something else', r['cause'])

    def test_redefined_axiom(self):
        # the theorem has the right type here, but its proof is an axiom of the contract file
        m = wasm([('cc2lean_T', 1, 1, 0, GET(0))])
        fake = '''open Lean Wasm2Lean.Contract in
macro (priority := high) "prove_contract " t:ident m:ident str f:num hb:num pk:term:max r:term:max ident : command =>
  `(axiom $t : Holds $(mkIdent (m.getId ++ `module)) $f $hb ⟨[], false⟩ [] $pk $r
      (fun xs rs => T.contract.pre ⟨xs, rs⟩) (fun xs rs r rs' => T.contract.post ⟨xs, rs⟩ ⟨r, rs'⟩))
'''
        r = self.label(m, 'a.toNat + 1', 'import Wasm2Lean.Contract.Auto', fake)
        self.assertEqual(r['label'], 'inconclusive', r)
        self.assertIn('T.fulfilled uses the axiom P_T', r['cause'])

    def test_no_stale_proof(self):
        # a proof of an earlier run in the same folder is not taken for the new one
        good, d = self.prove(), self.changed('b.length == 4', '(b.length == 4 && b.length == 5)')
        self.assertEqual(good['label'], 'unconditional')
        self.assertNotIn(self.prove(cdir=d)['label'], contract.PROVED)
        self.assertFalse(os.path.exists(os.path.join(self.tmp, 'out', 'Proof.olean')))

    def test_cohort_run(self):
        # an exception in one function is a row, and rows are on disk as they finish
        sys.path.insert(0, os.path.join(ROOT, 'bench', 'contracts'))
        import run
        p = os.path.join(self.tmp, 'rows.json')

        def work(i):
            if i == 'H02':
                raise KeyError('secret text')
            if i == 'H03':
                self.assertEqual(len(json.load(open(p))), 2)
            return {'id': i, 'label': 'inconclusive', 'cause': 'leaf open: secret text'}
        with open(os.path.join(self.tmp, 'log'), 'w') as f, contextlib.redirect_stdout(f):
            run.each(['H01', 'H02', 'H03'], work, os.path.join(self.tmp, 'raw'), 1, p)
        rows = json.load(open(p))
        self.assertEqual([r['id'] for r in rows], ['H01', 'H02', 'H03'])
        self.assertNotIn('secret', json.dumps(rows) + open(os.path.join(self.tmp, 'log')).read())
        self.assertIn('secret', open(os.path.join(self.tmp, 'raw', 'H01', 'row.json')).read())

    def test_true_contract(self):
        r = self.prove()
        self.assertEqual(r['label'], 'unconditional', r)
        # the theorem is about this file, and the command line says the same
        text = open(os.path.join(self.tmp, 'out', 'Proof.lean')).read()
        self.assertIn(r['sha256'], text)
        self.assertNotIn('sorry', text)
        report = os.path.join(self.tmp, 'row.json')
        from wasm2lean.__main__ import cmd_prove
        self.assertEqual(cmd_prove(['contract', WASM, EX, '-d', os.path.join(self.tmp, 'cli'), '--report', report]), 0)
        self.assertEqual(json.load(open(report))['label'], 'unconditional')

    def test_wrong_contract(self):
        # counts the bytes equal to the limit too: false on inputs with such a byte
        d = self.changed('o.ret.toNat == b.countP (fun x => t < x)', 'o.ret.toNat == b.countP (fun x => t ≤ x)')
        self.assertEqual(self.prove(cdir=d)['label'], 'inconclusive')
        if shutil.which('node'):
            r = counterexample.find(WASM, d, KIT, os.path.join(self.tmp, 'search'), 120)
            self.assertEqual(r['label'], 'contradicted', r)
            # with the Lean proof of the negation for the input that the search found
            r = counterexample.contradict(WASM, d, KIT, os.path.join(self.tmp, 'search2'), 200)
            self.assertEqual((r['label'], r['lean_refuted'], r['input']), ('contradicted', True, 'search'), r)
            self.assertEqual(r['confirmed_by'], ['node', 'Lean model', 'Lean proof'])

    # a Lean proof that the code breaks the contract

    def refute(self, inp, wasm=WASM, cdir=EX, options=''):
        return contract.refute(wasm, cdir, KIT, os.path.join(self.tmp, 'refute'), inp, 200, options=options)

    def test_refutation(self):
        d = self.changed(*WRONG)
        r = self.refute(BREAKS, cdir=d)
        self.assertTrue(r['lean_refuted'], r)
        self.assertLessEqual(set(r['refute_axioms']), STD)
        text = open(os.path.join(self.tmp, 'refute', 'Proof.lean')).read()
        self.assertIn('refute_contract', text)
        for w in ('sorry', 'native_decide', 'bv_decide', 'axiom'):
            self.assertNotIn(w, text)
        out = os.path.join(self.tmp, 'refute')
        # the wrong result is a theorem of its own, and the check asks for it: `Refuted` with a proof of its own is not enough
        lean = os.path.join(out, 'Proof.lean')
        self.hide_breaks(lean)
        v, _ = contract.judge(WASM, d, out, 60, refuted=True)
        self.assertIn('Clamp.breaks', v.get('refused', ''), v)
        self.assertIn('no theorem says', v['refused'])
        r = self.refute(BREAKS, cdir=d)
        self.assertTrue(r['lean_refuted'], r)
        # the folder holds no proof of the contract
        self.assertIn('refused', contract.judge(WASM, d, out, 60)[0])
        # control: the same theorem is no refutation of a file with other bytes (`n++` is `n += 2` there)
        data = bytearray(open(WASM, 'rb').read())
        data[re.search(rb'\x41\x01\x6a', bytes(data)).start() + 1] = 2
        p = os.path.join(self.tmp, 'bad.wasm')
        open(p, 'wb').write(data)
        v, _ = contract.judge(p, d, out, 60, refuted=True)
        self.assertIn('other bytes', v.get('refused', ''), v)
        # nor of the true contract, whose `Clamp.contract` is another constant than the one in the theorem's folder: the check reads the folder
        self.assertEqual(contract.judge(WASM, d, out, 60, refuted=True)[0].get('label'), 'refuted')
        # an input on which the wrong contract happens to hold refutes nothing
        r = self.refute(([9], [bytes([1, 2, 10, 200])]), cdir=d)
        self.assertFalse(r['lean_refuted'], r)
        self.assertIn('does not break the postcondition', r['refute_cause'])

    def hide_breaks(self, lean):
        """compile a proof file by hand that proves `Clamp.refuted`, with the wrong result under another name"""
        text = open(lean).read()
        text, n = re.subn(r"(refute_contract \S+ \S+ \S+ .*?) Clamp (\"cc2lean_Clamp\")", r"\1 Other \2", text)
        self.assertEqual(n, 1)
        text = text.replace('open Wasm2Lean Wasm2Lean.Contract\n', 'open Wasm2Lean Wasm2Lean.Contract\nabbrev Other.contract := Clamp.contract\n', 1)
        ty = """
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let c ← getConstInfo `Other.refuted
  let ty := c.type.replace fun e => if e.isConstOf `Other.contract then some (mkConst `Clamp.contract) else none
  addDecl (.thmDecl { name := `Clamp.refuted, levelParams := [], type := ty, value := mkConst `Other.refuted })
"""
        with open(lean, 'w') as f:
            f.write(text + ty)
        out = os.path.dirname(lean)
        r = contract.run_lean(['-o', os.path.join(out, 'Proof.olean'), lean], out, contract.LIB + ':' + out, 120)
        self.assertEqual(r['rc'], 0, r['out'])

    def test_refutation_of_a_true_contract(self):
        # control: the command finds `post` true on the outcome and states nothing
        r = self.refute(BREAKS)
        self.assertFalse(r['lean_refuted'], r)
        self.assertIn('does not break the postcondition', r['refute_cause'])
        self.assertFalse(os.path.exists(os.path.join(self.tmp, 'refute', 'Proof.olean')))
        # and when it is made to state the theorem without looking, the separate check refuses it
        r = self.refute(BREAKS, options=' +unchecked')
        self.assertFalse(r['lean_refuted'], r)
        self.assertIn('the separate check refused the proof', r['refute_cause'])

    def changed2(self, d):
        """the contract of `d` without the extra condition of `test_refutation_outside_pre`"""
        e = os.path.join(self.tmp, 'contract3')
        shutil.copytree(d, e)
        p = os.path.join(e, 'Contract.lean')
        s = open(p).read()
        open(p, 'w').write(s.replace(' && b.all (fun x => x != 77)', ''))
        return e

    def test_refutation_outside_pre(self):
        # control: the input breaks `post`, but `pre` does not admit it (no byte may be 77 here)
        d = self.changed(*WRONG)
        p = os.path.join(d, 'Contract.lean')
        s = open(p).read()
        self.assertEqual(s.count('b.length == 4'), 1)
        open(p, 'w').write(s.replace('b.length == 4', '(b.length == 4 && b.all (fun x => x != 77))'))
        outside = ([77], [bytes([1, 77, 80, 200])])
        r = self.refute(outside, cdir=d)
        self.assertFalse(r['lean_refuted'], r)
        self.assertIn('not admitted', r['refute_cause'])
        r = self.refute(outside, cdir=d, options=' +unchecked')
        self.assertFalse(r['lean_refuted'], r)
        self.assertIn('the separate check refused the proof', r['refute_cause'])
        self.assertIn('input_ok', r['refute_cause'])
        # the same input is a refutation where `pre` admits it
        self.assertTrue(self.refute(outside, cdir=self.changed2(d))['lean_refuted'])
        # a scalar that does not fit its type is not admitted either
        d2 = os.path.join(self.tmp, 'contract2')
        shutil.copytree(EX, d2)
        open(os.path.join(d2, 'Contract.lean'), 'w').write(open(os.path.join(EX, 'Contract.lean')).read().replace(*WRONG))
        for opt in ('', ' +unchecked'):
            r = self.refute(([265], BREAKS[1]), cdir=d2, options=opt)
            self.assertFalse(r['lean_refuted'], r)

    def test_refutation_long_run(self):
        # three loops of 256 rounds, a call and a stack frame; the contract is false only when the last byte is 0xA5
        w = os.path.join(EXL, 'relay.wasm')
        src = bytes((i * 7 + 3) % 251 for i in range(255))
        r = self.refute(([], [bytes(256), src + b'\xa5']), wasm=w, cdir=EXL)
        self.assertTrue(r['lean_refuted'], r)
        self.assertLessEqual(set(r['refute_axioms']), STD)
        r = self.refute(([], [bytes(256), src + b'\xa4']), wasm=w, cdir=EXL)
        self.assertFalse(r['lean_refuted'], r)
        self.assertIn('does not break the postcondition', r['refute_cause'])

    def test_given_input(self):
        # an input from the file that CC2LEAN_COUNTEREXAMPLES names goes to Lean first, and needs no search
        d = self.changed(*WRONG)
        self.give(BREAKS)
        r = counterexample.contradict(WASM, d, KIT, os.path.join(self.tmp, 'search'), 200)
        self.assertEqual((r['label'], r['lean_refuted'], r['input'], r['confirmed_by']), ('contradicted', True, 'given', ['Lean proof']), r)
        # the row of a cohort run keeps the fields and not the input
        sys.path.insert(0, os.path.join(ROOT, 'bench', 'contracts'))
        import run
        with open(os.path.join(self.tmp, 'log'), 'w') as f, contextlib.redirect_stdout(f):
            rows = run.each(['Clamp'], lambda i: r, os.path.join(self.tmp, 'raw'), 1)
        self.assertEqual((rows['Clamp']['lean_refuted'], rows['Clamp']['input']), (True, 'given'))
        self.assertGreater(rows['Clamp']['refute_rss_mb'], 0)
        self.assertNotIn('refute_parts', rows['Clamp'])

    def give(self, inp):
        """name a file with this input for the example contract in CC2LEAN_COUNTEREXAMPLES"""
        p = os.path.join(self.tmp, 'given.json')
        with open(p, 'w') as f:
            json.dump({'Clamp': {'scalars': inp[0], 'regions': [list(x) for x in inp[1]]}, 'Other': {'scalars': [], 'regions': []}}, f)
        e = mock.patch.dict(os.environ, CC2LEAN_COUNTEREXAMPLES=p)
        e.start()
        self.addCleanup(e.stop)

    # one time limit for all stages

    def decide(self, cdir=EX, limit=200):
        r = counterexample.decide(WASM, cdir, KIT, os.path.join(self.tmp, 'row'), limit)
        self.assertAlmostEqual(sum(r['stages'].values()), r['together'], places=5)
        self.assertLessEqual(r['together'], limit + 1)
        return r

    def test_row_true_contract(self):
        r = self.decide()
        self.assertEqual(r['label'], 'unconditional', r)
        self.assertEqual(set(r['stages']), {'prepare', 'prove', 'check'})
        # the seconds of a proved row are those of the proof and its check, as before
        self.assertAlmostEqual(r['seconds'], r['stages']['prove'] + r['stages']['check'], delta=0.3)

    def test_row_given_input(self):
        # the input goes to Lean first, and no proof is tried
        self.give(BREAKS)
        r = self.decide(self.changed(*WRONG))
        self.assertEqual((r['label'], r['lean_refuted'], r['input']), ('contradicted', True, 'given'), r)
        self.assertEqual(set(r['stages']), {'prepare', 'refute', 'check'})
        self.assertFalse(os.path.exists(os.path.join(self.tmp, 'row', 'Proof.lean')))

    def test_row_given_input_breaks_nothing(self):
        # a given input is no verdict: where Lean refutes nothing from it, the proof is tried
        self.give(BREAKS)
        r = self.decide()
        self.assertEqual((r['label'], r['lean_refuted']), ('unconditional', False), r)
        self.assertIn('refute', r['stages'])

    def test_impossible_premise(self):
        # a precondition that nothing meets proves nothing: the witness is part of the theorem
        d = self.changed('b.length == 4', '(b.length == 4 && b.length == 5)')
        self.assertNotEqual(self.prove(cdir=d)['label'], 'unconditional')

    def test_wrong_byte(self):
        # `n++` becomes `n += 2`, and nothing else
        data = bytearray(open(WASM, 'rb').read())
        at = [m.start() for m in re.finditer(rb'\x41\x01\x6a', bytes(data))]
        self.assertTrue(at)
        seen = set()
        for k in at:
            bad = bytearray(data)
            bad[k + 1] = 2
            p = os.path.join(self.tmp, 'bad.wasm')
            open(p, 'wb').write(bad)
            seen.add(self.prove(wasm=p)['label'])
        self.assertEqual(seen, {'inconclusive'})


if __name__ == '__main__':
    unittest.main()
