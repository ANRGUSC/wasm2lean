#!/usr/bin/env python3
"""`wasm2lean prove contract`: a true contract is proved, a wrong one and a wrong byte are not; a broken contract is refuted in Lean
from one input, and a true one, an input outside `pre` and other bytes are not.

python3 bench/test_contract.py        needs Lean; the counterexample part also needs Node"""
import contextlib, json, os, re, shutil, sys, tempfile, unittest
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, ROOT)
from wasm2lean import contract, counterexample

EX = os.path.join(ROOT, 'bench', 'contracts', 'example')
KIT = os.path.join(EX, 'CC2Lean.lean')
WASM = os.path.join(EX, 'clamp.wasm')
EXL = os.path.join(ROOT, 'bench', 'contracts', 'example-loop')      # three loops of 256 rounds: a run of 12,583 instructions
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


def wasm(funcs, glob=(), data=(), start=None, exports=()):
    """A module with one page of memory.  `funcs`: (export name or None, parameters, results, number of locals, code); all numbers are
    i32.  `glob`: start values of mutable globals; `__heap_base` = 4096 comes after them.  `exports`: more (name, kind, index)."""
    name = lambda n: leb(len(n)) + n.encode()
    sec = lambda i, b: bytes([i]) + leb(len(b)) + b
    ex = [name('memory') + b'\x02\x00', name('__heap_base') + b'\x03' + leb(len(glob))]
    ex += [name(f[0]) + b'\x00' + leb(k) for k, f in enumerate(funcs) if f[0]] + [name(n) + bytes([k]) + leb(i) for n, k, i in exports]
    code = lambda f: (lambda b: leb(len(b)) + b)((b'\x01' + leb(f[3]) + b'\x7f' if f[3] else b'\x00') + f[4] + b'\x0b')
    out = b'\0asm\1\0\0\0' + sec(1, vec([b'\x60' + vec([b'\x7f'] * f[1]) + vec([b'\x7f'] * f[2]) for f in funcs]))
    out += sec(3, vec([leb(k) for k in range(len(funcs))])) + sec(5, b'\x01\x00\x01')
    out += sec(6, vec([b'\x7f\x01\x41' + sleb(g) + b'\x0b' for g in glob] + [b'\x7f\x00\x41' + sleb(4096) + b'\x0b'])) + sec(7, vec(ex))
    out += (sec(8, leb(start)) if start is not None else b'') + sec(10, vec([code(f) for f in funcs]))
    return out + (sec(11, vec([b'\x00\x41' + sleb(a) + b'\x0b' + leb(len(b)) + b for a, b in data])) if data else b'')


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

    def label(self, module, result, before='', after=''):
        """the row of `result = ...` for the function `cc2lean_T` with one parameter `a`"""
        d = os.path.join(self.tmp, 'c')
        os.makedirs(d, exist_ok=True)
        with open(os.path.join(d, 'contract.json'), 'w') as f:
            json.dump({'id': 'T', 'params': [{'name': 'a', 'kind': 'u32'}], 'returns': 'u32'}, f)
        with open(os.path.join(d, 'Contract.lean'), 'w') as f:
            f.write(RESULT % (before, result, after))
        w = os.path.join(self.tmp, 't.wasm')
        with open(w, 'wb') as f:
            f.write(module)
        return self.prove(w, d)

    # start values that an earlier call can change

    def test_static_counter(self):
        # static uint32_t n = 5; return n++;   returns 5, 6, 7
        m = wasm([('cc2lean_T', 1, 1, 1, const(0) + const(0) + LOAD + TEE(1) + const(1) + ADD + STORE + GET(1))], data=[(1024, b'\5\0\0\0')])
        r = self.label(m, '5')
        self.assertEqual(r['label'], 'conditional', r)
        self.assertIn('data segments', ' '.join(r['premises']))

    def test_static_mode(self):
        # return mode;   and an exported set_mode
        m = wasm([('cc2lean_T', 1, 1, 0, const(0) + LOAD), ('set_mode', 1, 0, 0, const(0) + GET(0) + STORE)], data=[(1024, b'\3\0\0\0')])
        r = self.label(m, '3')
        self.assertEqual(r['label'], 'conditional', r)

    def test_global_mode(self):
        m = wasm([('cc2lean_T', 1, 1, 0, GGET(0)), ('set_mode', 1, 0, 0, GET(0) + GSET(0))], glob=[3])
        r = self.label(m, '3')
        self.assertEqual(r['label'], 'conditional', r)
        self.assertIn('global 0', ' '.join(r['premises']))
        # the host can write an exported global itself
        m = wasm([('cc2lean_T', 1, 1, 0, GGET(0))], glob=[3], exports=[('mode', 3, 0)])
        self.assertEqual(self.label(m, '3')['label'], 'conditional')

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
        self.assertNotIn(self.prove(cdir=d)['label'], ('unconditional', 'conditional'))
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
        p = os.path.join(self.tmp, 'given.json')
        with open(p, 'w') as f:
            json.dump({'Clamp': {'scalars': BREAKS[0], 'regions': [list(x) for x in BREAKS[1]]}, 'Other': {'scalars': [], 'regions': []}}, f)
        old = os.environ.get('CC2LEAN_COUNTEREXAMPLES')
        os.environ['CC2LEAN_COUNTEREXAMPLES'] = p
        self.addCleanup(lambda: os.environ.pop('CC2LEAN_COUNTEREXAMPLES') if old is None else os.environ.__setitem__('CC2LEAN_COUNTEREXAMPLES', old))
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
