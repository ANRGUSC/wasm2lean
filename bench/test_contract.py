#!/usr/bin/env python3
"""`wasm2lean prove contract`: a true contract is proved, a wrong one and a wrong byte are not.

python3 bench/test_contract.py        needs Lean; the counterexample part also needs Node"""
import json, os, re, shutil, sys, tempfile, unittest
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, ROOT)
from wasm2lean import contract, counterexample

EX = os.path.join(ROOT, 'bench', 'contracts', 'example')
KIT = os.path.join(EX, 'CC2Lean.lean')
WASM = os.path.join(EX, 'clamp.wasm')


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
