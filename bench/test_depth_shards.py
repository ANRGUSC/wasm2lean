"""The receipt collector must reject plausible but incomplete aggregates."""
import copy
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from bench.campaign3_depth_shards import collect, validate_report
from bench.campaign4_managed_depth import proposal, validate as validate_managed


class ShardReceipts(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.path = Path(tmp.name)
        raw = bytes.fromhex('0061736d01000000 010401600000 0303020000 0a0c02 0300000b 0600100010000b')
        (self.path / 'test.wasm').write_bytes(raw)
        module = dict(id='mod', wasm='test.wasm', sha256=sha256(raw).hexdigest())
        baseline = dict(certified=True, functions={
            str(i): dict(kind='loop-free', attempted=True, fuel=i+1) for i in range(2)})
        self.items = [(baseline, module)]
        row = dict(id='mod', sha256=module['sha256'], targets=2, historical_kernel=0, new=2,
                   audit=dict(theorems=3, axioms=['propext'], decode_axioms=[]),
                   unresolved=[], verified={'0': 1, '1': 2})
        self.report = dict(commit='abc', dirty=False, split='heldout', source='sha', complete=True,
                           modules=[row], denominator=2, verified=2, new=2)
        (self.path / 'touch.log').write_text('time run=shard commit=abc dirty=no modules=1 track=rust kind=depth-repeat\n')

    def validate(self, report):
        return validate_report(report, 'shard', 'heldout', 'abc', {'report_sha256': 'sha'}, self.items, self.path)

    def test_reject_mixed_or_incomplete(self):
        self.assertEqual(len(self.validate(self.report)), 1)
        for change in [dict(dirty=True), dict(commit='def'), dict(source='bad'), dict(split='dev'),
                       dict(modules=[]), dict(complete=False), dict(verified=1), dict(denominator=3)]:
            with self.assertRaises(ValueError):
                self.validate({**self.report, **change})
        (self.path / 'touch.log').write_text('wrong provenance')
        with self.assertRaises(ValueError):
            self.validate(self.report)

    def test_no_relabel_or_taint(self):
        for change in [dict(verified={'0': 2, '1': 1}), dict(verified={'0': True, '1': 2}),
                       dict(verified={'0': 1, '2': 2}), dict(sha256='another input'),
                       dict(unresolved=[1]), dict(new=1), dict(error='timeout'),
                       dict(audit=dict(theorems=3, axioms=['sorryAx'], decode_axioms=[]))]:
            report = copy.deepcopy(self.report)
            report['modules'][0].update(change)
            with self.assertRaises(ValueError):
                self.validate(report)
        (self.path / 'test.wasm').write_bytes(b'changed bytes')
        with self.assertRaises(ValueError):
            self.validate(self.report)

    def test_managed_receipts_reject_plans_and_promotion(self):
        data = bytes.fromhex('0061736d01000000 010401600000 030403000000 040401700001 '
                             '0a1303 02000b 0900100041001100000b 040010010b')
        module = dict(id='mod', prog='mod', cfg='test', sha256=sha256(data).hexdigest(), bytes=len(data))
        base = dict(functions={str(i): dict(kind='loop-free', attempted=True, fuel=i+1) for i in range(3)})
        plan, ml, _, _ = proposal(base, module, data)
        with self.assertRaises(ValueError):
            validate_managed(plan, base, module, data)
        receipt = dict(plan, namespace=ml.name, conditional_budgets={'1': 2, '2': 3},
                       audit=dict(theorems=4, axioms=['propext'], decode_axioms=[]))
        validate_managed(receipt, base, module, data)
        for change in (dict(direct=3, managed=0), dict(conditional_budgets={'1': 2, '2': 2}),
                       dict(audit=dict(theorems=4, axioms=['sorryAx'], decode_axioms=[]))):
            with self.assertRaises(ValueError):
                validate_managed({**receipt, **change}, base, module, data)

    def test_incomplete_shard_set(self):
        with self.assertRaises(ValueError):
            collect(self.path, 1)


if __name__ == '__main__':
    unittest.main()
