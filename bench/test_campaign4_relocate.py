"""Negative controls for graph search and its pinned development population."""
from pathlib import Path
import sys
from types import SimpleNamespace
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
from campaign4_relocate import audit_decodes, decode_batches, exported, frozen, proof, propose


def module(*bodies):
    return SimpleNamespace(n_imported_funcs=0, types=[([], [])], table_types=["funcref"],
                           funcs=[(0, [], b) for b in bodies])


class GraphTests(unittest.TestCase):
    def test_recursive_cycles_and_reordered_indices(self):
        a = module([("loop", ("empty",), [("call", 1)])], [("call", 0)])
        b = module([("call", 1)], [("loop", ("empty",), [("call", 0)])])
        self.assertEqual(propose(a, b, 0, 1), [(0, 1), (1, 0)])

    def test_changed_transitive_store_is_not_an_alignment(self):
        a = module([("call", 1)], [("store", "i32", 2, 4)])
        b = module([("call", 1)], [("store", "i32", 2, 8)])
        with self.assertRaisesRegex(ValueError, "body or type mismatch"):
            propose(a, b, 0, 0)

    def test_repeated_target_cannot_change_identity(self):
        a = module([("call", 1), ("call", 1)], [])
        b = module([("call", 1), ("call", 2)], [], [])
        with self.assertRaisesRegex(ValueError, "inconsistent call"):
            propose(a, b, 0, 0)

    def test_indirect_and_imported_calls_rejected(self):
        a = module([("call_indirect", 0, 0)])
        with self.assertRaisesRegex(ValueError, "indirect"):
            propose(a, a, 0, 0)
        a.n_imported_funcs = 1
        with self.assertRaisesRegex(ValueError, "imported"):
            propose(a, a, 1, 1)

    def test_host_managed_table_and_segment_operations_rejected(self):
        for ins in [("other", 0x25, 0, [0]), ("other", 0xFC, 8, [0])]:
            with self.subTest(ins=ins):
                a = module([("call", 1)], [("block", ("empty",), [ins])])
                with self.assertRaisesRegex(ValueError, "host-managed"):
                    propose(a, a, 0, 0)

    def test_pure_reference_operation_can_be_aligned(self):
        a = module([("other", 0xD2, 0, [0])])
        self.assertEqual(propose(a, a, 0, 0), [(0, 0)])

    def test_unique_function_export(self):
        fake = SimpleNamespace(exports=[(b"label", 0, 5)])
        self.assertEqual(exported(fake, "label"), 5)
        fake.exports.append((b"label", 0, 6))
        with self.assertRaisesRegex(ValueError, "ambiguous"):
            exported(fake, "label")

    def test_statement_binds_the_label_and_both_decodes(self):
        text = proof("Left", "Right", "Case", "xy", 4, 5, [(4, 5), (7, 3)])
        for name, f in [("Left", 4), ("Right", 5)]:
            self.assertIn(f"decode {name}.bytes = some {name}.module", text)
            self.assertIn(f"⟨[120, 121], 0, {f}⟩", text)
        self.assertIn("[(4, 5)] = false := krfl%", text)
        self.assertIn("[(4, 5), (7, 3)] = true := krfl%", text)

    def test_require_every_kernel_decode_audit(self):
        audit = "w2l_audit theorems=32 axioms=[propext] decode_axioms=[Quot.sound]\n"
        self.assertEqual(audit_decodes(audit, ["left"]), 32)
        with self.assertRaisesRegex(RuntimeError, "missing"):
            audit_decodes(audit, ["left", "right"])
        with self.assertRaisesRegex(RuntimeError, "unexpected"):
            audit_decodes(audit.replace("Quot.sound", "sorryAx"), ["left"])

    def test_decode_batches_are_stable_and_complete(self):
        keys = [f"id_{n:02}" for n in reversed(range(12))]
        binaries = {key: b"module" for key in keys}
        with patch("campaign4_relocate.decode_parts", side_effect=lambda batch: sorted(batch)):
            batches = list(decode_batches(binaries))
        self.assertEqual([name for name, _, _ in batches], ["CBatch0", "CBatch1", "CBatch2"])
        self.assertEqual([len(batch) for _, batch, _ in batches], [5, 5, 2])
        self.assertEqual([k for _, batch, _ in batches for k in batch], sorted(keys))
        for _, batch, source in batches:
            self.assertEqual(source.splitlines(), ["import Wasm2Lean", *batch])

    def test_frozen_development_rows(self):
        for name, builds, pairs in [("rust-dev", 7, 20), ("original-dev", 35, 65)]:
            _, pins, rows = frozen(name)
            self.assertEqual((len(pins), len(rows)), (builds, pairs))
            self.assertEqual(len(set(rows)), len(rows))
        with self.assertRaisesRegex(ValueError, "development"):
            frozen("rust-heldout")


if __name__ == "__main__":
    unittest.main()
