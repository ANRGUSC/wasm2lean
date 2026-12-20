"""Smoke tests for the certified-equation parameter parser."""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
from campaign3_lockstep import shape


def emitted_source(stack):
    frame = "{σ : Type} (host : Host σ) (fuel : Nat) (mem : Mem) (w : World σ)"
    fields = "(g0 : BitVec 32) (l0 : BitVec 32)"
    header_fields = f"{frame} {fields}"
    laws = [(".eq_zero", header_fields), (".eq_succ", header_fields),
            (".n1.eq_zero", header_fields),
            (".n1.eq_succ", header_fields + " (lf0 : Nat)"),
            (".n7.eq", header_fields + f" ({stack} : BitVec 32)")]
    return "".join(f"theorem f1{law} {params} :\n    x = x := by kernel_rfl\n"
                   for law, params in laws)


class BinderTests(unittest.TestCase):
    def test_preserves_emitted_stack_operand(self):
        eqs, header, _, _, _ = shape(emitted_source("s0"), "f1")
        self.assertEqual(header, ".n1")
        self.assertIn("(s0 : BitVec 32)", eqs[".n7.eq"][0])

    def test_unrecognized_operand_still_rejected(self):
        with self.assertRaisesRegex(ValueError, "unrecognized equation parameters"):
            shape(emitted_source("unknown"), "f1")


if __name__ == "__main__":
    unittest.main()
