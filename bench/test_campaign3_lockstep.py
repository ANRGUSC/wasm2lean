"""Smoke tests for the certified-equation parameter parser."""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
from campaign3_lockstep import align, checked_axes, loop_headers, nested_rank_aux, proof, shape
from campaign3_as_ranked_sweep import check_regressions


def emitted_source(stack, extra=""):
    frame = "{σ : Type} (host : Host σ) (fuel : Nat) (mem : Mem) (w : World σ)"
    fields = "(g0 : BitVec 32) (l0 : BitVec 32)"
    header_fields = f"{frame} {fields}"
    laws = [(".eq_zero", header_fields), (".eq_succ", header_fields),
            (".n1.eq_zero", header_fields + extra),
            (".n1.eq_succ", header_fields + extra + " (lf0 : Nat)"),
            (".n7.eq", header_fields + f" ({stack} : BitVec 32)")]
    return "".join(f"theorem f1{law} {params} :\n    x = x := by kernel_rfl\n"
                   for law, params in laws)


def nested_source(inner_depth=1):
    frame = "{σ : Type} (host : Host σ) (fuel : Nat)"
    fields = "(mem : Mem) (w : World σ) (g0 : BitVec 32) (l0 : BitVec 32)"
    def header(depth):
        return " ".join([frame, *(f"(lf{i} : Nat)" for i in range(depth)), fields])
    return emitted_source("s0") + (
        f"theorem f1.n3.eq_zero {header(inner_depth)} :\n    x = x := by kernel_rfl\n"
        f"theorem f1.n3.eq_succ {header(inner_depth+1)} :\n    x = x := by kernel_rfl\n")


class BinderTests(unittest.TestCase):
    def test_preserves_emitted_stack_operand(self):
        eqs, header, _, _, _ = shape(emitted_source("s0"), "f1")
        self.assertEqual(header, ".n1")
        self.assertIn("(s0 : BitVec 32)", eqs[".n7.eq"][0])

    def test_unrecognized_operand_still_rejected(self):
        with self.assertRaisesRegex(ValueError, "unrecognized equation parameters"):
            shape(emitted_source("unknown"), "f1")


class SynthesisTests(unittest.TestCase):
    def test_nested_induction_uses_distinct_budgets(self):
        pair = shape(nested_source(), "f1")
        self.assertEqual(loop_headers(pair[0]), [".n1", ".n3"])
        source = proof("A.f1", "B.f1", pair, pair, (1, 0))
        self.assertIn("B.f1.n1 host fuel lf mem w l0 g0", source)
        self.assertIn("B.f1.n3 host fuel lf k mem w l0 g0", source)
        self.assertIn("induction k with", source)

    def test_fixed_inner_guard_needs_a_nonnegative_signed_limit(self):
        eqs, _, params, _, _ = shape(nested_source(), "f1")
        for literal in (0, 8, 2147483647, 2147483648, 4294967295):
            eqs[".n3.eq_succ"] = ("", f"BitVec.slt l0 {literal}#32")
            args = ("A.f1", eqs, params, "l1", "l2", "", "")
            if literal < 2**31:
                limit, proof_text = nested_rank_aux(*args)
                self.assertEqual(limit, literal)
                self.assertIn(f"max l1.toInt.toNat {literal} < fuel", proof_text)
            else:
                with self.assertRaisesRegex(ValueError, "negative"):
                    nested_rank_aux(*args)

    def test_sibling_loops_are_not_nested(self):
        with self.assertRaisesRegex(ValueError, "expected nested loops"):
            shape(nested_source(inner_depth=0), "f1")

    def test_reject_different_depths(self):
        pair = shape(nested_source(), "f1")
        single = shape(emitted_source("s0"), "f1")
        with self.assertRaisesRegex(ValueError, "loop depths differ"):
            proof("A.f1", "B.f1", pair, single, (0, 1))

    def test_dropped_locals_are_universally_quantified(self):
        source = emitted_source("s0")
        bigger = emitted_source("s0", " (l1 : BitVec 32)")
        left, right = shape(bigger, "f1"), shape(source, "f1")
        mappings = list(align(left, right, 10))
        self.assertEqual(len(mappings), 6)
        self.assertTrue(all(len(set(m)) == 2 for m in mappings))
        certificate = proof("A.f1", "B.f1", left, right, (0, 1))
        self.assertIn("A.f1.n1 host fuel lf mem w g0 l0 l1 =", certificate)
        self.assertIn("B.f1.n1 host fuel lf mem w g0 l0 :=", certificate)

    def test_no_dropped_entry_argument(self):
        source = emitted_source("s0")
        other = source.replace("(l0 : BitVec 32)", "(l0 : BitVec 32) (a1 : BitVec 32)", 1)
        with self.assertRaisesRegex(ValueError, "parameter shapes"):
            align(shape(other, "f1"), shape(source, "f1"), 2)

    def test_explicit_recursion_only(self):
        frame = "{σ : Type} (host : Host σ) (mem : Mem) (w : World σ) (a0 : BitVec 32)"
        source = "".join(f"theorem f1{law} {frame} :\n    x = x := by kernel_rfl\n"
                         for law in (".eq_zero", ".eq_succ", ".n0.eq"))
        with self.assertRaisesRegex(ValueError, "no loop header or direct recursion"):
            shape(source, "f1")
        rec = shape(source.replace("x = x", "x = f1 host fuel mem w a0"), "f1")
        self.assertEqual(rec[1], "")
        self.assertEqual(list(align(rec, rec, 3)), [(0,)])
        loop = shape(emitted_source("s0"), "f1")
        with self.assertRaisesRegex(ValueError, "cannot align recursion"):
            align((*loop[:3], rec[3], loop[4]), rec, 3)

    def test_unproved_callee_rejected(self):
        source = emitted_source("s0").replace("x = x", "x = f7 host fuel mem w")
        with self.assertRaisesRegex(ValueError, "another generated function"):
            shape(source, "f1")

    def test_shared_fuel_audit_cannot_substitute_for_ranked(self):
        audit = "'CampaignLockstep.whole_result_shared_fuel' depends on axioms: [propext]"
        self.assertIsNone(checked_axes(audit, "whole_result_independent_fuel"))
        self.assertIsNone(checked_axes(audit.replace("propext", "sorryAx")))

    def test_namespaced_bundle_audit_must_match_the_requested_export(self):
        audit = "'sum.CampaignLockstep.whole_result_shared_fuel' depends on axioms: [propext]"
        self.assertEqual(checked_axes(audit, namespace="sum.CampaignLockstep"), ["propext"])
        self.assertIsNone(checked_axes(audit, namespace="sum_sq.CampaignLockstep"))
        self.assertIsNone(checked_axes(audit))


    def test_sweep_rejects_lost_proof_or_erased_condition(self):
        results = []
        for name in ("accumulate", "countDown", "fib", "fillInc", "sum", "isSorted", "insertionSort",
                     "fibRec", "gcd", "ack", "sumTo", "fact"):
            conditional = name in {"fact", "sumTo"}
            results.append({"identity": ["a", "b", name, "looping"], "ranked": {
                "status": "conditional:kernel" if conditional else "proved:kernel",
                "assumptions": ["signed inclusive upper bound < INT_MAX"] if conditional else []}})
        check_regressions(results)
        with self.assertRaisesRegex(RuntimeError, "crc32"):
            check_regressions(results, all_as_dev=True)
        extras = [dict(results[0], identity=["a", "b", name, "looping"]) for name in ("adler", "crc32")]
        check_regressions(results + extras, all_as_dev=True)
        with self.assertRaisesRegex(RuntimeError, "missing"):
            check_regressions(results[1:])
        with self.assertRaisesRegex(RuntimeError, "insertionSort"):
            check_regressions([r for r in results if r["identity"][2] != "insertionSort"])
        results[-1]["ranked"] = results[0]["ranked"]
        with self.assertRaisesRegex(RuntimeError, "incorrectly classified"):
            check_regressions(results)


if __name__ == "__main__":
    unittest.main()
