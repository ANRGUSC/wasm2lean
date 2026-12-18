/-
  Wasm2Lean.Lemmas — small facts for reasoning *about* lifted summaries
  (they are not used by the lifter or its certificates).
-/
import Wasm2Lean.Semantics
namespace Wasm2Lean

theorem I32.isZero_true_iff (a : BitVec 32) : I32.isZero a = true ↔ a = 0#32 := by
  rw [I32.isZero_eq]; simp

theorem I32.isZero_false_iff (a : BitVec 32) : I32.isZero a = false ↔ a ≠ 0#32 := by
  rw [I32.isZero_eq]; simp

theorem I64.isZero_true_iff (a : BitVec 64) : I64.isZero a = true ↔ a = 0#64 := by
  rw [I64.isZero_eq]; simp

theorem I64.isZero_false_iff (a : BitVec 64) : I64.isZero a = false ↔ a ≠ 0#64 := by
  rw [I64.isZero_eq]; simp

/-- a branch on a comparison result: `br_if` after `i32.lt_s` etc. -/
@[simp] theorem I32.isZero_ofBool (b : Bool) : I32.isZero (I32.ofBool b) = !b := by
  rw [I32.isZero_eq]; cases b <;> rfl

@[simp] theorem I32.ofBool_true : I32.ofBool true = 1#32 := rfl
@[simp] theorem I32.ofBool_false : I32.ofBool false = 0#32 := rfl

end Wasm2Lean
