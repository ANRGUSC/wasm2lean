import WideA
import WideChanged
open Wasm2Lean
namespace WideControl
set_option linter.all false
theorem original_one {σ : Type} (h : Host σ) (m : Mem) (w : World σ) :
    WideA.f0 h 3 m w 1#32 = .ok [.i32 240#32] ⟨m, [], w⟩ := by
  change WideA.f0 h (2+1) m w 1#32 = _
  rw [WideA.f0.eq_succ, WideA.f0.n0.eq]
  simp only [WideA.f0.n1.eq_succ, WideA.f0.n2.eq, I32.isZero_eq, I32.ofBool, BitVec.reduceBEq,
    BitVec.reduceAdd, BitVec.reduceSub, Bool.cond_true, Bool.cond_false]
theorem changed_one {σ : Type} (h : Host σ) (m : Mem) (w : World σ) :
    WideChanged.f0 h 3 m w 1#32 = .ok [.i32 232#32] ⟨m, [], w⟩ := by
  change WideChanged.f0 h (2+1) m w 1#32 = _
  rw [WideChanged.f0.eq_succ, WideChanged.f0.n0.eq]
  simp only [WideChanged.f0.n1.eq_succ, WideChanged.f0.n2.eq, I32.isZero_eq, I32.ofBool, BitVec.reduceBEq,
    BitVec.reduceAdd, BitVec.reduceSub, Bool.cond_true, Bool.cond_false]
#print axioms original_one
#print axioms changed_one
end WideControl
