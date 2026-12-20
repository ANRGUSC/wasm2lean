/- Actual twelve-byte vector allocation path, not the alternate aligned path. -/
import Coreutils
open Wasm2Lean
namespace CatVectorAllocate
set_option linter.all false
set_option maxHeartbeats 600000

/-- For size twelve and alignment four, real f22 invokes f813 directly. -/
theorem vector_allocator_uses_actual_malloc {σ : Type} (host : Host σ) (fuel : Nat)
    (m mf : Mem) (w : World σ) (g1 ptr : BitVec 32)
    (real : Coreutils.f813 host fuel m w 1048336#32 g1 12#32 =
      .ok [.i32 ptr] ⟨mf, [.i32 1048336#32, .i32 g1], w⟩) :
    Coreutils.f22 host (fuel+1) m w 1048352#32 g1 12#32 4#32 =
      .ok [.i32 ptr] ⟨mf, [.i32 1048352#32, .i32 g1], w⟩ := by
  rw [Coreutils.f22.eq_succ, Coreutils.f22.n0.eq]
  simp only [I32.ofBool, I32.isZero_eq, BitVec.reduceBEq, BitVec.reduceAdd, BitVec.reduceSub,
    Bool.cond_false, Bool.cond_true, show BitVec.ule 4#32 12#32 = true from by decide,
    Coreutils.f22.n1.eq]
  rw [real]
  simp only [Coreutils.f22.n2.eq, callRetK, decodeTuple, decodeVal, BitVec.reduceAdd]

#print axioms vector_allocator_uses_actual_malloc
end CatVectorAllocate
