/- Actual runtime shutdown flush on an empty compiled buffered writer. -/
import Coreutils
import Showcase.WasiFrameWrites

open Wasm2Lean
namespace CatRuntimeEmptyFlush
open Wasi
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem empty_flush {σ : Type} (host : Host σ) (fuel : Nat) (m : Mem) (w : World σ) (g1 : BitVec 32)
    (empty : m.load32 1623716 = some 0#32)
    (fit : 1048553 ≤ m.size) :
    Coreutils.f53 host (fuel+1) m w 1048544#32 g1 1048552#32 1623708#32 =
      .ok [] ⟨writeBytes m 1048552 [255], [.i32 1048544#32, .i32 g1], w⟩ := by
  have tag := byte_store_matches m 1048552 255#8 fit
  rw [Coreutils.f53.eq_succ, Coreutils.f53.n0.eq]
  simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.reduceAdd, Nat.add_zero,
    empty, optK, I32.isZero_eq, BitVec.reduceBEq, Bool.cond_true,
    (show BitVec.setWidth 8 255#32 = 255#8 from rfl), tag]
  rfl

theorem empty_result_tag (m : Mem) (fit : 1048553 ≤ m.size) :
    (writeBytes m 1048552 [255]).load8 1048552 = some 255#8 :=
  load8_written _ _ _ fit

#print axioms empty_flush
#print axioms empty_result_tag
end CatRuntimeEmptyFlush
