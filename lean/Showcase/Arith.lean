/-
  Loop-free functions: specifications and cross-compiler equivalence.

  `ArithClang` / `ArithZig` are the unmodified wasm2lean outputs for
  `bench/src/c/arith_basic.c` compiled by clang 18 -O2 and by `zig cc` -O2
  (a newer LLVM).  The two binaries differ; their lifted summaries are proved
  equal, and equal to bit-vector specifications, by `bv_decide`.
-/
import Showcase.ArithClang
import Showcase.ArithZig
import Std.Tactic.BVDecide
open Wasm2Lean

namespace ArithShowcase

/-- `avg_floor(a, b)` (wasm function 2) computes ⌊(a + b) / 2⌋ without overflow. -/
theorem avg_floor_spec {σ : Type} (host : Host σ) (fuel : Nat) (mem : Mem) (w : World σ) (g0 g1 a b : BitVec 32) :
    ArithClang.f2 host (fuel + 1) mem w g0 g1 a b =
      .ok [.i32 (((a.setWidth 33 + b.setWidth 33) >>> 1).setWidth 32)] ⟨mem, [.i32 g0, .i32 g1], w⟩ := by
  rw [ArithClang.f2.eq_succ, ArithClang.f2.n0.eq]
  congr 3
  simp only [I32.shrU]
  bv_decide

/-- `clamp(x, lo, hi)` (wasm function 3) against its source-level meaning. -/
theorem clamp_spec {σ : Type} (host : Host σ) (fuel : Nat) (mem : Mem) (w : World σ) (g0 g1 x lo hi : BitVec 32) :
    ArithClang.f3 host (fuel + 1) mem w g0 g1 x lo hi =
      .ok [.i32 (bif x.slt lo then lo else bif hi.slt x then hi else x)] ⟨mem, [.i32 g0, .i32 g1], w⟩ := by
  rw [ArithClang.f3.eq_succ, ArithClang.f3.n0.eq]
  congr 3
  simp only [I32.isZero_ofBool]
  bv_decide

/-- `absdiff(a, b)` (wasm function 1) is the unsigned distance. -/
theorem absdiff_spec {σ : Type} (host : Host σ) (fuel : Nat) (mem : Mem) (w : World σ) (g0 g1 a b : BitVec 32) :
    ArithClang.f1 host (fuel + 1) mem w g0 g1 a b =
      .ok [.i32 (bif b.ult a then a - b else b - a)] ⟨mem, [.i32 g0, .i32 g1], w⟩ := by
  rw [ArithClang.f1.eq_succ, ArithClang.f1.n0.eq]
  congr 3
  simp only [I32.isZero_ofBool]
  bv_decide

/-- The clang and zig builds of `avg_floor` are different code with the same meaning. -/
theorem avg_floor_clang_eq_zig {σ : Type} (host : Host σ) (fuel : Nat) (mem : Mem) (w : World σ) (g0 g1 a b : BitVec 32) :
    ArithClang.f2 host fuel mem w g0 g1 a b = ArithZig.f2 host fuel mem w g0 g1 a b := by
  cases fuel with
  | zero => rw [ArithClang.f2.eq_zero, ArithZig.f2.eq_zero]
  | succ n =>
    rw [ArithClang.f2.eq_succ, ArithZig.f2.eq_succ, ArithClang.f2.n0.eq, ArithZig.f2.n0.eq]
    congr 3
    simp only [I32.shrU]
    bv_decide

theorem clamp_clang_eq_zig {σ : Type} (host : Host σ) (fuel : Nat) (mem : Mem) (w : World σ) (g0 g1 x lo hi : BitVec 32) :
    ArithClang.f3 host fuel mem w g0 g1 x lo hi = ArithZig.f3 host fuel mem w g0 g1 x lo hi := by
  cases fuel with
  | zero => rw [ArithClang.f3.eq_zero, ArithZig.f3.eq_zero]
  | succ n => rw [ArithClang.f3.eq_succ, ArithZig.f3.eq_succ, ArithClang.f3.n0.eq, ArithZig.f3.n0.eq]

#print axioms avg_floor_spec
#print axioms clamp_spec

end ArithShowcase
