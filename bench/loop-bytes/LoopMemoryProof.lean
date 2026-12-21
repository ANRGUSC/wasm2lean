import LoopMemA
import LoopMemB
open Wasm2Lean

namespace LoopMemoryProof

private theorem doubleStep (b : BitVec 32) :
    (b+b) + 2#32 = (b+1#32) + (b+1#32) := by
  rw [show 2#32 = 1#32 + 1#32 by rfl]
  ac_rfl

theorem sameLoop {σ : Type} (h : Host σ) (f : Nat) (w : World σ) :
    ∀ lf n b m, LoopMemA.f0.n1 h f lf m w n (b+b) = LoopMemB.f0.n1 h f lf m w n b := by
  intro lf
  induction lf with
  | zero => intro n b m; rw [LoopMemA.f0.n1.eq_zero, LoopMemB.f0.n1.eq_zero]
  | succ lf ih =>
    intro n b m
    rw [LoopMemA.f0.n1.eq_succ, LoopMemB.f0.n1.eq_succ, doubleStep,
      LoopMemA.f0.n2.eq, LoopMemB.f0.n2.eq]
    cases sm : m.store8 ((b+b).toNat+0) (BitVec.setWidth 8 119#32) with
    | none => rfl
    | some m' => simp only [optK, ih]

theorem sameFuel {σ : Type} (h : Host σ) (w : World σ) (m : Mem) (n : BitVec 32) (fuel : Nat) :
    LoopMemA.f0 h fuel m w n = LoopMemB.f0 h fuel m w n := by
  cases fuel with
  | zero => rw [LoopMemA.f0.eq_zero, LoopMemB.f0.eq_zero]
  | succ f =>
    rw [LoopMemA.f0.eq_succ, LoopMemB.f0.eq_succ, LoopMemA.f0.n0.eq, LoopMemB.f0.n0.eq]
    exact sameLoop h f w f n 0#32 m

#print axioms sameFuel
end LoopMemoryProof
