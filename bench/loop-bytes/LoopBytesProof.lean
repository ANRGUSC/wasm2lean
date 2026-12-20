import LoopBytesA
import LoopBytesB
open Wasm2Lean

namespace LoopBytesProof

private theorem stepDouble (b : BitVec 32) :
    (b + b) + 2#32 = (b + 1#32) + (b + 1#32) := by
  rw [show 2#32 = 1#32 + 1#32 by rfl]
  ac_rfl

theorem sameLoop {σ : Type} (h : Host σ) (f : Nat) (m : Mem) (w : World σ) :
    ∀ lf n b, LoopBytesA.f0.n1 h f lf m w n (b+b) = LoopBytesB.f0.n1 h f lf m w n b := by
  intro lf
  induction lf with
  | zero => intro n b; rw [LoopBytesA.f0.n1.eq_zero, LoopBytesB.f0.n1.eq_zero]
  | succ lf ih =>
    intro n b
    rw [LoopBytesA.f0.n1.eq_succ, LoopBytesB.f0.n1.eq_succ, stepDouble]
    rw [ih, LoopBytesA.f0.n2.eq, LoopBytesB.f0.n2.eq]

theorem sameFuel {σ : Type} (h : Host σ) (m : Mem) (w : World σ) (n : BitVec 32) (fuel : Nat) :
    LoopBytesA.f0 h fuel m w n = LoopBytesB.f0 h fuel m w n := by
  cases fuel with
  | zero => rw [LoopBytesA.f0.eq_zero, LoopBytesB.f0.eq_zero]
  | succ f =>
    rw [LoopBytesA.f0.eq_succ, LoopBytesB.f0.eq_succ, LoopBytesA.f0.n0.eq, LoopBytesB.f0.n0.eq]
    exact sameLoop h f m w f n 0#32

private theorem addSub (a n : BitVec 32) :
    a + 2#32 + (n - 1#32) + (n - 1#32) = a + n + n := by
  calc
    _ = a + ((n - 1#32) + 1#32) + ((n - 1#32) + 1#32) := by
      rw [show 2#32 = 1#32 + 1#32 by rfl]
      ac_rfl
    _ = _ := by rw [BitVec.sub_add_cancel]

theorem loopSpec {σ : Type} (h : Host σ) (f : Nat) (m : Mem) (w : World σ) :
    ∀ lf (n a : BitVec 32), n.toNat < lf →
      LoopBytesA.f0.n1 h f lf m w n a = .ok [.i32 (a+n+n)] ⟨m, [], w⟩ := by
  intro lf
  induction lf with
  | zero => intro n a hlt; omega
  | succ lf ih =>
    intro n a hlt
    rw [LoopBytesA.f0.n1.eq_succ]
    by_cases z : n = 0#32
    · subst n
      simp [I32.isZero, I32.ofBool, sealv_eq, LoopBytesA.f0.n2.eq]
    · have nz : n.toNat ≠ 0 := fun hz => z (BitVec.eq_of_toNat_eq (by simpa using hz))
      have sub : (n - 1#32).toNat = n.toNat - 1 := by
        apply BitVec.toNat_sub_of_le
        show (1#32).toNat ≤ n.toNat
        simp only [BitVec.toNat_ofNat]
        omega
      have hz : I32.isZero (I32.ofBool (n == 0#32)) = true := by
        simp [beq_eq_false_iff_ne.mpr z, I32.ofBool, I32.isZero, sealv_eq]
      rw [hz, Bool.cond_true, ih _ _ (by rw [sub]; omega), addSub]

theorem sufficient {σ : Type} (h : Host σ) (m : Mem) (w : World σ) (n : BitVec 32) (fA fB : Nat)
    (a : n.toNat + 1 < fA) (b : n.toNat + 1 < fB) :
    LoopBytesA.f0 h fA m w n = .ok [.i32 (n+n)] ⟨m, [], w⟩ ∧
      LoopBytesB.f0 h fB m w n = .ok [.i32 (n+n)] ⟨m, [], w⟩ := by
  have core : ∀ f, n.toNat + 1 < f →
      LoopBytesA.f0 h f m w n = .ok [.i32 (n+n)] ⟨m, [], w⟩ := by
    intro f enough
    obtain ⟨k, rfl⟩ : ∃ k, f = k+1 := ⟨f-1, by omega⟩
    rw [LoopBytesA.f0.eq_succ, LoopBytesA.f0.n0.eq, loopSpec h k m w k n 0#32 (by omega)]
    simp
  exact ⟨core fA a, sameFuel h m w n fB ▸ core fB b⟩

#print axioms sameFuel
#print axioms sufficient
end LoopBytesProof
