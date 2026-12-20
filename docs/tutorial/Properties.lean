/-
  The theorems of docs/TUTORIAL.md, step 6: statements of your own about the lifted functions.

  `Tut` is the Lean module `wasm2lean check docs/tutorial/tut.wasm` wrote; `Tut.Prove` holds the
  summaries `wasm2lean prove all --exports` derived (`Tut.f0.sx` says what `sat_add` returns,
  `Tut.f1.sx` what `midpoint` returns, and so on).  Check this file with

      wasm2lean lean docs/tutorial/Properties.lean
-/
import Tut.Prove
open Wasm2Lean
namespace Tut

/-- `sat_add` is addition on the natural numbers, cut off at the largest 32-bit value.
    For every host, every memory and every value of the module's global, and the store is
    returned as it was. -/
theorem sat_add_spec {σ : Type} (host : Host σ) (fuel : Nat) (mem : Mem) (w : World σ)
    (g0 a b : BitVec 32) :
    ∃ r, f0 host (fuel + 1) mem w g0 a b = .ok [.i32 r] ⟨mem, [.i32 g0], w⟩ ∧
      r.toNat = min (a.toNat + b.toNat) (2 ^ 32 - 1) := by
  refine ⟨_, f0.sx host fuel mem w g0 a b, ?_⟩
  simp only [I32.isZero_eq, I32.ofBool]
  cases h : (a + b).ult a <;> simp [BitVec.ult, BitVec.toNat_add] at h ⊢ <;> omega

/-- `midpoint lo hi` lies between its arguments whenever `lo ≤ hi` (unsigned). -/
theorem midpoint_between {σ : Type} (host : Host σ) (fuel : Nat) (mem : Mem) (w : World σ)
    (g0 lo hi : BitVec 32) (h : lo ≤ hi) :
    ∃ m, f1 host (fuel + 1) mem w g0 lo hi = .ok [.i32 m] ⟨mem, [.i32 g0], w⟩ ∧ lo ≤ m ∧ m ≤ hi := by
  refine ⟨_, f1.sx host fuel mem w g0 lo hi, ?_, ?_⟩ <;>
    simp only [I32.shrU, show (1#32 &&& 31#32) = 1#32 from by decide, BitVec.le_def, BitVec.toNat_add,
      BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight, BitVec.toNat_sub, BitVec.toNat_ofNat,
      Nat.shiftRight_eq_div_pow, Nat.reducePow, Nat.reduceMod] at h ⊢ <;> omega

/-- The same statement with the bit-vector decision procedure.  Two lines shorter, and no longer
    decided by the kernel alone: `bv_decide` trusts the compiled evaluation of its checker. -/
theorem midpoint_between' {σ : Type} (host : Host σ) (fuel : Nat) (mem : Mem) (w : World σ)
    (g0 lo hi : BitVec 32) (h : lo ≤ hi) :
    ∃ m, f1 host (fuel + 1) mem w g0 lo hi = .ok [.i32 m] ⟨mem, [.i32 g0], w⟩ ∧ lo ≤ m ∧ m ≤ hi := by
  refine ⟨_, f1.sx host fuel mem w g0 lo hi, ?_, ?_⟩ <;> simp only [I32.shrU] <;> bv_decide

#print axioms sat_add_spec
#print axioms midpoint_between
#print axioms midpoint_between'
end Tut
