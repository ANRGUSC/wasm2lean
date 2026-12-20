import Wasm2Lean
open Wasm2Lean
namespace SignedLoopRank

def rank (n i : BitVec 32) : Nat := (n.toInt - i.toInt).toNat

theorem rank_down (n i : BitVec 32) (h : i.slt n = true) :
    rank n (i + 1#32) < rank n i := by
  have lt : i.toInt < n.toInt := BitVec.slt_iff_toInt_lt.mp h
  have upper : n.toInt < 2147483648 := BitVec.toInt_lt
  have low : -2147483648 ≤ i.toInt := by
    have bound := BitVec.le_toInt (x := i)
    exact bound
  have inc : (i + 1#32).toInt = i.toInt + 1 := by
    rw [BitVec.toInt_add]
    change (i.toInt + 1).bmod 4294967296 = i.toInt + 1
    apply Int.bmod_eq_of_le <;> omega
  unfold rank
  rw [inc]
  omega

theorem branch (b : Bool) : I32.isZero (I32.ofBool b) = !b := by
  cases b <;> simp [I32.isZero, I32.ofBool, sealv_eq]

end SignedLoopRank
