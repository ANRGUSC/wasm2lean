import Wasm2Lean
open Wasm2Lean
namespace SignedLoopRank

def rank (n i : BitVec 32) : Nat := (n.toInt - i.toInt).toNat

theorem inc_exact (n i : BitVec 32) (h : i.slt n = true) :
    (i + 1#32).toInt = i.toInt + 1 := by
  have lt : i.toInt < n.toInt := BitVec.slt_iff_toInt_lt.mp h
  have upper : n.toInt < 2147483648 := BitVec.toInt_lt
  have low : -2147483648 ≤ i.toInt := by
    have bound := BitVec.le_toInt (x := i)
    exact bound
  rw [BitVec.toInt_add]
  change (i.toInt + 1).bmod 4294967296 = i.toInt + 1
  apply Int.bmod_eq_of_le <;> omega

theorem rank_down (n i : BitVec 32) (h : i.slt n = true) :
    rank n (i + 1#32) < rank n i := by
  have lt : i.toInt < n.toInt := BitVec.slt_iff_toInt_lt.mp h
  have inc := inc_exact n i h
  unfold rank
  rw [inc]
  omega

/-- The signed inner counter may cross zero once, ending at −1. -/
def reverseRank (j : BitVec 32) : Nat := (j.toInt + 1).toNat

theorem dec_exact (j : BitVec 32) (h : 0 ≤ j.toInt) :
    (j - 1#32).toInt = j.toInt - 1 := by
  have upper : j.toInt < 2147483648 := BitVec.toInt_lt
  rw [BitVec.toInt_sub]
  change (j.toInt - 1).bmod 4294967296 = j.toInt - 1
  apply Int.bmod_eq_of_le <;> omega

theorem reverse_down (j : BitVec 32) (h : BitVec.sle 0#32 j = true) :
    reverseRank (j - 1#32) < reverseRank j := by
  have guard : 0 ≤ j.toInt := BitVec.sle_iff_toInt_le.mp h
  unfold reverseRank
  rw [dec_exact j guard]
  omega

theorem reverse_start (n i : BitVec 32) (hi : 0 ≤ i.toInt) (h : i.slt n = true)
    (fuel : Nat) (enough : n.toInt.toNat ≤ fuel) :
    reverseRank (i - 1#32) < fuel := by
  have lt : i.toInt < n.toInt := BitVec.slt_iff_toInt_lt.mp h
  unfold reverseRank
  rw [dec_exact i hi]
  omega

/-- An inclusive signed upper bound needs one extra iteration. It must
    be strictly below signed max; otherwise unit increments can wrap. -/
def inclusiveRank (n i : BitVec 32) : Nat := (n.toInt - i.toInt + 1).toNat

theorem inclusive_down (n i : BitVec 32) (nonWrapping : n.toInt < 2147483647)
    (h : i.sle n = true) :
    inclusiveRank n (i + 1#32) < inclusiveRank n i := by
  have lt : i.toInt ≤ n.toInt := BitVec.sle_iff_toInt_le.mp h
  have low : -2147483648 ≤ i.toInt := BitVec.le_toInt i
  have inc : (i + 1#32).toInt = i.toInt + 1 := by
    rw [BitVec.toInt_add]
    change (i.toInt + 1).bmod 4294967296 = i.toInt + 1
    apply Int.bmod_eq_of_le <;> omega
  unfold inclusiveRank
  rw [inc]
  omega

theorem branch (b : Bool) : I32.isZero (I32.ofBool b) = !b := by
  cases b <;> simp [I32.isZero, I32.ofBool, sealv_eq]

end SignedLoopRank
