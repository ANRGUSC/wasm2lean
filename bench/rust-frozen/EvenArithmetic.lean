import Wasm2Lean
open Wasm2Lean
namespace EvenArithmetic

theorem roundDown (n : BitVec 32) :
    (n &&& 4294967292#32).toNat = n.toNat - n.toNat % 4 := by
  let a := n.toNat
  have hi : a < 4294967296 := n.isLt
  have dv : (a &&& 4294967292) / 4 = a / 4 := by
    rw [show (4:Nat) = 2^2 by rfl, Nat.and_div_two_pow]
    change (a / 4) &&& 1073741823 = a / 4
    rw [show (1073741823:Nat) = 2^30-1 by rfl, Nat.and_two_pow_sub_one_of_lt_two_pow (by omega)]
  have md : (a &&& 4294967292) % 4 = 0 := by
    rw [show (4:Nat) = 2^2 by rfl, Nat.and_mod_two_pow]
    simp
  have whole := Nat.mod_add_div (a &&& 4294967292) 4
  rw [BitVec.toNat_and]
  change a &&& 4294967292 = a - a % 4
  omega

theorem tailCount (n : BitVec 32) : (n &&& 3#32).toNat = n.toNat % 4 := by
  rw [BitVec.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod n.toNat 2

theorem minusOne {r : BitVec 32} (h : 0 < r.toNat) :
    (r + 4294967295#32).toNat = r.toNat - 1 := by
  have hi := r.isLt
  rw [BitVec.toNat_add]
  change (r.toNat + 4294967295) % 4294967296 = r.toNat - 1
  omega

theorem plusFour {i : BitVec 32} (h : i.toNat + 4 < 4294967296) :
    (i + 4#32).toNat = i.toNat + 4 := by
  rw [BitVec.toNat_add]
  exact Nat.mod_eq_of_lt h

theorem cond_bool (b : Bool) : I32.isZero (I32.ofBool b) = !b := by
  cases b <;> simp [I32.isZero, I32.ofBool, sealv_eq]

theorem cond_count (n : BitVec 32) :
    I32.isZero (I32.ofBool (BitVec.ult n 4#32)) = decide (4 ≤ n.toNat) := by
  rw [cond_bool, BitVec.ult_eq_decide]
  change (!decide (n.toNat < 4)) = decide (4 ≤ n.toNat)
  by_cases small : n.toNat < 4
  · simp [small, show ¬ 4 ≤ n.toNat by omega]
  · simp [small, show 4 ≤ n.toNat by omega]

theorem cond_eq (a b : BitVec 32) :
    I32.isZero (I32.ofBool (a != b)) = (a == b) := by
  rw [cond_bool]
  simp only [bne, Bool.not_not]

theorem cond_ne (a b : BitVec 32) :
    I32.isZero (I32.ofBool (a == b)) = (a != b) := by
  rw [cond_bool]
  rfl

end EvenArithmetic
