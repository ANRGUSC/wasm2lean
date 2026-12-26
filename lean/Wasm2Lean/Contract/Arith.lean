/-
  Wasm2Lean.Contract.Arith — a normal form for the arithmetic of leaves: wrap-arounds that cannot
  happen are removed, and masks, disjoint `or`, complements and signed operations become `/`, `%`,
  `+` and `-`, so that `omega` can decide.  Side conditions are proved by `omega`.
-/
import Wasm2Lean.Contract.Norm
import Lean
open Lean Meta Elab
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
universe u
namespace Wasm2Lean.Contract

theorem mod_lt' {a n : Nat} (h : a < n) : a % n = a := Nat.mod_eq_of_lt h
theorem mod_mod_mul (x a b : Nat) : x % (a * b) % a = x % a := Nat.mod_mul_right_mod x a b
theorem mod_mod_mul' (x a b : Nat) (h : b % a = 0) : x % b % a = x % a := by
  obtain ⟨c, rfl⟩ := Nat.dvd_of_mod_eq_zero h; exact Nat.mod_mul_right_mod x a c
theorem or_hi {a b k : Nat} (h : a < 2 ^ k) (hb : b % 2 ^ k = 0) : a ||| b = a + b := by
  obtain ⟨c, rfl⟩ := Nat.dvd_of_mod_eq_zero hb
  rw [Nat.or_comm, ← Nat.two_pow_add_eq_or_of_lt h, Nat.add_comm]
theorem or_lo {a b k : Nat} (h : b < 2 ^ k) (ha : a % 2 ^ k = 0) : a ||| b = a + b := by
  rw [Nat.or_comm, or_hi h ha, Nat.add_comm]
theorem xor_hi {a b k : Nat} (h : a < 2 ^ k) (hb : b % 2 ^ k = 0) : a ^^^ b = a + b := by
  rw [← or_hi h hb]
  obtain ⟨c, rfl⟩ := Nat.dvd_of_mod_eq_zero hb
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_xor, Nat.testBit_or, Nat.testBit_two_pow_mul]
  by_cases hi : k ≤ i
  · have : a.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) hi))
    simp [this]
  · simp [hi]
theorem xor_lo {a b k : Nat} (h : b < 2 ^ k) (ha : a % 2 ^ k = 0) : a ^^^ b = a + b := by
  rw [Nat.xor_comm, xor_hi h ha, Nat.add_comm]
/-- a mask of adjacent bits -/
theorem and_mid (x j k : Nat) : x &&& (2 ^ j * (2 ^ k - 1)) = 2 ^ j * (x / 2 ^ j % 2 ^ k) := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_and, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases hi : j ≤ i
  · simp only [hi, decide_true, Bool.true_and, Nat.sub_add_cancel hi]; rw [Bool.and_comm]
  · simp [hi]
theorem and_mid' {x m : Nat} (j k : Nat) (h : m = 2 ^ j * (2 ^ k - 1)) : x &&& m = 2 ^ j * (x / 2 ^ j % 2 ^ k) := h ▸ and_mid x j k
theorem and_mid2 {x m : Nat} (j k : Nat) (h : m = 2 ^ j * (2 ^ k - 1)) : m &&& x = 2 ^ j * (x / 2 ^ j % 2 ^ k) := by rw [Nat.and_comm, and_mid' j k h]
/-- the complement -/
theorem xor_all {x m : Nat} (k : Nat) (hm : m = 2 ^ k - 1) (h : x < 2 ^ k) : x ^^^ m = m - x := by
  subst hm
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.sub_sub, Nat.add_comm 1 x, Nat.testBit_two_pow_sub_succ h]
  by_cases hi : i < k
  · simp [hi]
  · have : x.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hi)))
    simp [hi, this]
theorem xor_all' {x m : Nat} (k : Nat) (hm : m = 2 ^ k - 1) (h : x < 2 ^ k) : m ^^^ x = m - x := by rw [Nat.xor_comm, xor_all k hm h]
/-- the top bit flipped -/
theorem xor_top {x m : Nat} (k : Nat) (hm : m = 2 ^ k) (h : x < 2 * 2 ^ k) : x ^^^ m = if x < m then x + m else x - m := by
  subst hm
  split
  · next h' => exact xor_hi h' (Nat.mod_self _)
  · next h' =>
    have e : x = 2 ^ k ^^^ (x - 2 ^ k) := by
      rw [xor_lo (k := k) (by omega) (Nat.mod_self _)]; omega
    conv => lhs; rw [e, Nat.xor_comm, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

/-! signed operations -/
theorem ofInt32 (z : Int) : (BitVec.ofInt 32 z).toNat = (z % 4294967296).toNat := by rw [BitVec.toNat_ofInt]; rfl
theorem ofInt64 (z : Int) : (BitVec.ofInt 64 z).toNat = (z % 18446744073709551616).toNat := by rw [BitVec.toNat_ofInt]; rfl
theorem b32_divS (a b : Nat) (h : a % 4294967296 < 2147483648) (h' : b % 4294967296 < 2147483648) :
    (bin32 .divS (.ofNat 32 a) (.ofNat 32 b)).toNat = a % 4294967296 / (b % 4294967296) := by
  have m1 : (BitVec.ofNat 32 a).msb = false := by rw [BitVec.msb_eq_decide, BitVec.toNat_ofNat]; simp only [decide_eq_false_iff_not]; omega
  have m2 : (BitVec.ofNat 32 b).msb = false := by rw [BitVec.msb_eq_decide, BitVec.toNat_ofNat]; simp only [decide_eq_false_iff_not]; omega
  simp only [bin32, BitVec.sdiv_eq, m1, m2, BitVec.udiv_eq, BitVec.toNat_udiv, BitVec.toNat_ofNat]
theorem b64_divS (a b : Nat) (h : a % 18446744073709551616 < 9223372036854775808) (h' : b % 18446744073709551616 < 9223372036854775808) :
    (bin64 .divS (.ofNat 64 a) (.ofNat 64 b)).toNat = a % 18446744073709551616 / (b % 18446744073709551616) := by
  have m1 : (BitVec.ofNat 64 a).msb = false := by rw [BitVec.msb_eq_decide, BitVec.toNat_ofNat]; simp only [decide_eq_false_iff_not]; omega
  have m2 : (BitVec.ofNat 64 b).msb = false := by rw [BitVec.msb_eq_decide, BitVec.toNat_ofNat]; simp only [decide_eq_false_iff_not]; omega
  simp only [bin64, BitVec.sdiv_eq, m1, m2, BitVec.udiv_eq, BitVec.toNat_udiv, BitVec.toNat_ofNat]
theorem b32_remS (a b : Nat) (h : a % 4294967296 < 2147483648) (h' : b % 4294967296 < 2147483648) :
    (bin32 .remS (.ofNat 32 a) (.ofNat 32 b)).toNat = a % 4294967296 % (b % 4294967296) := by
  have m1 : (BitVec.ofNat 32 a).msb = false := by rw [BitVec.msb_eq_decide, BitVec.toNat_ofNat]; simp only [decide_eq_false_iff_not]; omega
  have m2 : (BitVec.ofNat 32 b).msb = false := by rw [BitVec.msb_eq_decide, BitVec.toNat_ofNat]; simp only [decide_eq_false_iff_not]; omega
  simp only [bin32, BitVec.srem_eq, m1, m2, BitVec.umod_eq, BitVec.toNat_umod, BitVec.toNat_ofNat]
theorem b64_remS (a b : Nat) (h : a % 18446744073709551616 < 9223372036854775808) (h' : b % 18446744073709551616 < 9223372036854775808) :
    (bin64 .remS (.ofNat 64 a) (.ofNat 64 b)).toNat = a % 18446744073709551616 % (b % 18446744073709551616) := by
  have m1 : (BitVec.ofNat 64 a).msb = false := by rw [BitVec.msb_eq_decide, BitVec.toNat_ofNat]; simp only [decide_eq_false_iff_not]; omega
  have m2 : (BitVec.ofNat 64 b).msb = false := by rw [BitVec.msb_eq_decide, BitVec.toNat_ofNat]; simp only [decide_eq_false_iff_not]; omega
  simp only [bin64, BitVec.srem_eq, m1, m2, BitVec.umod_eq, BitVec.toNat_umod, BitVec.toNat_ofNat]
/-- signed division by a positive number -/
theorem b32_divS' (a b : Nat) (h : ¬ a % 4294967296 < 2147483648) (h' : b % 4294967296 < 2147483648) :
    (bin32 .divS (.ofNat 32 a) (.ofNat 32 b)).toNat = (4294967296 - (4294967296 - a % 4294967296) / (b % 4294967296)) % 4294967296 := by
  have m1 : (BitVec.ofNat 32 a).msb = true := by rw [BitVec.msb_eq_decide, BitVec.toNat_ofNat]; simp only [decide_eq_true_eq]; omega
  have m2 : (BitVec.ofNat 32 b).msb = false := by rw [BitVec.msb_eq_decide, BitVec.toNat_ofNat]; simp only [decide_eq_false_iff_not]; omega
  have e : (4294967296 - a % 4294967296) % 4294967296 = 4294967296 - a % 4294967296 := by omega
  simp only [bin32, BitVec.sdiv_eq, m1, m2, BitVec.udiv_eq, BitVec.toNat_udiv, BitVec.toNat_neg, BitVec.toNat_ofNat]
  show (4294967296 - (4294967296 - a % 4294967296) % 4294967296 / (b % 4294967296)) % 4294967296 = _
  rw [e]
theorem b64_divS' (a b : Nat) (h : ¬ a % 18446744073709551616 < 9223372036854775808) (h' : b % 18446744073709551616 < 9223372036854775808) :
    (bin64 .divS (.ofNat 64 a) (.ofNat 64 b)).toNat = (18446744073709551616 - (18446744073709551616 - a % 18446744073709551616) / (b % 18446744073709551616)) % 18446744073709551616 := by
  have m1 : (BitVec.ofNat 64 a).msb = true := by rw [BitVec.msb_eq_decide, BitVec.toNat_ofNat]; simp only [decide_eq_true_eq]; omega
  have m2 : (BitVec.ofNat 64 b).msb = false := by rw [BitVec.msb_eq_decide, BitVec.toNat_ofNat]; simp only [decide_eq_false_iff_not]; omega
  have e : (18446744073709551616 - a % 18446744073709551616) % 18446744073709551616 = 18446744073709551616 - a % 18446744073709551616 := by omega
  simp only [bin64, BitVec.sdiv_eq, m1, m2, BitVec.udiv_eq, BitVec.toNat_udiv, BitVec.toNat_neg, BitVec.toNat_ofNat]
  show (18446744073709551616 - (18446744073709551616 - a % 18446744073709551616) % 18446744073709551616 / (b % 18446744073709551616)) % 18446744073709551616 = _
  rw [e]
theorem b32_remS' (a b : Nat) (h : ¬ a % 4294967296 < 2147483648) (h' : b % 4294967296 < 2147483648) :
    (bin32 .remS (.ofNat 32 a) (.ofNat 32 b)).toNat = (4294967296 - (4294967296 - a % 4294967296) % (b % 4294967296)) % 4294967296 := by
  have m1 : (BitVec.ofNat 32 a).msb = true := by rw [BitVec.msb_eq_decide, BitVec.toNat_ofNat]; simp only [decide_eq_true_eq]; omega
  have m2 : (BitVec.ofNat 32 b).msb = false := by rw [BitVec.msb_eq_decide, BitVec.toNat_ofNat]; simp only [decide_eq_false_iff_not]; omega
  have e : (4294967296 - a % 4294967296) % 4294967296 = 4294967296 - a % 4294967296 := by omega
  simp only [bin32, BitVec.srem_eq, m1, m2, BitVec.toNat_umod, BitVec.toNat_neg, BitVec.toNat_ofNat]
  show (4294967296 - (4294967296 - a % 4294967296) % 4294967296 % (b % 4294967296)) % 4294967296 = _
  rw [e]
theorem b64_remS' (a b : Nat) (h : ¬ a % 18446744073709551616 < 9223372036854775808) (h' : b % 18446744073709551616 < 9223372036854775808) :
    (bin64 .remS (.ofNat 64 a) (.ofNat 64 b)).toNat = (18446744073709551616 - (18446744073709551616 - a % 18446744073709551616) % (b % 18446744073709551616)) % 18446744073709551616 := by
  have m1 : (BitVec.ofNat 64 a).msb = true := by rw [BitVec.msb_eq_decide, BitVec.toNat_ofNat]; simp only [decide_eq_true_eq]; omega
  have m2 : (BitVec.ofNat 64 b).msb = false := by rw [BitVec.msb_eq_decide, BitVec.toNat_ofNat]; simp only [decide_eq_false_iff_not]; omega
  have e : (18446744073709551616 - a % 18446744073709551616) % 18446744073709551616 = 18446744073709551616 - a % 18446744073709551616 := by omega
  simp only [bin64, BitVec.srem_eq, m1, m2, BitVec.toNat_umod, BitVec.toNat_neg, BitVec.toNat_ofNat]
  show (18446744073709551616 - (18446744073709551616 - a % 18446744073709551616) % 18446744073709551616 % (b % 18446744073709551616)) % 18446744073709551616 = _
  rw [e]
/-- both signs, to split on -/
theorem b32_divS2 (a b : Nat) (h' : b % 4294967296 < 2147483648) : (bin32 .divS (.ofNat 32 a) (.ofNat 32 b)).toNat =
    if a % 4294967296 < 2147483648 then a % 4294967296 / (b % 4294967296) else (4294967296 - (4294967296 - a % 4294967296) / (b % 4294967296)) % 4294967296 := by
  split
  · next h => exact b32_divS a b h h'
  · next h => exact b32_divS' a b h h'
theorem b64_divS2 (a b : Nat) (h' : b % 18446744073709551616 < 9223372036854775808) : (bin64 .divS (.ofNat 64 a) (.ofNat 64 b)).toNat =
    if a % 18446744073709551616 < 9223372036854775808 then a % 18446744073709551616 / (b % 18446744073709551616) else (18446744073709551616 - (18446744073709551616 - a % 18446744073709551616) / (b % 18446744073709551616)) % 18446744073709551616 := by
  split
  · next h => exact b64_divS a b h h'
  · next h => exact b64_divS' a b h h'
theorem b32_remS2 (a b : Nat) (h' : b % 4294967296 < 2147483648) : (bin32 .remS (.ofNat 32 a) (.ofNat 32 b)).toNat =
    if a % 4294967296 < 2147483648 then a % 4294967296 % (b % 4294967296) else (4294967296 - (4294967296 - a % 4294967296) % (b % 4294967296)) % 4294967296 := by
  split
  · next h => exact b32_remS a b h h'
  · next h => exact b32_remS' a b h h'
theorem b64_remS2 (a b : Nat) (h' : b % 18446744073709551616 < 9223372036854775808) : (bin64 .remS (.ofNat 64 a) (.ofNat 64 b)).toNat =
    if a % 18446744073709551616 < 9223372036854775808 then a % 18446744073709551616 % (b % 18446744073709551616) else (18446744073709551616 - (18446744073709551616 - a % 18446744073709551616) % (b % 18446744073709551616)) % 18446744073709551616 := by
  split
  · next h => exact b64_remS a b h h'
  · next h => exact b64_remS' a b h h'
theorem toNat_of_toInt32 (x : BitVec 32) : x.toNat = (x.toInt % 4294967296).toNat := by
  rw [BitVec.toInt_eq_toNat_cond]; have := x.isLt; split <;> omega
theorem toNat_of_toInt64 (x : BitVec 64) : x.toNat = (x.toInt % 18446744073709551616).toNat := by
  rw [BitVec.toInt_eq_toNat_cond]; have := x.isLt; split <;> omega
theorem b32_shrS (a b : Nat) : (bin32 .shrS (.ofNat 32 a) (.ofNat 32 b)).toNat =
    (sg32 (a % 4294967296) / ((2 ^ (b % 4294967296 % 32) : Nat) : Int) % 4294967296).toNat := by
  rw [toNat_of_toInt32]
  have : (31 : Nat) = 2 ^ 5 - 1 := rfl
  simp only [bin32, I32.shrS, BitVec.sshiftRight', BitVec.toInt_sshiftRight, toInt32, BitVec.toNat_and, BitVec.toNat_ofNat, Int.shiftRight_eq_div_pow]
  rw [show (31 % 2 ^ 32 : Nat) = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
theorem b64_shrS (a b : Nat) : (bin64 .shrS (.ofNat 64 a) (.ofNat 64 b)).toNat =
    (sg64 (a % 18446744073709551616) / ((2 ^ (b % 18446744073709551616 % 64) : Nat) : Int) % 18446744073709551616).toNat := by
  rw [toNat_of_toInt64]
  simp only [bin64, I64.shrS, BitVec.sshiftRight', BitVec.toInt_sshiftRight, toInt64, BitVec.toNat_and, BitVec.toNat_ofNat, Int.shiftRight_eq_div_pow]
  rw [show (63 % 2 ^ 64 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
theorem sx_toNat (f t : Nat) (a : Nat) (h : f ≤ t) : (BitVec.signExtend t (BitVec.ofNat f a)).toNat =
    if 2 ^ f ≤ 2 * (a % 2 ^ f) then a % 2 ^ f + (2 ^ t - 2 ^ f) else a % 2 ^ f := by
  rw [BitVec.toNat_signExtend, BitVec.toNat_setWidth_of_le h, BitVec.msb_eq_decide, BitVec.toNat_ofNat]
  by_cases hf : f = 0
  · subst hf; simp [Nat.mod_one]
  · have e : 2 ^ f = 2 * 2 ^ (f - 1) := by rw [Nat.mul_comm, ← Nat.pow_succ]; congr 1; omega
    simp only [decide_eq_true_eq]; split <;> split <;> omega

/-- a statement for every value of a small number -/
def AllV {w : Nat} (P : BitVec w → Prop) (x : BitVec w) : Nat → Prop
  | 0 => x.toNat = 0 → P (BitVec.ofNat w 0)
  | n+1 => (x.toNat = n+1 → P (BitVec.ofNat w (n+1))) ∧ AllV P x n
theorem enumBv {w : Nat} (P : BitVec w → Prop) (x : BitVec w) : ∀ h, x.toNat ≤ h → AllV P x h → P x
  | 0, hx, H => by
    have e : x.toNat = 0 := by omega
    have := H e; rwa [← e, BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
  | n+1, hx, H => by
    by_cases e : x.toNat = n+1
    · have := H.1 e; rwa [← e, BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
    · exact enumBv P x n (by omega) H.2

theorem add_of_disj (n a b : Nat) (ha : a < 2 ^ n) (hb : b < 2 ^ n) (h : a &&& b = 0) : a + b = a ||| b := by
  have e : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have ea : a % 2 ^ (n + 1) = a := Nat.mod_eq_of_lt (by omega)
  have eb : b % 2 ^ (n + 1) = b := Nat.mod_eq_of_lt (by omega)
  have := congrArg BitVec.toNat (BitVec.add_eq_or_of_and_eq_zero (BitVec.ofNat (n + 1) a) (BitVec.ofNat (n + 1) b)
    (by apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, ea, eb, h]; simp))
  rw [BitVec.toNat_add, BitVec.toNat_or, BitVec.toNat_ofNat, BitVec.toNat_ofNat, ea, eb, Nat.mod_eq_of_lt (by omega)] at this
  exact this
theorem xor_lo_disj (x m c n : Nat) (e : m = c ^^^ (2 ^ n - 1)) (hx : x < 2 ^ n) : (x &&& m) + (x &&& c) = x := by
  rw [add_of_disj n _ _ (Nat.lt_of_le_of_lt Nat.and_le_left hx) (Nat.lt_of_le_of_lt Nat.and_le_left hx)]
  · apply Nat.eq_of_testBit_eq; intro i
    simp only [e, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_two_pow_sub_one]
    by_cases hi : i < n
    · simp only [hi]; cases x.testBit i <;> cases c.testBit i <;> rfl
    · have : x.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hi)))
      simp [this]
  · apply Nat.eq_of_testBit_eq; intro i
    simp only [e, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.zero_testBit]
    by_cases hi : i < n
    · simp only [hi]; cases x.testBit i <;> cases c.testBit i <;> rfl
    · have : x.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hi)))
      simp [this]
theorem ite_eq_left_of {α : Sort u} {p : Prop} [inst : Decidable p] {a b : α} (h : p) : (if p then a else b) = a := by simp [h]
theorem ite_eq_right_of {α : Sort u} {p : Prop} [inst : Decidable p] {a b : α} (h : ¬ p) : (if p then a else b) = b := by simp [h]
theorem mul_bound {a b A B N : Nat} (h : a ≤ A) (h' : b ≤ B) (e : A * B = N) : a * b ≤ N := e ▸ Nat.mul_le_mul h h'
theorem mod_sub {a b M : Nat} (h : b ≤ a ∧ a < M) : (a + (M - b)) % M = a - b := by
  rw [show a + (M - b) = (a - b) + M by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
theorem mod_ltI {a n : Int} (h : 0 ≤ a ∧ a < n) : a % n = a := Int.emod_eq_of_lt h.1 h.2
theorem ite_mod (p : Prop) [Decidable p] (a b n : Nat) : (if p then a else b) % n = if p then a % n else b % n := by split <;> rfl
theorem ite_div (p : Prop) [Decidable p] (a b n : Nat) : (if p then a else b) / n = if p then a / n else b / n := by split <;> rfl
theorem bit_and (p q : Prop) [Decidable p] [Decidable q] : (if p then 1 else 0) &&& (if q then 1 else 0) = if p ∧ q then 1 else 0 := by
  by_cases p <;> by_cases q <;> simp_all
theorem bit_or (p q : Prop) [Decidable p] [Decidable q] : (if p then 1 else 0) ||| (if q then 1 else 0) = if p ∨ q then 1 else 0 := by
  by_cases p <;> by_cases q <;> simp_all
theorem bmod32 (a : Int) : a.bmod 4294967296 = if a % 4294967296 < 2147483648 then a % 4294967296 else a % 4294967296 - 4294967296 := by
  rw [Int.bmod_def]; split <;> split <;> omega
theorem bmod64 (a : Int) : a.bmod 18446744073709551616 = if a % 18446744073709551616 < 9223372036854775808 then a % 18446744073709551616 else a % 18446744073709551616 - 18446744073709551616 := by
  rw [Int.bmod_def]; split <;> split <;> omega
/-- a mask with a gap -/
theorem and_gap {x m : Nat} (n c : Nat) (hm : m + c = 2 ^ n - 1) (hc : c < 2 ^ n) (hx : x < 2 ^ n) : x &&& m = x - (x &&& c) := by
  have e : m = c ^^^ (2 ^ n - 1) := by rw [xor_all n rfl hc]; omega
  have h := xor_lo_disj x m c n e hx
  omega

/-! leading zeros -/
theorem clz64_le (v : BitVec 64) : (I64.unop .clz v).toNat ≤ 64 := by
  have := BitVec.clz_le (x := v)
  simp only [I64.unop, I64.clz]; exact this
theorem clz32_le (v : BitVec 32) : (I32.unop .clz v).toNat ≤ 32 := by
  have := BitVec.clz_le (x := v)
  simp only [I32.unop, I32.clz]; exact this
theorem clz64_ge (v : BitVec 64) (k : Nat) (hk : 1 ≤ k ∧ k ≤ 64) (h : v.toNat < 2 ^ k) : 64 - k ≤ (I64.unop .clz v).toNat := by
  simp only [I64.unop, I64.clz]
  by_cases hv : v = 0#64
  · have := (BitVec.clz_eq_iff_eq_zero (x := v)).2 hv
    rw [this]; show 64 - k ≤ 64; omega
  · have h1 := BitVec.two_pow_sub_clz_le_toNat_of_ne_zero (x := v) (by decide) hv
    have h2 := Nat.lt_of_le_of_lt h1 h
    have h3 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).1 h2
    omega
theorem clz32_ge (v : BitVec 32) (k : Nat) (hk : 1 ≤ k ∧ k ≤ 32) (h : v.toNat < 2 ^ k) : 32 - k ≤ (I32.unop .clz v).toNat := by
  simp only [I32.unop, I32.clz]
  by_cases hv : v = 0#32
  · have := (BitVec.clz_eq_iff_eq_zero (x := v)).2 hv
    rw [this]; show 32 - k ≤ 32; omega
  · have h1 := BitVec.two_pow_sub_clz_le_toNat_of_ne_zero (x := v) (by decide) hv
    have h2 := Nat.lt_of_le_of_lt h1 h
    have h3 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).1 h2
    omega
/-- `x ||| 1` stays below a power of two -/
theorem or_lt {a b : Nat} (k : Nat) (h : a < 2 ^ k) (h' : b < 2 ^ k) : a ||| b < 2 ^ k := Nat.or_lt_two_pow h h'

/-! ### the rewriting -/

/-- inside `simp`: the hypotheses below this index may be used.  Those that `simp` itself brings
    into scope may not, because its cache would carry a proof out of their scope. -/
initialize scopeRef : IO.Ref (Option Nat) ← IO.mkRef none
def inSimp {α} (x : MetaM α) : MetaM α := do
  let n := (← getLCtx).decls.size
  let old ← scopeRef.get
  scopeRef.set (some n)
  try x finally scopeRef.set old

/-- prove by `omega` with the hypotheses in scope -/
def byOmega (p : Expr) : MetaM (Option Expr) := do
  let p ← instantiateMVars p
  if p.hasMVar then return none
  let g ← mkFreshExprSyntheticOpaqueMVar p
  let mut g' := g.mvarId!
  if let some n ← scopeRef.get then
    if (← getLCtx).decls.size > n then
      let mut out := #[]
      for d in ← getLCtx do
        if d.index ≥ n then if ← isProp d.type then out := out.push d.fvarId
      g' ← g'.tryClearMany out
  let st ← saveState
  try
    let r ← (Term.withoutErrToSorry <| Tactic.run g' (Tactic.withoutRecover (Tactic.evalTactic (← `(tactic| omega))))).run'
    if r.isEmpty then return some (← instantiateMVars g)
    st.restore; return none
  catch _ => st.restore; return none

def nlit? (e : Expr) : Option Nat := e.nat? <|> e.rawNatLit?
def tz (n : Nat) : Nat := if n == 0 then 0 else ((List.range 64).takeWhile fun k => n % 2 ^ (k+1) == 0).length
/-- a power of two that divides the value -/
partial def divs (e : Expr) : Nat :=
  match nlit? e with
  | some 0 => 64
  | some n => tz n
  | none => match e.getAppFnArgs with
    | (``HMul.hMul, #[_, _, _, _, a, b]) => divs a + divs b
    | (``HAdd.hAdd, #[_, _, _, _, a, b]) => min (divs a) (divs b)
    | (``HMod.hMod, #[_, _, _, _, a, b]) => min (divs a) (divs b)
    | (``HPow.hPow, #[_, _, _, _, a, b]) => match nlit? a, nlit? b with | some 2, some k => k | _, _ => 0
    | _ => 0
def natEqE (a b : Expr) : Expr := mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) a b
def litP (a : Nat) (b : Expr) : Expr := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) (let _ := b; mkNatLit a)

def cond (n : Name) (args : Array (Option Expr)) : MetaM (Option (Expr × Expr)) := do
  -- apply a conditional equation, prove its conditions, return the new side and the proof
  let e ← mkConstWithFreshMVarLevels n
  let (ms, _, ty) ← forallMetaTelescope (← inferType e)
  for (m, a) in ms.zip args do
    if let some a := a then unless ← isDefEq m a do return none
  for m in ms do
    let m' ← instantiateMVars m
    if m'.isMVar then
      let t ← instantiateMVars (← inferType m')
      unless ← isProp t do return none
      let some p ← (do
        if !t.hasFVar then
          if let some d ← (try some <$> mkDecideProof t catch _ => pure none) then return some d
        byOmega t) | return none
      m'.mvarId!.assign p
  let ty ← instantiateMVars ty
  let some (_, _, r) := ty.eq? | return none
  return some (r, ← instantiateMVars (mkAppN e ms))

def res (r : Option (Expr × Expr)) : Simp.Step := match r with
  | some (e, p) => .visit { expr := e, proof? := some p }
  | none => .continue

/-- the sign known, or both cases -/
def cond3 (n n' n2 : Name) (a b : Expr) : MetaM (Option (Expr × Expr)) := do
  if let some r ← cond n #[some a, some b] then return some r
  if let some r ← cond n' #[some a, some b] then return some r
  cond n2 #[some a, some b]

simproc_decl modLt ((_ : Nat) % _) := fun e => do
  let_expr HMod.hMod _ _ _ _ a b := e | return .continue
  let some n := nlit? b | return .continue
  if (nlit? a).isSome then return .continue
  if let (``HMod.hMod, #[_, _, _, _, x, b']) := a.getAppFnArgs then
    if let some n' := nlit? b' then if n' % n == 0 && n > 0 then
      return res (← cond ``mod_mod_mul' #[some x, some b, some b'])
  if let some r ← cond ``mod_lt' #[some a, some b] then return res (some r)
  if let (``HAdd.hAdd, #[_, _, _, _, x, y]) := a.getAppFnArgs then
    if let (``HSub.hSub, #[_, _, _, _, m, z]) := y.getAppFnArgs then
      if nlit? m == some n then return res (← cond ``mod_sub #[some x, some z, some b])
  return .continue

simproc_decl modLtI ((_ : Int) % _) := fun e => do
  let_expr HMod.hMod _ _ _ _ a b := e | return .continue
  if (b.int?).isNone || (a.int?).isSome then return .continue
  return res (← cond ``mod_ltI #[some a, some b])

/-- a mask `2^j * (2^k - 1)` -/
def mask? (m : Nat) : Option (Nat × Nat) :=
  if m == 0 then none else
  let j := tz m
  let q := m / 2 ^ j + 1
  let k := Nat.log2 q
  if 2 ^ k == q then some (j, k) else none

simproc_decl andMask ((_ : Nat) &&& _) := fun e => do
  let_expr HAnd.hAnd _ _ _ _ a b := e | return .continue
  if let some m := nlit? b then
    if let some (j, k) := mask? m then return res (← cond ``and_mid' #[some a, some b, some (mkNatLit j), some (mkNatLit k)])
    for n in [32, 64, 8, 16] do
      if m < 2 ^ n then
        if (mask? (2 ^ n - 1 - m)).isSome then
          if let some r ← cond ``and_gap #[some a, some b, some (mkNatLit n), some (mkNatLit (2 ^ n - 1 - m))] then return res (some r)
  if let some m := nlit? a then
    if let some (j, k) := mask? m then return res (← cond ``and_mid2 #[some b, some a, some (mkNatLit j), some (mkNatLit k)])
  return .continue

simproc_decl orAdd ((_ : Nat) ||| _) := fun e => do
  let_expr HOr.hOr _ _ _ _ a b := e | return .continue
  let kb := divs b
  let ka := divs a
  if kb > 0 then if let some r ← cond ``or_hi #[some a, some b, some (mkNatLit kb)] then return res (some r)
  if ka > 0 then if let some r ← cond ``or_lo #[some a, some b, some (mkNatLit ka)] then return res (some r)
  return .continue

simproc_decl xorAdd ((_ : Nat) ^^^ _) := fun e => do
  let_expr HXor.hXor _ _ _ _ a b := e | return .continue
  let kb := divs b
  let ka := divs a
  if kb > 0 then if let some r ← cond ``xor_hi #[some a, some b, some (mkNatLit kb)] then return res (some r)
  if ka > 0 then if let some r ← cond ``xor_lo #[some a, some b, some (mkNatLit ka)] then return res (some r)
  if let some m := nlit? b then
    if let some (0, k) := mask? m then
      if let some r ← cond ``xor_all #[some a, some b, some (mkNatLit k)] then return res (some r)
    if m > 0 && 2 ^ (Nat.log2 m) == m then
      if let some r ← cond ``xor_top #[some a, some b, some (mkNatLit (Nat.log2 m))] then return res (some r)
  if let some m := nlit? a then
    if let some (0, k) := mask? m then
      if let some r ← cond ``xor_all' #[some b, some a, some (mkNatLit k)] then return res (some r)
  return .continue

/-- signed operations on numbers without sign -/
simproc_decl signed (BitVec.toNat _) := fun e => do
  let_expr BitVec.toNat _ v := e | return .continue
  let num (e : Expr) : Option Expr := match e.getAppFnArgs with
    | (``BitVec.ofNat, #[_, n]) => some n
    | (``OfNat.ofNat, #[_, n, _]) => some n
    | _ => none
  match v.getAppFnArgs with
  | (``bin32, #[op, a, b]) =>
    let some a := num a | return .continue
    let some b := num b | return .continue
    if op.isConstOf ``IBinOp.divS then return res (← cond3 ``b32_divS ``b32_divS' ``b32_divS2 a b)
    if op.isConstOf ``IBinOp.remS then return res (← cond3 ``b32_remS ``b32_remS' ``b32_remS2 a b)
    return .continue
  | (``bin64, #[op, a, b]) =>
    let some a := num a | return .continue
    let some b := num b | return .continue
    if op.isConstOf ``IBinOp.divS then return res (← cond3 ``b64_divS ``b64_divS' ``b64_divS2 a b)
    if op.isConstOf ``IBinOp.remS then return res (← cond3 ``b64_remS ``b64_remS' ``b64_remS2 a b)
    return .continue
  | (``BitVec.signExtend, #[f, t, a]) =>
    let some a := num a | return .continue
    return res (← cond ``sx_toNat #[some f, some t, some a])
  | _ => return .continue

/-- decide a condition by the hypotheses -/
simproc_decl iteBy (ite _ _ _) := fun e => do
  let_expr f@ite ty p inst a b := e | return .continue
  if (← isProp p) && p.hasFVar then
    if let some h ← byOmega p then
      return .visit { expr := a, proof? := some (mkAppN (mkConst ``ite_eq_left_of f.constLevels!) #[ty, p, inst, a, b, h]) }
    if let some h ← byOmega (mkApp (mkConst ``Not) p) then
      return .visit { expr := b, proof? := some (mkAppN (mkConst ``ite_eq_right_of f.constLevels!) #[ty, p, inst, a, b, h]) }
  return .continue

theorem min_l {a b : Nat} (h : a ≤ b) : min a b = a := Nat.min_eq_left h
theorem min_r {a b : Nat} (h : b ≤ a) : min a b = b := Nat.min_eq_right h
simproc_decl minBy (min (_ : Nat) _) := fun e => do
  let_expr Min.min _ _ a b := e | return .continue
  if let some r ← cond ``min_l #[some a, some b] then return res (some r)
  if let some r ← cond ``min_r #[some a, some b] then return res (some r)
  return .continue

/-! digits put together again: `x / p % n + n * (x / (p * n) % m) = x / p % (n * m)` -/
theorem fuse_mod (x p q n m N : Nat) (hq : q = p * n) (hN : N = n * m) : x / p % n + n * (x / q % m) = x / p % N := by
  subst hq; subst hN; rw [← Nat.div_div_eq_div_mul, Nat.mod_mul]
theorem fuse_mod0 (x n m N : Nat) (hN : N = n * m) : x % n + n * (x / n % m) = x % N := by
  subst hN; rw [Nat.mod_mul]
theorem fuse_mod_c (x p q n m N : Nat) (hq : q = p * n) (hN : N = n * m) : x / p % n + x / q % m * n = x / p % N := by
  rw [Nat.mul_comm, fuse_mod x p q n m N hq hN]
theorem fuse_mod0_c (x n m N : Nat) (hN : N = n * m) : x % n + x / n % m * n = x % N := by
  rw [Nat.mul_comm, fuse_mod0 x n m N hN]
theorem fuse_mod1 (x n m N M : Nat) (hN : N = n * m) (hM : M % N = 0) : x % n + n * (x % M / n % m) = x % N := by
  have e : N ∣ M := Nat.dvd_of_mod_eq_zero hM
  have h := fuse_mod0 (x % M) n m N hN
  rwa [Nat.mod_mod_of_dvd _ e, Nat.mod_mod_of_dvd _ (Nat.dvd_trans ⟨m, hN⟩ e)] at h
theorem fuse_mod1_c (x n m N M : Nat) (hN : N = n * m) (hM : M % N = 0) : x % n + x % M / n % m * n = x % N := by
  rw [Nat.mul_comm, fuse_mod1 x n m N M hN hM]
theorem fuse_div (x p q n : Nat) (hq : q = p * n) : x / p % n + n * (x / q) = x / p := by
  subst hq; rw [← Nat.div_div_eq_div_mul]; exact Nat.mod_add_div _ _
theorem fuse_div0 (x n : Nat) : x % n + n * (x / n) = x := Nat.mod_add_div _ _
theorem fuse_div_c (x p q n : Nat) (hq : q = p * n) : x / p % n + x / q * n = x / p := by rw [Nat.mul_comm, fuse_div x p q n hq]
theorem fuse_div0_c (x n : Nat) : x % n + x / n * n = x := by rw [Nat.mul_comm, fuse_div0]
theorem fuse_div_r (x p q n R : Nat) (hq : q = p * n) : x / p % n + n * (x / q + R) = x / p + n * R := by
  rw [Nat.mul_add, ← Nat.add_assoc, fuse_div x p q n hq]
theorem fuse_div0_r (x n R : Nat) : x % n + n * (x / n + R) = x + n * R := by
  rw [Nat.mul_add, ← Nat.add_assoc, fuse_div0]
theorem fuse_mod_r (x p q n m N R : Nat) (hq : q = p * n) (hN : N = n * m) : x / p % n + n * (x / q % m + R) = x / p % N + n * R := by
  rw [Nat.mul_add, ← Nat.add_assoc, fuse_mod x p q n m N hq hN]
theorem fuse_mod0_r (x n m N R : Nat) (hN : N = n * m) : x % n + n * (x / n % m + R) = x % N + n * R := by
  rw [Nat.mul_add, ← Nat.add_assoc, fuse_mod0 x n m N hN]
simproc_decl fuseMod ((_ : Nat) + _) := fun e => do
  let (``HAdd.hAdd, #[_, _, _, _, a, b]) := e.getAppFnArgs | return .continue
  let (``HMod.hMod, #[_, _, _, _, a1, n]) := a.getAppFnArgs | return .continue
  let (``HMul.hMul, #[_, _, _, _, u, v]) := b.getAppFnArgs | return .continue
  let some nn := nlit? n | return .continue
  let (c, r) ← if nlit? u == some nn then pure (false, v) else if nlit? v == some nn then pure (true, u) else return .continue
  if let (``HAdd.hAdd, #[_, _, _, _, u, R]) := r.getAppFnArgs then
    if c then return .continue
    let (u, m?) := match u.getAppFnArgs with | (``HMod.hMod, #[_, _, _, _, u, m]) => (u, some m) | _ => (u, none)
    let (``HDiv.hDiv, #[_, _, _, _, x', q]) := u.getAppFnArgs | return .continue
    let some qq := nlit? q | return .continue
    let N? := m?.bind fun m => (nlit? m).map fun mm => mkNatLit (nn * mm)
    if qq == nn && x' == a1 then
      match m?, N? with
      | some m, some N => return res (← cond ``fuse_mod0_r #[some a1, some n, some m, some N, some R])
      | none, _ => return res (← cond ``fuse_div0_r #[some a1, some n, some R])
      | _, _ => return .continue
    let (``HDiv.hDiv, #[_, _, _, _, x, p]) := a1.getAppFnArgs | return .continue
    let some pp := nlit? p | return .continue
    if x == x' && qq == pp * nn then
      match m?, N? with
      | some m, some N => return res (← cond ``fuse_mod_r #[some x, some p, some q, some n, some m, some N, some R])
      | none, _ => return res (← cond ``fuse_div_r #[some x, some p, some q, some n, some R])
      | _, _ => return .continue
    return .continue
  if let (``HDiv.hDiv, #[_, _, _, _, x', q]) := r.getAppFnArgs then
    let some qq := nlit? q | return .continue
    if qq == nn && x' == a1 then return res (← cond (if c then ``fuse_div0_c else ``fuse_div0) #[some a1, some n])
    let (``HDiv.hDiv, #[_, _, _, _, x, p]) := a1.getAppFnArgs | return .continue
    let some pp := nlit? p | return .continue
    if x == x' && qq == pp * nn then return res (← cond (if c then ``fuse_div_c else ``fuse_div) #[some x, some p, some q, some n])
    return .continue
  let (``HMod.hMod, #[_, _, _, _, b1, m]) := r.getAppFnArgs | return .continue
  let some mm := nlit? m | return .continue
  let (``HDiv.hDiv, #[_, _, _, _, x', q]) := b1.getAppFnArgs | return .continue
  let some qq := nlit? q | return .continue
  let N := mkNatLit (nn * mm)
  if qq == nn && x' == a1 then
    return res (← cond (if c then ``fuse_mod0_c else ``fuse_mod0) #[some a1, some n, some m, some N])
  if let (``HMod.hMod, #[_, _, _, _, x2, M]) := x'.getAppFnArgs then
    if qq == nn && x2 == a1 && (nlit? M).isSome then
      return res (← cond (if c then ``fuse_mod1_c else ``fuse_mod1) #[some a1, some n, some m, some N, some M])
  let (``HDiv.hDiv, #[_, _, _, _, x, p]) := a1.getAppFnArgs | return .continue
  let some pp := nlit? p | return .continue
  if x == x' && qq == pp * nn then
    return res (← cond (if c then ``fuse_mod_c else ``fuse_mod) #[some x, some p, some q, some n, some m, some N])
  return .continue

def arithProcs (s : Simprocs) : CoreM Simprocs := do
  let mut s := s
  for n in [``modLt, ``modLtI, ``andMask, ``orAdd, ``xorAdd, ``signed, ``iteBy, ``minBy, ``fuseMod] do s ← s.add n true
  return s

end Wasm2Lean.Contract
