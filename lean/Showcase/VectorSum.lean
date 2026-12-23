/-
  An auto-vectorised loop is correct.

  `VectorSumO2` is the unmodified wasm2lean output for `sum` of
  `bench/tracks/simd/src/c/va_sum.c`,

      int sum(const int *a, int n) { int s = 0; for (int i = 0; i < n; i++) s += a[i]; return s; }

  compiled by `clang -O2 -msimd128`.  LLVM turned the loop into a vector loop over four lanes
  (`v128.load`, `i32x4.add`), a horizontal sum by two shuffles, and a scalar loop for the last
  `n % 4` elements.  `sum_correct` proves that those bytes return the sum of the array, for
  every `n`, never trap, and change neither memory nor globals nor the outside world.
  Only Lean's three standard axioms are used.
-/
import Showcase.VectorSumO2
import Wasm2Lean.SimdLemmas
open Wasm2Lean
namespace VectorSumO2

/-- the sum of the `n` 32-bit words at address `a` (wrapping, as in C on this target) -/
def total (m : Mem) (a n : Nat) : BitVec 32 := (m.u32s a n).foldl (· + ·) 0#32

theorem total_zero (m : Mem) (a : Nat) : total m a 0 = 0#32 := rfl
theorem total_succ (m : Mem) (a n : Nat) : total m a (n + 1) = total m a n + m.read32 (a + 4 * n) := by
  simp only [total, Mem.u32s_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
theorem total_add (m : Mem) (a n : Nat) : ∀ k, total m a (n + k) = total m a n + total m (a + 4 * n) k
  | 0 => by simp [total_zero]
  | k + 1 => by
    rw [← Nat.add_assoc, total_succ, total_add m a n k, total_succ, BitVec.add_assoc,
      show a + 4 * (n + k) = a + 4 * n + 4 * k by omega]

/-- the horizontal sum of a vector -/
def hsum (v : BitVec 128) : BitVec 32 := V128.get 32 0 v + V128.get 32 1 v + V128.get 32 2 v + V128.get 32 3 v

theorem hsum_zero : hsum 0#128 = 0#32 := by simp [hsum, V128.get_zero]
theorem hsum_add (nan : NanChoice) (x y : BitVec 128) :
    hsum (V128.bin nan (.add .i32x4) x y) = hsum x + hsum y := by
  simp only [hsum, V128.get32_add _ _ _ _ (show 0 < 4 by omega), V128.get32_add _ _ _ _ (show 1 < 4 by omega),
    V128.get32_add _ _ _ _ (show 2 < 4 by omega), V128.get32_add _ _ _ _ (show 3 < 4 by omega)]
  ac_rfl
/-- four elements loaded as a vector -/
theorem hsum_read128 (m : Mem) (a : Nat) : hsum (m.read128 a) = total m a 4 := by
  simp only [hsum, Mem.get32_read128 _ _ _ (show 0 < 4 by omega), Mem.get32_read128 _ _ _ (show 1 < 4 by omega),
    Mem.get32_read128 _ _ _ (show 2 < 4 by omega), Mem.get32_read128 _ _ _ (show 3 < 4 by omega)]
  rw [show (4 : Nat) = 0 + 1 + 1 + 1 + 1 from rfl, total_succ, total_succ, total_succ, total_succ, total_zero]
  simp

/-- LLVM's reduction (two shuffles and two vector additions) is the horizontal sum -/
theorem reduction (nan : NanChoice) (v : BitVec 128) :
    let t1 := V128.bin nan (.add .i32x4) v
      (V128.bin nan (.shuffle [8, 9, 10, 11, 12, 13, 14, 15, 0, 1, 2, 3, 0, 1, 2, 3]) v v)
    V128.get 32 0 (V128.bin nan (.add .i32x4) t1
      (V128.bin nan (.shuffle [4, 5, 6, 7, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3]) t1 t1)) = hsum v := by
  intro t1
  rw [V128.get32_add _ _ _ _ (by omega),
    V128.get_shuffle32 _ _ _ _ 0 1 (by omega) (by omega) (by decide),
    V128.get32_add _ _ _ _ (by omega), V128.get32_add _ _ _ _ (by omega),
    V128.get_shuffle32 _ _ _ _ 0 2 (by omega) (by omega) (by decide),
    V128.get_shuffle32 _ _ _ _ 1 3 (by omega) (by omega) (by decide)]
  simp only [hsum]
  ac_rfl

theorem isZero_dec {x : BitVec 32} {k c : Nat} (hx : x.toNat = k + c) (hc : 0 < c) (d : BitVec 32)
    (hd : d.toNat = 4294967296 - c) (hlt : c < 4294967296) :
    (x + d).toNat = k ∧ I32.isZero (x + d) = decide (k = 0) := by
  have h1 : (x + d).toNat = k := by
    rw [BitVec.toNat_add, hx, hd]; have := x.isLt; omega
  refine ⟨h1, ?_⟩
  by_cases h0 : k = 0
  · rw [(I32.isZero_true_iff _).2 (BitVec.eq_of_toNat_eq (by rw [h1, h0]; rfl))]; simp [h0]
  · rw [(I32.isZero_false_iff _).2 (fun e => h0 (by rw [← h1, e]; rfl))]; simp [h0]

variable {σ : Type} (host : Host σ) (fuel : Nat) (mem : Mem) (w : World σ) (g0 g1 : BitVec 32)

/-- the scalar loop (node `f0.n4`) with `k + 1` elements to go -/
theorem scalar_loop (hm : mem.size ≤ 4294967296) (l0 l2 : BitVec 32) (l4 : BitVec 128) :
    ∀ (k lf : Nat) (l1 l3 l5 : BitVec 32), l1.toNat = k + 1 → k < lf → l5.toNat + 4 * (k + 1) ≤ mem.size →
      f0.n4 host fuel lf mem w g0 g1 l0 l1 l2 l3 l4 l5 =
        .ok [.i32 (l3 + total mem l5.toNat (k + 1))] ⟨mem, [.i32 g0, .i32 g1], w⟩ := by
  intro k
  induction k with
  | zero =>
    intro lf l1 l3 l5 h1 hlf hb
    obtain ⟨lf, rfl⟩ : ∃ n, lf = n + 1 := ⟨lf - 1, by omega⟩
    have hz := (isZero_dec (k := 0) (c := 1) (by omega) (by omega) 4294967295#32 rfl (by omega)).2
    rw [f0.n4.eq_succ, Mem.load32_eq_some (by omega)]
    simp only [optK, hz, decide_true, Bool.cond_true, f0.n6.eq, f0.n7.eq]
    rw [total_succ, total_zero, BitVec.zero_add, BitVec.add_comm]
  | succ k ih =>
    intro lf l1 l3 l5 h1 hlf hb
    obtain ⟨lf, rfl⟩ : ∃ n, lf = n + 1 := ⟨lf - 1, by omega⟩
    have hz := isZero_dec (k := k + 1) (c := 1) (x := l1) (by omega) (by omega) 4294967295#32 rfl (by omega)
    have h5 : (l5 + 4#32).toNat = l5.toNat + 4 := by
      rw [BitVec.toNat_add, show (4#32).toNat = 4 from rfl]; omega
    rw [f0.n4.eq_succ, Mem.load32_eq_some (by omega)]
    simp only [optK, hz.2, show ¬ (k + 1 = 0) by omega, decide_false, Bool.cond_false]
    rw [ih lf _ _ _ hz.1 (by omega) (by rw [h5]; omega), h5,
      show k + 1 + 1 = 1 + (k + 1) by omega, total_add mem l5.toNat 1 (k + 1),
      show total mem l5.toNat 1 = total mem l5.toNat 0 + mem.read32 (l5.toNat + 4 * 0) from total_succ _ _ 0, total_zero]
    simp only [BitVec.zero_add, Nat.mul_zero, Nat.mul_one]
    congr 3
    ac_rfl

/-- the vector loop (node `f0.n3`) with `k + 1` blocks of four to go -/
theorem vector_loop (hm : mem.size ≤ 4294967296) (l0 l1 l2 : BitVec 32) :
    ∀ (k lf : Nat) (l3 : BitVec 32) (l4 : BitVec 128) (l5 : BitVec 32),
      l3.toNat = 4 * (k + 1) → k < lf → l5.toNat + 16 * (k + 1) ≤ mem.size →
      ∃ (c : BitVec 32) (v : BitVec 128) (p : BitVec 32),
        f0.n3 host fuel lf mem w g0 g1 l0 l1 l2 l3 l4 l5 = f0.n5 host fuel mem w g0 g1 l0 l1 l2 c v p ∧
        hsum v = hsum l4 + total mem l5.toNat (4 * (k + 1)) := by
  intro k
  induction k with
  | zero =>
    intro lf l3 l4 l5 h3 hlf hb
    obtain ⟨lf, rfl⟩ : ∃ n, lf = n + 1 := ⟨lf - 1, by omega⟩
    have hz := (isZero_dec (k := 0) (c := 4) (x := l3) (by omega) (by omega) 4294967292#32 rfl (by omega)).2
    rw [f0.n3.eq_succ, Mem.load128_eq_some (by omega)]
    simp only [optK, hz, decide_true, Bool.cond_true]
    refine ⟨_, _, _, rfl, ?_⟩
    rw [hsum_add, Nat.add_zero, hsum_read128, BitVec.add_comm]
  | succ k ih =>
    intro lf l3 l4 l5 h3 hlf hb
    obtain ⟨lf, rfl⟩ : ∃ n, lf = n + 1 := ⟨lf - 1, by omega⟩
    have hz := isZero_dec (k := 4 * (k + 1)) (c := 4) (x := l3) (by omega) (by omega) 4294967292#32 rfl (by omega)
    have h5 : (l5 + 16#32).toNat = l5.toNat + 16 := by
      rw [BitVec.toNat_add, show (16#32).toNat = 16 from rfl]; omega
    rw [f0.n3.eq_succ, Mem.load128_eq_some (by omega)]
    simp only [optK, hz.2, show ¬ (4 * (k + 1) = 0) by omega, decide_false, Bool.cond_false]
    obtain ⟨c, v, p, he, hs⟩ := ih lf _ (V128.bin host.nan (.add .i32x4) (mem.read128 (l5.toNat + 0)) l4) (l5 + 16#32)
      hz.1 (by omega) (by rw [h5]; omega)
    refine ⟨c, v, p, he, ?_⟩
    rw [hs, hsum_add, Nat.add_zero, hsum_read128, h5, show 4 * (k + 1 + 1) = 4 + 4 * (k + 1) by omega, total_add]
    ac_rfl

/-- the scalar tail (node `f0.n2`) from element `i < n` on -/
theorem tail (hm : mem.size ≤ 4294967296) (l0 l1 l2 l3 l5 : BitVec 32) (l4 : BitVec 128)
    (hi : l2.toNat < l1.toNat) (hf : l1.toNat ≤ fuel) (hb : l0.toNat + 4 * l1.toNat ≤ mem.size) :
    f0.n2 host fuel mem w g0 g1 l0 l1 l2 l3 l4 l5 =
      .ok [.i32 (l3 + total mem (l0.toNat + 4 * l2.toNat) (l1.toNat - l2.toNat))] ⟨mem, [.i32 g0, .i32 g1], w⟩ := by
  have hs : (I32.shl l2 2#32).toNat = 4 * l2.toNat := by
    simp only [I32.shl, show (2#32 &&& 31#32 : BitVec 32) = 2#32 from by decide, BitVec.shiftLeft_eq',
      show (2#32).toNat = 2 from rfl, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    omega
  have ha : (l0 + I32.shl l2 2#32).toNat = l0.toNat + 4 * l2.toNat := by rw [BitVec.toNat_add, hs]; omega
  have hd : (l1 - l2).toNat = l1.toNat - l2.toNat := by
    rw [BitVec.toNat_sub]; have := l1.isLt; omega
  rw [f0.n2.eq]
  simp only []
  rw [scalar_loop host fuel mem w g0 g1 hm l0 l2 l4 (l1.toNat - l2.toNat - 1) fuel _ _ _ (by rw [hd]; omega)
    (by omega) (by rw [ha]; omega), ha, show l1.toNat - l2.toNat - 1 + 1 = l1.toNat - l2.toNat by omega]

/-- the number of elements the vector loop handles -/
theorem round4 (x : BitVec 32) (h : x.toNat < 2147483648) : (x &&& 2147483644#32).toNat = 4 * (x.toNat / 4) := by
  rw [BitVec.toNat_and]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, show 4 * (x.toNat / 4) = 2 ^ 2 * (x.toNat / 2 ^ 2) from rfl, Nat.testBit_two_pow_mul,
    Nat.testBit_div_two_pow]
  rw [show (2147483644#32).toNat = 2147483644 from rfl]
  by_cases h2 : 2 ≤ i
  · rw [Nat.sub_add_cancel h2]
    by_cases h31 : i < 31
    · have : ∀ j, j < 31 → 2 ≤ j → Nat.testBit 2147483644 j = true := by decide
      rw [this i h31 h2]; simp [h2]
    · have : x.toNat.testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show x.toNat < 2 ^ 31 from h)
          (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt h31)))
      rw [this]; simp
  · have : ∀ j, j < 2 → Nat.testBit 2147483644 j = false := by decide
    rw [this i (by omega)]; simp [h2]

/-- **The vectorised `sum` returns the sum of the array.**  `f0` is wasm function 0 of the module
    whose bytes are `VectorSumO2.bytes`.  For every `n` (a negative one counts as 0), when the
    array lies inside the memory and the fuel exceeds `n`: the function returns, does not trap,
    and leaves the store and the world as they were, for every host. -/
theorem sum_correct (hm : mem.size ≤ 4294967296) (a n : BitVec 32) (hf : n.toInt.toNat < fuel)
    (hb : a.toNat + 4 * n.toInt.toNat ≤ mem.size) :
    f0 host fuel mem w g0 g1 a n =
      .ok [.i32 (total mem a.toNat n.toInt.toNat)] ⟨mem, [.i32 g0, .i32 g1], w⟩ := by
  obtain ⟨fuel, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
  rw [f0.eq_succ, f0.n0.eq, I32.isZero_ofBool]
  by_cases h1 : (1#32).sle n
  · have hpos : n.toInt = n.toNat ∧ 1 ≤ n.toNat ∧ n.toNat < 2147483648 := by
      have h1' : (1#32).toInt ≤ n.toInt := by simpa [BitVec.sle] using h1
      rw [show (1#32).toInt = 1 from by decide] at h1'
      have := n.isLt
      rw [BitVec.toInt_eq_toNat_cond] at h1' ⊢
      split at h1' <;> omega
    obtain ⟨e, hge, hlt⟩ := hpos
    have en : n.toInt.toNat = n.toNat := by omega
    rw [en] at hf hb ⊢
    simp only [h1, Bool.not_true, Bool.cond_false]
    rw [f0.n1.eq, I32.isZero_ofBool]
    by_cases h4 : n.toNat < 4
    · have : BitVec.ult n 4#32 = true := by simp [BitVec.ult, h4]
      simp only [this, Bool.not_true, Bool.cond_false]
      rw [tail host fuel mem w g0 g1 hm a n 0#32 0#32 _ _ (by simp; omega) (by omega) hb]
      simp
    · have : BitVec.ult n 4#32 = false := by simp [BitVec.ult]; omega
      simp only [this, Bool.not_false, Bool.cond_true]
      have hr := round4 n hlt
      obtain ⟨c, v, p, he, hs⟩ := vector_loop host fuel mem w g0 g1 hm a n (n &&& 2147483644#32) (n.toNat / 4 - 1) fuel
        (n &&& 2147483644#32) 0#128 a (by rw [hr]; omega) (by omega) (by omega)
      rw [he, f0.n5.eq]
      simp only [reduction, I32.isZero_ofBool]
      rw [hsum_zero, BitVec.zero_add, show 4 * (n.toNat / 4 - 1 + 1) = 4 * (n.toNat / 4) by omega] at hs
      by_cases hq : (n &&& 2147483644#32) = n
      · simp only [hq, beq_self_eq_true, Bool.not_true, Bool.cond_false, f0.n7.eq]
        rw [hs, ← hr, hq]
      · have : ((n &&& 2147483644#32) == n) = false := by simpa using hq
        simp only [this, Bool.not_false, Bool.cond_true]
        have hne : 4 * (n.toNat / 4) ≠ n.toNat := fun h => hq (BitVec.eq_of_toNat_eq (by rw [hr, h]))
        rw [tail host fuel mem w g0 g1 hm a n _ _ _ _ (by rw [hr]; omega) (by omega) hb, hs, hr, ← total_add,
          show 4 * (n.toNat / 4) + (n.toNat - 4 * (n.toNat / 4)) = n.toNat by omega]
  · have h1' : (1#32).sle n = false := by simpa using h1
    have en : n.toInt.toNat = 0 := by
      have : ¬ (1#32).toInt ≤ n.toInt := by simpa [BitVec.sle] using h1
      rw [show (1#32).toInt = 1 from by decide] at this
      omega
    simp only [h1', Bool.not_false, Bool.cond_true, en, total_zero]

#print axioms sum_correct

end VectorSumO2
