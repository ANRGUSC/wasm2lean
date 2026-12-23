/-
  Wasm2Lean.SimdLemmas — reasoning about vector instructions lane by lane.

  `V128.get w i` of a result is the scalar operation on `V128.get w i` of the operands
  (`get_bin_add`, …), a lane of a loaded vector is a scalar load (`get_read128`), a scalar
  load from a stored vector is a lane (`readN_write128`).  With these a proof about vectorised
  code never sees a 128-bit value.  Everything is proved by the kernel alone (no `bv_decide`).
  Nothing here is trusted.
-/
import Wasm2Lean.Semantics
import Wasm2Lean.MemLemmas
set_option linter.unusedSimpArgs false
namespace Wasm2Lean
namespace V128

/-! ### bits of a vector given by its lanes -/

theorem getLsbD_lane (w i : Nat) (x : BitVec 128) (k : Nat) (hk : k < w) :
    (lane w i x).getLsbD k = x.getLsbD (i * w + k) := by
  simp only [lane, BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and]

theorem getLsbD_ofLanes (w : Nat) (hw : 0 < w) : ∀ (l : List (BitVec w)) (k : Nat), k < 128 →
    (ofLanes w l).getLsbD k = (match l[k / w]? with | some v => v.getLsbD (k % w) | none => false)
  | [], k, _ => by simp [ofLanes]
  | v :: vs, k, hk => by
    simp only [ofLanes, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, hk, decide_true, Bool.true_and]
    by_cases h : k < w
    · simp [h, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]
    · have h' : w ≤ k := Nat.le_of_not_lt h
      have e1 : k / w = (k - w) / w + 1 := by
        rw [← Nat.add_div_right _ hw, Nat.sub_add_cancel h']
      have e2 : k % w = (k - w) % w := by rw [Nat.mod_eq_sub_mod h']
      rw [getLsbD_ofLanes w hw vs (k - w) (by omega), e1, List.getElem?_cons_succ, ← e2,
        BitVec.getLsbD_of_ge v k h']
      simp [h]

/-- lane `i` of the vector whose lanes are `f 0, f 1, …` is `f i` -/
theorem lane_build (w n i : Nat) (f : Nat → BitVec w) (hi : i < n) (h : w * n ≤ 128) :
    lane w i (build w n f) = f i := by
  rcases Nat.eq_zero_or_pos w with h0 | hw
  · subst h0; exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_of_zero_length rfl, BitVec.toNat_of_zero_length rfl])
  · apply BitVec.eq_of_getLsbD_eq
    intro k hk
    have hb : i * w + k < 128 := by
      have : (i + 1) * w ≤ n * w := Nat.mul_le_mul_right _ hi
      rw [Nat.succ_mul] at this; rw [Nat.mul_comm] at h; omega
    have e1 : (i * w + k) / w = i := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hw, Nat.div_eq_of_lt hk, Nat.zero_add]
    have e2 : (i * w + k) % w = k := by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk]
    rw [getLsbD_lane _ _ _ _ hk, build, getLsbD_ofLanes w hw _ _ hb, e1, e2]
    simp [hi]

/-- two vectors with the same lanes are equal -/
theorem ext_lanes (w n : Nat) (hw : 0 < w) (h : w * n = 128) {x y : BitVec 128}
    (hl : ∀ i, i < n → get w i x = get w i y) : x = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have hi : k / w < n := by rw [Nat.div_lt_iff_lt_mul hw, Nat.mul_comm, h]; exact hk
  have := congrArg (fun v => BitVec.getLsbD v (k % w)) (hl _ hi)
  simp only [get_eq] at this
  rw [getLsbD_lane _ _ _ _ (Nat.mod_lt _ hw), getLsbD_lane _ _ _ _ (Nat.mod_lt _ hw)] at this
  have e : k / w * w + k % w = k := by rw [Nat.mul_comm]; exact Nat.div_add_mod k w
  rwa [e] at this

/-! ### one lane of a result -/

theorem VShape.bits_count (s : VShape) : s.bits * s.count = 128 := by cases s <;> rfl

section
variable (nan : NanChoice) (s : VShape) (i : Nat) (x y : BitVec 128) (hi : i < s.count)
include hi
theorem get_add : get s.bits i (bin nan (.add s) x y) = get s.bits i x + get s.bits i y := by
  simp only [get_eq, bin_eq, binImpl]; exact lane_build _ _ _ _ hi (Nat.le_of_eq (VShape.bits_count s))
theorem get_sub : get s.bits i (bin nan (.sub s) x y) = get s.bits i x - get s.bits i y := by
  simp only [get_eq, bin_eq, binImpl]; exact lane_build _ _ _ _ hi (Nat.le_of_eq (VShape.bits_count s))
theorem get_mul : get s.bits i (bin nan (.mul s) x y) = get s.bits i x * get s.bits i y := by
  simp only [get_eq, bin_eq, binImpl]; exact lane_build _ _ _ _ hi (Nat.le_of_eq (VShape.bits_count s))
theorem get_min (sg : Bool) : get s.bits i (bin nan (.min s sg) x y) = minL sg (get s.bits i x) (get s.bits i y) := by
  simp only [get_eq, bin_eq, binImpl]; exact lane_build _ _ _ _ hi (Nat.le_of_eq (VShape.bits_count s))
theorem get_max (sg : Bool) : get s.bits i (bin nan (.max s sg) x y) = maxL sg (get s.bits i x) (get s.bits i y) := by
  simp only [get_eq, bin_eq, binImpl]; exact lane_build _ _ _ _ hi (Nat.le_of_eq (VShape.bits_count s))
theorem get_rel (op : IRelOp) :
    get s.bits i (bin nan (.rel s op) x y) = mask s.bits (relL op (get s.bits i x) (get s.bits i y)) := by
  simp only [get_eq, bin_eq, binImpl]; exact lane_build _ _ _ _ hi (Nat.le_of_eq (VShape.bits_count s))
theorem get_neg : get s.bits i (un nan (.neg s) x) = -(get s.bits i x) := by
  simp only [get_eq, un_eq, unImpl]; exact lane_build _ _ _ _ hi (Nat.le_of_eq (VShape.bits_count s))
theorem get_shl (n : BitVec 32) :
    get s.bits i (shift (.shl s) x n) = get s.bits i x <<< (n &&& BitVec.ofNat 32 (s.bits - 1)) := by
  simp only [get_eq, shift_eq, shiftImpl]; exact lane_build _ _ _ _ hi (Nat.le_of_eq (VShape.bits_count s))
end

/-- `i32x4.add` and `i32x4.mul`, with the width written as a number -/
theorem get32_add (nan : NanChoice) (i : Nat) (x y : BitVec 128) (hi : i < 4) :
    get 32 i (bin nan (.add .i32x4) x y) = get 32 i x + get 32 i y := get_add nan .i32x4 i x y hi
theorem get32_mul (nan : NanChoice) (i : Nat) (x y : BitVec 128) (hi : i < 4) :
    get 32 i (bin nan (.mul .i32x4) x y) = get 32 i x * get 32 i y := get_mul nan .i32x4 i x y hi

/-- the bitwise instructions act on lanes of every width -/
theorem get_and (nan : NanChoice) (w i : Nat) (x y : BitVec 128) :
    get w i (bin nan .and x y) = get w i x &&& get w i y := by
  simp only [get_eq, bin_eq, binImpl]; apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [getLsbD_lane _ _ _ _ hk, BitVec.getLsbD_and]
theorem get_or (nan : NanChoice) (w i : Nat) (x y : BitVec 128) :
    get w i (bin nan .or x y) = get w i x ||| get w i y := by
  simp only [get_eq, bin_eq, binImpl]; apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [getLsbD_lane _ _ _ _ hk, BitVec.getLsbD_or]
theorem get_xor (nan : NanChoice) (w i : Nat) (x y : BitVec 128) :
    get w i (bin nan .xor x y) = get w i x ^^^ get w i y := by
  simp only [get_eq, bin_eq, binImpl]; apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [getLsbD_lane _ _ _ _ hk, BitVec.getLsbD_xor]

theorem get_splat (w i : Nat) (v : BitVec w) (h : (i + 1) * w ≤ 128) : get w i (splat w v) = v := by
  rcases Nat.eq_zero_or_pos w with h0 | hw
  · subst h0; exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_of_zero_length rfl, BitVec.toNat_of_zero_length rfl])
  · simp only [get_eq, splat_eq, splatImpl]
    exact lane_build _ _ _ _ ((Nat.le_div_iff_mul_le hw).2 h) (Nat.mul_div_le _ _)

theorem get_zero (w i : Nat) : get w i 0#128 = 0#w := by
  simp only [get_eq]; apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [getLsbD_lane _ _ _ _ hk, BitVec.getLsbD_zero]

/-- A shuffle that moves whole 32-bit lanes: if bytes `4·i … 4·i+3` of the selection are the
    bytes of lane `j` of the first operand, lane `i` of the result is lane `j`. -/
theorem get_shuffle32 (nan : NanChoice) (ls : List Nat) (x y : BitVec 128) (i j : Nat) (hi : i < 4) (hj : j < 4)
    (h : ∀ k, k < 4 → ls[4 * i + k]? = some (4 * j + k)) :
    get 32 i (bin nan (.shuffle ls) x y) = get 32 j x := by
  simp only [get_eq, bin_eq, binImpl]
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  rw [getLsbD_lane _ _ _ _ hk, getLsbD_lane _ _ _ _ hk, getLsbD_ofLanes 8 (by omega) _ _ (by omega)]
  have e1 : (i * 32 + k) / 8 = 4 * i + k / 8 := by omega
  have e2 : (i * 32 + k) % 8 = k % 8 := by omega
  rw [e1, e2, List.getElem?_map, h (k / 8) (by omega)]
  simp only [Option.map_some, show 4 * j + k / 8 < 16 by omega, ite_true]
  rw [getLsbD_lane _ _ _ _ (Nat.mod_lt _ (by omega))]
  congr 1
  omega

end V128

/-! ### vectors and memory -/

namespace Mem

theorem readLE_testBit (b : ByteArray) : ∀ (n ea k : Nat),
    (readLE b ea n).testBit k = (decide (k < 8 * n) && ((b.get! (ea + k / 8)).toNat).testBit (k % 8))
  | 0, ea, k => by simp [readLE]
  | n + 1, ea, k => by
    have hb : (b.get! ea).toNat < 2 ^ 8 := (b.get! ea).toNat_lt
    rw [readLE, Nat.add_comm, show (256 : Nat) = 2 ^ 8 from rfl, Nat.testBit_two_pow_mul_add _ hb]
    by_cases h : k < 8
    · rw [ite_eq_left h, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]
      simp [show k < 8 * (n + 1) by omega]
    · rw [ite_eq_right h, readLE_testBit b n (ea + 1) (k - 8)]
      have e1 : ea + 1 + (k - 8) / 8 = ea + k / 8 := by omega
      have e2 : (k - 8) % 8 = k % 8 := by omega
      rw [e1, e2]
      congr 1
      exact decide_eq_decide.mpr (by omega)

/-- lane `i` of `n` bytes of a loaded vector is a read of `n` bytes -/
theorem get_read128 (m : Mem) (a n i : Nat) (h : (i + 1) * n ≤ 16) :
    V128.get (8 * n) i (m.read128 a) = BitVec.ofNat (8 * n) (m.readN (a + i * n) n) := by
  simp only [V128.get_eq]
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  rw [Nat.succ_mul] at h
  have e0 : i * (8 * n) + k = 8 * (i * n) + k := by rw [Nat.mul_left_comm]
  rw [V128.getLsbD_lane _ _ _ _ hk, e0]
  simp only [read128, readN, BitVec.getLsbD_ofNat, readLE_testBit]
  have e1 : a + (8 * (i * n) + k) / 8 = a + i * n + k / 8 := by omega
  have e2 : (8 * (i * n) + k) % 8 = k % 8 := by omega
  rw [e1, e2]
  simp [hk, show 8 * (i * n) + k < 128 by omega, show 8 * (i * n) + k < 8 * 16 by omega]

/-- the four 32-bit lanes of a loaded vector -/
theorem get32_read128 (m : Mem) (a i : Nat) (h : i < 4) : V128.get 32 i (m.read128 a) = m.read32 (a + 4 * i) := by
  have := get_read128 m a 4 i (by omega)
  rw [Nat.mul_comm i 4] at this
  exact this
theorem get8_read128 (m : Mem) (a i : Nat) (h : i < 16) : V128.get 8 i (m.read128 a) = m.read8 (a + i) := by
  have := get_read128 m a 1 i (by omega)
  simp only [Nat.mul_one] at this
  exact this

/-- reading back part of a stored vector: `n` bytes at lane `i` -/
theorem readN_write128 (m : Mem) (a n i : Nat) (v : BitVec 128) (h : (i + 1) * n ≤ 16) (hb : a + 16 ≤ m.size) :
    BitVec.ofNat (8 * n) ((m.write128 a v).readN (a + i * n) n) = V128.get (8 * n) i v := by
  rw [← get_read128 _ _ _ _ h, read128_write128_same hb]
theorem read32_write128 (m : Mem) (a i : Nat) (v : BitVec 128) (h : i < 4) (hb : a + 16 ≤ m.size) :
    (m.write128 a v).read32 (a + 4 * i) = V128.get 32 i v := by
  rw [← get32_read128 _ _ _ h, read128_write128_same hb]
theorem read8_write128 (m : Mem) (a i : Nat) (v : BitVec 128) (h : i < 16) (hb : a + 16 ≤ m.size) :
    (m.write128 a v).read8 (a + i) = V128.get 8 i v := by
  rw [← get8_read128 _ _ _ h, read128_write128_same hb]

end Mem
end Wasm2Lean
