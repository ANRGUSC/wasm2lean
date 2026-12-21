import Wasm2Lean
open Wasm2Lean
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
namespace RecursiveRank

theorem through_call {σ : Type} {rt gt : List ValType} {r : FRes σ}
    {k : Tuple rt → Mem → Tuple gt → World σ → FRes σ}
    (hr : r ≠ .oof) (hk : ∀ v m g w, k v m g w ≠ .oof) :
    callRetK rt gt r k .trap .exit .oof .invalid .unsupported ≠ .oof := by
  cases r with
  | ok vs st =>
    simp only [callRetK]
    split
    · apply hk
    · nofun
  | oof => contradiction
  | _ => simp [callRetK]

theorem lex_left {x y z : BitVec 32} (hx : ¬ x = 0#32) :
    (x - 1#32).toNat * 4294967296 + z.toNat < x.toNat * 4294967296 + y.toNat := by
  rw [BitVec.toNat_eq] at hx
  change ¬ x.toNat = 0 at hx
  have h : 1 ≤ x.toNat := by omega
  rw [BitVec.toNat_sub_of_le (show 1#32 ≤ x from h)]
  change (x.toNat - 1) * 4294967296 + z.toNat < x.toNat * 4294967296 + y.toNat
  have l := Nat.add_lt_add_left (show z.toNat < 4294967296 from z.isLt)
    ((x.toNat - 1) * 4294967296)
  rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel h] at l
  exact Nat.lt_of_lt_of_le l (Nat.le_add_right _ _)

theorem lex_right {x y : BitVec 32} (hy : ¬ y = 0#32) :
    x.toNat * 4294967296 + (y - 1#32).toNat < x.toNat * 4294967296 + y.toNat := by
  rw [BitVec.toNat_eq] at hy
  change ¬ y.toNat = 0 at hy
  have h : 1 ≤ y.toNat := by omega
  rw [BitVec.toNat_sub_of_le (show 1#32 ≤ y from h)]
  exact Nat.add_lt_add_left (Nat.sub_lt h (show 0 < 1 from Nat.zero_lt_one)) _

theorem rem_down {x y : BitVec 32} (hy : ¬ y = 0#32) :
    (x % y).toNat < y.toNat := by
  rw [BitVec.toNat_umod]
  rw [BitVec.toNat_eq] at hy
  change ¬y.toNat = 0 at hy
  exact Nat.mod_lt _ (by omega)

theorem signed_down {x k : BitVec 32} (h : ¬ x.slt 2#32 = true)
    (hk : 1 ≤ k.toNat ∧ k.toNat ≤ 2) :
    (x - k).toNat < x.toNat := by
  have h2 : 2 ≤ x.toNat := by
    rw [BitVec.slt_iff_toInt_lt] at h
    change ¬ x.toInt < 2 at h
    rw [BitVec.toInt_eq_toNat_bmod] at h
    by_cases hh : x.toNat < 2
    · rw [Int.bmod_eq_of_le (by omega) (by omega)] at h
      omega
    · omega
  rw [BitVec.toNat_sub_of_le (show k ≤ x from Nat.le_trans hk.2 h2)]
  omega
end RecursiveRank
