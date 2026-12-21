/- The Rust String and Vec descriptors use adjacent little-endian words.
   Establish the exact relation to the emitted i64 loads and stores. -/
import Wasm2Lean.MemLemmas

open Wasm2Lean
namespace CatWordPairs
set_option maxHeartbeats 500000

def pair (lo hi : BitVec 32) := BitVec.ofNat 64 (lo.toNat + 4294967296 * hi.toNat)

theorem read_pair (m : Mem) (a : Nat) :
    m.read64 a = pair (m.read32 a) (m.read32 (a+4)) := by
  have h (p : Nat) : (m.read32 p).toNat = m.readN p 4 :=
    Nat.mod_eq_of_lt (m.readN_lt p 4)
  unfold pair
  rw [h, h]
  unfold Mem.read64
  apply congrArg (BitVec.ofNat 64)
  simp only [Mem.readN, Mem.readLE, Nat.add_assoc, Nat.reduceAdd]
  omega

theorem load_pair (m : Mem) (a : Nat) (lo hi : BitVec 32)
    (l : m.load32 a = some lo) (h : m.load32 (a+4) = some hi) :
    m.load64 a = some (pair lo hi) := by
  obtain ⟨_, rfl⟩ := Mem.load32_eq_some_iff.mp l
  obtain ⟨fit, rfl⟩ := Mem.load32_eq_some_iff.mp h
  rw [Mem.load64_eq_some (by omega), read_pair]

theorem split_pair {m : Mem} {a : Nat} {lo hi : BitVec 32}
    (h : m.load64 a = some (pair lo hi)) :
    m.load32 a = some lo ∧ m.load32 (a+4) = some hi := by
  have bound (x y : BitVec 32) : (pair x y).toNat = x.toNat + 4294967296 * y.toNat := by
    have hx := x.isLt
    have hy := y.isLt
    unfold pair
    exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨fit, e⟩ := Mem.load64_eq_some_iff.mp h
  rw [read_pair] at e
  have t := congrArg BitVec.toNat e
  rw [bound, bound] at t
  rw [Mem.load32_eq_some (by omega), Mem.load32_eq_some (by omega)]
  constructor <;> congr 1 <;> apply BitVec.eq_of_toNat_eq <;> omega

theorem long_written (m : Mem) (a : Nat) (v : BitVec 64) (fit : a+8 ≤ m.size) :
    (m.write64 a v).load64 a = some v := by
  rw [Mem.load64_eq_some (by rw [Mem.size_write64]; exact fit), Mem.read64_write64_same fit]

theorem word_long_away (m : Mem) (a b : Nat) (v : BitVec 64)
    (apart : a+4 ≤ b ∨ b+8 ≤ a) : (m.write64 b v).load32 a = m.load32 a := by
  by_cases fits : a+4 ≤ m.size
  · rw [Mem.load32_eq_some (by rw [Mem.size_write64]; exact fits),
        Mem.load32_eq_some fits, Mem.read32_write64_disjoint apart]
  · rw [Mem.load32_eq_none (by rw [Mem.size_write64]; omega), Mem.load32_eq_none (by omega)]

theorem word_byte_away (m : Mem) (a b : Nat) (v : BitVec 8)
    (apart : a+4 ≤ b ∨ b+1 ≤ a) : (m.write8 b v).load32 a = m.load32 a := by
  by_cases fits : a+4 ≤ m.size
  · rw [Mem.load32_eq_some (by rw [Mem.size_write8]; exact fits),
        Mem.load32_eq_some fits, Mem.read32_write8_disjoint apart]
  · rw [Mem.load32_eq_none (by rw [Mem.size_write8]; omega), Mem.load32_eq_none (by omega)]

#print axioms read_pair
#print axioms load_pair
#print axioms split_pair
end CatWordPairs
