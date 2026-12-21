/- Small memory lemmas for audited compiled stdin/frame stores. -/
import Showcase.WasiWordBridge
import Showcase.WasiStdinRecord

namespace Wasm2Lean.Wasi

theorem byte_store_matches (m : Mem) (addr : Nat) (v : BitVec 8)
    (fits : addr+1 ≤ m.size) :
    m.store8 addr v = some (writeBytes m addr [UInt8.ofNat v.toNat]) := by
  rw [Mem.store8_eq]
  simp only [Mem.store8Impl, fits, ↓reduceIte, Option.some.injEq, Mem.writeLE, writeBytes, writeBA]
  have h : v.toNat < 256 := v.isLt
  rw [Nat.mod_eq_of_lt h]

theorem cache_zero_matches (m : Mem) (addr : Nat) (fits : addr+8 ≤ m.size) :
    m.store64 addr 0#64 = some (writeBytes m addr (List.replicate 8 0)) := by
  rw [Mem.store64_eq]; simp only [Mem.store64Impl, fits, ↓reduceIte, Option.some.injEq]
  rfl

theorem load8_after_away (m : Mem) (a b : Nat) (xs : List UInt8)
    (apart : a < b ∨ b + xs.length ≤ a) :
    (writeBytes m b xs).load8 a = m.load8 a := by
  simp only [Mem.load8_eq, Mem.load8Impl, size_writeBytes, Mem.readLE,
    Nat.mul_zero, Nat.add_zero]
  change (if a+1 ≤ m.size then _ else none) = _
  have h : (writeBytes m b xs).bytes.get! a = m.bytes.get! a := get!_writeBA _ _ _ _ apart
  rw [h]

theorem load32_after_away (m : Mem) (a b : Nat) (xs : List UInt8)
    (apart : a+4 ≤ b ∨ b + xs.length ≤ a) :
    (writeBytes m b xs).load32 a = m.load32 a := by
  rw [Mem.load32_eq, Mem.load32_eq]
  simp only [Mem.load32Impl, size_writeBytes]
  change (if a+4 ≤ m.size then some (BitVec.ofNat 32 ((writeBytes m b xs).readN a 4)) else none) = _
  rw [readN_after_disjoint_write _ _ _ _ _ apart]
  rfl

theorem load64_after_away (m : Mem) (a b : Nat) (xs : List UInt8)
    (apart : a+8 ≤ b ∨ b + xs.length ≤ a) :
    (writeBytes m b xs).load64 a = m.load64 a := by
  rw [Mem.load64_eq, Mem.load64_eq]
  simp only [Mem.load64Impl, size_writeBytes]
  change (if a+8 ≤ m.size then some (BitVec.ofNat 64 ((writeBytes m b xs).readN a 8)) else none) = _
  rw [readN_after_disjoint_write _ _ _ _ _ apart]
  rfl

theorem load8_written (m : Mem) (a : Nat) (b : UInt8) (fits : a+1 ≤ m.size) :
    (writeBytes m a [b]).load8 a = some (BitVec.ofNat 8 b.toNat) := by
  simp only [Mem.load8_eq, Mem.load8Impl, size_writeBytes, fits, ↓reduceIte, Mem.readLE,
    Nat.mul_zero, Nat.add_zero]
  have h := get_written_byte m.bytes a [b] 0 (by exact fits) (by simp)
  have hb : (writeBytes m a [b]).bytes.get! a = b := by
    simpa [writeBytes] using h
  rw [hb]

theorem cache_zero_word (m : Mem) (a offset : Nat) (fits : a+8 ≤ m.size)
    (inside : offset+4 ≤ 8) :
    (writeBytes m a (List.replicate 8 0)).load32 (a+offset) = some 0#32 := by
  let xs : List UInt8 := List.replicate 8 0
  let w := writeBytes m a xs
  have fit' : a + xs.length ≤ m.bytes.size := by simpa [xs, Mem.size] using fits
  have getz : ∀ n, n < 8 → w.bytes.get! (a+n) = 0 := by
    intro n hn
    have ix : n < xs.length := by simpa [xs] using hn
    have z : xs[n] = 0 := by simpa only [xs, List.getElem_replicate]
    have := get_written_byte m.bytes a xs n fit' ix
    rw [z] at this
    simpa [w, writeBytes, xs] using this
  have fits' : a+offset+4 ≤ m.size := by omega
  have g0 := getz offset (by omega)
  have g1 : w.bytes.get! (a+offset+1) = 0 := by simpa [Nat.add_assoc] using getz (offset+1) (by omega)
  have g2 : w.bytes.get! (a+offset+1+1) = 0 := by simpa [Nat.add_assoc] using getz (offset+1+1) (by omega)
  have g3 : w.bytes.get! (a+offset+1+1+1) = 0 := by simpa [Nat.add_assoc] using getz (offset+1+1+1) (by omega)
  change w.load32 (a+offset) = some 0#32
  rw [Mem.load32_eq]
  have sw : w.size = m.size := size_writeBytes _ _ _
  simp [Mem.load32Impl, sw, fits', Mem.readLE, g0, g1, g2, g3]

#print axioms byte_store_matches
#print axioms cache_zero_matches
#print axioms load8_after_away
#print axioms load32_after_away
#print axioms load64_after_away
#print axioms load8_written
#print axioms cache_zero_word
end Wasm2Lean.Wasi
