/- Tie the host's byte-oriented WASI writes to the guest's load32. -/
import Showcase.WasiMemoryBridge

namespace Wasm2Lean.Wasi

theorem read_written_word (m : Mem) (addr : Nat) (v : BitVec 32)
    (fits : addr + 4 ≤ m.size) :
    (writeBytes m addr (le 4 v.toNat)).readN addr 4 = v.toNat := by
  let b := writeBytes m addr (le 4 v.toNat)
  have fit : addr + (le 4 v.toNat).length ≤ m.bytes.size := by
    simpa [le, Mem.size] using fits
  have h0 : b.bytes.get! addr = UInt8.ofNat (v.toNat % 256) := by
    simpa [b, writeBytes, le] using get_written_byte m.bytes addr (le 4 v.toNat) 0 fit (by simp [le])
  have h1 : b.bytes.get! (addr+1) = UInt8.ofNat (v.toNat / 256 % 256) := by
    simpa [b, writeBytes, le] using get_written_byte m.bytes addr (le 4 v.toNat) 1 fit (by simp [le])
  have h2 : b.bytes.get! (addr+1+1) = UInt8.ofNat (v.toNat / 65536 % 256) := by
    simpa [b, writeBytes, le, Nat.add_assoc] using get_written_byte m.bytes addr (le 4 v.toNat) 2 fit (by simp [le])
  have h3 : b.bytes.get! (addr+1+1+1) = UInt8.ofNat (v.toNat / 16777216 % 256) := by
    simpa [b, writeBytes, le, Nat.add_assoc] using get_written_byte m.bytes addr (le 4 v.toNat) 3 fit (by simp [le])
  change Mem.readLE b.bytes addr 4 = v.toNat
  simp only [Mem.readLE, h0, h1, h2, h3, UInt8.toNat_ofNat', Nat.reducePow, Nat.mod_mod, Nat.mul_zero, Nat.add_zero]
  have vb := v.isLt
  omega

theorem load_written_word (m : Mem) (addr : Nat) (v : BitVec 32)
    (fits : addr + 4 ≤ m.size) :
    (writeBytes m addr (le 4 v.toNat)).load32 addr = some v := by
  rw [Mem.load32_eq]
  simp only [Mem.load32Impl, size_writeBytes, fits, ↓reduceIte, Option.some.injEq]
  change BitVec.ofNat 32 ((writeBytes m addr (le 4 v.toNat)).readN addr 4) = v
  rw [read_written_word _ _ _ fits]
  simp

theorem readN_after_disjoint_write (m : Mem) (a n b : Nat) (xs : List UInt8)
    (apart : a + n ≤ b ∨ b + xs.length ≤ a) :
    (writeBytes m b xs).readN a n = m.readN a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    change _ + 256 * (writeBytes m b xs).readN (a+1) n = _ + 256 * m.readN (a+1) n
    rw [ih _ (by omega)]
    rw [show (writeBytes m b xs).bytes.get! a = m.bytes.get! a from get!_writeBA _ _ _ _ (by omega)]

/-- A length store followed by a pointer store constructs the single descriptor
    used by the compiled POSIX read and write shims. -/
theorem single_iovec_after_two_words (m : Mem) (a : Nat) (ptr len : BitVec 32)
    (fits : a + 8 ≤ m.size) :
    let dm := writeBytes (writeBytes m (a+4) (le 4 len.toNat)) a (le 4 ptr.toNat)
    iovecs dm a 1 = [(ptr.toNat, len.toNat)] := by
  dsimp only [iovecs]
  change [((writeBytes (writeBytes m (a+4) (le 4 len.toNat)) a (le 4 ptr.toNat)).readN a 4,
    (writeBytes (writeBytes m (a+4) (le 4 len.toNat)) a (le 4 ptr.toNat)).readN (a+4) 4)] = _
  rw [read_written_word _ _ _ (by simp only [size_writeBytes]; omega),
      readN_after_disjoint_write _ _ _ _ _ (Or.inr (by simp [le])),
      read_written_word _ _ _ (by omega)]

theorem stored_word_matches_host (m : Mem) (addr : Nat) (v : BitVec 32)
    (fits : addr + 4 ≤ m.size) :
    m.store32 addr v = some (writeBytes m addr (le 4 v.toNat)) := by
  rw [Mem.store32_eq]
  unfold Mem.store32Impl
  simp only [fits, ↓reduceIte, Option.some.injEq]
  change ({ bytes := Mem.writeLE m.bytes addr 4 v.toNat, maxPages := m.maxPages } : Mem) =
    { bytes := writeBA m.bytes addr (le 4 v.toNat), maxPages := m.maxPages }
  have h : le 4 v.toNat =
    [UInt8.ofNat (v.toNat % 256), UInt8.ofNat (v.toNat / 256 % 256),
      UInt8.ofNat (v.toNat / 65536 % 256), UInt8.ofNat (v.toNat / 16777216 % 256)] := by
    change [UInt8.ofNat (v.toNat / 1 % 256), UInt8.ofNat (v.toNat / 256 % 256),
      UInt8.ofNat (v.toNat / 65536 % 256), UInt8.ofNat (v.toNat / 16777216 % 256)] = _
    simp
  rw [h]
  simp only [Mem.writeLE, writeBA, Nat.div_div_eq_div_mul, Nat.reduceMul]

#print axioms load_written_word
#print axioms stored_word_matches_host
#print axioms single_iovec_after_two_words

end Wasm2Lean.Wasi
