/- Bridge the exact Rust stdin success record into the compiled caller. -/
import Showcase.WasiWordBridge

namespace Wasm2Lean.Wasi

def stdinSuccessWord (n : BitVec 32) : BitVec 64 :=
  I64.shl (BitVec.setWidth 64 n) 32#64 ||| 255#64

theorem stdinSuccessWordNat (n : BitVec 32) :
    (stdinSuccessWord n).toNat = 255 + 4294967296 * n.toNat := by
  change (((BitVec.setWidth 64 n <<< (32 : Nat)) ||| 255#64).toNat) = _
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth_of_le (by decide)]
  simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  have fit : n.toNat <<< 32 < 18446744073709551616 := by
    rw [Nat.shiftLeft_eq]
    have hb := n.isLt
    omega
  rw [Nat.mod_eq_of_lt fit, ← Nat.shiftLeft_add_eq_or_of_lt (by decide : 255 < 2^32), Nat.shiftLeft_eq]
  omega

/-- The compiled 64-bit record store agrees with a four-byte tag field
    followed by the little-endian count. -/
theorem stdin_record_store (m : Mem) (addr : Nat) (n : BitVec 32)
    (fits : addr + 8 ≤ m.size) :
    m.store64 addr (stdinSuccessWord n) =
      some (writeBytes (writeBytes m addr [255,0,0,0]) (addr+4) (le 4 n.toNat)) := by
  rw [Mem.store64_eq]
  simp only [Mem.store64Impl, fits, ↓reduceIte, Option.some.injEq, stdinSuccessWordNat]
  let w := writeBytes m addr [255,0,0,0]
  have fits4 : addr+4+4 ≤ w.size := by simp only [w, size_writeBytes]; omega
  have tail := stored_word_matches_host w (addr+4) n fits4
  rw [Mem.store32_eq] at tail
  simp only [Mem.store32Impl, fits4, ↓reduceIte, Option.some.injEq] at tail
  rw [← tail]
  have h0 : (255 + 4294967296 * n.toNat) % 256 = 255 := by omega
  have h1 : (255 + 4294967296 * n.toNat) / 256 % 256 = 0 := by omega
  have h2 : (255 + 4294967296 * n.toNat) / 65536 % 256 = 0 := by omega
  have h3 : (255 + 4294967296 * n.toNat) / 16777216 % 256 = 0 := by omega
  have h4 : (255 + 4294967296 * n.toNat) / 4294967296 = n.toNat := by omega
  simp only [w, writeBytes, writeBA, Mem.writeLE, Nat.div_div_eq_div_mul,
    Nat.reduceMul, h0, h1, h2, h3, h4, Nat.add_assoc, Nat.reduceAdd]
  rfl

theorem stdin_record_load_tag (m : Mem) (addr : Nat) (n : BitVec 32)
    (fits : addr+8 ≤ m.size) :
    (writeBytes (writeBytes m addr [255,0,0,0]) (addr+4) (le 4 n.toNat)).load8 addr = some 255#8 := by
  rw [Mem.load8_eq]
  have fit : addr+1 ≤ m.size := by omega
  simp only [Mem.load8Impl, size_writeBytes, fit, ↓reduceIte, Mem.readLE,
    Nat.mul_zero, Nat.add_zero, Option.some.injEq]
  have front := get_written_byte m.bytes addr [255,0,0,0] 0 (by simpa [Mem.size] using (show addr+4 ≤ m.size by omega)) (by decide)
  change BitVec.ofNat 8 ((writeBA (writeBA m.bytes addr [255,0,0,0]) (addr+4) (le 4 n.toNat)).get! addr).toNat = 255#8
  rw [get!_writeBA _ _ _ _ (Or.inl (by omega))]
  have hb : (writeBA m.bytes addr [255,0,0,0]).get! addr = 255 := by simpa only [Nat.add_zero, List.getElem_cons_zero] using front
  rw [hb]
  decide

theorem stdin_record_load_count (m : Mem) (addr : Nat) (n : BitVec 32)
    (fits : addr+8 ≤ m.size) :
    (writeBytes (writeBytes m addr [255,0,0,0]) (addr+4) (le 4 n.toNat)).load32 (addr+4) = some n :=
  load_written_word _ _ _ (by simp only [size_writeBytes]; omega)

#print axioms stdinSuccessWordNat
#print axioms stdin_record_store
#print axioms stdin_record_load_tag
#print axioms stdin_record_load_count
end Wasm2Lean.Wasi
