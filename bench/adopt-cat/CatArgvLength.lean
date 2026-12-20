/- Snapshot-free exact strlen for aligned canonical argv0. -/
import Coreutils

import Showcase.WasiFrameWrites
open Wasm2Lean
namespace CatArgvLength
set_option maxRecDepth 100000
set_option maxHeartbeats 250000
set_option linter.all false
attribute [local irreducible] Coreutils.f810.n3 Coreutils.f810.n5 Coreutils.f810.n6 Coreutils.f810.n7

theorem length_of_cat {σ : Type} (host : Host σ) (fuel : Nat) (m : Mem)
    (w : World σ) (g0 g1 : BitVec 32)
    (word : m.load32 1624688 = some 7627107#32)
    (b0 : m.load8 1624688 = some 99#8) (b1 : m.load8 1624689 = some 97#8)
    (b2 : m.load8 1624690 = some 116#8) (b3 : m.load8 1624691 = some 0#8) :
    Coreutils.f810 host (fuel+5) m w g0 g1 1624688#32 =
    .ok [.i32 3#32] ⟨m, [.i32 g0, .i32 g1], w⟩ := by
  change Coreutils.f810 host ((fuel+4)+1) m w g0 g1 1624688#32 = _
  rw [Coreutils.f810.eq_succ, Coreutils.f810.n0.eq]
  simp only [I32.ofBool, I32.isZero_eq, BitVec.reduceAnd, BitVec.reduceBEq, Bool.cond_true, Bool.cond_false]
  rw [Coreutils.f810.n1.eq, Coreutils.f810.n3.eq_succ]
  simp only [I32.ofBool, I32.isZero_eq, BitVec.reduceAdd, BitVec.reduceSub, BitVec.reduceAnd, BitVec.reduceOr,
    BitVec.reduceBEq, Bool.cond_true, Bool.cond_false, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
    Nat.add_zero, word, optK]
  rw [Coreutils.f810.n5.eq, Coreutils.f810.n6.eq_succ]
  simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.add_zero, b0, optK,
    show BitVec.setWidth 32 99#8 = 99#32 from rfl, BitVec.reduceAdd,
    I32.isZero_eq, BitVec.reduceBEq, Bool.cond_false]
  rw [Coreutils.f810.n6.eq_succ]
  simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.add_zero, b1, optK,
    show BitVec.setWidth 32 97#8 = 97#32 from rfl, BitVec.reduceAdd,
    I32.isZero_eq, BitVec.reduceBEq, Bool.cond_false]
  rw [Coreutils.f810.n6.eq_succ]
  simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.add_zero, b2, optK,
    show BitVec.setWidth 32 116#8 = 116#32 from rfl, BitVec.reduceAdd,
    I32.isZero_eq, BitVec.reduceBEq, Bool.cond_false]
  rw [Coreutils.f810.n6.eq_succ]
  simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.add_zero, b3, optK,
    show BitVec.setWidth 32 0#8 = 0#32 from rfl, BitVec.reduceAdd,
    I32.isZero_eq, BitVec.reduceBEq, Bool.cond_true, Coreutils.f810.n7.eq, Coreutils.f810.n4.eq,
    BitVec.reduceSub]

#print axioms length_of_cat

/-- A buffer filled by the exact modeled args_get, at the address from the
second real allocation, supplies every word and byte read by compiled strlen. -/
theorem length_after_canonical_argv_write {σ : Type} (host : Host σ) (fuel : Nat)
    (m : Mem) (w : World σ) (g0 g1 : BitVec 32) (fit : 1624692 ≤ m.size) :
    let b := Wasi.writeBytes m 1624688 [99,97,116,0]
    Coreutils.f810 host (fuel+5) b w g0 g1 1624688#32 =
    .ok [.i32 3#32] ⟨b, [.i32 g0, .i32 g1], w⟩ := by
  let b := Wasi.writeBytes m 1624688 [99,97,116,0]
  have word : b.load32 1624688 = some 7627107#32 :=
    Wasi.load_written_word m 1624688 7627107#32 fit
  have byte (i : Nat) (hi : i < 4) :
      b.load8 (1624688+i) = some
        (BitVec.ofNat 8 ([99,97,116,0] : List UInt8)[i].toNat) := by
    have fits : 1624688+i+1 ≤ b.size := by
      dsimp only [b]; rw [Wasi.size_writeBytes]; omega
    simp only [Mem.load8_eq, Mem.load8Impl, fits, ↓reduceIte, Mem.readLE, Nat.mul_zero, Nat.add_zero]
    have proof := Wasi.get_written_byte m.bytes 1624688 [99,97,116,0] i fit hi
    rw [show b.bytes.get! (1624688+i) = ([99,97,116,0] : List UInt8)[i] from proof]
  exact length_of_cat _ _ _ _ _ _ word
    (byte 0 (by decide)) (byte 1 (by decide)) (byte 2 (by decide)) (byte 3 (by decide))

#print axioms length_after_canonical_argv_write
end CatArgvLength
