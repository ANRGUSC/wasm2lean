import CatArgvFinishMemory
import Showcase.WasiFrameWrites
open Wasm2Lean CatFirstAllocation CatArgvWarmIntegration CatArgvStringAllocation CatArgvFinishMemory
open Wasm2Lean.Wasi
namespace CatArgvReleaseMemory
set_option maxHeartbeats 100000
set_option linter.all false

/-- The three 16-byte allocated chunks are still live before either temporary free. -/
theorem before_free_chunk_headers (m : Mem) (fit : 1638352 ≤ m.size) :
    (beforeArgvFree m).load32 1624668 = some 19#32 ∧
    (beforeArgvFree m).load32 1624684 = some 19#32 ∧
    (beforeArgvFree m).load32 1624700 = some 19#32 := by
  have preserve (a : Nat) (lo : 1048364 ≤ a) (hi : a+4 ≤ 1624704) :=
    before_free_preserves_heap_word m a fit lo hi
  have after (q : Mem) (a b : Nat) (v : BitVec 32) (apart : a+4 ≤ b ∨ b+4 ≤ a) :=
    load32_after_write32_away q a b v apart
  have raw (q : Mem) (a b : Nat) (vs : List UInt8)
      (apart : a+4 ≤ b ∨ b + vs.length ≤ a) :=
    load32_after_away q a b vs apart
  constructor
  · rw [preserve _ (by decide) (by decide)]
    simp (disch := decide) only [withPayload, vectorBuilderReady, withVectorSlot, splitWarm16,
      withWrittenArgv, initialPair, splitSecond, splitFirst, BitVec.reduceAdd,
      BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.reduceAdd, after, raw]
    exact load32_written_exact _ _ _ (by
      simp only [topReady, coldBins, binBatch, prepare, Mem.size_write32, Mem.size_write64]; omega)
  · constructor
    · rw [preserve _ (by decide) (by decide)]
      simp (disch := decide) only [withPayload, vectorBuilderReady, withVectorSlot,
        splitWarm16, withWrittenArgv, initialPair, splitSecond,
        BitVec.reduceAdd, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.reduceAdd, after, raw]
      exact load32_written_exact _ _ _ (by
        simp only [splitFirst, topReady, coldBins, binBatch, prepare, Mem.size_write32, Mem.size_write64]; omega)
    · rw [preserve _ (by decide) (by decide)]
      simp (disch := decide) only [withPayload, vectorBuilderReady, withVectorSlot,
        splitWarm16, BitVec.reduceAdd, BitVec.toNat_ofNat,
        Nat.reducePow, Nat.reduceMod, Nat.reduceAdd, after]
      exact load32_written_exact _ _ _ (by simp only [Mem.size_write32, argv_size]; omega)

#print axioms before_free_chunk_headers
/-- The bit map remains clear up to the first actual temporary-pointer free. -/
theorem before_free_initial_bitmap (m : Mem) (fit : 1638352 ≤ m.size)
    (init : m.load32 1624160 = some 0#32) :
    (beforeArgvFree m).load32 1624160 = some 0#32 := by
  rw [before_free_preserves_heap_word _ _ fit (by decide) (by decide)]
  have keep (q : Mem) (a : Nat) (v : BitVec 32) (apart : 1624164 ≤ a) :=
    load32_after_write32_away q 1624160 a v (Or.inl apart)
  unfold withPayload splitWarm16
  simp (disch := decide) only [keep]
  rw [builder_preserves_bitmap _ _ (by decide) (by decide), init]

#print axioms before_free_initial_bitmap
/-- Canonical allocator initialization installs its lower bound and retains the absent victim chunk. -/
theorem before_free_allocator_bottom (m : Mem) (fit : 1638352 ≤ m.size)
    (initialVictim : m.load32 1624180 = some 0#32) :
    (beforeArgvFree m).load32 1624176 = some 1624656#32 ∧
    (beforeArgvFree m).load32 1624180 = some 0#32 := by
  have untouched (q : Mem) (a b : Nat) (v : BitVec 32)
      (apart : a+4 ≤ b ∨ b+4 ≤ a) :=
    load32_after_write32_away q a b v apart
  have unraw (q : Mem) (a b : Nat) (vs : List UInt8)
      (apart : a+4 ≤ b ∨ b + vs.length ≤ a) :=
    load32_after_away q a b vs apart
  have untouched64 (q : Mem) (a : Nat) (apart : a+4 ≤ 1624644) :
      (q.write64 1624644 18446744073709551615#64).load32 a = q.load32 a := by
    by_cases fits : a+4 ≤ q.size
    · rw [Mem.load32_eq_some (by simpa only [Mem.size_write64] using fits),
          Mem.load32_eq_some fits, Mem.read32_write64_disjoint (Or.inl apart)]
    · rw [Mem.load32_eq_none (by rw [Mem.size_write64]; omega), Mem.load32_eq_none (by omega)]
  constructor
  · rw [before_free_preserves_heap_word _ _ fit (by decide) (by decide)]
    simp (disch := decide) only [withPayload, vectorBuilderReady, withVectorSlot, splitWarm16,
      withWrittenArgv, initialPair, splitFirst, splitSecond, topReady, coldBins, binBatch, prepare,
      BitVec.reduceAdd, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.reduceAdd,
      untouched, unraw, untouched64]
    exact load32_written_exact _ _ _ (by simp only [Mem.size_write32, Mem.size_write64]; omega)
  · rw [before_free_preserves_heap_word _ _ fit (by decide) (by decide)]
    simp (disch := decide) only [withPayload, vectorBuilderReady, withVectorSlot, splitWarm16,
      withWrittenArgv, initialPair, splitFirst, splitSecond, topReady, coldBins, binBatch, prepare,
      BitVec.reduceAdd, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.reduceAdd,
      untouched, unraw, untouched64]
    exact initialVictim

#print axioms before_free_allocator_bottom
end CatArgvReleaseMemory
