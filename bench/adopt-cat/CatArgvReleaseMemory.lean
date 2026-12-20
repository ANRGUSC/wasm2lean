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
end CatArgvReleaseMemory
