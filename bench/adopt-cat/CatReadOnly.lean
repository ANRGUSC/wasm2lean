/- All concrete argv and allocator operations leave the first data segment
   unchanged. This covers both the selector word and the "cat" literal. -/
import CatArgvStartup

open Wasm2Lean Wasi CatStartupPrefix CatThreadBootstrap CatMainFirstStep CatArgvFirstStep
open CatArgvColdIntegration CatFirstAllocation CatArgvWarmIntegration CatArgvStringAllocation
open CatArgvFinishMemory CatArgvRelease CatArgvReturnAllocate CatArgvReturnDrop
open CatArgvHeapState CatArgvStartup CatMainArgAllocate
namespace CatReadOnly
set_option maxRecDepth 30000
set_option maxHeartbeats 260000
set_option pp.maxSteps 1000
set_option Elab.async false

/-- The complete first data segment, the initial locale sentinel, and
    the locale flag and exit status that are zero at initialization. -/
def region (a : Nat) : Prop :=
  1048576 ≤ a ∧ a < 1623972 ∧ (a < 1623402 ∨ 1623652 ≤ a ∧ a < 1623656 ∨ 1623952 ≤ a)

private abbrev apart (a n : Nat) : Prop :=
  a+n ≤ 1048576 ∨ 1623402 ≤ a ∧ a+n ≤ 1623652 ∨
  1623656 ≤ a ∧ a+n ≤ 1623952 ∨ 1623972 ≤ a

private theorem byteAway {i : Nat} (hi : region i) (m : Mem) (a : Nat) (v : BitVec 8)
    (far : apart a 1) : (m.write8 a v).byte i = m.byte i := by
  unfold region at hi
  unfold apart at far
  exact Mem.byte_write8_of_disjoint (by omega)

private theorem wordAway {i : Nat} (hi : region i) (m : Mem) (a : Nat) (v : BitVec 32)
    (far : apart a 4) : (m.write32 a v).byte i = m.byte i := by
  unfold region at hi
  unfold apart at far
  exact Mem.byte_write32_of_disjoint (by omega)

private theorem longAway {i : Nat} (hi : region i) (m : Mem) (a : Nat) (v : BitVec 64)
    (far : apart a 8) : (m.write64 a v).byte i = m.byte i := by
  unfold region at hi
  unfold apart at far
  exact Mem.byte_write64_of_disjoint (by omega)

private theorem bytesAway {i : Nat} (hi : region i) (m : Mem) (a : Nat) (vs : List UInt8)
    (far : apart a vs.length) : (writeBytes m a vs).byte i = m.byte i := by
  unfold region at hi
  unfold apart at far
  exact byte_writeBytes m a vs i (by omega)

private theorem preamble (stdin : List UInt8) (i : Nat) (hi : region i) :
    (readyMalloc stdin).byte i = (Coreutils.module.initStore (catInitial stdin)).mem.byte i := by
  simp (disch := decide) only [readyMalloc, preparedArgv, readyMain, lengths, oncePrepared,
    argsCallback, mainThreadMem, initAlloc, initGuarded, oneStore, word, bytesAway hi]

private theorem payload (m : Mem) (i : Nat) (hi : region i) :
    (withPayload m).byte i = m.byte i := by
  simp (disch := decide) only [withPayload, vectorBuilderReady, withVectorSlot, withWrittenArgv,
    initialPair, splitWarm16, splitSecond, splitFirst, topReady, coldBins, binBatch, prepare,
    wordAway hi, longAway hi, bytesAway hi]

private theorem afterCopy (m : Mem) (z : Fresh m) (i : Nat) (hi : region i) :
    (copiedArgvString m).byte i = m.byte i := by
  have fit := z.fit
  have lt := hi.2
  rw [copiedArgvString, Mem.byte_copied _ _ _ _ _ (by rw [with_payload_size]; omega)
    (by rw [with_payload_size]; omega), ite_eq_right (by omega), payload m i hi]

private theorem publish (m : Mem) (z : Fresh m) (i : Nat) (hi : region i) :
    (published m).byte i = m.byte i := by
  simp (disch := decide) only [published, savePair, saveCount, returned, counted, dropped,
    releasedOldVector, filled, allocated, exactReturnVectorHeap, second, releasedArgvTemp,
    first, releasedPointers, beforeArgvFree, wordAway hi, longAway hi, byteAway hi]
  exact afterCopy m z i hi

private theorem copyThree (m : Mem) (hs : 1624720 + 3 ≤ m.size) :
    Mem.EqOn (fun i => i < 1624672 ∨ 1624675 ≤ i) m (m.copied 1624672 1624720 3) := by
  have hd : 1624672 + 3 ≤ m.size := by omega
  refine ⟨Mem.size_copied m 1624672 1624720 3 hs hd,
    Mem.maxPages_copied m 1624672 1624720 3, ?_⟩
  intro i hi
  rw [Mem.byte_copied m 1624672 1624720 3 i hs hd, ite_eq_right (by omega)]

theorem copyFrame (m : Mem) (z : Fresh m) :
    Mem.EqOn (fun i => i < 1624672 ∨ 1624675 ≤ i)
      (splitReusedArgv (published m)) (copiedName m) := by
  have fit := z.fit
  have hs : 1624720 + 3 ≤ (splitReusedArgv (published m)).size := by
    simp only [splitReusedArgv, Mem.size_write32, published_size m z]
    omega
  exact copyThree (splitReusedArgv (published m)) hs

theorem copied (stdin : List UInt8) :
    Mem.EqOn region (Coreutils.module.initStore (catInitial stdin)).mem
      (copiedName (readyMalloc stdin)) := by
  have z := fresh stdin
  have eq := copyFrame _ z
  constructor
  · rw [eq.size]
    simp only [splitReusedArgv, Mem.size_write32, published_size _ z, ready_malloc_size,
      init_memory_size, CatInitialMachine.exact_mem_pages]
    rfl
  · simp only [copiedName, splitReusedArgv, published, savePair, saveCount, returned, counted,
      dropped, releasedOldVector, filled, allocated, exactReturnVectorHeap, second, releasedArgvTemp,
      first, releasedPointers, beforeArgvFree, copiedArgvString, withPayload, vectorBuilderReady,
      withVectorSlot, withWrittenArgv, initialPair, splitWarm16, splitSecond, splitFirst, topReady,
      coldBins, binBatch, prepare, readyMalloc, preparedArgv, readyMain, lengths, oncePrepared,
      argsCallback, mainThreadMem, initAlloc, initGuarded, oneStore, word, Mem.maxPages_copied,
      Mem.maxPages_write8, Mem.maxPages_write32, Mem.maxPages_write64, maxPages_writeBytes]
  · intro i hi
    have lt := hi.2
    rw [eq.byte i (Or.inl (by omega))]
    simp (disch := decide) only [splitReusedArgv, wordAway hi]
    rw [publish _ z i hi, preamble stdin i hi]

#print axioms copied
end CatReadOnly
