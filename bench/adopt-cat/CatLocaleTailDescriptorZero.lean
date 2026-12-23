/- Exact startup preservation for the locale tail lock and sentinel words. -/
import CatFound
import CatZeroFound
import CatReadOnly

open Wasm2Lean Wasi CatStartupPrefix CatThreadBootstrap CatMainFirstStep CatArgvFirstStep
open CatArgvColdIntegration CatFirstAllocation CatArgvWarmIntegration CatArgvStringAllocation
open CatArgvFinishMemory CatArgvRelease CatArgvReturnAllocate CatArgvReturnDrop
open CatArgvHeapState CatArgvStartup CatMainArgAllocate
namespace CatLocaleTailDescriptorZero
set_option maxRecDepth 30000
set_option maxHeartbeats 260000
set_option pp.maxSteps 1000
set_option Elab.async false

def region (a : Nat) : Prop := (1048293 ≤ a ∧ a < 1048296) ∨ (1048304 ≤ a ∧ a < 1048324) ∨ (1048364 ≤ a ∧ a < 1048372)
private abbrev apart (a n : Nat) : Prop := a+n ≤ 1048293 ∨ (1048296 ≤ a ∧ a+n ≤ 1048304) ∨ (1048324 ≤ a ∧ a+n ≤ 1048364) ∨ 1048372 ≤ a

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

private theorem payload (m : Mem) (i : Nat) (hi : region i) :
    (withPayload m).byte i = m.byte i := by
  simp (disch := decide) only [withPayload, vectorBuilderReady, withVectorSlot, withWrittenArgv,
    initialPair, splitWarm16, splitSecond, splitFirst, topReady, coldBins, binBatch, prepare,
    wordAway hi, longAway hi, bytesAway hi]

private theorem afterCopy (m : Mem) (z : Fresh m) (i : Nat) (hi : region i) :
    (copiedArgvString m).byte i = m.byte i := by
  have fit := z.fit
  have lt : i < 1048372 := by unfold region at hi; omega
  rw [copiedArgvString, Mem.byte_copied _ _ _ _ _ (by rw [with_payload_size]; omega)
    (by rw [with_payload_size]; omega), ite_eq_right (by omega), payload m i hi]

private theorem publish (m : Mem) (z : Fresh m) (i : Nat) (hi : region i) :
    (published m).byte i = m.byte i := by
  simp (disch := decide) only [published, savePair, saveCount, returned, counted, dropped,
    releasedOldVector, filled, allocated, exactReturnVectorHeap, second, releasedArgvTemp,
    first, releasedPointers, beforeArgvFree, wordAway hi, longAway hi, byteAway hi]
  exact afterCopy m z i hi

theorem copied (stdin : List UInt8) :
    Mem.EqOn region (readyMalloc stdin)
      (copiedName (readyMalloc stdin)) := by
  have z := fresh stdin
  have eq := CatReadOnly.copyFrame _ z
  constructor
  · rw [eq.size]
    simp only [splitReusedArgv, Mem.size_write32, published_size _ z]
  · simp only [copiedName, splitReusedArgv, published, savePair, saveCount, returned, counted,
      dropped, releasedOldVector, filled, allocated, exactReturnVectorHeap, second, releasedArgvTemp,
      first, releasedPointers, beforeArgvFree, copiedArgvString, withPayload, vectorBuilderReady,
      withVectorSlot, withWrittenArgv, initialPair, splitWarm16, splitSecond, splitFirst, topReady,
      coldBins, binBatch, prepare, Mem.maxPages_copied,
      Mem.maxPages_write8, Mem.maxPages_write32, Mem.maxPages_write64, maxPages_writeBytes]
  · intro i hi
    have lt : i < 1048372 := by unfold region at hi; omega
    rw [eq.byte i (Or.inl (by omega))]
    simp (disch := decide) only [splitReusedArgv, wordAway hi]
    rw [publish _ z i hi]

private abbrev zeroApart (a n : Nat) : Prop := a+n ≤ 1048293 ∨ (1048296 ≤ a ∧ a+n ≤ 1048304) ∨ (1048324 ≤ a ∧ a+n ≤ 1048368) ∨ 1048372 ≤ a
private theorem zeroAway {i : Nat} (hi : region i) (h0 : i < 1048364 ∨ 1048368 ≤ i)
    (m : Mem) (a : Nat) (vs : List UInt8) (far : zeroApart a vs.length) :
    (writeBytes m a vs).byte i = m.byte i := by
  unfold region at hi; unfold zeroApart at far
  exact byte_writeBytes m a vs i (by omega)

theorem zero (stdin : List UInt8) (i : Nat) (hi : region i)
    (away : i < 1048364 ∨ 1048368 ≤ i) :
    (copiedName (readyMalloc stdin)).byte i = 0 := by
  rw [(copied stdin).byte i hi]
  simp (disch := decide) only [readyMalloc, preparedArgv, readyMain, lengths, oncePrepared,
    argsCallback, mainThreadMem, initAlloc, initGuarded, oneStore, word, zeroAway hi away]
  exact CatZeroFound.initialLow stdin i (by unfold region at hi; omega)

#print axioms zero
end CatLocaleTailDescriptorZero
