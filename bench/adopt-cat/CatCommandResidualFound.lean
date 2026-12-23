/- Low stack and unwritten high heap preserved by exact argv startup. -/
import CatZeroFound

open Wasm2Lean Wasi CatStartupPrefix CatThreadBootstrap CatMainFirstStep CatArgvFirstStep
open CatArgvColdIntegration CatFirstAllocation CatArgvWarmIntegration CatArgvStringAllocation
open CatArgvFinishMemory CatArgvRelease CatArgvReturnAllocate CatArgvReturnDrop
open CatArgvHeapState CatArgvStartup CatMainArgAllocate
namespace CatCommandResidualFound
set_option maxRecDepth 30000
set_option maxHeartbeats 260000
set_option pp.maxSteps 1000
set_option Elab.async false

/-- Regions needed for the locale-construction seed. -/
def region (a : Nat) : Prop :=
  (1623408 ≤ a ∧ a < 1623412) ∨ a = 1623420 ∨ a = 1623728 ∨ a = 1623768 ∨ a = 1623796 ∨ a = 1623964 ∨ (1623968 ≤ a ∧ a < 1623972) ∨ (1624016 ≤ a ∧ a < 1624020) ∨ (1624504 ≤ a ∧ a < 1624508)

private abbrev apart (a n : Nat) : Prop :=
  a+n ≤ 1623408 ∨ (1623412 ≤ a ∧ a+n ≤ 1623420) ∨ (1623421 ≤ a ∧ a+n ≤ 1623728) ∨ (1623729 ≤ a ∧ a+n ≤ 1623768) ∨ (1623769 ≤ a ∧ a+n ≤ 1623796) ∨ (1623797 ≤ a ∧ a+n ≤ 1623964) ∨ (1623965 ≤ a ∧ a+n ≤ 1623968) ∨ (1623972 ≤ a ∧ a+n ≤ 1624016) ∨ (1624020 ≤ a ∧ a+n ≤ 1624504) ∨ 1624508 ≤ a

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
  unfold region at hi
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
    rw [eq.byte i (by unfold region at hi; omega)]
    simp (disch := decide) only [splitReusedArgv, wordAway hi]
    rw [publish _ z i hi, preamble stdin i hi]

#print axioms copied


open CatUtilityName CatPathComponent CatLookup
attribute [local irreducible] Mem.write8 Mem.write16 Mem.write32 Mem.write64 Mem.writeN Mem.readN Mem.byte Coreutils.module
theorem foundByte (stdin : List UInt8) (i : Nat) (hi : region i) :
    (CatFound.found stdin).byte i = (Coreutils.module.initStore (catInitial stdin)).mem.byte i := by
  have old := (copied stdin).byte i hi
  unfold region at hi
  simp (disch := omega) only [CatFound.found, CatFound.allocatedName, selected, withUtility, validated,
    descriptorAt, withName, withTail, reserve, result, descriptor, CatPathComponent.componentMemory,
    transferred, fourth, third, CatPathComponent.second, CatPathComponent.first, move, pathOut,
    CatUtilityName.frame, Mem.byte_write64_of_disjoint, Mem.byte_write32_of_disjoint,
    Mem.byte_write16_of_disjoint, Mem.byte_write8_of_disjoint]
  exact old


#print axioms foundByte


def fieldRegion (i : Nat) : Prop :=
  (1623428 ≤ i ∧ i < 1623437) ∨ (1624720 ≤ i ∧ i < 1624723) ∨ (1624740 ≤ i ∧ i < 1624748)

theorem fieldByte (stdin : List UInt8) (i : Nat) (hi : fieldRegion i) :
    (CatFound.found stdin).byte i = (published (readyMalloc stdin)).byte i := by
  unfold fieldRegion at hi
  simp (disch := omega) only [CatFound.found, CatFound.allocatedName, selected, withUtility, validated,
    descriptorAt, withName, withTail, reserve, result, descriptor, CatPathComponent.componentMemory,
    transferred, fourth, third, CatPathComponent.second, CatPathComponent.first, move, pathOut,
    CatUtilityName.frame, Mem.byte_write64_of_disjoint, Mem.byte_write32_of_disjoint,
    Mem.byte_write16_of_disjoint, Mem.byte_write8_of_disjoint]
  rw [(copyFrame _ (fresh stdin)).byte i (by omega)]
  simp (disch := omega) only [splitReusedArgv,Mem.byte_write32_of_disjoint]

theorem argumentByte (stdin : List UInt8) (i : Nat) (hi : i < 3) :
    (CatFound.found stdin).byte (1624720+i) = ([99,97,116] : List UInt8)[i] := by
  rw [fieldByte stdin _ (by unfold fieldRegion; omega)]
  have w32 (q : Mem) (a : Nat) (v : BitVec 32) (h : a+4 ≤ 1624720 ∨ 1624723 ≤ a) :
      (q.write32 a v).byte (1624720+i) = q.byte (1624720+i) :=
    Mem.byte_write32_of_disjoint (by omega)
  have w64 (q : Mem) (a : Nat) (v : BitVec 64) (h : a+8 ≤ 1624720 ∨ 1624723 ≤ a) :
      (q.write64 a v).byte (1624720+i) = q.byte (1624720+i) :=
    Mem.byte_write64_of_disjoint (by omega)
  have w8 (q : Mem) (a : Nat) (v : BitVec 8) (h : a+1 ≤ 1624720 ∨ 1624723 ≤ a) :
      (q.write8 a v).byte (1624720+i) = q.byte (1624720+i) :=
    Mem.byte_write8_of_disjoint (by omega)
  simp (disch := decide) only [published, savePair, saveCount, returned,
      counted, dropped, CatArgvReturnDrop.releasedOldVector, filled, allocated,
      CatArgvReturnAllocate.exactReturnVectorHeap, CatArgvHeapState.second, CatArgvRelease.releasedArgvTemp,
      CatArgvHeapState.first, CatArgvRelease.releasedPointers, CatArgvFinishMemory.beforeArgvFree, w32, w64, w8]
  exact CatArgvStringAllocation.copied_payload_byte _ i (fresh stdin).fit hi

#print axioms fieldByte
#print axioms argumentByte


end CatCommandResidualFound
