/- All concrete argv and allocator operations leave the first data segment
   unchanged. This covers both the selector word and the "cat" literal. -/
import CatFound
import CatEnvironment

open Wasm2Lean Wasi CatStartupPrefix CatThreadBootstrap CatMainFirstStep CatArgvFirstStep
open CatArgvColdIntegration CatFirstAllocation CatArgvWarmIntegration CatArgvStringAllocation
open CatArgvFinishMemory CatArgvRelease CatArgvReturnAllocate CatArgvReturnDrop
open CatArgvHeapState CatArgvStartup CatMainArgAllocate
open CatPathComponent (componentMemory preserved)
open CatLookup (reserve selected withUtility validated withName withTail)
open CatUtilityName (result descriptorAt descriptor)
namespace CatEnvironmentMemory
set_option maxRecDepth 30000
set_option maxHeartbeats 600000
set_option pp.maxSteps 1000
set_option Elab.async false

/-- The exact LANG bytes, lazy-environment sentinel and empty vector. -/
def region (i : Nat) : Prop :=
  (1613996 ≤ i ∧ i < 1614000) ∨ (1623660 ≤ i ∧ i < 1623664) ∨ (1624016 ≤ i ∧ i < 1624020)

private abbrev apart (a n : Nat) : Prop :=
  a+n ≤ 1613996 ∨ (1614000 ≤ a ∧ a+n ≤ 1623660) ∨
  (1623664 ≤ a ∧ a+n ≤ 1624016) ∨ 1624020 ≤ a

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
  have lt : i < 1624020 := by unfold region at hi; omega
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
    have lt : i < 1624020 := by unfold region at hi; omega
    rw [eq.byte i (Or.inl (by omega))]
    simp (disch := decide) only [splitReusedArgv, wordAway hi]
    rw [publish _ z i hi, preamble stdin i hi]


private theorem reservedFrame (m : Mem) :
    Mem.EqOn region m (reserve (result (componentMemory m))) := by
  have eq := preserved m
  constructor
  · simp only [reserve, result, descriptor, descriptorAt, Mem.size_write32, eq.size]
  · simp only [reserve, result, descriptor, descriptorAt, Mem.maxPages_write32, eq.maxPages]
  · intro i hi
    unfold region at hi
    simp (disch := omega) only [reserve, result, descriptor, descriptorAt, Mem.byte_write32_of_disjoint]
    exact eq.byte i (by omega)

private theorem selectedFrame (m : Mem) : Mem.EqOn region m (selected m) := by
  constructor
  · simp only [selected, withUtility, validated, descriptorAt, withName, withTail,
      Mem.size_write32, Mem.size_write16, Mem.size_write8]
  · simp only [selected, withUtility, validated, descriptorAt, withName, withTail,
      Mem.maxPages_write32, Mem.maxPages_write16, Mem.maxPages_write8]
  · intro i hi
    unfold region at hi
    simp (disch := omega) only [selected, withUtility, validated, descriptorAt, withName, withTail,
      Mem.byte_write32_of_disjoint, Mem.byte_write16_of_disjoint, Mem.byte_write8_of_disjoint]

theorem readOnly (stdin : List UInt8) :
    Mem.EqOn region (Coreutils.module.initStore (catInitial stdin)).mem (CatFound.found stdin) :=
  ((copied stdin).trans (reservedFrame _)).trans (selectedFrame _)

theorem source (stdin : List UInt8) : CatEnvironment.Layout (CatFound.found stdin) := by
  have eq := readOnly stdin
  let m := (Coreutils.module.initStore (catInitial stdin)).mem
  have size : (CatFound.found stdin).size = 1638400 := CatFound.size stdin
  have a := CatImage.byte (catInitial stdin) 1613996 76 (by decide) (by decide) (by kernel_rfl)
  have b := CatImage.byte (catInitial stdin) 1613997 65 (by decide) (by decide) (by kernel_rfl)
  have c := CatImage.byte (catInitial stdin) 1613998 78 (by decide) (by decide) (by kernel_rfl)
  have d := CatImage.byte (catInitial stdin) 1613999 71 (by decide) (by decide) (by kernel_rfl)
  have s0 := CatImage.secondByte (catInitial stdin) 1623660 255 (by decide) (by decide) (by kernel_rfl)
  have s1 := CatImage.secondByte (catInitial stdin) 1623661 255 (by decide) (by decide) (by kernel_rfl)
  have s2 := CatImage.secondByte (catInitial stdin) 1623662 255 (by decide) (by decide) (by kernel_rfl)
  have s3 := CatImage.secondByte (catInitial stdin) 1623663 255 (by decide) (by decide) (by kernel_rfl)
  have sentinel : m.read32 1623660 = 4294967295#32 := by
    unfold Mem.byte at s0 s1 s2 s3
    dsimp only [m, Mem.read32, Mem.readN, Mem.readLE]
    simp only [Nat.reduceAdd, s0,s1,s2,s3]
    rfl
  have empty := CatInitialMachine.zero_load32_of_tail m 1624016
    (by rw [show m.size = _ from init_memory_size _ _, CatInitialMachine.exact_mem_pages]; decide)
    (fun i hi => CatInitialMachine.zero_byte_after_data stdin i (by omega))
  refine ⟨by rw [size]; exact Nat.le_refl _, by change (CatFound.found stdin).size / Mem.pageSize = 25; rw [size]; decide, ?_,?_,?_,?_,?_,?_⟩
  · exact (eq.byte _ (by unfold region; omega)).trans a
  · exact (eq.byte _ (by unfold region; omega)).trans b
  · exact (eq.byte _ (by unfold region; omega)).trans c
  · exact (eq.byte _ (by unfold region; omega)).trans d
  · exact Mem.load32_eq_some_iff.mpr ⟨by rw [size]; decide,
      (eq.read32 _ (by intro i hi; unfold region; omega)).trans sentinel⟩
  · exact Mem.load32_eq_some_iff.mpr ⟨by rw [size]; decide,
      (eq.read32 _ (by intro i hi; unfold region; omega)).trans (Mem.load32_eq_some_iff.mp empty).2⟩

/-- A helper that does not touch the environment's three data ranges
    also preserves every premise of the empty lookup theorem. -/
theorem preserveLayout {m m' : Mem} (layout : CatEnvironment.Layout m)
    (eq : Mem.EqOn region m m') : CatEnvironment.Layout m' := by
  have fit := layout.fit
  refine ⟨by rw [eq.size]; exact fit, ?_,?_,?_,?_,?_,?_,?_⟩
  · change m'.size / Mem.pageSize = 25; rw [eq.size]; exact layout.pageCount
  · exact (eq.byte _ (by unfold region; omega)).trans layout.l
  · exact (eq.byte _ (by unfold region; omega)).trans layout.a
  · exact (eq.byte _ (by unfold region; omega)).trans layout.n
  · exact (eq.byte _ (by unfold region; omega)).trans layout.g
  · exact Mem.load32_eq_some_iff.mpr ⟨by rw [eq.size]; omega,
      (eq.read32 _ (by intro i hi; unfold region; omega)).trans (Mem.load32_eq_some_iff.mp layout.sentinel).2⟩
  · exact Mem.load32_eq_some_iff.mpr ⟨by rw [eq.size]; omega,
      (eq.read32 _ (by intro i hi; unfold region; omega)).trans (Mem.load32_eq_some_iff.mp layout.emptyVector).2⟩

theorem storeFrame32 (m : Mem) (a : Nat) (v : BitVec 32) (away : apart a 4) :
    Mem.EqOn region m (m.write32 a v) :=
  ⟨Mem.size_write32 _ _ _, Mem.maxPages_write32 _ _ _, fun _i hi => wordAway hi m a v away⟩

theorem storeFrame64 (m : Mem) (a : Nat) (v : BitVec 64) (away : apart a 8) :
    Mem.EqOn region m (m.write64 a v) :=
  ⟨Mem.size_write64 _ _ _, Mem.maxPages_write64 _ _ _, fun _i hi => longAway hi m a v away⟩

/-- The six initial locale stores preceding formatting preserve the
    static environment cells as well. -/
theorem beforeFormatting (m : Mem) (h : CatEnvironment.Layout m) :
    CatEnvironment.Layout ((((((m.write32 1047804 3#32).write32 1047800 1624688#32).write32 1623952 1#32).write32 1623952 0#32).write64 1047928 4777962138238978#64).write64 1048048 17180917112#64) :=
  preserveLayout h ((storeFrame32 m 1047804 3#32 (by decide)).trans
    ((storeFrame32 _ 1047800 1624688#32 (by decide)).trans
      ((storeFrame32 _ 1623952 1#32 (by decide)).trans
        ((storeFrame32 _ 1623952 0#32 (by decide)).trans
          ((storeFrame64 _ 1047928 4777962138238978#64 (by decide)).trans
            (storeFrame64 _ 1048048 17180917112#64 (by decide)))))))

/-- The three stores between f43's return and f147's invocation do not
    change the LANG literal, environment-init flag or empty-vector cell. -/
theorem beforeLookup (m : Mem) (h : CatEnvironment.Layout m) :
    CatEnvironment.Layout (((m.write32 1047808 7#32).write64 1047812 6978462862540924#64).write32 1047820 71#32) :=
  preserveLayout h ((storeFrame32 m 1047808 7#32 (by decide)).trans
    ((storeFrame64 _ 1047812 6978462862540924#64 (by decide)).trans
      (storeFrame32 _ 1047820 71#32 (by decide))))

theorem canonicalTrace (m : Mem) (layout : CatEnvironment.Layout m) (es : List Event) :
    CatEnvironment.trace m es = ⟨.imp 4, [.i32 1047404#32,.i32 1047400#32], 25, some [.i32 0#32]⟩ :: es := by
  simp only [CatEnvironment.trace, CatEnvironmentHost.trace, layout.pageCount]

#print axioms canonicalTrace
#print axioms source
#print axioms preserveLayout
#print axioms beforeFormatting
#print axioms beforeLookup
end CatEnvironmentMemory
