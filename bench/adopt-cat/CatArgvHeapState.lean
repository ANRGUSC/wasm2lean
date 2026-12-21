/- Tie every allocator premise after the Rust String copy to the actual
   earlier stores. All facts here concern the original linear memory. -/
import CatArgvReleaseMemory
import CatArgvRelease
import CatArgvReturnAllocate
import CatArgvReturnDrop
import CatWordPairs

open Wasm2Lean CatWordPairs CatFirstAllocation CatArgvWarmIntegration
open CatArgvStringAllocation CatArgvFinishMemory CatArgvReleaseMemory
open CatArgvRelease CatArgvReturnAllocate CatArgvReturnDrop
namespace CatArgvHeapState
set_option maxRecDepth 20000
set_option maxHeartbeats 300000

structure Fresh (m : Mem) : Prop where
  fit : 1638352 ≤ m.size
  small : m.load32 1624160 = some 0#32
  tree : m.load32 1624164 = some 0#32
  dv : m.load32 1624168 = some 0#32
  victim : m.load32 1624180 = some 0#32

def first (m : Mem) := releasedPointers (beforeArgvFree m)
def second (m : Mem) := releasedArgvTemp (first m)
def stringFields := pair 1624720#32 3#32
def vecFields := pair 4#32 1624736#32
def allocated (m : Mem) := exactReturnVectorHeap (second m)
def filled (m : Mem) :=
  let a := (allocated m).write64 1624740 stringFields
  let b := a.write32 1624736 3#32
  let c := b.write32 1048356 1624736#32
  (c.write32 1048352 4#32).write32 1048360 1#32
def dropped (m : Mem) := releasedOldVector (filled m)
def counted (m : Mem) := (dropped m).write32 1048380 1#32
def returned (m : Mem) := (counted m).write64 1048372 vecFields

theorem first_size (m : Mem) (z : Fresh m) : (first m).size = m.size := by
  simp only [first, releasedPointers, Mem.size_write32, before_free_size m z.fit]
theorem second_size (m : Mem) (z : Fresh m) : (second m).size = m.size := by
  simp only [second, releasedArgvTemp, Mem.size_write32, first_size m z]
theorem alloc_size (m : Mem) (z : Fresh m) : (allocated m).size = m.size := by
  simp only [allocated, exactReturnVectorHeap, Mem.size_write32, second_size m z]
theorem filled_size (m : Mem) (z : Fresh m) : (filled m).size = m.size := by
  simp only [filled, Mem.size_write32, Mem.size_write64, alloc_size m z]
theorem dropped_size (m : Mem) (z : Fresh m) : (dropped m).size = m.size := by
  simp only [dropped, releasedOldVector, Mem.size_write32, filled_size m z]
theorem returned_size (m : Mem) (z : Fresh m) : (returned m).size = m.size := by
  simp only [returned, counted, Mem.size_write32, Mem.size_write64, dropped_size m z]

theorem after_first (m : Mem) (z : Fresh m) :
    (first m).load32 1048356 = some 1624704#32 ∧
    (first m).load32 1048352 = some 1#32 ∧
    (first m).load32 1624684 = some 18#32 ∧
    (first m).load32 1624680 = some 16#32 ∧
    (first m).load32 1624176 = some 1624656#32 ∧
    (first m).load32 1624180 = some 0#32 ∧
    (first m).load32 1624676 = some 1624216#32 ∧
    (first m).load32 1624672 = some 1624216#32 ∧
    (first m).load32 1624160 = some 4#32 ∧
    ((first m).write32 1624160 0#32).load32 1624700 = some 19#32 := by
  have fit := z.fit
  obtain ⟨l, v⟩ := before_free_allocator_bottom m fit z.victim
  have n := (before_free_chunk_headers m fit).2.2
  have src : 1624688+3 ≤ (withPayload m).size := by rw [with_payload_size]; omega
  have dst : 1624720+3 ≤ (withPayload m).size := by rw [with_payload_size]; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp (disch := decide) only [first, releasedPointers, load32_after_write32_away, l, v, n]
  · simp (disch := decide) only [beforeArgvFree, copiedArgvString, load32_after_write32_away]
    rw [word_after_copy_away _ _ _ _ _ src dst (by decide)]
    simp (disch := decide) only [withPayload, splitWarm16, vectorBuilderReady,
      BitVec.reduceAdd, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.reduceAdd,
      load32_after_write32_away]
    exact load32_written_exact _ _ _ (by
      simp only [Mem.size_write32, withVectorSlot, splitWarm16, argv_size]; omega)
  · simp (disch := decide) only [beforeArgvFree, copiedArgvString, load32_after_write32_away]
    rw [word_after_copy_away _ _ _ _ _ src dst (by decide)]
    simp (disch := decide) only [withPayload, splitWarm16, vectorBuilderReady,
      BitVec.reduceAdd, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.reduceAdd,
      load32_after_write32_away]
    exact load32_written_exact _ _ _ (by
      simp only [Mem.size_write32, withVectorSlot, splitWarm16, argv_size]; omega)
  all_goals exact load32_written_exact _ _ _ (by
    simp only [Mem.size_write32, before_free_size m fit]; omega)

theorem after_second (m : Mem) (z : Fresh m) :
    (second m).load32 1624704 = some 3#32 ∧
    (second m).load64 1624708 = some stringFields ∧
    (second m).load32 1624184 = some 1624728#32 ∧
    (second m).load32 1624160 = some 16#32 ∧
    (second m).load32 1624164 = some 0#32 ∧
    (second m).load32 1624168 = some 0#32 ∧
    (second m).load32 1624172 = some 13616#32 := by
  have fit := z.fit
  obtain ⟨c, p, n, _⟩ := before_free_has_actual_string m fit
  refine ⟨?_, load_pair _ _ _ _ ?_ ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp (disch := decide) only [second, releasedArgvTemp, first, releasedPointers,
    load32_after_write32_away, Nat.reduceAdd, c, p, n]
  · rw [before_free_preserves_heap_word _ _ fit (by decide) (by decide)]
    simp (disch := decide) only [withPayload, splitWarm16, BitVec.reduceAdd, BitVec.reduceSub,
      BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.reduceAdd, load32_after_write32_away]
    exact load32_written_exact _ _ _ (by simp only [Mem.size_write32, builder_size]; omega)
  · exact load32_written_exact _ _ _ (by simp only [Mem.size_write32, before_free_size m fit]; omega)
  all_goals
    rw [before_free_preserves_heap_word _ _ fit (by decide) (by decide)]
    simp (disch := decide) only [withPayload, splitWarm16, BitVec.reduceAdd, BitVec.reduceSub,
      BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.reduceAdd, load32_after_write32_away,
      builder_preserves_bitmap, z.tree, z.dv]
  exact load32_written_exact _ _ _ (by simp only [Mem.size_write32, builder_size]; omega)

theorem before_drop (m : Mem) (z : Fresh m) :
    (filled m).load32 1624700 = some 18#32 ∧
    (filled m).load32 1624696 = some 32#32 ∧
    (filled m).load32 1624176 = some 1624656#32 ∧
    (filled m).load32 1624180 = some 0#32 ∧
    (filled m).load32 1624676 = some 1624232#32 ∧
    (filled m).load32 1624672 = some 1624232#32 ∧
    (filled m).load32 1624160 = some 16#32 ∧
    ((filled m).write32 1624160 0#32).load32 1624716 = some 19#32 := by
  have fit := z.fit
  obtain ⟨l, v⟩ := before_free_allocator_bottom m fit z.victim
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp (disch := decide) only [filled, allocated, exactReturnVectorHeap, second,
    releasedArgvTemp, first, releasedPointers, load32_after_write32_away, word_long_away, l, v]
  iterate 5
    · exact load32_written_exact _ _ _ (by simp only [Mem.size_write32, before_free_size m fit]; omega)
  simp (disch := decide) only [beforeArgvFree, copiedArgvString, load32_after_write32_away]
  rw [word_after_copy_away _ _ _ _ _ (by rw [with_payload_size]; omega)
    (by rw [with_payload_size]; omega) (by decide)]
  unfold withPayload splitWarm16
  exact load32_written_exact _ _ _ (by
    simp only [Mem.size_write32, builder_size, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega)

theorem after_drop (m : Mem) (z : Fresh m) :
    (dropped m).load32 1048360 = some 1#32 ∧
    (counted m).load64 1048352 = some vecFields := by
  have fit := z.fit
  refine ⟨?_, load_pair _ _ _ _ ?_ ?_⟩
  all_goals
    simp (disch := decide) only [counted, dropped, releasedOldVector, filled,
      Nat.reduceAdd, load32_after_write32_away]
    exact load32_written_exact _ _ _ (by
      simp only [Mem.size_write32, Mem.size_write64, alloc_size m z]; omega)

theorem return_fields (m : Mem) (z : Fresh m) :
    (returned m).load32 1048380 = some 1#32 ∧
    (returned m).load64 1048372 = some vecFields ∧
    (returned m).load32 1624744 = some 3#32 ∧
    (returned m).load32 1624740 = some 1624720#32 ∧
    (returned m).load32 1624184 = some 1624792#32 ∧
    (returned m).load32 1624160 = some 64#32 ∧
    (returned m).load32 1624168 = some 0#32 ∧
    (returned m).load32 1624256 = some 1624664#32 ∧
    (returned m).load32 1624672 = some 1624248#32 := by
  have fit := z.fit
  have p := long_written (allocated m) 1624740 stringFields (by rw [alloc_size m z]; omega)
  obtain ⟨src, len⟩ := split_pair p
  have dv := (after_second m z).2.2.2.2.2.1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold returned counted
    rw [word_long_away _ _ _ _ (by decide)]
    exact load32_written_exact _ _ _ (by rw [dropped_size m z]; omega)
  · exact long_written _ _ _ (by unfold counted; rw [Mem.size_write32, dropped_size m z]; omega)
  all_goals simp (disch := decide) only [returned, counted, dropped, releasedOldVector,
    filled, load32_after_write32_away, word_long_away, src, len]
  · simp (disch := decide) only [allocated, exactReturnVectorHeap, load32_after_write32_away]
    exact load32_written_exact _ _ _ (by simp only [Mem.size_write32, second_size m z]; omega)
  · exact load32_written_exact _ _ _ (by
      simp only [Mem.size_write32, Mem.size_write64, alloc_size m z]; omega)
  · simp (disch := decide) only [allocated, exactReturnVectorHeap, load32_after_write32_away, dv]
  all_goals exact load32_written_exact _ _ _ (by
    simp only [Mem.size_write32, Mem.size_write64, alloc_size m z]; omega)

#print axioms after_first
#print axioms after_second
#print axioms before_drop
#print axioms after_drop
#print axioms return_fields
end CatArgvHeapState
