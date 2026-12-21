/- From the exact args_get writeback through the compiled vector builder.
   The three bytes passed to strlen survive all intervening heap updates. -/
import CatArgvFirstStep
import CatVectorAllocate
import CatArgvLength
import CatArgvFinishMemory

open Wasm2Lean Wasm2Lean.Wasi CatFirstAllocation CatArgvWarmIntegration
open CatArgvStringAllocation CatArgvFinishMemory CatArgvFirstStep
namespace CatArgvBuild
set_option maxRecDepth 20000
set_option maxHeartbeats 1500000
attribute [local irreducible] Coreutils.f658.n9 Coreutils.f658.n14 Coreutils.f658.n15
  Coreutils.f658.n17 Coreutils.f22 Coreutils.f810 Coreutils.f813

theorem builder_arguments (m : Mem) (fit : 1638352 ≤ m.size) :
    (vectorBuilderReady m).load32 1624672 = some 1624688#32 ∧
    (vectorBuilderReady m).load32 1624688 = some 7627107#32 ∧
    ∀ i : Nat, i < 4 → (vectorBuilderReady m).load8 (1624688+i) =
      some (BitVec.ofNat 8 ([99,97,116,0] : List UInt8)[i]!.toNat) := by
  refine ⟨?_, ?_, ?_⟩
  · simp (disch := decide) only [vectorBuilderReady, withVectorSlot, splitWarm16,
      BitVec.reduceAdd, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.reduceAdd,
      load32_after_write32_away]
    unfold withWrittenArgv
    rw [load32_after_away _ _ _ _ (Or.inl (by decide))]
    exact load_written_word _ _ 1624688#32 (by rw [initial_pair_size]; omega)
  · simp (disch := decide) only [vectorBuilderReady, withVectorSlot, splitWarm16,
      BitVec.reduceAdd, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.reduceAdd,
      load32_after_write32_away]
    unfold withWrittenArgv
    exact load_written_word _ _ 7627107#32 (by rw [size_writeBytes, initial_pair_size]; omega)
  · intro i hi
    have fits : 1624688+i+1 ≤ (vectorBuilderReady m).size := by rw [builder_size]; omega
    simp only [Mem.load8_eq, Mem.load8Impl, fits, ↓reduceIte, Mem.readLE, Nat.mul_zero, Nat.add_zero]
    have same (q : Mem) (b : Nat) (v : BitVec 32) (away : 1624688+i < b ∨ b+4 ≤ 1624688+i) :
        (q.write32 b v).byte (1624688+i) = q.byte (1624688+i) :=
      Mem.byte_writeN_of_disjoint _ _ _ _ _ away
    have within : 1624688+4 ≤ (writeBytes (initialPair m) 1624672 (le 4 1624688)).size := by
      rw [size_writeBytes, initial_pair_size]; omega
    have h4 : i < ([99,97,116,0] : List UInt8).length := hi
    have e : (vectorBuilderReady m).byte (1624688+i) = ([99,97,116,0] : List UInt8)[i] := by
      simp (disch := omega) only [vectorBuilderReady, withVectorSlot, splitWarm16,
        BitVec.reduceAdd, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.reduceAdd, same]
      exact get_written_byte _ 1624688 [99,97,116,0] i within h4
    unfold Mem.byte at e
    rw [e]
    have r : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases r with rfl | rfl | rfl | rfl <;> rfl

theorem header_after_copy (m : Mem) (fit : 1638352 ≤ m.size) :
    (copiedArgvString m).load32 1048352 = some 1#32 := by
  unfold copiedArgvString
  rw [word_after_copy_away _ _ _ _ _ (by rw [with_payload_size]; omega)
    (by rw [with_payload_size]; omega) (by decide)]
  simp (disch := decide) only [withPayload, splitWarm16, BitVec.reduceAdd,
    BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.reduceAdd, load32_after_write32_away]
  unfold vectorBuilderReady
  exact load32_written_exact _ _ _ (by
    simp only [Mem.size_write32, withVectorSlot, splitWarm16, argv_size]; omega)

theorem builds_single_string {σ : Type} (host : Host σ) (fuel : Nat)
    (m : Mem) (w : World σ) (g1 : BitVec 32) (fit : 1638352 ≤ m.size)
    (small : m.load32 1624160 = some 0#32) (tree : m.load32 1624164 = some 0#32)
    (dv : m.load32 1624168 = some 0#32) :
    Coreutils.f658.n9 host (fuel+10) (withWrittenArgv m) w 1048352#32 g1
      1048372#32 1048352#32 1#32 4#32 4#32 1624672#32 1#32 1624688#32
      0#32 0#32 0#32 0#32 0#32 0#32 0#64 =
    Coreutils.f658.n14 host (fuel+10) (beforeArgvFree m) w 1048352#32 g1
      1048372#32 1048352#32 3#32 0#32 4#32 1624672#32 1#32 1624688#32
      1#32 20#32 1624704#32 1624676#32 1624720#32 1624712#32 0#64 := by
  have sz : (withVectorSlot m).size = m.size := by
    simp only [withVectorSlot, splitWarm16, Mem.size_write32, argv_size]
  have a := allocates_actual_vector_slot host (fuel+7) m w g1 fit small tree dv
  have b := CatVectorAllocate.vector_allocator_uses_actual_malloc _ _ _ _ _ _ _ a
  have c := one_item_vector_header host (fuel+10) _ _ _ _ (vectorBuilderReady m) w g1
    1624672#32 1624688#32 1624704#32 (by decide) b
    (Mem.store32_eq_some (by rw [sz]; omega))
    (Mem.store32_eq_some (by rw [Mem.size_write32, sz]; omega))
    (Mem.store32_eq_some (by rw [Mem.size_write32, Mem.size_write32, sz]; omega))
  obtain ⟨ptr, word, byte⟩ := builder_arguments m fit
  have len := CatArgvLength.length_of_cat host (fuel+5) _ w 1048352#32 g1 word
    (byte 0 (by decide)) (byte 1 (by decide)) (byte 2 (by decide)) (byte 3 (by decide))
  have d := copy_single_argument host (fuel+10) (fuel+9) _ _ _ w g1
    1624672#32 1624688#32 1624704#32 1624720#32 ptr (by decide) len
    (allocates_actual_string_buffer host (fuel+8) m w g1 fit small tree dv)
    (copied_exact_string_bytes m fit)
  have sz' : (copiedArgvString m).size = m.size := by
    unfold copiedArgvString
    rw [Mem.size_copied _ _ _ _ (by rw [with_payload_size]; omega)
      (by rw [with_payload_size]; omega), with_payload_size]
  have e := installs_single_string host (fuel+10) (fuel+9) _ _ _ _ (beforeArgvFree m) w g1
    1624672#32 1624688#32 1624704#32 1624720#32 (header_after_copy m fit)
    (Mem.store32_eq_some (by rw [sz']; exact Nat.le_trans (by decide : 1624712+4 ≤ 1638352) fit))
    (Mem.store32_eq_some (by rw [Mem.size_write32, sz']; exact Nat.le_trans (by decide : 1624708+4 ≤ 1638352) fit))
    (Mem.store32_eq_some (by rw [Mem.size_write32, Mem.size_write32, sz']; exact Nat.le_trans (by decide : 1624704+4 ≤ 1638352) fit))
    (Mem.store32_eq_some (by simp only [Mem.size_write32, sz']; omega))
  exact c.trans (d.trans e)

#print axioms builds_single_string
end CatArgvBuild
