import CatArgvStringAllocation
open Wasm2Lean
open CatFirstAllocation CatArgvWarmIntegration CatArgvStringAllocation
namespace CatArgvFinishMemory
set_option linter.all false
set_option maxHeartbeats 1800000

def beforeArgvFree (m : Mem) : Mem :=
  let m1 := (copiedArgvString m).write32 1624712 3#32
  let m2 := m1.write32 1624708 1624720#32
  let m3 := m2.write32 1624704 3#32
  m3.write32 1048360 1#32

theorem before_free_size (m : Mem) (fit : 1638352 ≤ m.size) :
    (beforeArgvFree m).size = m.size := by
  unfold beforeArgvFree copiedArgvString
  simp only [Mem.size_write32]
  rw [Mem.size_copied _ _ _ _ (by rw [with_payload_size]; omega)
    (by rw [with_payload_size]; omega), with_payload_size]

theorem before_free_has_actual_string (m : Mem) (fit : 1638352 ≤ m.size) :
    (beforeArgvFree m).load32 1624704 = some 3#32 ∧
    (beforeArgvFree m).load32 1624708 = some 1624720#32 ∧
    (beforeArgvFree m).load32 1624712 = some 3#32 ∧
    (beforeArgvFree m).load32 1048360 = some 1#32 := by
  have sz : (copiedArgvString m).size = m.size := by
    unfold copiedArgvString
    rw [Mem.size_copied _ _ _ _ (by rw [with_payload_size]; omega)
        (by rw [with_payload_size]; omega), with_payload_size]
  unfold beforeArgvFree
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [load32_after_write32_away _ _ _ _ (Or.inr (by decide))]
    exact load32_written_exact _ _ _ (by simp only [Mem.size_write32, sz]; omega)
  · rw [load32_after_write32_away _ _ _ _ (Or.inr (by decide)),
        load32_after_write32_away _ _ _ _ (Or.inr (by decide))]
    exact load32_written_exact _ _ _ (by simp only [Mem.size_write32, sz]; omega)
  · rw [load32_after_write32_away _ _ _ _ (Or.inr (by decide)),
        load32_after_write32_away _ _ _ _ (Or.inr (by decide)),
        load32_after_write32_away _ _ _ _ (Or.inr (by decide))]
    exact load32_written_exact _ _ _ (by omega)
  · exact load32_written_exact _ _ _ (by simp only [Mem.size_write32, sz]; omega)

theorem before_free_preserves_heap_word (m : Mem) (a : Nat) (fit : 1638352 ≤ m.size)
    (low : 1048364 ≤ a) (high : a+4 ≤ 1624704) :
    (beforeArgvFree m).load32 a = (withPayload m).load32 a := by
  unfold beforeArgvFree copiedArgvString
  rw [load32_after_write32_away _ _ _ _ (Or.inr (by omega)),
      load32_after_write32_away _ _ _ _ (Or.inl (by omega)),
      load32_after_write32_away _ _ _ _ (Or.inl (by omega)),
      load32_after_write32_away _ _ _ _ (Or.inl (by omega)),
      word_after_copy_away _ _ _ _ _ (by rw [with_payload_size]; omega)
        (by rw [with_payload_size]; omega) (Or.inl (by omega))]

#print axioms before_free_has_actual_string
#print axioms before_free_preserves_heap_word
end CatArgvFinishMemory
