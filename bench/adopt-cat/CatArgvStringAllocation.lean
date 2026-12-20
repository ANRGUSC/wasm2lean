import CatArgvWarmIntegration
open Wasm2Lean
namespace CatArgvStringAllocation
open CatFirstAllocation
open CatArgvWarmIntegration
set_option linter.all false
set_option maxHeartbeats 1500000

def withPayload (m : Mem) : Mem := splitWarm16 (vectorBuilderReady m) 1624712#32 13632#32

theorem builder_size (m : Mem) : (vectorBuilderReady m).size = m.size := by
  simp only [vectorBuilderReady, withVectorSlot, splitWarm16, Mem.size_write32, argv_size]

theorem builder_preserves_bitmap (m : Mem) (a : Nat)
    (lo : 1048364 ≤ a) (hi : a+4 ≤ 1624172) :
    (vectorBuilderReady m).load32 a = m.load32 a := by
  have before (q : Mem) (b : Nat) (v : BitVec 32) (h : b+4 ≤ 1048364) :
      (q.write32 b v).load32 a = q.load32 a :=
    load32_after_write32_away _ _ _ _ (Or.inr (by omega))
  have after (q : Mem) (b : Nat) (v : BitVec 32) (h : 1624172 ≤ b) :
      (q.write32 b v).load32 a = q.load32 a :=
    load32_after_write32_away _ _ _ _ (Or.inl (by omega))
  simp (disch := decide) only [vectorBuilderReady, withVectorSlot, splitWarm16,
    BitVec.reduceAdd, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.reduceAdd, before, after]
  exact argv_preserves_bitmap m a hi

theorem builder_allocator_state (m : Mem) (fit : 1638352 ≤ m.size) :
    (vectorBuilderReady m).load32 1624184 = some 1624712#32 ∧
    (vectorBuilderReady m).load32 1624172 = some 13632#32 := by
  constructor
  · unfold vectorBuilderReady withVectorSlot splitWarm16
    rw [load32_after_write32_away _ _ _ _ (Or.inr (by decide)),
        load32_after_write32_away _ _ _ _ (Or.inr (by decide)),
        load32_after_write32_away _ _ _ _ (Or.inr (by decide)),
        load32_after_write32_away _ _ _ _ (Or.inl (by decide)),
        load32_after_write32_away _ _ _ _ (Or.inr (by decide))]
    exact load32_written_exact _ _ _ (by rw [Mem.size_write32, argv_size]; omega)
  · unfold vectorBuilderReady withVectorSlot splitWarm16
    rw [load32_after_write32_away _ _ _ _ (Or.inr (by decide)),
        load32_after_write32_away _ _ _ _ (Or.inr (by decide)),
        load32_after_write32_away _ _ _ _ (Or.inr (by decide)),
        load32_after_write32_away _ _ _ _ (Or.inl (by decide))]
    exact load32_written_exact _ _ _ (by rw [Mem.size_write32, Mem.size_write32, argv_size]; omega)

/-- Exact three-byte string buffer allocation after the real vector slot
and compiler's stack builder writes. -/
theorem allocates_actual_string_buffer {σ : Type} (host : Host σ) (fuel : Nat)
    (m : Mem) (w : World σ) (g1 : BitVec 32) (fit : 1638352 ≤ m.size)
    (small : m.load32 1624160 = some 0#32) (tree : m.load32 1624164 = some 0#32)
    (dv : m.load32 1624168 = some 0#32) :
    Coreutils.f813 host (fuel+2) (vectorBuilderReady m) w 1048352#32 g1 3#32 =
      .ok [.i32 1624720#32] ⟨withPayload m, [.i32 1048352#32, .i32 g1], w⟩ := by
  have z (a : Nat) (lo : 1048364 ≤ a) (hi : a+4 ≤ 1624172) (v : m.load32 a = some 0#32) :
      (vectorBuilderReady m).load32 a = some 0#32 := (builder_preserves_bitmap m a lo hi).trans v
  obtain ⟨top, cap⟩ := builder_allocator_state m fit
  exact warm_malloc_with_room host fuel _ w 1048352#32 g1 3#32 1624712#32 13632#32
    (by decide) (by decide) (by decide) top
    (z _ (by decide) (by decide) small) (z _ (by decide) (by decide) tree)
    (z _ (by decide) (by decide) dv) cap (by decide)
    (by rw [builder_size]; change 1624720 ≤ m.size; omega)
    (by rw [builder_size]; change 1624736 ≤ m.size; omega)
    (by rw [builder_size]; omega)

#print axioms allocates_actual_string_buffer
end CatArgvStringAllocation
