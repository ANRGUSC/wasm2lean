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
/-- Exact linear-memory copying preserves reads whose entire interval lies
outside the destination. No disjointness of source and destination is needed. -/
theorem read_after_copy_away (m : Mem) (a width d s n : Nat)
    (src : s+n ≤ m.size) (dst : d+n ≤ m.size)
    (apart : a+width ≤ d ∨ d+n ≤ a) :
    (m.copied d s n).readN a width = m.readN a width := by
  induction width generalizing a with
  | zero => rfl
  | succ k ih =>
    change ((m.copied d s n).byte a).toNat + 256 * (m.copied d s n).readN (a+1) k =
      (m.byte a).toNat + 256 * m.readN (a+1) k
    rw [ih _ (by omega), Mem.byte_copied _ _ _ _ _ src dst,
        if_neg (by omega)]

theorem word_after_copy_away (m : Mem) (a d s n : Nat) (src : s+n ≤ m.size)
    (dst : d+n ≤ m.size) (apart : a+4 ≤ d ∨ d+n ≤ a) :
    (m.copied d s n).load32 a = m.load32 a := by
  by_cases h : a+4 ≤ m.size
  · rw [Mem.load32_eq_some (by rw [Mem.size_copied _ _ _ _ src dst]; exact h), Mem.load32_eq_some h]
    unfold Mem.read32
    rw [read_after_copy_away _ _ _ _ _ _ src dst apart]
  · rw [Mem.load32_eq_none (by rw [Mem.size_copied _ _ _ _ src dst]; omega),
        Mem.load32_eq_none (by omega)]

def copiedArgvString (m : Mem) : Mem := (withPayload m).copied 1624720 1624688 3

theorem copied_exact_string_bytes (m : Mem) (fit : 1638352 ≤ m.size) :
    (withPayload m).copy 1624720 1624688 3 = some (copiedArgvString m) := by
  have sz : (withPayload m).size = m.size := by
    simp only [withPayload, splitWarm16, Mem.size_write32, builder_size]
  exact Mem.copy_eq_some (by rw [sz]; omega) (by rw [sz]; omega)

#print axioms read_after_copy_away
#print axioms word_after_copy_away
#print axioms copied_exact_string_bytes
open Wasm2Lean.Wasi
theorem with_payload_size (m : Mem) : (withPayload m).size = m.size := by
  simp only [withPayload, splitWarm16, Mem.size_write32, builder_size]

/-- Every byte of the compiled Rust String payload equals the concrete
canonical WASI argv byte at the corresponding offset. -/
theorem copied_payload_byte (m : Mem) (i : Nat) (fit : 1638352 ≤ m.size) (hi : i < 3) :
    (copiedArgvString m).byte (1624720+i) = ([99,97,116] : List UInt8)[i] := by
  have src : 1624688+3 ≤ (withPayload m).size := by rw [with_payload_size]; omega
  have dst : 1624720+3 ≤ (withPayload m).size := by rw [with_payload_size]; omega
  have inside : 1624720 ≤ 1624720+i ∧ 1624720+i < 1624720+3 := by omega
  unfold copiedArgvString
  rw [Mem.byte_copied _ _ _ _ _ src dst, if_pos inside, Nat.add_sub_cancel_left]
  have same (q : Mem) (b : Nat) (v : BitVec 32) (away : 1624688+i < b ∨ b+4 ≤ 1624688+i) :
      (q.write32 b v).byte (1624688+i) = q.byte (1624688+i) :=
    Mem.byte_writeN_of_disjoint _ _ _ _ _ away
  simp (disch := omega) only [withPayload, vectorBuilderReady, withVectorSlot, splitWarm16,
    BitVec.reduceAdd, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.reduceAdd, same]
  unfold withWrittenArgv
  have within : 1624688+4 ≤ (writeBytes (initialPair m) 1624672 (le 4 1624688)).size := by
    rw [size_writeBytes, initial_pair_size]; omega
  have h4 : i < ([99,97,116,0] : List UInt8).length := by simp; omega
  have w := get_written_byte _ 1624688 [99,97,116,0] i within h4
  change _ = ([99,97,116] : List UInt8)[i]
  rw [show (writeBytes (writeBytes (initialPair m) 1624672 (le 4 1624688)) 1624688 [99,97,116,0]).byte
    (1624688+i) = ([99,97,116,0] : List UInt8)[i] from w]
  have ho : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases ho with rfl | rfl | rfl <;> rfl

#print axioms copied_payload_byte
end CatArgvStringAllocation
