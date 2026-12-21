/- Concrete warm argv allocations from the two earlier actual malloc results. -/
import CatFirstAllocation
import Showcase.WasiFrameWrites
open Wasm2Lean
open Wasm2Lean.Wasi
namespace CatArgvWarmIntegration
open CatFirstAllocation
set_option linter.all false
set_option maxHeartbeats 1800000

def initialPair (m : Mem) : Mem := splitSecond (splitFirst (topReady (coldBins (prepare m))))

def withWrittenArgv (m : Mem) : Mem :=
  writeBytes (writeBytes (initialPair m) 1624672 (le 4 1624688)) 1624688 [99,97,116,0]

def withVectorSlot (m : Mem) : Mem := splitWarm16 (withWrittenArgv m) 1624696#32 13648#32

def vectorBuilderReady (m : Mem) : Mem :=
  (((withVectorSlot m).write32 1048360 0#32).write32 1048356 1624704#32).write32 1048352 1#32

theorem initial_pair_size (m : Mem) : (initialPair m).size = m.size := by
  simp only [initialPair, splitSecond, splitFirst, topReady, coldBins, binBatch, prepare,
    Mem.size_write32, Mem.size_write64]

theorem argv_size (m : Mem) : (withWrittenArgv m).size = m.size := by
  simp only [withWrittenArgv, size_writeBytes, initial_pair_size]

theorem argv_vector_metadata (m : Mem) (fit : 1638352 ≤ m.size) :
    (withWrittenArgv m).load32 1624184 = some 1624696#32 ∧
    (withWrittenArgv m).load32 1624172 = some 13648#32 := by
  have beforeSize : (splitFirst (topReady (coldBins (prepare m)))).size = m.size := by
    simp only [splitFirst, topReady, coldBins, binBatch, prepare, Mem.size_write32, Mem.size_write64]
  constructor
  · unfold withWrittenArgv initialPair splitSecond
    rw [load32_after_away _ _ _ _ (Or.inl (by decide)),
        load32_after_away _ _ _ _ (Or.inl (by decide)),
        load32_after_write32_away _ _ _ _ (Or.inl (by decide)),
        load32_after_write32_away _ _ _ _ (Or.inr (by decide))]
    exact load32_written_exact _ _ _ (by rw [Mem.size_write32, beforeSize]; omega)
  · unfold withWrittenArgv initialPair splitSecond
    rw [load32_after_away _ _ _ _ (Or.inl (by decide)),
        load32_after_away _ _ _ _ (Or.inl (by decide)),
        load32_after_write32_away _ _ _ _ (Or.inl (by decide))]
    exact load32_written_exact _ _ _ (by rw [Mem.size_write32, Mem.size_write32, beforeSize]; omega)

theorem argv_preserves_bitmap (m : Mem) (a : Nat) (hi : a+4 ≤ 1624172) :
    (withWrittenArgv m).load32 a = m.load32 a := by
  have w32 (q : Mem) (b : Nat) (v : BitVec 32) (lo : 1624172 ≤ b) :
      (q.write32 b v).load32 a = q.load32 a :=
    load32_after_write32_away _ _ _ _ (Or.inl (by omega))
  have wb (q : Mem) (b : Nat) (bs : List UInt8) (lo : 1624172 ≤ b) :
      (writeBytes q b bs).load32 a = q.load32 a :=
    load32_after_away _ _ _ _ (Or.inl (by omega))
  simp (disch := decide) only [withWrittenArgv, initialPair, splitFirst, splitSecond, wb, w32]
  exact initialized_bitmap_words m a hi

theorem allocates_actual_vector_slot {σ : Type} (host : Host σ) (fuel : Nat)
    (m : Mem) (w : World σ) (g1 : BitVec 32) (fit : 1638352 ≤ m.size)
    (small : m.load32 1624160 = some 0#32) (tree : m.load32 1624164 = some 0#32)
    (dv : m.load32 1624168 = some 0#32) :
    Coreutils.f813 host (fuel+2) (withWrittenArgv m) w 1048336#32 g1 12#32 =
      .ok [.i32 1624704#32] ⟨withVectorSlot m, [.i32 1048336#32, .i32 g1], w⟩ := by
  have z (a : Nat) (h : a+4 ≤ 1624172) (v : m.load32 a = some 0#32) :
      (withWrittenArgv m).load32 a = some 0#32 := (argv_preserves_bitmap m a h).trans v
  obtain ⟨top, cap⟩ := argv_vector_metadata m fit
  exact warm_malloc_with_room host fuel _ w 1048336#32 g1 12#32 1624696#32 13648#32
    (by decide) (by decide) (by decide) top (z _ (by decide) small) (z _ (by decide) tree)
    (z _ (by decide) dv) cap (by decide) (by rw [argv_size]; change 1624704 ≤ m.size; omega)
    (by rw [argv_size]; change 1624720 ≤ m.size; omega) (by rw [argv_size]; omega)

#print axioms allocates_actual_vector_slot
end CatArgvWarmIntegration
