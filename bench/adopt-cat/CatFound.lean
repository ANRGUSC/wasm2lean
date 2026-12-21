/- Instantiate all lookup inputs on the real startup memory, including the
   allocator's designated victim, "cat" literal and selected function slot. -/
import CatImage
import CatReadOnly
import CatPathComponent
import CatLookup

open Wasm2Lean Wasm2Lean.Wasi CatArgvColdIntegration CatArgvStartup
open CatArgvHeapState CatMainArgAllocate CatUtilityName CatLookup
open CatPathComponent (componentMemory preserved)
open CatReadOnly (region)
namespace CatFound
set_option maxHeartbeats 500000
set_option maxRecDepth 50000
set_option Elab.async false

def allocatedName (stdin : List UInt8) : Mem :=
  reserve (result (componentMemory (copiedName (readyMalloc stdin))))

def found (stdin : List UInt8) : Mem := selected (allocatedName stdin)

theorem layout (m : Mem) (z : Fresh m) :
    Layout (result (componentMemory (copiedName m))) := by
  have fit := z.fit
  have copyEq := CatReadOnly.copyFrame _ z
  have saved := preserved (copiedName m)
  have heap (a : Nat) (lo : 1048384 ≤ a) (hi : a+4 ≤ 1624672) :
      (componentMemory (copiedName m)).read32 a =
      (splitReusedArgv (published m)).read32 a :=
    (Mem.EqAbove.read32 saved lo).trans (copyEq.read32 a (by intro i h; omega))
  have top := (Mem.load32_eq_some_iff.mp (publication m z).top).2
  constructor
  all_goals simp (disch := decide) only [result, descriptor, descriptorAt, Nat.reduceAdd,
    Mem.load32_eq_some_iff, Mem.size_write32, saved.size, copyEq.size, splitReusedArgv,
    published_size m z, Mem.read32_write32_disjoint, heap]
  · omega
  all_goals refine ⟨by omega, ?_⟩
  · exact top
  all_goals exact Mem.read32_write32_same (by simp only [Mem.size_write32, published_size m z]; omega)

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
    Mem.EqOn region (Coreutils.module.initStore (catInitial stdin)).mem (found stdin) :=
  ((CatReadOnly.copied stdin).trans (reservedFrame _)).trans (selectedFrame _)

theorem size (stdin : List UInt8) : (found stdin).size = 1638400 := by
  rw [(readOnly stdin).size, init_memory_size, CatInitialMachine.exact_mem_pages]
  rfl

theorem select (stdin : List UInt8) : (found stdin).load32 1059256 = some 96#32 := by
  refine Mem.load32_eq_some_iff.mpr ⟨by rw [size]; decide, ?_⟩
  rw [(readOnly stdin).read32 1059256 (by intro i h; unfold region; omega)]
  exact CatImage.selector _

def inputs {σ : Type} (host : Host σ) (fuel : Nat) (w : World σ) (stdin : List UInt8) :
    Inputs host fuel (copiedName (readyMalloc stdin)) (found stdin) w := by
  let m := readyMalloc stdin
  have eq : Mem.EqOn region (Coreutils.module.initStore (catInitial stdin)).mem
      (reserve (result (componentMemory (copiedName m)))) :=
    (CatReadOnly.copied stdin).trans (reservedFrame _)
  have h := CatImage.literal (catInitial stdin)
  refine ⟨componentMemory (copiedName m), CatPathComponent.component host fuel w _ (name_bytes stdin),
    layout m (fresh stdin), ?_, ?_, rfl⟩
  · refine Mem.load8_eq_some_iff.mpr ⟨?_, ?_⟩
    · rw [eq.size, init_memory_size, CatInitialMachine.exact_mem_pages]; decide
    · exact (eq.read8 1111443 (by intro i hi; unfold region; omega)).trans h.2
  · refine Mem.load16_eq_some_iff.mpr ⟨?_, ?_⟩
    · rw [eq.size, init_memory_size, CatInitialMachine.exact_mem_pages]; decide
    · exact (eq.read16 1111441 (by intro i hi; unfold region; omega)).trans h.1

#print axioms inputs
#print axioms select
end CatFound
