/- From the modeled args_get memory to the real compiled thunk return.
   No allocation, free, length scan or vector-tail premise remains. -/
import CatArgvBuild
import CatArgvHeapState
import CatArgvCleanup
import CatArgvReturnTail

open Wasm2Lean CatArgvBuild CatArgvWarmIntegration CatArgvFinishMemory
open CatArgvRelease CatArgvReleaseMemory CatArgvCleanup CatArgvHeapState
open CatArgvReturnAllocate CatArgvReturnTail CatArgvReturnDrop
namespace CatArgvComplete
set_option maxRecDepth 20000
set_option maxHeartbeats 500000
attribute [local irreducible] Coreutils.f658.n9 Coreutils.f658.n14 Coreutils.f658.n19
  Coreutils.f658.n22 Coreutils.f658.n26 Coreutils.f658.n27 Coreutils.f658.n30
  Coreutils.f816 Coreutils.f813

theorem releases_then_allocates {σ : Type} (host : Host σ) (fuel : Nat)
    (m : Mem) (w : World σ) (g1 : BitVec 32) (z : Fresh m) :
    Coreutils.f658.n14 host (fuel+10) (beforeArgvFree m) w 1048352#32 g1
      1048372#32 1048352#32 3#32 0#32 4#32 1624672#32 1#32 1624688#32
      1#32 20#32 1624704#32 1624676#32 1624720#32 1624712#32 0#64 =
    Coreutils.f658.n27 host (fuel+10) (allocated m) w 1048352#32 g1
      1048372#32 1048352#32 3#32 1624704#32 4#32 1624716#32 1#32 1624688#32
      1#32 12#32 1624736#32 1#32 48#32 4#32 stringFields := by
  have fit := z.fit
  obtain ⟨before, next, _⟩ := before_free_chunk_headers m fit
  have f := first_pointer_release host (fuel+8) _ w 1048352#32 g1 before next
    (before_free_initial_bitmap m fit z.small) (by rw [before_free_size m fit]; omega)
  obtain ⟨vec, cap, cur, prev, lim, victim, bk, fd, small, n⟩ := after_first m z
  have s := second_string_release host (fuel+8) (first m) w 1048352#32 g1
    cur prev lim victim bk fd small n (by rw [first_size m z]; omega)
  have h := releases_temporary_argv host (fuel+10) _ (first m) (second m) w g1 f vec cap s
  obtain ⟨len, data, top, bin, tree, dv, size⟩ := after_second m z
  have i := live_string_selects_return_vector host (fuel+10) _ w g1 len
  have j := return_vector_requests_48 host (fuel+10) _ w g1 _ data
  have a := allocates_actual_return_vector host (fuel+8) _ w g1 top bin tree dv size
    (by rw [second_size m z]; exact fit)
  exact h.trans (i.trans (j.trans (return_allocation_success _ _ _ _ _ _ _ a)))

theorem fills_then_returns {σ : Type} (host : Host σ) (fuel : Nat)
    (m : Mem) (w : World σ) (g1 : BitVec 32) (z : Fresh m) :
    Coreutils.f658.n27 host (fuel+10) (allocated m) w 1048352#32 g1
      1048372#32 1048352#32 3#32 1624704#32 4#32 1624716#32 1#32 1624688#32
      1#32 12#32 1624736#32 1#32 48#32 4#32 stringFields =
    .ok [] ⟨returned m, [.i32 1048368#32, .i32 g1], w⟩ := by
  have fit := z.fit
  have a := one_item_return_stores host (fuel+10) (allocated m) _ _ _ _ (filled m) w g1 stringFields
    (Mem.store64_eq_some (by rw [alloc_size m z]; omega))
    (Mem.store32_eq_some (by rw [Mem.size_write64, alloc_size m z]; omega))
    (Mem.store32_eq_some (by simp only [Mem.size_write32, Mem.size_write64, alloc_size m z]; omega))
    (Mem.store32_eq_some (by simp only [Mem.size_write32, Mem.size_write64, alloc_size m z]; omega))
    (Mem.store32_eq_some (by simp only [Mem.size_write32, Mem.size_write64, alloc_size m z]; omega))
  obtain ⟨cur, prev, lim, victim, bk, fd, small, n⟩ := before_drop m z
  have f := old_vector_drop host (fuel+8) (filled m) w 1048352#32 g1
    cur prev lim victim bk fd small n (by rw [filled_size m z]; omega)
  obtain ⟨count, fields⟩ := after_drop m z
  exact a.trans (drops_prior_vec_and_returns host (fuel+10) _ (dropped m) (counted m) _ w g1
    stringFields vecFields f count (Mem.store32_eq_some (by rw [dropped_size m z]; omega))
    fields (Mem.store64_eq_some (by unfold counted; rw [Mem.size_write32, dropped_size m z]; omega)))

theorem vector_tail {σ : Type} (host : Host σ) (fuel : Nat)
    (m : Mem) (w : World σ) (g1 : BitVec 32) (z : Fresh m) :
    Coreutils.f658.n9 host (fuel+10) (withWrittenArgv m) w 1048352#32 g1
      1048372#32 1048352#32 1#32 4#32 4#32 1624672#32 1#32 1624688#32
      0#32 0#32 0#32 0#32 0#32 0#32 0#64 =
    .ok [] ⟨returned m, [.i32 1048368#32, .i32 g1], w⟩ := by
  exact (builds_single_string host fuel m w g1 z.fit z.small z.tree z.dv).trans
    ((releases_then_allocates host fuel m w g1 z).trans (fills_then_returns host fuel m w g1 z))

#print axioms vector_tail
end CatArgvComplete
