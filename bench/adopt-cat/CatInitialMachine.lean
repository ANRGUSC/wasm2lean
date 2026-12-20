/- Exact decoded initialization facts for the canonical no-options guest. -/
import Coreutils
import Showcase.InitialDataBounds
import Showcase.WasiCatArguments

open Wasm2Lean
namespace CatInitialMachine
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option linter.all false

theorem no_start_section : Coreutils.module.start = none := by kernel_rfl
theorem exact_initial_globals : initGlobalsOf Coreutils.module = [.i32 1048576#32, .i32 0#32] := by kernel_rfl
theorem exact_mem_pages : Coreutils.module.memLimits.min = 25 := by kernel_rfl
theorem exact_initialized_data_end :
    Coreutils.module.datas.all (initDataEndsBy (initGlobalsOf Coreutils.module) 1623668) = true := by
  kernel_rfl

theorem all_after_initial_data (i : Nat) (hi : 1623668 ≤ i) :
    Coreutils.module.datas.all (initDataEndsBy (initGlobalsOf Coreutils.module) i) = true := by
  apply List.all_eq_true.mpr
  intro x hx
  have old := List.all_eq_true.mp exact_initialized_data_end x hx
  unfold initDataEndsBy at *
  split
  · rename_i ty offset e
    rw [e, decide_eq_true_eq] at old
    rw [decide_eq_true_eq]
    omega
  · rfl

theorem zero_byte_after_data (stdin : List UInt8) (i : Nat) (hi : 1623668 ≤ i) :
    (Coreutils.module.initStore (Wasi.catInitial stdin)).mem.bytes.get! i = 0 :=
  init_memory_byte_past _ _ _ (all_after_initial_data i hi)

theorem guard_zero (stdin : List UInt8) :
    (Coreutils.module.initStore (Wasi.catInitial stdin)).mem.load32 1623672 = some 0#32 := by
  let mem := (Coreutils.module.initStore (Wasi.catInitial stdin)).mem
  have bounds : 1623672+4 ≤ mem.size := by
    rw [show mem.size = Coreutils.module.memLimits.min * Mem.pageSize from init_memory_size _ _, exact_mem_pages]
    decide
  change mem.load32 1623672 = _
  rw [Mem.load32_eq]
  simp only [Mem.load32Impl, bounds, ↓reduceIte, Mem.readLE]
  have q0 : mem.bytes.get! 1623672 = 0 := zero_byte_after_data _ _ (by decide)
  have q1 : mem.bytes.get! 1623673 = 0 := zero_byte_after_data _ _ (by decide)
  have q2 : mem.bytes.get! 1623674 = 0 := zero_byte_after_data _ _ (by decide)
  have q3 : mem.bytes.get! 1623675 = 0 := zero_byte_after_data _ _ (by decide)
  simp only [Nat.reduceAdd, q0, q1, q2, q3]
  rfl

#print axioms no_start_section
#print axioms exact_initial_globals
#print axioms guard_zero
end CatInitialMachine
