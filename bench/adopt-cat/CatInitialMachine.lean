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
  have fileSize : Coreutils.file.len = 1218610 := by kernel_rfl
  have slen (a b : Nat) (lo : a ≤ b) (hi : b ≤ 1218610) :
      (Coreutils.file.slx a b []).length = b-a := by
    have h : b ≤ Coreutils.file.len := by rwa [fileSize]
    rw [Decode.File.slx_eq _ _ _ _ lo h]
    exact Decode.File.sl_length _ _ _ lo h
  let b1 := Coreutils.file.slx 551134 1125960 []
  let b2 := Coreutils.file.slx 1125969 1126233 []
  let p1 := (.i32Const 1048576#32 ;; Instrs.nil : Instrs)
  let p2 := (.i32Const 1623404#32 ;; Instrs.nil : Instrs)
  have shape : Coreutils.module.datas = [⟨.active 0 p1, b1⟩, ⟨.active 0 p2, b2⟩] := by kernel_rfl
  have small (xs ys : List Nat) (i j : Instrs) (x y : Nat)
      (a1 : dataAddress (initGlobalsOf Coreutils.module) i = x)
      (a2 : dataAddress (initGlobalsOf Coreutils.module) j = y)
      (one : x+xs.length ≤ 1623668) (two : y+ys.length ≤ 1623668) :
      ([⟨.active 0 i, xs⟩, ⟨.active 0 j, ys⟩] : List Data).all
        (initDataEndsBy (initGlobalsOf Coreutils.module) 1623668) = true := by
    simp only [List.all_cons, List.all_nil, initDataEndsBy, a1, a2,
      decide_eq_true_eq.mpr one, decide_eq_true_eq.mpr two, Bool.and_self]
  rw [shape]
  exact small b1 b2 p1 p2 1048576 1623404 (by kernel_rfl) (by kernel_rfl)
    (by dsimp only [b1]; rw [slen 551134 1125960 (by decide) (by decide)]; decide)
    (by dsimp only [b2]; rw [slen 1125969 1126233 (by decide) (by decide)]; decide)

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
theorem zero_load32_of_tail (m : Mem) (a : Nat) (fits : a+4 ≤ m.size)
    (zero : ∀ i, a ≤ i → m.bytes.get! i = 0) : m.load32 a = some 0#32 := by
  rw [Mem.load32_eq]
  simp only [Mem.load32Impl, fits, ↓reduceIte, Mem.readLE]
  rw [zero a (by omega), zero (a+1) (by omega), zero (a+1+1) (by omega),
    zero (a+1+1+1) (by omega)]
  rfl

theorem zero_load8_of_byte (m : Mem) (a : Nat) (fits : a+1 ≤ m.size)
    (zero : m.bytes.get! a = 0) : m.load8 a = some 0#8 := by
  rw [Mem.load8_eq]
  simp only [Mem.load8Impl, fits, ↓reduceIte, Mem.readLE, zero]
  rfl

theorem initial_stdin_fields (stdin : List UInt8) :
    let mem := (Coreutils.module.initStore (Wasi.catInitial stdin)).mem
    mem.load8 1623772 = some 0#8 ∧
    mem.load32 1623780 = some 0#32 ∧
    mem.load32 1623784 = some 0#32 ∧
    mem.load32 1623788 = some 0#32 := by
  let mem := (Coreutils.module.initStore (Wasi.catInitial stdin)).mem
  have hsize : mem.size = 1638400 := by
    rw [show mem.size = _ from init_memory_size _ _, exact_mem_pages]
    rfl
  have hz (i : Nat) (hi : 1623668 ≤ i) : mem.bytes.get! i = 0 :=
    zero_byte_after_data stdin i hi
  change mem.load8 1623772 = _ ∧ mem.load32 1623780 = _ ∧ mem.load32 1623784 = _ ∧ mem.load32 1623788 = _
  exact ⟨zero_load8_of_byte mem _ (by omega) (hz _ (by omega)),
    zero_load32_of_tail mem _ (by omega) (fun i hi => hz i (by omega)),
    zero_load32_of_tail mem _ (by omega) (fun i hi => hz i (by omega)),
    zero_load32_of_tail mem _ (by omega) (fun i hi => hz i (by omega))⟩

#print axioms initial_stdin_fields

/-- Allocator metadata is initially zero because both words lie beyond the
    final active data initializer. This does not assume that bytes read from
    within the actual guest are zero after arbitrary calls. -/
theorem allocator_first_words_zero (stdin : List UInt8) :
    let mem := (Coreutils.module.initStore (Wasi.catInitial stdin)).mem
    mem.load32 1624184 = some 0#32 ∧ mem.load32 1624632 = some 0#32 := by
  let mem := (Coreutils.module.initStore (Wasi.catInitial stdin)).mem
  have hsize : mem.size = 1638400 := by
    rw [show mem.size = _ from init_memory_size _ _, exact_mem_pages]
    rfl
  have h (a : Nat) (lo : 1623668 ≤ a) (hi : a+4 ≤ 1638400) : mem.load32 a = some 0#32 :=
    zero_load32_of_tail mem a (by omega)
      (fun i ge => zero_byte_after_data stdin i (by omega))
  exact ⟨h 1624184 (by decide) (by decide), h 1624632 (by decide) (by decide)⟩

#print axioms allocator_first_words_zero
end CatInitialMachine
