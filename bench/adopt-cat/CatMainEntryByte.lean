/- Canonical sparse data lookup at the main's Once-cell flag. -/
import Coreutils
import Showcase.InitialDataBounds
import Showcase.WasiCatArguments

open Wasm2Lean
namespace CatMainEntryByte
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

def mainOffset : Instrs := .i32Const 1623404#32 ;; Instrs.nil
def mainData : Data := ⟨.active 0 mainOffset, Coreutils.file.slx 1125969 1126233 []⟩

theorem flag_zero (stdin : List UInt8) :
    (Coreutils.module.initStore (Wasi.catInitial stdin)).mem.bytes.get! 1623436 = 0 := by
  have shape : Coreutils.module.datas = Coreutils.datas.l0 ++ [mainData] := by kernel_rfl
  have loc : dataAddress (initGlobalsOf Coreutils.module) mainOffset = 1623404 := by kernel_rfl
  have len : mainData.bytes.length = 264 := by kernel_rfl
  have present : 32 < mainData.bytes.length := by rw [len]; decide
  have pages : Coreutils.module.memLimits.min = 25 := by kernel_rfl
  have fit : 1623404+32 < Coreutils.module.memLimits.min * Mem.pageSize := by rw [pages]; decide
  have val : UInt8.ofNat (getElem mainData.bytes 32 present) = 0 := by kernel_rfl
  have found := init_memory_last_segment_byte Coreutils.module (Wasi.catInitial stdin)
    Coreutils.datas.l0 mainData 0 mainOffset 1623404 32 shape rfl loc present fit
  rw [val] at found
  exact found

private theorem from_segment (stdin : List UInt8) (offset : Nat)
    (present : offset < mainData.bytes.length) (within : 1623404+offset < 1638400) :
    (Coreutils.module.initStore (Wasi.catInitial stdin)).mem.bytes.get! (1623404+offset) =
      UInt8.ofNat (getElem mainData.bytes offset present) := by
  have shape : Coreutils.module.datas = Coreutils.datas.l0 ++ [mainData] := by kernel_rfl
  have loc : dataAddress (initGlobalsOf Coreutils.module) mainOffset = 1623404 := by kernel_rfl
  have pages : Coreutils.module.memLimits.min = 25 := by kernel_rfl
  apply init_memory_last_segment_byte Coreutils.module (Wasi.catInitial stdin)
    Coreutils.datas.l0 mainData 0 mainOffset _ _ shape rfl loc present
  rw [pages]
  exact within

private theorem main_segment_size : mainData.bytes.length = 264 := by kernel_rfl

theorem ctor_slot_word (stdin : List UInt8) :
    (Coreutils.module.initStore (Wasi.catInitial stdin)).mem.load32 1623424 = some 273#32 := by
  let m := (Coreutils.module.initStore (Wasi.catInitial stdin)).mem
  have btn (i : Nat) (lt : i < 264) :
      m.bytes.get! (1623404+i) =
        UInt8.ofNat (getElem mainData.bytes i (by rwa [main_segment_size])) :=
    from_segment stdin i (by rwa [main_segment_size]) (by omega)
  have p0 := btn 20 (by decide)
  have p1 := btn 21 (by decide)
  have p2 := btn 22 (by decide)
  have p3 := btn 23 (by decide)
  have v0 : UInt8.ofNat (getElem mainData.bytes 20 (by rw [main_segment_size]; decide)) = 17 := by kernel_rfl
  have v1 : UInt8.ofNat (getElem mainData.bytes 21 (by rw [main_segment_size]; decide)) = 1 := by kernel_rfl
  have v2 : UInt8.ofNat (getElem mainData.bytes 22 (by rw [main_segment_size]; decide)) = 0 := by kernel_rfl
  have v3 : UInt8.ofNat (getElem mainData.bytes 23 (by rw [main_segment_size]; decide)) = 0 := by kernel_rfl
  rw [v0] at p0; rw [v1] at p1; rw [v2] at p2; rw [v3] at p3
  have pages : Coreutils.module.memLimits.min = 25 := by kernel_rfl
  have size : m.size = 1638400 := by
    rw [show m.size = _ from init_memory_size _ _, pages]; rfl
  change m.load32 1623424 = _
  rw [Mem.load32_eq]
  simp only [Mem.load32Impl, size, Nat.reduceAdd, Mem.readLE] at p0 p1 p2 p3 ⊢
  rw [p0, p1, p2, p3]
  rfl

theorem ctor_table_lookup :
    tableLookup Coreutils.module.elems 273 = some 658 := by
  rw [tableLookup_eq]
  kernel_rfl

theorem ctor_signature : Coreutils.module.funcType 658 = some ⟨[.i32], []⟩ := by kernel_rfl

theorem dispatch_argv_thunk (strict : Bool) (nan : NanChoice) (fuel : Nat)
    (st : Store Wasi.State) (result : BitVec 32) :
    callIndirectFn (mkEnv Coreutils.module (Wasi.host Coreutils.module nan strict) fuel)
      0 ⟨[.i32], []⟩ 273#32 [.i32 result] st =
    invoke (Wasi.host Coreutils.module nan strict) fuel Coreutils.module 658 [.i32 result] st := by
  have tableStatic : Coreutils.module.staticTable = true := by kernel_rfl
  have imports : Coreutils.module.nImportedFuncs = 14 := by kernel_rfl
  have defined : ¬ 658 < Coreutils.module.nImportedFuncs := by rw [imports]; decide
  simp only [callIndirectFn, mkEnv, Wasi.host, tableStatic, ctor_table_lookup,
    ctor_signature, callFn, defined, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
    Nat.not_lt_zero, Bool.false_eq_true, not_false_eq_true, false_or, ↓reduceIte]
  rfl

#print axioms dispatch_argv_thunk
#print axioms ctor_slot_word
#print axioms ctor_table_lookup
#print axioms ctor_signature
#print axioms flag_zero
end CatMainEntryByte
