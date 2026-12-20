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

#print axioms flag_zero
end CatMainEntryByte
