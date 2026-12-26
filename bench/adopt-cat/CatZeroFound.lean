import CatZeroFrame
import CatFound
open Wasm2Lean Wasi CatArgvColdIntegration CatArgvStartup CatUtilityName CatPathComponent CatLookup
open CatZeroFrame (region copied)
namespace CatZeroFound
set_option maxHeartbeats 600000
set_option maxRecDepth 50000
set_option Elab.async false
attribute [local irreducible] Mem.write8 Mem.write16 Mem.write32 Mem.write64 Mem.writeN Mem.readN Mem.byte Coreutils.module

theorem foundByte (stdin : List UInt8) (i : Nat) (hi : region i) :
    (CatFound.found stdin).byte i = (Coreutils.module.initStore (catInitial stdin)).mem.byte i := by
  have old := (copied stdin).byte i hi
  unfold region at hi
  simp (disch := omega) only [CatFound.found, CatFound.allocatedName, selected, withUtility, validated,
    descriptorAt, withName, withTail, reserve, result, descriptor, CatPathComponent.componentMemory,
    transferred, fourth, third, CatPathComponent.second, CatPathComponent.first, move, pathOut,
    CatUtilityName.frame, Mem.byte_write64_of_disjoint, Mem.byte_write32_of_disjoint,
    Mem.byte_write16_of_disjoint, Mem.byte_write8_of_disjoint]
  exact old

attribute [local semireducible] Mem.byte

private def startsAt (gs : List Value) (lo : Nat) (d : Data) : Bool :=
  match d.mode with
  | .active _ o => decide (lo ≤ dataAddress gs o)
  | _ => true

private theorem foldBefore (gs : List Value) (bytes : ByteArray) (ds : List Data) (i lo : Nat)
    (h : i < lo) (bound : ds.all (startsAt gs lo) = true) :
    (ds.foldl (applyInitData gs) bytes).get! i = bytes.get! i := by
  induction ds generalizing bytes with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.all_cons, Bool.and_eq_true] at bound
    rw [List.foldl_cons, ih _ bound.2]
    unfold applyInitData startsAt at *
    split
    · rename_i index o hm
      simp only [hm, decide_eq_true_eq] at bound
      exact dataFold_get_before _ _ _ _ (by omega)
    · rfl

private theorem initialBefore {σ : Type} (modl : Module) (state : σ) (i lo : Nat)
    (h : i < lo) (bound : modl.datas.all (startsAt (initGlobalsOf modl) lo) = true) :
    (modl.initStore state).mem.byte i = 0 := by
  change (modl.datas.foldl (applyInitData (initGlobalsOf modl))
    (ByteArray.mk (Array.replicate (modl.memLimits.min * Mem.pageSize) 0))).get! i = 0
  rw [foldBefore _ _ _ _ _ h bound, Mem.ba_get!]
  simp only [Array.getElem?_replicate]
  split <;> rfl

theorem initialLow (stdin : List UInt8) (i : Nat) (hi : i < 1048576) :
    (Coreutils.module.initStore (catInitial stdin)).mem.byte i = 0 :=
  initialBefore Coreutils.module (catInitial stdin) i 1048576 hi (by kernel_rfl)

theorem zero (stdin : List UInt8) (i : Nat) (hi : region i) :
    (CatFound.found stdin).byte i = 0 := by
  rw [foundByte stdin i hi]
  rcases hi with low | high
  · exact initialLow stdin i (by omega)
  · exact CatInitialMachine.zero_byte_after_data stdin i (by omega)

#print axioms zero
end CatZeroFound
