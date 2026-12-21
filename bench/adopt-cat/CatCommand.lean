/- Byte-level composition for the default uutils command.
   This is a conditional theorem. The remaining helper calls and preheader
   facts are obligations to prove on the exact binary, not host assumptions. -/
import CatExport
import Wasm2Lean.Fuel
import CatDispatchAllocation
import CatArgvStartup
import CatLookup
import CatLocale
import CatAppletPrefix
import CatHeap

open Wasm2Lean Wasm2Lean.Wasi CatArgvColdIntegration CatDefaultArguments
open CatDefaultFlow CatDefaultReturn CatStdinDrain
namespace CatCommand
set_option maxRecDepth 30000
set_option maxHeartbeats 900000
attribute [local irreducible] Coreutils.module Coreutils.f16 Coreutils.f99.n6 Coreutils.f99.n52
  Coreutils.f105 Coreutils.f17 Coreutils.f17.n143 Coreutils.f813 CatExport.command

def prior (stdin : List UInt8) : List Event :=
  ⟨.imp 4, [.i32 1047404#32, .i32 1047400#32], 25, some [.i32 0#32]⟩ :: (argWorld stdin).trace

def dispatch (mem : Mem) : Mem :=
  dispatchMemory (CatDispatchAllocation.reserved mem) 1658992#32 1624688#32 3#32 1624748#32 1624748#32

/-- Execute the exported _start from the decoded, initialized bytes. All
    returns after the preheader, including the three destructor calls, are
    derived. The preheader includes the writer state and the heap words
    used by the destructor trace. No output or I/O result is a premise. -/
theorem conditional_command (strict : Bool) (nan : NanChoice) (fuel : Nat)
    (stdin : List UInt8) (found mem m : Mem)
    (name : CatLookup.Inputs (Wasi.host Coreutils.module nan strict) fuel
      (CatArgvStartup.copiedName (readyMalloc stdin)) found (argWorld stdin))
    (select : found.load32 1059256 = some 96#32)
    (locale : CatLocale.Inputs (Wasi.host Coreutils.module nan strict) fuel found mem (argWorld stdin)
      ⟨catInitial stdin, prior stdin⟩)
    (sentinel : mem.load32 1048432 = some 4294967295#32)
    (allocator : CatDispatchAllocation.Layout mem)
    (applet : CatAppletPrefix.Inputs strict nan fuel (dispatch mem) m stdin (prior stdin))
    (writer : Writer m 1024#32 1668400#32)
    (quiet : m.load8 982477 = some 0#8)
    (noError : m.load32 982492 = some 0#32)
    (noAlloc : m.load32 982484 = some 0#32)
    (exitStatus : m.load32 1623968 = some 0#32)
    (layout : CatHeap.Layout m)
    (positive : 0 < fuel)
    (adequate : (stdin.length + 65535) / 65536 < fuel+11) :
    CatExport.command Coreutils.bytes strict nan (fuel+16) stdin =
      some (.ok [] ⟨finished (CatHeap.released m (catInitial stdin)), [.i32 1048576#32, .i32 0#32],
        ⟨{catInitial stdin with stdin := [], stdout := stdin},
          drainTrace m.pages (chunks (catInitial stdin)) (CatAppletInit.trace (dispatch mem) m (prior stdin))⟩⟩) := by
  let w : World State := ⟨catInitial stdin, prior stdin⟩
  have startup := CatArgvStartup.startup strict nan fuel stdin found mem (argWorld stdin) w
    3#32 1624688#32 1624688#32 3#32 1624748#32 1624748#32 1059256#32 1048432#32
    1059256#32 1624672#32 0#64 (CatLookup.lookup name (CatArgvStartup.name_bytes stdin)) select (CatLocale.locale locale) sentinel
  have prefixStep := CatAppletPrefix.to_preheader applet writer.ready
  have alloc := CatDispatchAllocation.allocate (Wasi.host Coreutils.module nan strict)
    (fuel+10) mem w allocator
  have fits := allocator.fit
  have vectorFits : (1658992#32).toNat + 12 ≤ (CatDispatchAllocation.reserved mem).size := by
    rw [CatDispatchAllocation.size]
    exact Nat.le_trans (by decide : 1658992+12 ≤ 1659008) fits
  have stackFits : 1048536 ≤ (CatDispatchAllocation.reserved mem).size := by
    rw [CatDispatchAllocation.size]
    omega
  rw [CatExport.command_eq]
  apply congrArg some
  exact CatHeap.copy strict nan fuel (fuel+9) stdin (prior stdin) (CatAppletInit.trace (dispatch mem) m (prior stdin))
    mem (CatDispatchAllocation.reserved mem) m w 3#32 1624688#32 1624688#32 3#32 1624748#32 1624748#32 1059256#32 1048432#32
    0#64 1658992#32 1024#32 8192#32 1060356#32 1670780#32 1676248#32 1624688#32 1679440#32
    45#32 1#32 1670780#32 982431#32 1670896#32 16768734776706384730#64 1#32 0#32 0#32 0#32
    1601765980019928199#64 1113540#32 1#32 0#32 4295949980#64 982512#64 8590917104#64 982528#64
    12885884416#64 982688#32 0#32 0#32 4776226971451394#64 982536#32 4765042876612610#64
    1676248#32 982521#32 982523#32 1670924#32 0#64 0#32 0#64
    startup (by decide) alloc vectorFits stackFits prefixStep (CatAppletPrefix.ready applet)
    adequate rfl rfl quiet rfl writer noError noAlloc exitStatus positive layout

#print axioms conditional_command

/-- A normal return fixes the entire store, including memory and trace,
    for every larger budget. This argument is independent of the guest. -/
theorem return_stable {bytes : List Nat} {strict : Bool} {nan : NanChoice}
    {lo hi : Nat} {stdin : List UInt8} {st : Store State}
    (le : lo ≤ hi)
    (ok : CatExport.command bytes strict nan lo stdin = some (.ok [] st)) :
    CatExport.command bytes strict nan hi stdin = some (.ok [] st) := by
  unfold CatExport.command at *
  cases dec : decode bytes with
  | none => simp [dec] at ok
  | some modl =>
    cases init : modl.start with
    | some f => simp [dec, init, guard, failure] at ok
    | none =>
      cases entry : Link.findExport modl 0 [95, 115, 116, 97, 114, 116] with
      | none => simp [dec, init, entry, guard] at ok
      | some idx =>
        simp [dec, init, entry, guard] at ok ⊢
        have finished : invoke (Wasi.host modl nan strict) lo modl idx []
            (modl.initStore (catInitial stdin)) ≠ .oof := by rw [ok]; nofun
        rw [← Fuel.invoke_stable _ _ _ _ _ _ _ le finished]
        exact ok

/-- Under the same explicit startup and layout obligations, all larger
    budgets consume the complete input, return normally, and change only
    stdin and stdout in the WASI state. No extra startup replay is needed. -/
theorem conditional_io (strict : Bool) (nan : NanChoice) (fuel : Nat)
    (stdin : List UInt8) (found mem m : Mem)
    (name : CatLookup.Inputs (Wasi.host Coreutils.module nan strict) fuel
      (CatArgvStartup.copiedName (readyMalloc stdin)) found (argWorld stdin))
    (select : found.load32 1059256 = some 96#32)
    (locale : CatLocale.Inputs (Wasi.host Coreutils.module nan strict) fuel found mem (argWorld stdin)
      ⟨catInitial stdin, prior stdin⟩)
    (sentinel : mem.load32 1048432 = some 4294967295#32)
    (allocator : CatDispatchAllocation.Layout mem)
    (applet : CatAppletPrefix.Inputs strict nan fuel (dispatch mem) m stdin (prior stdin))
    (writer : Writer m 1024#32 1668400#32)
    (quiet : m.load8 982477 = some 0#8)
    (noError : m.load32 982492 = some 0#32)
    (noAlloc : m.load32 982484 = some 0#32)
    (exitStatus : m.load32 1623968 = some 0#32)
    (layout : CatHeap.Layout m)
    (positive : 0 < fuel)
    (adequate : (stdin.length + 65535) / 65536 < fuel+11) (budget : Nat)
    (enough : fuel+16 ≤ budget) :
    ∃ finalMem events, CatExport.command Coreutils.bytes strict nan budget stdin =
      some (.ok [] ⟨finalMem, [.i32 1048576#32, .i32 0#32],
        ⟨{catInitial stdin with stdin := [], stdout := stdin}, events⟩⟩) :=
  ⟨_, _, return_stable enough (conditional_command strict nan fuel stdin found mem m
    name select locale sentinel allocator applet writer quiet noError noAlloc exitStatus
    layout positive adequate)⟩

#print axioms conditional_io
end CatCommand
