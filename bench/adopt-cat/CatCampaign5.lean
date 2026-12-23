/- Compose the reduced localization obligations with the original end-to-end
   default command theorem and its input-dependent loop budget. -/
import CatLocaleMid
import CatLocaleTailCompose
import CatLocaleTailSeed
import CatAppletParserBridge
import CatBudget

open Wasm2Lean Wasi CatDefaultArguments CatDefaultFlow CatDefaultReturn CatStdinDrain
namespace CatCampaign5
set_option maxRecDepth 100000
set_option maxHeartbeats 500000
set_option Elab.async false
attribute [local irreducible] CatFound.found CatCommand.dispatch CatExport.command Coreutils.module Mem.writeN Mem.write8 Mem.write16 Mem.write32 Mem.write64

/-- Exact canonical localization is derived up to f660. The remaining
    argument helpers and downstream memory observations are explicit
    obligations, never assumed in the public release claim. -/
theorem conditional_io (strict : Bool) (nan : NanChoice)
    (stdin : List UInt8) (late45 : CatLocale.Room) (mem m : Mem)
    (locale : CatLocaleMid.Tail strict nan stdin late45 mem)
    (applet : CatAppletPrefix.Inputs strict nan 81 (CatCommand.dispatch mem) m stdin (CatCommand.prior stdin))
    (writer : Writer m 1024#32 1668400#32)
    (exitStatus : m.load32 1623968 = some 0#32)
    (layout : CatHeap.Layout m)
    (budget : Nat) (enough : max 97 ((stdin.length + 65535) / 65536 + 6) ≤ budget) :
    ∃ finalMem events, CatExport.command Coreutils.bytes strict nan budget stdin =
      some (.ok [] ⟨finalMem, [.i32 1048576#32, .i32 0#32],
        ⟨{catInitial stdin with stdin := [], stdout := stdin}, events⟩⟩) := by
  exact CatBudget.conditional_io strict nan stdin mem m
    (CatLocaleMid.inputs strict nan stdin late45 mem locale)
    applet writer exitStatus layout budget enough

/-- Reduce all remaining post-f660 localization observations to one byte
    model. This still explicitly requires the exact f660 call and the applet
    and final heap obligations; it is not the release theorem. -/
theorem conditional_io_model (strict : Bool) (nan : NanChoice)
    (stdin : List UInt8) (late45 : CatLocale.Room) (m : Mem)
    (fit : 1703936 ≤ late45.mem.size)
    (seed : CatByteTrace.Models late45.mem CatLocaleTailMemory.seed.get)
    (call : Coreutils.f660 (Wasi.host Coreutils.module nan strict) 92
      ((CatLocaleMid.frames stdin late45).snap 44) (CatLocaleEarly.prior stdin)
      1047792#32 0#32 1048192#32 1047928#32 1624688#32 3#32 =
      .ok [] ⟨late45.mem,[.i32 1047792#32,.i32 0#32],CatLocaleEarly.prior stdin⟩)
    (applet : CatAppletPrefix.Inputs strict nan 81
      (CatCommand.dispatch (CatLocaleDrop.result ((CatLocaleMid.frames stdin late45).snap 101)))
      m stdin (CatCommand.prior stdin))
    (writer : Writer m 1024#32 1668400#32)
    (exitStatus : m.load32 1623968 = some 0#32)
    (layout : CatHeap.Layout m)
    (budget : Nat) (enough : max 97 ((stdin.length + 65535) / 65536 + 6) ≤ budget) :
    ∃ finalMem events, CatExport.command Coreutils.bytes strict nan budget stdin =
      some (.ok [] ⟨finalMem, [.i32 1048576#32, .i32 0#32],
        ⟨{catInitial stdin with stdin := [], stdout := stdin}, events⟩⟩) := by
  exact conditional_io strict nan stdin late45 _ m
    (CatLocaleTailCompose.derive strict nan stdin late45 fit seed call)
    applet writer exitStatus layout budget enough

/-- Compose the reduced parser and cleanup bridge with the split locale byte
    model. The explicit outstanding execution and memory premises remain. -/
theorem conditional_io_reduced (strict : Bool) (nan : NanChoice)
    (stdin : List UInt8) (late45 : CatLocale.Room) (m : Mem)
    (fit : 1703936 ≤ late45.mem.size)
    (known : CatByteTrace.Models late45.mem CatLocaleTailSeed.known.get)
    (residual : CatByteTrace.Models late45.mem CatLocaleTailSeed.residual.get)
    (call : Coreutils.f660 (Wasi.host Coreutils.module nan strict) 92
      ((CatLocaleMid.frames stdin late45).snap 44) (CatLocaleEarly.prior stdin)
      1047792#32 0#32 1048192#32 1047928#32 1624688#32 3#32 =
      .ok [] ⟨late45.mem,[.i32 1047792#32,.i32 0#32],CatLocaleEarly.prior stdin⟩)
    (applet : CatAppletParserBridge.Reduced strict nan 81
      (CatCommand.dispatch (CatLocaleDrop.result ((CatLocaleMid.frames stdin late45).snap 101)))
      m stdin (CatCommand.prior stdin))
    (writer : Writer m 1024#32 1668400#32)
    (exitStatus : m.load32 1623968 = some 0#32)
    (layout : CatHeap.Layout m)
    (budget : Nat) (enough : max 97 ((stdin.length + 65535) / 65536 + 6) ≤ budget) :
    ∃ finalMem events, CatExport.command Coreutils.bytes strict nan budget stdin =
      some (.ok [] ⟨finalMem, [.i32 1048576#32, .i32 0#32],
        ⟨{catInitial stdin with stdin := [], stdout := stdin}, events⟩⟩) := by
  exact conditional_io_model strict nan stdin late45 m fit
    (CatLocaleTailSeed.assemble _ known residual) call
    (CatAppletParserBridge.inputs applet) writer exitStatus layout budget enough

#print axioms conditional_io_reduced
#print axioms conditional_io_model
#print axioms conditional_io
end CatCampaign5
