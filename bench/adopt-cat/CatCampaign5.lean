/- Compose the reduced localization obligations with the original end-to-end
   default command theorem and its input-dependent loop budget. -/
import CatLocaleMid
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

#print axioms conditional_io
end CatCampaign5
