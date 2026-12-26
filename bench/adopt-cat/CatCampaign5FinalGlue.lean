/- Final composition: the concrete successful locale path and its checked
   data certificate suffice for the end-to-end default cat property. -/
import CatCampaign5Entry
import CatLocaleExecutionBridge
open Wasm2Lean Wasi CatByteTrace
namespace CatCampaign5FinalGlue
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option Elab.async false
attribute [local irreducible] Coreutils.module CatExport.command
theorem io (strict : Bool) (nan : NanChoice) (stdin : List UInt8) (m : Mem)
    (h : CatLocaleExecutionBridge.Result stdin m)
    (call : Coreutils.f660 (Wasi.host Coreutils.module nan strict) 92
      (CatLocale660Seed.before stdin) (CatLocaleEarly.prior stdin)
      1047792#32 0#32 1048192#32 1047928#32 1624688#32 3#32 =
      .ok [] ⟨m,[.i32 1047792#32,.i32 0#32],CatLocaleEarly.prior stdin⟩)
    (budget : Nat) (enough : max 97 ((stdin.length + 65535) / 65536 + 6) ≤ budget) :
    ∃ finalMem events, CatExport.command Coreutils.bytes strict nan budget stdin =
      some (.ok [] ⟨finalMem, [.i32 1048576#32, .i32 0#32],
        ⟨{catInitial stdin with stdin := [], stdout := stdin}, events⟩⟩) := by
  let r := CatLocaleExecutionBridge.room stdin m h
  apply CatCampaign5Entry.conditional_io strict nan stdin r h.size h.known h.residual h.frame _ budget enough
  rw [CatLocaleInputProof.entry]
  exact call
#print axioms io
end CatCampaign5FinalGlue
