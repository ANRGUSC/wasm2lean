/- The end-to-end continuation of the exact locale call. All downstream
   applet, writer, status and heap observations are derived. -/
import CatCampaign5
import CatAppletReduced
import CatAppletEntrySeed
import CatLocaleOutputProof
import CatCommandWriterEntry
open Wasm2Lean Wasi CatByteTrace
namespace CatCampaign5Entry
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option Elab.async false
attribute [local irreducible] CatFound.found CatCommand.dispatch CatExport.command Coreutils.module Mem.writeN Mem.write8 Mem.write16 Mem.write32 Mem.write64 CatStartupCopy.Path.effect CatStartupTrace.Path.effect

theorem conditional_io (strict : Bool) (nan : NanChoice)
    (stdin : List UInt8) (late45 : CatLocale.Room)
    (fit : late45.mem.size = 1703936)
    (known : Models late45.mem CatCommandModeledTransferCore.known.get)
    (residual : Models late45.mem CatLocaleTailSeed.residual.get)
    (frame : ∀ i, CatCommandEntryFrame.region i →
      late45.mem.byte i = (CatLocale660Seed.before stdin).byte i)
    (call : Coreutils.f660 (Wasi.host Coreutils.module nan strict) 92
      ((CatLocaleMid.frames stdin late45).snap 44) (CatLocaleEarly.prior stdin)
      1047792#32 0#32 1048192#32 1047928#32 1624688#32 3#32 =
      .ok [] ⟨late45.mem,[.i32 1047792#32,.i32 0#32],CatLocaleEarly.prior stdin⟩)
    (budget : Nat) (enough : max 97 ((stdin.length + 65535) / 65536 + 6) ≤ budget) :
    ∃ finalMem events, CatExport.command Coreutils.bytes strict nan budget stdin =
      some (.ok [] ⟨finalMem, [.i32 1048576#32, .i32 0#32],
        ⟨{catInitial stdin with stdin := [], stdout := stdin}, events⟩⟩) := by
  have hf := Nat.le_of_eq fit.symm
  have name := CatCommandParserEntry.nameHeader stdin late45 hf frame
  have writer := CatCommandWriterEntry.writer stdin late45 hf known residual frame
  have status := CatCommandParserEntry.exitStatus stdin late45 hf frame
  have nextName := (CatAppletCommandFacts.facts stdin late45 hf known residual frame).nextName
  let h := CatAppletEntrySeed.seed stdin late45 hf known residual frame name nextName
  let applet := CatAppletReduced.reduced strict nan stdin late45 fit known residual frame h
  have ready := CatAppletEntryFacts.ready stdin late45 hf frame h writer status
  exact CatCampaign5.conditional_io_reduced strict nan stdin late45 (CatAppletReduced.output stdin late45) hf
    (CatLocaleOutputProof.known _ known) residual call applet ready.writer ready.status ready.layout budget enough

#print axioms conditional_io
end CatCampaign5Entry
