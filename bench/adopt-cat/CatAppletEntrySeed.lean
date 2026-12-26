/- Assemble the complete finite f26 input and post-parser residual model
   from the same exact f18 execution and startup frame. -/
import CatAppletEntryFacts
import CatParserResidualSeed
open Wasm2Lean CatByteTrace CatAppletParserBridge CatCommandParserEntry
namespace CatAppletEntrySeed
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option Elab.async false
attribute [local irreducible] Mem.byte Mem.writeN Mem.write32 Mem.write64 Mem.write8 Mem.write16 Mem.copied CatStartupCopy.Path.effect CatStartupTrace.Path.effect

theorem seed (stdin : List UInt8) (late45 : CatLocale.Room)
    (fit : 1703936 ≤ late45.mem.size)
    (known : Models late45.mem CatCommandModeledTransferCore.known.get)
    (residual : Models late45.mem CatLocaleTailSeed.residual.get)
    (frame : ∀ i, CatCommandEntryFrame.region i →
      late45.mem.byte i = (CatLocale660Seed.before stdin).byte i)
    (name : (command stdin late45).load32 1624684 = some 19#32)
    (nextName : (command stdin late45).load32 1624700 = some 19#32) :
    Seed (command stdin late45) := by
  have hEntry := CatCommandEntryProof.seed stdin late45 fit known residual frame
  have fitEntry : 1703936 ≤ (CatCommandEntryFrame.entry stdin late45).size := by
    rw [CatCommandEntryProof.entrySize]
    exact fit
  exact CatParserResidualSeed.seed _ (CatAppletEntryFacts.fitCommand stdin late45 fit) name nextName
    (CatCommandConstructionReadback.byteModel _ fitEntry hEntry)
    (CatAppletEntryFacts.staticResidual stdin late45 frame)
    (CatCommandParserEntry.parser stdin late45 fit known residual frame)

#print axioms seed
end CatAppletEntrySeed
