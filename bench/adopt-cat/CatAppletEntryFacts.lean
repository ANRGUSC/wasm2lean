/- Grow-aware exact-entry frames discharge the parser's static residuals,
   the last heap header, and the remaining caller reads. -/
import CatAppletDownstream
import CatHeapEntryHeader
import CatParserResidualCore
import CatCommandParserEntry
open Wasm2Lean CatAppletParserBridge CatCommandParserEntry
namespace CatAppletEntryFacts
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option Elab.async false
attribute [local irreducible] Mem.byte Mem.writeN Mem.write32 Mem.write64 Mem.write8 Mem.write16 Mem.copied CatStartupCopy.Path.effect CatStartupTrace.Path.effect

theorem entryByte (stdin : List UInt8) (late45 : CatLocale.Room)
    (frame : ∀ i, CatCommandEntryFrame.region i → late45.mem.byte i = (CatLocale660Seed.before stdin).byte i)
    (i : Nat) (h : CatCommandEntryFrame.region i) :
    (CatCommandEntryFrame.entry stdin late45).byte i = (CatLocale660Seed.before stdin).byte i := by
  rw [CatCommandEntryFrame.entry, CatCommandEntryFrame.dispatchFrame _ i h, CatCommandEntryFrame.tailFrame _ i h]
  exact frame i h

theorem commandByte (stdin : List UInt8) (late45 : CatLocale.Room)
    (frame : ∀ i, CatCommandEntryFrame.region i → late45.mem.byte i = (CatLocale660Seed.before stdin).byte i)
    (i : Nat) (h : 1048576 ≤ i ∧ i < 1623402) :
    (command stdin late45).byte i = (CatLocale660Seed.before stdin).byte i := by
  rw [(CatCommandConstructionReadback.staticFrame _).byte i h]
  exact entryByte stdin late45 frame i (by unfold CatCommandEntryFrame.region; omega)

theorem fitCommand (stdin : List UInt8) (late45 : CatLocale.Room) (fit : 1703936 ≤ late45.mem.size) :
    1703936 ≤ (command stdin late45).size := by
  rw [command, CatCommandConstructionReadback.size, CatCommandEntryProof.entrySize]
  exact fit

theorem staticResidual (stdin : List UInt8) (late45 : CatLocale.Room)
    (frame : ∀ i, CatCommandEntryFrame.region i → late45.mem.byte i = (CatLocale660Seed.before stdin).byte i) :
    CatByteTrace.Models (command stdin late45) CatParserResidualCore.staticSeed.get :=
  CatParserResidualCore.staticOfByteFrame stdin _ (commandByte stdin late45 frame)

theorem heapStatic (stdin : List UInt8) (late45 : CatLocale.Room) (fit : 1703936 ≤ late45.mem.size)
    (frame : ∀ i, CatCommandEntryFrame.region i → late45.mem.byte i = (CatLocale660Seed.before stdin).byte i) :
    CatHeapStaticWords.StaticWords (command stdin late45) :=
  CatHeapStaticWords.staticOfByteFrame stdin _ (Nat.le_trans (by decide) (fitCommand stdin late45 fit))
    (commandByte stdin late45 frame)

theorem header (stdin : List UInt8) (late45 : CatLocale.Room) (fit : 1703936 ≤ late45.mem.size)
    (frame : ∀ i, CatCommandEntryFrame.region i → late45.mem.byte i = (CatLocale660Seed.before stdin).byte i) :
    (command stdin late45).load32 1624668 = some 19#32 := by
  have f : 1624672 ≤ (CatCommandEntryFrame.entry stdin late45).size := by
    rw [CatCommandEntryProof.entrySize]; omega
  exact CatHeapEntryHeader.commandHeader _ (CatHeapEntryHeader.headerOfByteFrame stdin _ f
    (fun i hi => entryByte stdin late45 frame i (by unfold CatCommandEntryFrame.region; omega)))

theorem residualReads (stdin : List UInt8) (late45 : CatLocale.Room) (fit : 1703936 ≤ late45.mem.size)
    (frame : ∀ i, CatCommandEntryFrame.region i → late45.mem.byte i = (CatLocale660Seed.before stdin).byte i)
    (seed : Seed (command stdin late45)) : ResidualReadbacks (matched (command stdin late45)) := by
  have stat := CatAppletDownstream.entryStatic stdin (command stdin late45)
    (Nat.le_trans (by decide) (fitCommand stdin late45 fit)) (commandByte stdin late45 frame)
  have cold := CatCommandParserEntry.coldReadbacks stdin late45 fit frame
  exact CatAppletResidualFrame.residualOfCommand _ seed
    ⟨stat.lineA,stat.lineB,stat.tableA,stat.tableB,stat.downcastA,stat.downcastB,cold.1,cold.2⟩

theorem ready (stdin : List UInt8) (late45 : CatLocale.Room) (fit : 1703936 ≤ late45.mem.size)
    (frame : ∀ i, CatCommandEntryFrame.region i → late45.mem.byte i = (CatLocale660Seed.before stdin).byte i)
    (seed : Seed (command stdin late45))
    (writer : CatDefaultReturn.Writer (command stdin late45) 1024#32 1668400#32)
    (status : (command stdin late45).load32 1623968 = some 0#32) :
    CatAppletDownstream.Ready (CatAppletDownstream.pre (command stdin late45)) :=
  CatAppletDownstream.ready _ seed writer status (heapStatic stdin late45 fit frame) (header stdin late45 fit frame)

#print axioms residualReads
#print axioms ready
end CatAppletEntryFacts
