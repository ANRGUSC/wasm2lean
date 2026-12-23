/- Exact TLS bytes and writer record derived from startup and f18. -/
import CatCommandParserEntry
import CatCommandTid
open Wasm2Lean CatByteTrace
namespace CatCommandWriterEntry
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000
set_option Elab.async false

theorem tidEntry (stdin : List UInt8) (late45 : CatLocale.Room)
    (fit : 1703936 ≤ late45.mem.size)
    (frame : ∀ i, CatCommandEntryFrame.region i →
      late45.mem.byte i = (CatLocale660Seed.before stdin).byte i) :
    (CatCommandEntryFrame.entry stdin late45).load64 1623752 = some 1#64 := by
  have fit' : 1703936 ≤ (CatCommandEntryFrame.entry stdin late45).size := by
    rw [CatCommandEntryProof.entrySize]
    exact fit
  refine Mem.load64_eq_some_iff.mpr ⟨by omega,?_⟩
  have eq : (CatCommandEntryFrame.entry stdin late45).read64 1623752 =
      (CatLocale660Seed.before stdin).read64 1623752 := by
    apply Mem.read64_congr
    intro i hi
    have h : CatCommandEntryFrame.region (1623752+i) := by unfold CatCommandEntryFrame.region; omega
    rw [CatCommandEntryFrame.entry,CatCommandEntryFrame.dispatchFrame _ _ h,CatCommandEntryFrame.tailFrame _ _ h]
    exact frame _ h
  exact eq.trans (Mem.load64_eq_some_iff.mp (CatCommandTid.writerTid stdin)).2

theorem writer (stdin : List UInt8) (late45 : CatLocale.Room)
    (fit : 1703936 ≤ late45.mem.size)
    (known : Models late45.mem CatCommandModeledTransferCore.known.get)
    (residual : Models late45.mem CatLocaleTailSeed.residual.get)
    (frame : ∀ i, CatCommandEntryFrame.region i →
      late45.mem.byte i = (CatLocale660Seed.before stdin).byte i) :
    CatDefaultReturn.Writer (CatCommandParserEntry.command stdin late45) 1024#32 1668400#32 := by
  apply CatCommandConstructionReadback.writer
  · rw [CatCommandEntryProof.entrySize]; exact fit
  · exact CatCommandEntryProof.seed stdin late45 fit known residual frame
  · exact CatCommandParserEntry.writerFlag stdin late45 fit frame
  · exact tidEntry stdin late45 fit frame

#print axioms tidEntry
#print axioms writer
end CatCommandWriterEntry
