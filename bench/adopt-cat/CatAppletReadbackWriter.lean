/- Compose the argument parser, two frees, parser cleanup and final caller
   stores for the writer and exit status. This is independent of the
   parser's result values and uses only its checked effects. -/
import CatAppletParseFrame
import CatAppletParseReadback
open Wasm2Lean CatHeapTrace CatStartupTrace
namespace CatAppletReadbackWriter
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option Elab.async false

def pre (m : Mem) : Mem :=
  CatAppletWriterFrame.pre
    (CatAppletPostMatches.after (CatAppletParseReadback.after (CatAppletParseWords.after m)))

private theorem freesFrame (m : Mem) : Mem.EqOn CatAppletWriterFrame.region m (CatAppletParseReadback.after m) := by
  constructor
  · exact CatAppletParseReadback.sizeAfter m
  · simp only [CatAppletParseReadback.after, CatAppletFree.releasedArgs, CatAppletFree.releasedName,
      CatAppletFree.t816_1624688, CatAppletFree.t816_1669904, Trace.effect, Mem.maxPages_write32]
  · intro i hi
    have h : i < 1624160 := by unfold CatAppletWriterFrame.region at hi; omega
    simp (disch := omega) only [CatAppletParseReadback.after, CatAppletFree.releasedArgs,
      CatAppletFree.releasedName, CatAppletFree.t816_1624688, CatAppletFree.t816_1669904,
      Trace.effect, Mem.byte_write32_of_disjoint]

theorem frame (m : Mem) (fit : 1703936 ≤ m.size)
    (h : CatByteTrace.Models m CatParseMatchesData.snapshot0.get)
    (hr : Trace.Models (CatAppletParseReadback.after (CatAppletParseWords.after m))
        CatAppletParseReadback.residual.get) :
    Mem.EqOn CatAppletWriterFrame.region m (pre m) := by
  let parsed := CatAppletParseWords.after m
  let released := CatAppletParseReadback.after parsed
  let matchMem := CatAppletPostMatches.after released
  have sz : 1703936 ≤ parsed.size := by change 1703936 ≤ (CatAppletParseWords.after m).size; rw [CatAppletParseWords.sizeAfter]; exact fit
  have hs := CatAppletParseReadback.seed parsed sz (CatAppletParseWords.byteModel m fit h) hr
  have dropFrame : Mem.EqOn CatAppletWriterFrame.region released matchMem :=
    ((Snapshot.applyPath_sound CatDropMatchesData.t0 released CatDropMatchesData.snapshot0
      CatDropMatchesData.finalSnapshot hs CatDropMatchesData.verified).2.2).mono
      (by intro i hi; unfold CatAppletWriterFrame.region at hi; exact Or.inl (by omega))
  exact (CatAppletParseFrame.writerFrame m).trans ((freesFrame parsed).trans
    (dropFrame.trans (CatAppletWriterFrame.preserved matchMem)))

theorem writer (m : Mem) (fit : 1703936 ≤ m.size)
    (h : CatByteTrace.Models m CatParseMatchesData.snapshot0.get)
    (hr : Trace.Models (CatAppletParseReadback.after (CatAppletParseWords.after m))
        CatAppletParseReadback.residual.get)
    (c p : BitVec 32) (hw : CatDefaultReturn.Writer m c p) :
    CatDefaultReturn.Writer (pre m) c p :=
  CatAppletWriterFrame.writerOfFrame (frame m fit h hr) c p hw

theorem exitStatus (m : Mem) (fit : 1703936 ≤ m.size)
    (h : CatByteTrace.Models m CatParseMatchesData.snapshot0.get)
    (hr : Trace.Models (CatAppletParseReadback.after (CatAppletParseWords.after m))
        CatAppletParseReadback.residual.get)
    (hw : m.load32 1623968 = some 0#32) :
    (pre m).load32 1623968 = some 0#32 :=
  CatAppletWriterFrame.exitStatusOfFrame (frame m fit h hr) hw

#print axioms frame
#print axioms writer
#print axioms exitStatus
end CatAppletReadbackWriter
