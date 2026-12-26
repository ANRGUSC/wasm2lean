/- Combine the exact parser seed, cleanup and caller heap layout with the
   preserved writer and exit status. No final observations are hypotheses. -/
import CatHeapResidualStatic
import CatAppletReadbackWriter
import CatAppletResidualStartup
open Wasm2Lean CatAppletParserBridge CatAppletResidualStartup
namespace CatAppletDownstream
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option Elab.async false
attribute [local irreducible] Mem.byte Mem.writeN Mem.write32 Mem.write64 Mem.write8 Mem.write16 Mem.copied CatStartupCopy.Path.effect CatStartupTrace.Path.effect

theorem entryStatic (stdin : List UInt8) (m : Mem) (fit : 1623402 ≤ m.size)
    (frame : ∀ i, 1048576 ≤ i ∧ i < 1623402 → m.byte i = (CatLocale660Seed.before stdin).byte i) :
    StaticReads m := by
  have reads := staticBefore stdin
  have word (a : Nat) (v : BitVec 32) (lo : 1048576 ≤ a) (hi : a+4 ≤ 1623402)
      (h : (CatLocale660Seed.before stdin).load32 a = some v) : m.load32 a = some v :=
    Mem.load32_eq_some_iff.mpr ⟨by omega,
      (Mem.read32_congr (fun i h => frame _ (by omega))).trans (Mem.load32_eq_some_iff.mp h).2⟩
  have long (a : Nat) (v : BitVec 64) (lo : 1048576 ≤ a) (hi : a+8 ≤ 1623402)
      (h : (CatLocale660Seed.before stdin).load64 a = some v) : m.load64 a = some v :=
    Mem.load64_eq_some_iff.mpr ⟨by omega,
      (Mem.read64_congr (fun i h => frame _ (by omega))).trans (Mem.load64_eq_some_iff.mp h).2⟩
  exact ⟨word _ _ (by decide) (by decide) reads.lineA, word _ _ (by decide) (by decide) reads.lineB,
    long _ _ (by decide) (by decide) reads.tableA, long _ _ (by decide) (by decide) reads.tableB,
    word _ _ (by decide) (by decide) reads.downcastA, word _ _ (by decide) (by decide) reads.downcastB⟩

def pre (c : Mem) := CatAppletWriterFrame.pre (matched c)

theorem writerFrame (c : Mem) (h : Seed c) : Mem.EqOn CatAppletWriterFrame.region c (pre c) := by
  have f : Mem.EqOn CatAppletWriterFrame.region c (before c) := (CatAppletResidualFrame.setupFrame c (by have := h.fit; omega)).mono
    (fun i hi => show CatAppletResidualFrame.region i from by
      unfold CatAppletWriterFrame.region at hi
      unfold CatAppletResidualFrame.region
      omega)
  exact f.trans (CatAppletReadbackWriter.frame (before c) (beforeFits c h) h.parser h.residual)

structure Ready (m : Mem) : Prop where
  layout : CatHeap.Layout m
  writer : CatDefaultReturn.Writer m 1024#32 1668400#32
  status : m.load32 1623968 = some 0#32

theorem ready (c : Mem) (h : Seed c)
    (writer : CatDefaultReturn.Writer c 1024#32 1668400#32)
    (status : c.load32 1623968 = some 0#32)
    (heapStatic : CatHeapStaticWords.StaticWords c)
    (header : c.load32 1624668 = some 19#32) :
    Ready (pre c) :=
  ⟨CatHeapResidualStatic.commandLayout c h heapStatic header,
    CatAppletWriterFrame.writerOfFrame (writerFrame c h) _ _ writer,
    CatAppletWriterFrame.exitStatusOfFrame (writerFrame c h) status⟩

#print axioms entryStatic
#print axioms ready
end CatAppletDownstream
