/- Derive the final heap layout from the exact parser/cleanup and static image. -/
import CatHeapStaticWords
import CatAppletHeapLayout
open Wasm2Lean CatByteTrace CatAppletParserBridge CatHeapTrace CatStartupTrace CatAppletPrefix
namespace CatHeapResidualStatic
open CatHeapStaticWords
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option Elab.async false
theorem residual (m : Mem) (fit : 1680928 ≤ m.size) (h : StaticWords m)
    (last : m.load32 1624668 = some 19#32) : Trace.Models m CatAppletHeapLayout.residual.get := by
  apply CatAppletObservation.modelsOfWords _ _ fit
  intro a v hv
  simp only [CatAppletHeapLayout.residual, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hv
  rcases hv with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  all_goals first | exact h.a | exact h.b | exact h.c | exact h.d | exact h.e | exact last

def region (i : Nat) : Prop :=
  1624668 ≤ i ∧ i < 1624672

private theorem initialFrame (m : Mem) : Mem.EqOn region m (CatAppletParseSetup.initial m) := by
  refine ⟨CatAppletParseSetup.sizeInitial m, ?_, ?_⟩
  · simp only [CatAppletParseSetup.initial, args, CatAppletFree.released, CatAppletFree.t816_1658992,
      Trace.effect, copiedArg, vector, CatAppletAlloc.reserveVector, Mem.maxPages_write32, Mem.maxPages_write64]
  intro i hi
  unfold region at hi
  simp (disch := omega) only [CatAppletParseSetup.initial, args, CatAppletFree.released,
    CatAppletFree.t816_1658992, Trace.effect, copiedArg, vector, CatAppletAlloc.reserveVector,
    Mem.byte_write32_of_disjoint, Mem.byte_write64_of_disjoint]

private theorem bufFrame (m : Mem) :
    Mem.EqOn region (CatAppletParseSetup.initial m) (CatAppletParseSetup.buf m) := by
  have preserved := CatAppletName.preserved (CatAppletParseSetup.initial m)
  refine ⟨(CatAppletParseSetup.sizeBuf m).trans (CatAppletParseSetup.sizeInitial m).symm, ?_, ?_⟩
  · simp only [CatAppletParseSetup.buf, CatAppletAlloc.reserveName, CatAppletName.validated,
      CatUtilityName.descriptorAt, Mem.maxPages_write32, preserved.maxPages]
  intro i hi
  unfold region at hi
  simp (disch := omega) only [CatAppletParseSetup.buf, CatAppletAlloc.reserveName,
    CatAppletName.validated, CatUtilityName.descriptorAt, Nat.reduceAdd, Mem.byte_write32_of_disjoint]
  exact preserved.byte i (by omega)

private theorem copyFrame (m : Mem) (fit : 1670940 ≤ m.size) :
    Mem.EqOn region (CatAppletParseSetup.buf m) (before m) := by
  have hs : 1624688+3 ≤ (CatAppletParseSetup.buf m).size := by rw [CatAppletParseSetup.sizeBuf]; omega
  have hd : 1658992+3 ≤ (CatAppletParseSetup.buf m).size := by rw [CatAppletParseSetup.sizeBuf]; omega
  refine ⟨(CatAppletParseSetup.sizeBefore m fit).trans (CatAppletParseSetup.sizeBuf m).symm, ?_, ?_⟩
  · simp only [before, CatAppletParseSetup.before, commandName, Mem.maxPages_write32, Mem.maxPages_copied]
  intro i hi
  unfold region at hi
  simp (disch := omega) only [before, CatAppletParseSetup.before, commandName, Mem.byte_write32_of_disjoint]
  rw [Mem.byte_copied _ _ _ _ _ hs hd, ite_eq_right (by omega)]

theorem setupFrame (m : Mem) (fit : 1670940 ≤ m.size) : Mem.EqOn region m (before m) :=
  (initialFrame m).trans ((bufFrame m).trans (copyFrame m fit))

private theorem parserFrame (m : Mem) : Mem.EqOn region m (CatAppletParseWords.after m) :=
  CatAppletParseFrame.frame CatParseMatchesData.t0 m 1624668 1624672 (by kernel_rfl)

private theorem freesFrame (m : Mem) : Mem.EqOn region m (CatAppletParseReadback.after m) := by
  refine ⟨CatAppletParseReadback.sizeAfter m, ?_, ?_⟩
  · simp only [CatAppletParseReadback.after, CatAppletFree.releasedArgs, CatAppletFree.releasedName,
      CatAppletFree.t816_1624688, CatAppletFree.t816_1669904, Trace.effect, Mem.maxPages_write32]
  intro i hi
  unfold region at hi
  simp (disch := omega) only [CatAppletParseReadback.after, CatAppletFree.releasedArgs, CatAppletFree.releasedName,
    CatAppletFree.t816_1624688, CatAppletFree.t816_1669904, Trace.effect, Mem.byte_write32_of_disjoint]


theorem lastReleased (m : Mem) (h : Seed m) (last : m.load32 1624668 = some 19#32) :
    (released m).load32 1624668 = some 19#32 := by
  have f := (setupFrame m (by have := h.fit; omega)).trans
    ((parserFrame (before m)).trans (freesFrame (parsed m)))
  obtain ⟨fit, eq⟩ := Mem.load32_eq_some_iff.mp last
  exact Mem.load32_eq_some_iff.mpr ⟨by change 1624668+4 ≤ (CatAppletParseReadback.after (parsed m)).size; rw [f.size]; exact fit, (f.read32 _ (by intro i hi; unfold region; omega)).trans eq⟩

theorem layout (m : Mem) (h : Seed m) (reads : StaticWords m)
    (last : (released m).load32 1624668 = some 19#32) :
    CatHeap.Layout (CatAppletWriterFrame.pre (matched m)) :=
  CatAppletHeapLayout.layout m h (residual _ (by
    change 1680928 ≤ (CatAppletParseReadback.after (parsed m)).size
    rw [CatAppletParseReadback.sizeAfter]
    have := parsedFits m h; omega) (releasedStatic m h reads) last)

theorem commandLayout (m : Mem) (h : Seed m) (reads : StaticWords m)
    (last : m.load32 1624668 = some 19#32) :
    CatHeap.Layout (CatAppletWriterFrame.pre (matched m)) :=
  layout m h reads (lastReleased m h last)

#print axioms commandLayout
#print axioms layout
end CatHeapResidualStatic
