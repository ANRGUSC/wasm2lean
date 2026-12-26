/- All eight residual caller observations are unchanged by the parser
   preparation, exact f26 execution, argument frees, and f28 cleanup.
   Readbacks from f18's output can therefore be supplied before this
   section instead of after it. -/
import CatAppletParserBridge

open Wasm2Lean Coreutils CatHeapTrace CatStartupTrace CatAppletPrefix CatAppletParserBridge
namespace CatAppletResidualFrame
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option Elab.async false
set_option linter.all false

def region (i : Nat) : Prop :=
  (1048576 ≤ i ∧ i < 1623972) ∨ (1624504 ≤ i ∧ i < 1624508)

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

private theorem parserFrame (m : Mem) : Mem.EqOn region m (CatAppletParseWords.after m) := by
  have s := CatAppletParseFrame.frame CatParseMatchesData.t0 m 1048576 1623972 (by kernel_rfl)
  have b := CatAppletParseFrame.frame CatParseMatchesData.t0 m 1624504 1624508 (by kernel_rfl)
  refine ⟨s.size, s.maxPages, ?_⟩
  intro i hi
  rcases hi with hs | hb
  · exact s.byte _ hs
  · exact b.byte _ hb

private theorem freesFrame (m : Mem) : Mem.EqOn region m (CatAppletParseReadback.after m) := by
  refine ⟨CatAppletParseReadback.sizeAfter m, ?_, ?_⟩
  · simp only [CatAppletParseReadback.after, CatAppletFree.releasedArgs, CatAppletFree.releasedName,
      CatAppletFree.t816_1624688, CatAppletFree.t816_1669904, Trace.effect, Mem.maxPages_write32]
  intro i hi
  unfold region at hi
  simp (disch := omega) only [CatAppletParseReadback.after, CatAppletFree.releasedArgs, CatAppletFree.releasedName,
    CatAppletFree.t816_1624688, CatAppletFree.t816_1669904, Trace.effect, Mem.byte_write32_of_disjoint]

private theorem cleanupFrame (m : Mem) (h : Trace.Models m CatDropMatchesData.seed) :
    Mem.EqOn region m (CatAppletPostMatches.after m) := by
  have frame := (Snapshot.applyPath_sound CatDropMatchesData.t0 m CatDropMatchesData.snapshot0
    CatDropMatchesData.finalSnapshot h CatDropMatchesData.verified).2.2
  refine ⟨frame.size, frame.maxPages, ?_⟩
  intro i hi
  rcases hi with hs | hb
  · exact frame.byte _ (Or.inl (by omega))
  · have e : i = 1624504 ∨ i = 1624505 ∨ i = 1624506 ∨ i = 1624507 := by omega
    rcases e with rfl | rfl | rfl | rfl <;>
      exact CatAppletObservation.pathPreserve CatDropMatchesData.t0 m _ (by kernel_rfl)

theorem frame (m : Mem) (h : Seed m) : Mem.EqOn region m (matched m) :=
  (setupFrame m (by have := h.fit; omega)).trans
    ((parserFrame (before m)).trans ((freesFrame (parsed m)).trans (cleanupFrame (released m) (cleanupSeed m h))))

private theorem word {m n : Mem} (hf : Mem.EqOn region m n) (a : Nat) (v : BitVec 32)
    (hr : ∀ i, i < 4 → region (a+i)) (h : m.load32 a = some v) : n.load32 a = some v := by
  obtain ⟨fit, eq⟩ := Mem.load32_eq_some_iff.mp h
  exact Mem.load32_eq_some_iff.mpr ⟨by rw [hf.size]; exact fit, (hf.read32 _ hr).trans eq⟩

private theorem long {m n : Mem} (hf : Mem.EqOn region m n) (a : Nat) (v : BitVec 64)
    (hr : ∀ i, i < 8 → region (a+i)) (h : m.load64 a = some v) : n.load64 a = some v := by
  obtain ⟨fit, eq⟩ := Mem.load64_eq_some_iff.mp h
  exact Mem.load64_eq_some_iff.mpr ⟨by rw [hf.size]; exact fit, (hf.read64 _ hr).trans eq⟩

private theorem byte {m n : Mem} (hf : Mem.EqOn region m n) (a : Nat) (v : BitVec 8)
    (hr : ∀ i, i < 1 → region (a+i)) (h : m.load8 a = some v) : n.load8 a = some v := by
  obtain ⟨fit, eq⟩ := Mem.load8_eq_some_iff.mp h
  exact Mem.load8_eq_some_iff.mpr ⟨by rw [hf.size]; exact fit, (hf.read8 _ hr).trans eq⟩

theorem residualOfCommand (m : Mem) (h : Seed m) (reads : ResidualReadbacks m) :
    ResidualReadbacks (matched m) := by
  have f := frame m h
  exact ⟨word f _ _ (by intro i hi; unfold region; omega) reads.lineA,
    word f _ _ (by intro i hi; unfold region; omega) reads.lineB,
    long f _ _ (by intro i hi; unfold region; omega) reads.tableA,
    long f _ _ (by intro i hi; unfold region; omega) reads.tableB,
    word f _ _ (by intro i hi; unfold region; omega) reads.downcastA,
    word f _ _ (by intro i hi; unfold region; omega) reads.downcastB,
    byte f _ _ (by intro i hi; unfold region; omega) reads.initialized,
    word f _ _ (by intro i hi; unfold region; omega) reads.bin⟩

#print axioms frame
#print axioms residualOfCommand
end CatAppletResidualFrame
