/- Transport the split argv header through the early locale calls. -/
import CatLocale660Seed
import CatAppletParseFrame
import CatCommandConstructionReadback

open Wasm2Lean CatByteTrace CatParseMemory CatFormatTimeline
namespace CatHeapEntryHeader
open CatLocale660Seed
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option Elab.async false
set_option linter.unusedSimpArgs false
attribute [local irreducible] Mem.writeN Mem.readN Mem.copied Mem.byte Mem.write32 Mem.write64 Mem.write16 Mem.write8

private theorem firstByte (m : Mem) (a : Nat) (away : a < 1624160 ∨ 1624720 ≤ a) :
    (CatLocaleFree.first m).byte a = m.byte a := (CatLocaleFree.first_frame m).byte a away

private theorem secondByte (m : Mem) (a : Nat) (away : a < 1624172 ∨ 1624928 ≤ a) :
    (CatLocaleFree.second m).byte a = m.byte a := (CatLocaleFree.second_frame m).byte a away

private theorem parseByte (m : Mem) (a : Nat)
    (away : (a < 1047768 ∨ 1047788 ≤ a) ∧ (a < 1048192 ∨ 1048216 ≤ a)) :
    (CatParse.after m).byte a = m.byte a := (CatParse.frame m).byte a away

private theorem copyByte (m : Mem) (fit : 1638400 ≤ m.size) (a : Nat)
    (away : a < 1624928 ∨ 1624933 ≤ a) : (m27 m).byte a = (m26 m).byte a := by
  have hfit : 1638400 ≤ (m26 m).size := by rw [CatParseMemory.size26]; exact fit
  rw [m27, Mem.byte_copied _ _ _ _ _ (by omega) (by omega), ite_eq_right (by omega)]

private theorem sourceParser (m : Mem) (fit : 1638400 ≤ m.size) (a : Nat)
    (h : 1624668 ≤ a ∧ a < 1624672) : (m44 m).byte a = m.byte a := by
  simp (disch := omega) only [m44,m41,m40,m37,m36,m32,m31,m30,
    CatLocaleFree.first,CatLocaleFree.second,CatLocaleFree.t816_1624704,CatLocaleFree.t816_1624928,
    CatHeapTrace.Trace.effect,parseByte,copyByte m fit,m26,m25,m24,m12,
    CatLocaleAlloc.after13,CatLocaleAlloc.after26,CatLocaleSearch.after,CatLocaleSearch.prepared,
    Mem.byte_write32_of_disjoint,Mem.byte_write64_of_disjoint,Mem.byte_write16_of_disjoint,
    Mem.byte_write8_of_disjoint]


private theorem headerFrame (stdin : List UInt8) (a : Nat)
    (h : 1624668 ≤ a ∧ a < 1624672) :
    (before stdin).byte a = (CatFound.found stdin).byte a := by
  rw [before, sourceParser _ (CatParseActual.fit stdin) _ h]
  have eq := CatEnvironmentResult.frame (m10 stdin) (by rw [CatFormatTimeline.size10]; exact Nat.le_refl _)
  change (CatEnvironment.after (m10 stdin)).byte a = _
  rw [eq.byte a (by unfold CatEnvironmentResult.region; omega)]
  simp (disch := omega) only [m10,m9,m8,Mem.byte_write32_of_disjoint,Mem.byte_write64_of_disjoint]
  have hf := CatAppletParseFrame.frame (.leaf CatFormatData.t0) (m6 stdin) 1624668 1624672 (by kernel_rfl)
  change ((CatStartupCopy.Path.leaf CatFormatData.t0).effect (m6 stdin)).byte a = _
  rw [hf.byte a h]
  simp (disch := omega) only [m6, CatFormatSeed.before, Mem.byte_write32_of_disjoint, Mem.byte_write64_of_disjoint]

open CatArgvColdIntegration CatArgvHeapState CatArgvStartup CatMainArgAllocate CatUtilityName CatLookup

private theorem headerFound (stdin : List UInt8) : (CatFound.found stdin).read32 1624668 = 19#32 := by
  have hf := CatReadOnly.copyFrame _ (fresh stdin)
  have hg := CatPathComponent.preserved (copiedName (readyMalloc stdin))
  have h : (CatFound.found stdin).read32 1624668 =
      (CatPathComponent.componentMemory (copiedName (readyMalloc stdin))).read32 1624668 := by
    apply Mem.read32_congr
    intro i hi
    simp (disch := omega) only [CatFound.found, CatFound.allocatedName, selected, withUtility, validated,
      withName, withTail, reserve, result, descriptor, descriptorAt, Mem.byte_write32_of_disjoint,
      Mem.byte_write8_of_disjoint, Mem.byte_write16_of_disjoint]
  rw [h, Mem.EqAbove.read32 hg (by decide), hf.read32 _ (by intro i hi; omega)]
  simp (disch := decide) only [splitReusedArgv, Mem.read32_write32_disjoint]
  apply Mem.read32_write32_same
  rw [Mem.size_write32, published_size _ (fresh stdin), ready_malloc_size]
  decide

theorem header (stdin : List UInt8) : (before stdin).load32 1624668 = some 19#32 := by
  have sz : (before stdin).size = 1638400 := by
    unfold before
    rw [CatParseMemory.size44 _ (by rw [CatFormatTimeline.size11]; decide), CatFormatTimeline.size11]
  refine Mem.load32_eq_some_iff.mpr ⟨by rw [sz]; decide, ?_⟩
  exact (Mem.read32_congr (fun i hi => headerFrame stdin _ (by omega))).trans (headerFound stdin)

theorem commandHeader (m : Mem) (h : m.load32 1624668 = some 19#32) :
    (CatCommandConstructionReadback.after m).load32 1624668 = some 19#32 := by
  have f := CatAppletParseFrame.frame CatCommandConstructionReadback.path m 1624668 1624672 (by kernel_rfl)
  obtain ⟨fit, eq⟩ := Mem.load32_eq_some_iff.mp h
  exact Mem.load32_eq_some_iff.mpr ⟨by rw [CatCommandConstructionReadback.size]; exact fit,
    (f.read32 _ (by intro i hi; omega)).trans eq⟩

theorem headerOfByteFrame (stdin : List UInt8) (m : Mem) (fit : 1624672 ≤ m.size)
    (frame : ∀ i, 1624668 ≤ i ∧ i < 1624672 → m.byte i = (before stdin).byte i) :
    m.load32 1624668 = some 19#32 := by
  have eq := (Mem.load32_eq_some_iff.mp (header stdin)).2
  exact Mem.load32_eq_some_iff.mpr ⟨by omega, (Mem.read32_congr (fun i hi => frame _ (by omega))).trans eq⟩

#print axioms headerOfByteFrame
#print axioms commandHeader
#print axioms header
end CatHeapEntryHeader
