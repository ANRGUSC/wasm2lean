/- Five of the six extra heap words are part of the immutable loaded image. -/
import CatAppletResidualStartup
open Wasm2Lean CatByteTrace CatAppletParserBridge CatHeapTrace CatStartupTrace
namespace CatHeapStaticWords
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option Elab.async false
structure StaticWords (m : Mem) : Prop where
  a : m.load32 1060356 = some 107#32
  b : m.load32 1060360 = some 12#32
  c : m.load32 1060364 = some 4#32
  d : m.load32 1060372 = some 0#32
  e : m.load32 1060376 = some 1#32

def staticSeed : CatByteTrace.Snapshot :=
  [(1060356,4,107),(1060360,4,12),(1060364,4,4),(1060372,4,0),(1060376,4,1)]

theorem staticModels (stdin : List UInt8) : CatByteTrace.Models (CatLocale660Seed.before stdin) staticSeed.get := by
  unfold staticSeed
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  intro a v h
  contradiction

theorem staticBefore (stdin : List UInt8) : StaticWords (CatLocale660Seed.before stdin) := by
  have sz : (CatLocale660Seed.before stdin).size = 1638400 := by
    unfold CatLocale660Seed.before
    rw [CatParseMemory.size44 _ (by rw [CatFormatTimeline.size11]; decide), CatFormatTimeline.size11]
  have hm := staticModels stdin
  exact ⟨Width.read_ok .b32 _ 1060356 107 (by rw [sz]; decide) (readLE_ok hm _ _ _ (by kernel_rfl)),
    Width.read_ok .b32 _ 1060360 12 (by rw [sz]; decide) (readLE_ok hm _ _ _ (by kernel_rfl)),
    Width.read_ok .b32 _ 1060364 4 (by rw [sz]; decide) (readLE_ok hm _ _ _ (by kernel_rfl)),
    Width.read_ok .b32 _ 1060372 0 (by rw [sz]; decide) (readLE_ok hm _ _ _ (by kernel_rfl)),
    Width.read_ok .b32 _ 1060376 1 (by rw [sz]; decide) (readLE_ok hm _ _ _ (by kernel_rfl))⟩

private theorem word {P : Nat → Prop} {m n : Mem} (hf : Mem.EqOn P m n) (a : Nat) (v : BitVec 32)
    (hr : ∀ i, i < 4 → P (a+i)) (h : m.load32 a = some v) : n.load32 a = some v := by
  obtain ⟨fit, eq⟩ := Mem.load32_eq_some_iff.mp h
  exact Mem.load32_eq_some_iff.mpr ⟨by rw [hf.size]; exact fit, (hf.read32 _ hr).trans eq⟩

theorem staticTransport {m n : Mem} (frame : Mem.EqOn (fun i => 1048576 ≤ i ∧ i < 1623402) m n)
    (reads : StaticWords m) : StaticWords n :=
  ⟨word frame _ _ (by intro i hi; omega) reads.a,
    word frame _ _ (by intro i hi; omega) reads.b,
    word frame _ _ (by intro i hi; omega) reads.c,
    word frame _ _ (by intro i hi; omega) reads.d,
    word frame _ _ (by intro i hi; omega) reads.e⟩

theorem staticOfByteFrame (stdin : List UInt8) (m : Mem) (fit : 1623402 ≤ m.size)
    (frame : ∀ i, 1048576 ≤ i ∧ i < 1623402 → m.byte i = (CatLocale660Seed.before stdin).byte i) :
    StaticWords m := by
  have reads := staticBefore stdin
  have transfer (a : Nat) (v : BitVec 32) (lo : 1048576 ≤ a) (hi : a+4 ≤ 1623402)
      (h : (CatLocale660Seed.before stdin).load32 a = some v) : m.load32 a = some v :=
    Mem.load32_eq_some_iff.mpr ⟨by omega,
      (Mem.read32_congr (fun i h => frame _ (by omega))).trans (Mem.load32_eq_some_iff.mp h).2⟩
  exact ⟨transfer _ _ (by decide) (by decide) reads.a, transfer _ _ (by decide) (by decide) reads.b,
    transfer _ _ (by decide) (by decide) reads.c, transfer _ _ (by decide) (by decide) reads.d,
    transfer _ _ (by decide) (by decide) reads.e⟩

private theorem releaseFrame (m : Mem) :
    Mem.EqOn (fun i => 1048576 ≤ i ∧ i < 1623402) m (CatAppletParseReadback.after m) := by
  refine ⟨CatAppletParseReadback.sizeAfter m, ?_, ?_⟩
  · simp only [CatAppletParseReadback.after, CatAppletFree.releasedArgs, CatAppletFree.releasedName,
      CatAppletFree.t816_1624688, CatAppletFree.t816_1669904, Trace.effect, Mem.maxPages_write32]
  intro i hi
  simp (disch := omega) only [CatAppletParseReadback.after, CatAppletFree.releasedArgs, CatAppletFree.releasedName,
    CatAppletFree.t816_1624688, CatAppletFree.t816_1669904, Trace.effect, Mem.byte_write32_of_disjoint]

theorem releasedStatic (m : Mem) (h : Seed m) (reads : StaticWords m) : StaticWords (released m) :=
  staticTransport
    (((CatAppletResidualFrame.setupFrame m (by have := h.fit; omega)).mono
      (by intro i hi; unfold CatAppletResidualFrame.region; omega)).trans
      ((CatAppletParseFrame.staticFrame (before m)).trans (releaseFrame (parsed m)))) reads

theorem commandStatic (m : Mem) (reads : StaticWords m) :
    StaticWords (CatCommandConstructionReadback.after m) :=
  staticTransport (CatCommandConstructionReadback.staticFrame m) reads

#print axioms staticBefore
#print axioms staticOfByteFrame
#print axioms releasedStatic
end CatHeapStaticWords
