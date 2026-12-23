/- Exact residual static reads from the decoded data image, and
   transfer of all eight residuals across the f18 memory effect. -/
import CatAppletResidualFrame
import CatCommandConstructionReadback
import CatLocale660Seed

open Wasm2Lean CatByteTrace CatAppletParserBridge
namespace CatAppletResidualStartup
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option Elab.async false
set_option linter.all false

structure StaticReads (m : Mem) : Prop where
  lineA : m.load32 1111704 = some 538976288#32
  lineB : m.load32 1111707 = some 154214432#32
  tableA : m.load64 1112064 = some 4776226971451394#64
  tableB : m.load64 1109464 = some 4765042876612610#64
  downcastA : m.load32 1060364 = some 4#32
  downcastB : m.load32 1060368 = some 108#32

def staticSeed : Snapshot := [(1111704,4,538976288), (1111707,4,154214432),
  (1112064,8,4776226971451394), (1109464,8,4765042876612610), (1060364,4,4), (1060368,4,108)]

theorem staticModels (stdin : List UInt8) : Models (CatLocale660Seed.before stdin) staticSeed.get := by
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
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  intro a v h
  contradiction

theorem staticBefore (stdin : List UInt8) : StaticReads (CatLocale660Seed.before stdin) := by
  have sz : (CatLocale660Seed.before stdin).size = 1638400 := by
    unfold CatLocale660Seed.before
    rw [CatParseMemory.size44 _ (by rw [CatFormatTimeline.size11]; decide), CatFormatTimeline.size11]
  have hm := staticModels stdin
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Width.read_ok .b32 _ 1111704 538976288 (by rw [sz]; decide) (readLE_ok hm _ _ _ (by kernel_rfl))
  · exact Width.read_ok .b32 _ 1111707 154214432 (by rw [sz]; decide) (readLE_ok hm _ _ _ (by kernel_rfl))
  · exact Width.read_ok .b64 _ 1112064 4776226971451394 (by rw [sz]; decide) (readLE_ok hm _ _ _ (by kernel_rfl))
  · exact Width.read_ok .b64 _ 1109464 4765042876612610 (by rw [sz]; decide) (readLE_ok hm _ _ _ (by kernel_rfl))
  · exact Width.read_ok .b32 _ 1060364 4 (by rw [sz]; decide) (readLE_ok hm _ _ _ (by kernel_rfl))
  · exact Width.read_ok .b32 _ 1060368 108 (by rw [sz]; decide) (readLE_ok hm _ _ _ (by kernel_rfl))

private theorem word {P : Nat → Prop} {m n : Mem} (hf : Mem.EqOn P m n) (a : Nat) (v : BitVec 32)
    (hr : ∀ i, i < 4 → P (a+i)) (h : m.load32 a = some v) : n.load32 a = some v := by
  obtain ⟨fit, eq⟩ := Mem.load32_eq_some_iff.mp h
  exact Mem.load32_eq_some_iff.mpr ⟨by rw [hf.size]; exact fit, (hf.read32 _ hr).trans eq⟩

private theorem long {P : Nat → Prop} {m n : Mem} (hf : Mem.EqOn P m n) (a : Nat) (v : BitVec 64)
    (hr : ∀ i, i < 8 → P (a+i)) (h : m.load64 a = some v) : n.load64 a = some v := by
  obtain ⟨fit, eq⟩ := Mem.load64_eq_some_iff.mp h
  exact Mem.load64_eq_some_iff.mpr ⟨by rw [hf.size]; exact fit, (hf.read64 _ hr).trans eq⟩

private theorem byte {P : Nat → Prop} {m n : Mem} (hf : Mem.EqOn P m n) (a : Nat) (v : BitVec 8)
    (hr : ∀ i, i < 1 → P (a+i)) (h : m.load8 a = some v) : n.load8 a = some v := by
  obtain ⟨fit, eq⟩ := Mem.load8_eq_some_iff.mp h
  exact Mem.load8_eq_some_iff.mpr ⟨by rw [hf.size]; exact fit, (hf.read8 _ hr).trans eq⟩

theorem staticTransport {m n : Mem} (frame : Mem.EqOn (fun i => 1048576 ≤ i ∧ i < 1623402) m n)
    (reads : StaticReads m) : StaticReads n :=
  ⟨word frame _ _ (by intro i hi; omega) reads.lineA,
    word frame _ _ (by intro i hi; omega) reads.lineB,
    long frame _ _ (by intro i hi; omega) reads.tableA,
    long frame _ _ (by intro i hi; omega) reads.tableB,
    word frame _ _ (by intro i hi; omega) reads.downcastA,
    word frame _ _ (by intro i hi; omega) reads.downcastB⟩

theorem commandResidual (m : Mem) (static : StaticReads m)
    (flag : m.load8 1623796 = some 0#8) (bin : m.load32 1624504 = some 0#32) :
    ResidualReadbacks (CatCommandConstructionReadback.after m) := by
  have hs := staticTransport (CatCommandConstructionReadback.staticFrame m) static
  exact ⟨hs.lineA, hs.lineB, hs.tableA, hs.tableB, hs.downcastA, hs.downcastB,
    byte (CatCommandConstructionReadback.stdinFlagFrame m) _ _ (by intro i hi; omega) flag,
    word (CatCommandConstructionReadback.binFrame m) _ _ (by intro i hi; omega) bin⟩

theorem parserResidual (m : Mem) (static : StaticReads m)
    (flag : m.load8 1623796 = some 0#8) (bin : m.load32 1624504 = some 0#32)
    (h : Seed (CatCommandConstructionReadback.after m)) :
    ResidualReadbacks (matched (CatCommandConstructionReadback.after m)) :=
  CatAppletResidualFrame.residualOfCommand _ h (commandResidual m static flag bin)

#print axioms staticBefore
#print axioms commandResidual
#print axioms parserResidual
end CatAppletResidualStartup
