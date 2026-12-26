/- Derive the parser cleanup's 265 residual words from the f18 output,
   precise setup stores, parser path, and argument frees. Five words
   outside f18's footprint come from the immutable Wasm data image. -/
import CatByteTraceUnmodeled
import CatAppletParserBridge
import CatCommandConstructionReadback
import CatLocale660Seed
import CatCommandParserSeed
open Wasm2Lean CatByteTrace CatAppletParserBridge CatAppletPrefix CatByteTraceUnmodeled
namespace CatParserResidualCore
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option Elab.async false
set_option linter.all false
attribute [local irreducible] Mem.byte Mem.writeN Mem.write32 Mem.write64 Mem.write8 Mem.write16 Mem.copied CatAppletParseSetup.before CatStartupCopy.Path.effect CatStartupTrace.Path.effect CatHeapTrace.Trace.effect

def staticSeed : Snapshot := [(1060380,4,1),(1060384,4,109),(1111408,4,0),(1111412,4,1),(1111416,4,1)]

theorem staticBefore (stdin : List UInt8) : Models (CatLocale660Seed.before stdin) staticSeed.get := by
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

private theorem support (i v : Nat) (h : staticSeed.get i = some v) : 1048576 ≤ i ∧ i < 1623402 := by
  simp only [staticSeed, Snapshot.get, put] at h
  repeat' first | split at h | contradiction
  all_goals omega

theorem staticOfByteFrame (stdin : List UInt8) (m : Mem)
    (frame : ∀ i, 1048576 ≤ i ∧ i < 1623402 → m.byte i = (CatLocale660Seed.before stdin).byte i) :
    Models m staticSeed.get := by
  intro i v h
  rw [frame i (support i v h)]
  exact staticBefore stdin i v h

theorem commandStatic (m : Mem) (hs : Models m staticSeed.get) :
    Models (CatCommandConstructionReadback.after m) staticSeed.get := by
  intro i v h
  rw [(CatCommandConstructionReadback.staticFrame m).byte i (support i v h)]
  exact hs i v h

private def baseModel : Model := overlay CatCommandConstructionReadback.output.get staticSeed.get
private theorem baseSound (m : Mem) (h : Models m CatCommandConstructionReadback.output.get)
    (hs : Models m staticSeed.get) : Models m baseModel := by
  intro i v e
  unfold baseModel overlay at e
  cases he : CatCommandConstructionReadback.output.get i with
  | none => rw [he] at e; exact hs i v e
  | some k => rw [he] at e; exact h i v (by rw [he]; exact e)


private instance (i : Nat) : Decidable (CatCommandParserSeed.untouched i) := by
  unfold CatCommandParserSeed.untouched
  infer_instance

def beforeModel : Model := fun i =>
  if 982840 ≤ i ∧ i < 982844 then some (3 / 256^(i-982840) % 256)
  else if 982844 ≤ i ∧ i < 982848 then some (1658992 / 256^(i-982844) % 256)
  else if 1658988 ≤ i ∧ i < 1658992 then some (19 / 256^(i-1658988) % 256)
  else if 1659004 ≤ i ∧ i < 1659008 then some (51 / 256^(i-1659004) % 256)
  else if CatCommandParserSeed.untouched i then baseModel i else none

theorem beforeSound (m : Mem) (fit : 1703936 ≤ m.size)
    (h : Models m CatCommandConstructionReadback.output.get)
    (hs : Models m staticSeed.get) : Models (before m) beforeModel := by
  have hb := baseSound m h hs
  intro i v hv
  change ((CatAppletParseSetup.before m).byte i).toNat = v % 256
  unfold beforeModel at hv
  split at hv
  · rename_i hr
    have e := CatCommandParserSeed.write982840 m fit (i-982840) (by omega)
    rw [show 982840+(i-982840) = i by omega] at e
    exact e.trans (by injection hv with hv; rw [← hv, Nat.mod_mod])
  split at hv
  · rename_i hr
    have e := CatCommandParserSeed.write982844 m fit (i-982844) (by omega)
    rw [show 982844+(i-982844) = i by omega] at e
    exact e.trans (by injection hv with hv; rw [← hv, Nat.mod_mod])
  split at hv
  · rename_i hr
    have e := CatCommandParserSeed.write1658988 m fit (i-1658988) (by omega)
    rw [show 1658988+(i-1658988) = i by omega] at e
    exact e.trans (by injection hv with hv; rw [← hv, Nat.mod_mod])
  split at hv
  · rename_i hr
    have e := CatCommandParserSeed.write1659004 m fit (i-1659004) (by omega)
    rw [show 1659004+(i-1659004) = i by omega] at e
    exact e.trans (by injection hv with hv; rw [← hv, Nat.mod_mod])
  split at hv
  · rename_i hr
    change ((CatAppletParseSetup.before m).byte i).toNat = v % 256
    rw [CatCommandParserSeed.setupFrame m fit i hr]
    exact hb i v hv
  · contradiction

private def parsedModel : Model := overlay CatParseMatchesData.finalSnapshot.get beforeModel
def finalModel : Model := CatAppletObservation.byteUpdate CatAppletParseReadback.frees parsedModel

private theorem freesEffect (m : Mem) :
    CatAppletParseReadback.frees.effect m = CatAppletParseReadback.after m := by
  unfold CatAppletParseReadback.frees CatAppletParseReadback.after CatAppletFree.releasedArgs CatAppletFree.releasedName
  rw [CatHeapTrace.Trace.effect]

theorem residualByteModel (m : Mem) (fit : 1703936 ≤ m.size)
    (h : Models m CatCommandConstructionReadback.output.get)
    (hs : Models m staticSeed.get)
    (parser : Models (before m) CatParseMatchesData.snapshot0.get) :
    Models (released m) finalModel := by
  have fb : 1703936 ≤ (before m).size := by
    change 1703936 ≤ (CatAppletParseSetup.before m).size
    rw [CatAppletParseSetup.sizeBefore m (by omega)]
    exact fit
  have hp : Models (CatParseMatchesData.t0.effect (before m)) parsedModel :=
    soundOverlay CatParseMatchesData.t0 (before m) 1703936 _ _ beforeModel fb parser
      (beforeSound m fit h hs) CatParseMatchesData.verified
  have fp : 1703936 ≤ (parsed m).size := by
    change 1703936 ≤ (CatAppletParseWords.after (before m)).size
    rw [CatAppletParseWords.sizeAfter]
    exact fb
  change Models (CatAppletParseReadback.after (parsed m)) finalModel
  rw [← freesEffect]
  change Models (CatAppletParseReadback.frees.effect (CatParseMatchesData.t0.effect (before m))) finalModel
  change 1703936 ≤ (CatParseMatchesData.t0.effect (before m)).size at fp
  exact CatAppletObservation.traceByteSound CatAppletParseReadback.frees _ 1703936 parsedModel fp hp (by kernel_rfl)

#print axioms residualByteModel
end CatParserResidualCore
