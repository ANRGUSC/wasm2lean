/- Transport parser additions from actual startup through locale and command entry. -/
import CatCommandEntryProof
import CatCommandParserSeed
open Wasm2Lean CatByteTrace CatLocale660Seed
namespace CatCommandParserEntry
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option Elab.async false

abbrev command (stdin : List UInt8) (late45 : CatLocale.Room) :=
  CatCommandConstructionReadback.after (CatCommandEntryFrame.entry stdin late45)

private theorem entryByte (stdin : List UInt8) (late45 : CatLocale.Room)
    (frame : ∀ i, CatCommandEntryFrame.region i →
      late45.mem.byte i = (CatLocale660Seed.before stdin).byte i)
    (i : Nat) (h : CatCommandEntryFrame.region i) :
    (CatCommandEntryFrame.entry stdin late45).byte i = (CatLocale660Seed.before stdin).byte i := by
  rw [CatCommandEntryFrame.entry, CatCommandEntryFrame.dispatchFrame _ i h,
      CatCommandEntryFrame.tailFrame _ i h]
  exact frame i h

private theorem staticByte (stdin : List UInt8) (late45 : CatLocale.Room)
    (frame : ∀ i, CatCommandEntryFrame.region i →
      late45.mem.byte i = (CatLocale660Seed.before stdin).byte i)
    (i : Nat) (lo : 1048576 ≤ i) (hi : i < 1623402) :
    (command stdin late45).byte i = (CatLocale660Seed.before stdin).byte i := by
  rw [(CatCommandConstructionReadback.staticFrame _).byte i ⟨lo,hi⟩]
  exact entryByte stdin late45 frame i (by unfold CatCommandEntryFrame.region; omega)

theorem staticModel (stdin : List UInt8) (late45 : CatLocale.Room)
    (frame : ∀ i, CatCommandEntryFrame.region i →
      late45.mem.byte i = (CatLocale660Seed.before stdin).byte i) :
    Models (command stdin late45) CatCommandParserStatic.seed.get := by
  unfold CatCommandParserStatic.seed
  apply consModel
  · intro i hi; rw [staticByte stdin late45 frame _ (by omega) (by omega)]; exact modelRange (CatCommandParserStatic.models stdin) 1060228 16 74484837202795168974482589160156483361 (by kernel_rfl) i hi
  apply consModel
  · intro i hi; rw [staticByte stdin late45 frame _ (by omega) (by omega)]; exact modelRange (CatCommandParserStatic.models stdin) 1060340 16 29547367099402182583134513069510804314 (by kernel_rfl) i hi
  apply consModel
  · intro i hi; rw [staticByte stdin late45 frame _ (by omega) (by omega)]; exact modelRange (CatCommandParserStatic.models stdin) 1060380 8 468151435265 (by kernel_rfl) i hi
  apply consModel
  · intro i hi; rw [staticByte stdin late45 frame _ (by omega) (by omega)]; exact modelRange (CatCommandParserStatic.models stdin) 1060759 1 104 (by kernel_rfl) i hi
  apply consModel
  · intro i hi; rw [staticByte stdin late45 frame _ (by omega) (by omega)]; exact modelRange (CatCommandParserStatic.models stdin) 1062892 10 530904601567440744837712 (by kernel_rfl) i hi
  apply consModel
  · intro i hi; rw [staticByte stdin late45 frame _ (by omega) (by omega)]; exact modelRange (CatCommandParserStatic.models stdin) 1062980 13 8749578195052691395123241120336 (by kernel_rfl) i hi
  apply consModel
  · intro i hi; rw [staticByte stdin late45 frame _ (by omega) (by omega)]; exact modelRange (CatCommandParserStatic.models stdin) 1063648 8 579820585094 (by kernel_rfl) i hi
  apply consModel
  · intro i hi; rw [staticByte stdin late45 frame _ (by omega) (by omega)]; exact modelRange (CatCommandParserStatic.models stdin) 1063688 4 141 (by kernel_rfl) i hi
  apply consModel
  · intro i hi; rw [staticByte stdin late45 frame _ (by omega) (by omega)]; exact modelRange (CatCommandParserStatic.models stdin) 1063712 8 622770258064 (by kernel_rfl) i hi
  apply consModel
  · intro i hi; rw [staticByte stdin late45 frame _ (by omega) (by omega)]; exact modelRange (CatCommandParserStatic.models stdin) 1068932 4 1 (by kernel_rfl) i hi
  apply consModel
  · intro i hi; rw [staticByte stdin late45 frame _ (by omega) (by omega)]; exact modelRange (CatCommandParserStatic.models stdin) 1090228 5 435728179558 (by kernel_rfl) i hi
  apply consModel
  · intro i hi; rw [staticByte stdin late45 frame _ (by omega) (by omega)]; exact modelRange (CatCommandParserStatic.models stdin) 1111408 12 18446744078004518912 (by kernel_rfl) i hi
  apply consModel
  · intro i hi; rw [staticByte stdin late45 frame _ (by omega) (by omega)]; exact modelRange (CatCommandParserStatic.models stdin) 1111440 1 45 (by kernel_rfl) i hi
  apply consModel
  · intro i hi; rw [staticByte stdin late45 frame _ (by omega) (by omega)]; exact modelRange (CatCommandParserStatic.models stdin) 1111756 64 5678592018242950443288047647891288170561986400922518617145177662870492993820680021339265295806947264310161716628484423599300852704267805335062497535029619 (by kernel_rfl) i hi
  apply consModel
  · intro i hi; rw [staticByte stdin late45 frame _ (by omega) (by omega)]; exact modelRange (CatCommandParserStatic.models stdin) 1111820 27 47466347678856940831638672190465923559387239407336084698777413481 (by kernel_rfl) i hi
  intro a v h; cases h

theorem freshZero (stdin : List UInt8) (late45 : CatLocale.Room)
    (frame : ∀ i, CatCommandEntryFrame.region i →
      late45.mem.byte i = (CatLocale660Seed.before stdin).byte i)
    (i : Nat) (h : CatCommandParserSeed.freshRegion i) :
    (command stdin late45).byte i = 0 := by
  unfold CatCommandParserSeed.freshRegion at h
  rw [(CatCommandConstructionReadback.freshHeapFrame _).byte i (by omega)]
  rw [entryByte stdin late45 frame i (by unfold CatCommandEntryFrame.region; omega)]
  apply Mem.byte_of_size_le
  rw [before,CatParseMemory.size44 _ (CatParseActual.fit stdin),CatFormatTimeline.size11]
  omega

theorem parser (stdin : List UInt8) (late45 : CatLocale.Room)
    (fit : 1703936 ≤ late45.mem.size)
    (known : Models late45.mem CatCommandModeledTransferCore.known.get)
    (residual : Models late45.mem CatLocaleTailSeed.residual.get)
    (frame : ∀ i, CatCommandEntryFrame.region i →
      late45.mem.byte i = (CatLocale660Seed.before stdin).byte i) :
    Models (CatAppletParseSetup.before (command stdin late45)) CatParseMatchesData.snapshot0.get := by
  have f : 1703936 ≤ (CatCommandEntryFrame.entry stdin late45).size := by
    rw [CatCommandEntryProof.entrySize]; exact fit
  have h := CatCommandEntryProof.seed stdin late45 fit known residual frame
  apply CatCommandParserSeed.parserModel _ (by rw [command,CatCommandConstructionReadback.size]; exact f)
  · exact CatCommandConstructionReadback.byteModel _ f h
  · exact staticModel stdin late45 frame
  · exact freshZero stdin late45 frame

theorem coldReadbacks (stdin : List UInt8) (late45 : CatLocale.Room)
    (fit : 1703936 ≤ late45.mem.size)
    (frame : ∀ i, CatCommandEntryFrame.region i →
      late45.mem.byte i = (CatLocale660Seed.before stdin).byte i) :
    (command stdin late45).load8 1623796 = some 0#8 ∧ (command stdin late45).load32 1624504 = some 0#32 := by
  have fit' : 1703936 ≤ (command stdin late45).size := by
    rw [command,CatCommandConstructionReadback.size,CatCommandEntryProof.entrySize]
    exact fit
  constructor
  · refine Mem.load8_eq_some_iff.mpr ⟨by omega,?_⟩
    rw [(CatCommandConstructionReadback.stdinFlagFrame _).read8 1623796 (by intro i hi; omega)]
    have eq : (CatCommandEntryFrame.entry stdin late45).read8 1623796 = (before stdin).read8 1623796 :=
      Mem.read8_congr (fun i hi => entryByte stdin late45 frame _ (by unfold CatCommandEntryFrame.region; omega))
    exact eq.trans (Mem.load8_eq_some_iff.mp (CatCommandEntryStatic.parserColdFlag stdin)).2
  · refine Mem.load32_eq_some_iff.mpr ⟨by omega,?_⟩
    rw [(CatCommandConstructionReadback.binFrame _).read32 1624504 (by intro i hi; omega)]
    have eq : (CatCommandEntryFrame.entry stdin late45).read32 1624504 = (before stdin).read32 1624504 :=
      Mem.read32_congr (fun i hi => entryByte stdin late45 frame _ (by unfold CatCommandEntryFrame.region; omega))
    exact eq.trans (Mem.load32_eq_some_iff.mp (CatCommandEntryStatic.parserBin stdin)).2

theorem nameHeader (stdin : List UInt8) (late45 : CatLocale.Room)
    (fit : 1703936 ≤ late45.mem.size)
    (frame : ∀ i, CatCommandEntryFrame.region i →
      late45.mem.byte i = (CatLocale660Seed.before stdin).byte i) :
    (command stdin late45).load32 1624684 = some 19#32 := by
  have fit' : 1703936 ≤ (command stdin late45).size := by
    rw [command,CatCommandConstructionReadback.size,CatCommandEntryProof.entrySize]
    exact fit
  refine Mem.load32_eq_some_iff.mpr ⟨by omega,?_⟩
  rw [(CatCommandConstructionReadback.nameFrame _).read32 1624684 (by intro i hi; omega)]
  have eq : (CatCommandEntryFrame.entry stdin late45).read32 1624684 = (before stdin).read32 1624684 :=
    Mem.read32_congr (fun i hi => entryByte stdin late45 frame _ (by unfold CatCommandEntryFrame.region; omega))
  exact eq.trans (Mem.load32_eq_some_iff.mp (CatCommandEntryStatic.nameHeader stdin)).2

theorem exitStatus (stdin : List UInt8) (late45 : CatLocale.Room)
    (fit : 1703936 ≤ late45.mem.size)
    (frame : ∀ i, CatCommandEntryFrame.region i →
      late45.mem.byte i = (CatLocale660Seed.before stdin).byte i) :
    (command stdin late45).load32 1623968 = some 0#32 := by
  have fit' : 1703936 ≤ (command stdin late45).size := by
    rw [command,CatCommandConstructionReadback.size,CatCommandEntryProof.entrySize]
    exact fit
  refine Mem.load32_eq_some_iff.mpr ⟨by omega,?_⟩
  rw [(CatCommandConstructionReadback.statusFrame _).read32 1623968 (by intro i hi; omega)]
  have eq : (CatCommandEntryFrame.entry stdin late45).read32 1623968 = (before stdin).read32 1623968 :=
    Mem.read32_congr (fun i hi => entryByte stdin late45 frame _ (by unfold CatCommandEntryFrame.region; omega))
  exact eq.trans (Mem.load32_eq_some_iff.mp (CatCommandEntryStatic.exitStatus stdin)).2

theorem writerFlag (stdin : List UInt8) (late45 : CatLocale.Room)
    (fit : 1703936 ≤ late45.mem.size)
    (frame : ∀ i, CatCommandEntryFrame.region i →
      late45.mem.byte i = (CatLocale660Seed.before stdin).byte i) :
    (CatCommandEntryFrame.entry stdin late45).load8 1623768 = some 0#8 := by
  have fit' : 1703936 ≤ (CatCommandEntryFrame.entry stdin late45).size := by
    rw [CatCommandEntryProof.entrySize]
    exact fit
  refine Mem.load8_eq_some_iff.mpr ⟨by omega,?_⟩
  have eq : (CatCommandEntryFrame.entry stdin late45).read8 1623768 = (before stdin).read8 1623768 :=
    Mem.read8_congr (fun i hi => entryByte stdin late45 frame _ (by unfold CatCommandEntryFrame.region; omega))
  exact eq.trans (Mem.load8_eq_some_iff.mp (CatCommandEntryStatic.writerFlag stdin)).2

#print axioms nameHeader
#print axioms exitStatus
#print axioms writerFlag
#print axioms coldReadbacks
#print axioms staticModel
#print axioms freshZero
#print axioms parser
end CatCommandParserEntry
