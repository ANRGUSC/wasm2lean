/- Exact caller setup for the f26 argument parser. -/
import CatCommandConstructionReadback
import CatCommandParserStatic
import CatAppletParseSetup
import CatParseMatchesData
import CatLocale660Seed
import CatLocaleTailSeed
open Wasm2Lean CatByteTrace CatLocale660Seed
namespace CatCommandParserSeed
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option Elab.async false
set_option linter.unusedSimpArgs false
attribute [local irreducible] Mem.write32 Mem.write8 Mem.write16 Mem.write64 Mem.writeN Mem.copied Mem.byte

def untouched (i : Nat) : Prop :=
  i < 982336 ∨ (982376 ≤ i ∧ i < 982496) ∨ (982508 ≤ i ∧ i < 982528) ∨
  (982560 ≤ i ∧ i < 982840) ∨ (982852 ≤ i ∧ i < 1048232) ∨
  (1048260 ≤ i ∧ i < 1624160) ∨ (1624164 ≤ i ∧ i < 1624168) ∨
  (1624172 ≤ i ∧ i < 1624180) ∨ (1624184 ≤ i ∧ i < 1624224) ∨
  (1624232 ≤ i ∧ i < 1658988) ∨ (1659008 ≤ i ∧ i < 1669900) ∨
  (1669920 ≤ i ∧ i < 1670936) ∨ 1670940 ≤ i

private theorem copyAway (m : Mem) (fit : 1703936 ≤ m.size) (i : Nat)
    (h : i < 1658992 ∨ 1658995 ≤ i) :
    ((CatAppletParseSetup.buf m).copied 1658992 1624688 3).byte i = (CatAppletParseSetup.buf m).byte i := by
  have hs := CatAppletParseSetup.sizeBuf m
  rw [Mem.byte_copied _ _ _ _ _ (by omega) (by omega),ite_eq_right (by omega)]

theorem setupFrame (m : Mem) (fit : 1703936 ≤ m.size) (i : Nat) (h : untouched i) :
    (CatAppletParseSetup.before m).byte i = m.byte i := by
  unfold untouched at h
  simp (disch := omega) only [CatAppletParseSetup.before,CatAppletPrefix.commandName,Mem.byte_write32_of_disjoint,copyAway m fit]
  simp (disch := omega) only [CatAppletParseSetup.buf,CatAppletAlloc.reserveName,CatAppletName.validated,CatUtilityName.descriptorAt,
    Nat.reduceAdd,CatAppletName.componentMemory,CatAppletName.transferred,CatAppletName.fourth,
    CatAppletName.third,CatAppletName.second,CatAppletName.first,CatPathComponent.move,
    CatAppletName.pathOut,CatAppletName.frame,CatAppletParseSetup.initial,CatAppletPrefix.args,
    CatAppletFree.released,CatAppletFree.t816_1658992,CatHeapTrace.Trace.effect,
    CatAppletPrefix.copiedArg,CatAppletPrefix.vector,CatAppletAlloc.reserveVector,
    Mem.byte_write32_of_disjoint,Mem.byte_write64_of_disjoint,Mem.byte_write16_of_disjoint,Mem.byte_write8_of_disjoint]



private theorem wordByte (m : Mem) (a : Nat) (v : BitVec 32) (i : Nat) (fit : a+4 ≤ m.size) (hi : i<4) :
    ((m.write32 a v).byte (a+i)).toNat = v.toNat / 256^i % 256 := by
  rw [Mem.write32,Mem.byte_writeN_in _ _ _ _ _ fit hi,UInt8.toNat_ofNat',Nat.mod_mod]

theorem write982504 (m : Mem) (fit : 1703936 ≤ m.size) (i : Nat) (hi : i < 4) :
    ((CatAppletParseSetup.before m).byte (982504+i)).toNat = 1 / 256^i % 256 := by
  simp (disch := omega) only [CatAppletParseSetup.before,CatAppletPrefix.commandName,Mem.byte_write32_of_disjoint,copyAway m fit]
  simp (disch := omega) only [CatAppletParseSetup.buf,CatAppletAlloc.reserveName,CatAppletName.validated,CatUtilityName.descriptorAt,
    Nat.reduceAdd,CatAppletName.componentMemory,CatAppletName.transferred,CatAppletName.fourth,
    CatAppletName.third,CatAppletName.second,CatAppletName.first,CatPathComponent.move,
    CatAppletName.pathOut,CatAppletName.frame,CatAppletParseSetup.initial,CatAppletPrefix.args,
    CatAppletFree.released,CatAppletFree.t816_1658992,CatHeapTrace.Trace.effect,
    CatAppletPrefix.copiedArg,CatAppletPrefix.vector,CatAppletAlloc.reserveVector,
    Mem.byte_write32_of_disjoint,Mem.byte_write64_of_disjoint,Mem.byte_write16_of_disjoint,Mem.byte_write8_of_disjoint]
  apply wordByte _ _ _ _ _ hi
  try simp only [Mem.size_write32,Mem.size_write64,Mem.size_write8,Mem.size_write16]
  try rw [Mem.size_copied _ _ _ _ (by rw [CatAppletParseSetup.sizeBuf]; omega) (by rw [CatAppletParseSetup.sizeBuf]; omega),CatAppletParseSetup.sizeBuf]
  omega

theorem write1624160 (m : Mem) (fit : 1703936 ≤ m.size) (i : Nat) (hi : i < 4) :
    ((CatAppletParseSetup.before m).byte (1624160+i)).toNat = 16 / 256^i % 256 := by
  simp (disch := omega) only [CatAppletParseSetup.before,CatAppletPrefix.commandName,Mem.byte_write32_of_disjoint,copyAway m fit]
  simp (disch := omega) only [CatAppletParseSetup.buf,CatAppletAlloc.reserveName,CatAppletName.validated,CatUtilityName.descriptorAt,
    Nat.reduceAdd,CatAppletName.componentMemory,CatAppletName.transferred,CatAppletName.fourth,
    CatAppletName.third,CatAppletName.second,CatAppletName.first,CatPathComponent.move,
    CatAppletName.pathOut,CatAppletName.frame,CatAppletParseSetup.initial,CatAppletPrefix.args,
    CatAppletFree.released,CatAppletFree.t816_1658992,CatHeapTrace.Trace.effect,
    CatAppletPrefix.copiedArg,CatAppletPrefix.vector,CatAppletAlloc.reserveVector,
    Mem.byte_write32_of_disjoint,Mem.byte_write64_of_disjoint,Mem.byte_write16_of_disjoint,Mem.byte_write8_of_disjoint]
  apply wordByte _ _ _ _ _ hi
  try simp only [Mem.size_write32,Mem.size_write64,Mem.size_write8,Mem.size_write16]
  try rw [Mem.size_copied _ _ _ _ (by rw [CatAppletParseSetup.sizeBuf]; omega) (by rw [CatAppletParseSetup.sizeBuf]; omega),CatAppletParseSetup.sizeBuf]
  omega

theorem write1624168 (m : Mem) (fit : 1703936 ≤ m.size) (i : Nat) (hi : i < 4) :
    ((CatAppletParseSetup.before m).byte (1624168+i)).toNat = 1024 / 256^i % 256 := by
  simp (disch := omega) only [CatAppletParseSetup.before,CatAppletPrefix.commandName,Mem.byte_write32_of_disjoint,copyAway m fit]
  simp (disch := omega) only [CatAppletParseSetup.buf,CatAppletAlloc.reserveName,CatAppletName.validated,CatUtilityName.descriptorAt,
    Nat.reduceAdd,CatAppletName.componentMemory,CatAppletName.transferred,CatAppletName.fourth,
    CatAppletName.third,CatAppletName.second,CatAppletName.first,CatPathComponent.move,
    CatAppletName.pathOut,CatAppletName.frame,CatAppletParseSetup.initial,CatAppletPrefix.args,
    CatAppletFree.released,CatAppletFree.t816_1658992,CatHeapTrace.Trace.effect,
    CatAppletPrefix.copiedArg,CatAppletPrefix.vector,CatAppletAlloc.reserveVector,
    Mem.byte_write32_of_disjoint,Mem.byte_write64_of_disjoint,Mem.byte_write16_of_disjoint,Mem.byte_write8_of_disjoint]
  apply wordByte _ _ _ _ _ hi
  try simp only [Mem.size_write32,Mem.size_write64,Mem.size_write8,Mem.size_write16]
  try rw [Mem.size_copied _ _ _ _ (by rw [CatAppletParseSetup.sizeBuf]; omega) (by rw [CatAppletParseSetup.sizeBuf]; omega),CatAppletParseSetup.sizeBuf]
  omega

theorem write1624180 (m : Mem) (fit : 1703936 ≤ m.size) (i : Nat) (hi : i < 4) :
    ((CatAppletParseSetup.before m).byte (1624180+i)).toNat = 1669912 / 256^i % 256 := by
  simp (disch := omega) only [CatAppletParseSetup.before,CatAppletPrefix.commandName,Mem.byte_write32_of_disjoint,copyAway m fit]
  simp (disch := omega) only [CatAppletParseSetup.buf,CatAppletAlloc.reserveName,CatAppletName.validated,CatUtilityName.descriptorAt,
    Nat.reduceAdd,CatAppletName.componentMemory,CatAppletName.transferred,CatAppletName.fourth,
    CatAppletName.third,CatAppletName.second,CatAppletName.first,CatPathComponent.move,
    CatAppletName.pathOut,CatAppletName.frame,CatAppletParseSetup.initial,CatAppletPrefix.args,
    CatAppletFree.released,CatAppletFree.t816_1658992,CatHeapTrace.Trace.effect,
    CatAppletPrefix.copiedArg,CatAppletPrefix.vector,CatAppletAlloc.reserveVector,
    Mem.byte_write32_of_disjoint,Mem.byte_write64_of_disjoint,Mem.byte_write16_of_disjoint,Mem.byte_write8_of_disjoint]
  apply wordByte _ _ _ _ _ hi
  try simp only [Mem.size_write32,Mem.size_write64,Mem.size_write8,Mem.size_write16]
  try rw [Mem.size_copied _ _ _ _ (by rw [CatAppletParseSetup.sizeBuf]; omega) (by rw [CatAppletParseSetup.sizeBuf]; omega),CatAppletParseSetup.sizeBuf]
  omega

theorem write1658988 (m : Mem) (fit : 1703936 ≤ m.size) (i : Nat) (hi : i < 4) :
    ((CatAppletParseSetup.before m).byte (1658988+i)).toNat = 19 / 256^i % 256 := by
  simp (disch := omega) only [CatAppletParseSetup.before,CatAppletPrefix.commandName,Mem.byte_write32_of_disjoint,copyAway m fit]
  simp (disch := omega) only [CatAppletParseSetup.buf,CatAppletAlloc.reserveName,CatAppletName.validated,CatUtilityName.descriptorAt,
    Nat.reduceAdd,CatAppletName.componentMemory,CatAppletName.transferred,CatAppletName.fourth,
    CatAppletName.third,CatAppletName.second,CatAppletName.first,CatPathComponent.move,
    CatAppletName.pathOut,CatAppletName.frame,CatAppletParseSetup.initial,CatAppletPrefix.args,
    CatAppletFree.released,CatAppletFree.t816_1658992,CatHeapTrace.Trace.effect,
    CatAppletPrefix.copiedArg,CatAppletPrefix.vector,CatAppletAlloc.reserveVector,
    Mem.byte_write32_of_disjoint,Mem.byte_write64_of_disjoint,Mem.byte_write16_of_disjoint,Mem.byte_write8_of_disjoint]
  apply wordByte _ _ _ _ _ hi
  try simp only [Mem.size_write32,Mem.size_write64,Mem.size_write8,Mem.size_write16]
  try rw [Mem.size_copied _ _ _ _ (by rw [CatAppletParseSetup.sizeBuf]; omega) (by rw [CatAppletParseSetup.sizeBuf]; omega),CatAppletParseSetup.sizeBuf]
  omega

theorem write1659004 (m : Mem) (fit : 1703936 ≤ m.size) (i : Nat) (hi : i < 4) :
    ((CatAppletParseSetup.before m).byte (1659004+i)).toNat = 51 / 256^i % 256 := by
  simp (disch := omega) only [CatAppletParseSetup.before,CatAppletPrefix.commandName,Mem.byte_write32_of_disjoint,copyAway m fit]
  simp (disch := omega) only [CatAppletParseSetup.buf,CatAppletAlloc.reserveName,CatAppletName.validated,CatUtilityName.descriptorAt,
    Nat.reduceAdd,CatAppletName.componentMemory,CatAppletName.transferred,CatAppletName.fourth,
    CatAppletName.third,CatAppletName.second,CatAppletName.first,CatPathComponent.move,
    CatAppletName.pathOut,CatAppletName.frame,CatAppletParseSetup.initial,CatAppletPrefix.args,
    CatAppletFree.released,CatAppletFree.t816_1658992,CatHeapTrace.Trace.effect,
    CatAppletPrefix.copiedArg,CatAppletPrefix.vector,CatAppletAlloc.reserveVector,
    Mem.byte_write32_of_disjoint,Mem.byte_write64_of_disjoint,Mem.byte_write16_of_disjoint,Mem.byte_write8_of_disjoint]
  apply wordByte _ _ _ _ _ hi
  try simp only [Mem.size_write32,Mem.size_write64,Mem.size_write8,Mem.size_write16]
  try rw [Mem.size_copied _ _ _ _ (by rw [CatAppletParseSetup.sizeBuf]; omega) (by rw [CatAppletParseSetup.sizeBuf]; omega),CatAppletParseSetup.sizeBuf]
  omega

theorem write982840 (m : Mem) (fit : 1703936 ≤ m.size) (i : Nat) (hi : i < 4) :
    ((CatAppletParseSetup.before m).byte (982840+i)).toNat = 3 / 256^i % 256 := by
  simp (disch := omega) only [CatAppletParseSetup.before,CatAppletPrefix.commandName,Mem.byte_write32_of_disjoint,copyAway m fit]
  apply wordByte _ _ _ _ _ hi
  try simp only [Mem.size_write32,Mem.size_write64,Mem.size_write8,Mem.size_write16]
  try rw [Mem.size_copied _ _ _ _ (by rw [CatAppletParseSetup.sizeBuf]; omega) (by rw [CatAppletParseSetup.sizeBuf]; omega),CatAppletParseSetup.sizeBuf]
  omega

theorem write982844 (m : Mem) (fit : 1703936 ≤ m.size) (i : Nat) (hi : i < 4) :
    ((CatAppletParseSetup.before m).byte (982844+i)).toNat = 1658992 / 256^i % 256 := by
  simp (disch := omega) only [CatAppletParseSetup.before,CatAppletPrefix.commandName,Mem.byte_write32_of_disjoint,copyAway m fit]
  apply wordByte _ _ _ _ _ hi
  try simp only [Mem.size_write32,Mem.size_write64,Mem.size_write8,Mem.size_write16]
  try rw [Mem.size_copied _ _ _ _ (by rw [CatAppletParseSetup.sizeBuf]; omega) (by rw [CatAppletParseSetup.sizeBuf]; omega),CatAppletParseSetup.sizeBuf]
  omega

theorem write982848 (m : Mem) (fit : 1703936 ≤ m.size) (i : Nat) (hi : i < 4) :
    ((CatAppletParseSetup.before m).byte (982848+i)).toNat = 3 / 256^i % 256 := by
  simp (disch := omega) only [CatAppletParseSetup.before,CatAppletPrefix.commandName,Mem.byte_write32_of_disjoint,copyAway m fit]
  apply wordByte _ _ _ _ _ hi
  try simp only [Mem.size_write32,Mem.size_write64,Mem.size_write8,Mem.size_write16]
  try rw [Mem.size_copied _ _ _ _ (by rw [CatAppletParseSetup.sizeBuf]; omega) (by rw [CatAppletParseSetup.sizeBuf]; omega),CatAppletParseSetup.sizeBuf]
  omega



def freshRegion (i : Nat) : Prop :=
  (1676208 ≤ i ∧ i < 1676220) ∨ (1677616 ≤ i ∧ i < 1677628) ∨
  (1678112 ≤ i ∧ i < 1678124)

private theorem allocatorModel (m : Mem) (fit : 1703936 ≤ m.size)
    (h : Models m CatCommandConstructionReadback.output.get) :
    Models (CatAppletParseSetup.before m) (Snapshot.get [(1624160, 4, 16), (1624164, 4, 0), (1624168, 4, 1024), (1624172, 4, 27920), (1624176, 4, 1624656), (1624180, 4, 1669912), (1624184, 4, 1675960)]) := by
  apply consModel
  · exact write1624160 m fit
  apply consModel
  · intro i hi; rw [setupFrame m fit _ (by unfold untouched; omega)]; exact modelRange h 1624164 4 0 (by kernel_rfl) i hi
  apply consModel
  · exact write1624168 m fit
  apply consModel
  · intro i hi; rw [setupFrame m fit _ (by unfold untouched; omega)]; exact modelRange h 1624172 4 27920 (by kernel_rfl) i hi
  apply consModel
  · intro i hi; rw [setupFrame m fit _ (by unfold untouched; omega)]; exact modelRange h 1624176 4 1624656 (by kernel_rfl) i hi
  apply consModel
  · exact write1624180 m fit
  apply consModel
  · intro i hi; rw [setupFrame m fit _ (by unfold untouched; omega)]; exact modelRange h 1624184 4 1675960 (by kernel_rfl) i hi
  intro a v e; cases e


private def written : Snapshot := [(982504,4,1),(1624160,4,16),(1624168,4,1024),(1624180,4,1669912)]

private theorem writtenModel (m : Mem) (fit : 1703936 ≤ m.size) :
    Models (CatAppletParseSetup.before m) written.get := by
  unfold written
  apply consModel
  · exact write982504 m fit
  apply consModel
  · exact write1624160 m fit
  apply consModel
  · exact write1624168 m fit
  apply consModel
  · exact write1624180 m fit
  intro a v e; cases e

private def fresh : Snapshot := [(1676208,12,0),(1677616,12,0),(1678112,12,0)]

private theorem freshModel (m : Mem) (fit : 1703936 ≤ m.size)
    (hz : ∀ i, freshRegion i → m.byte i = 0) : Models m fresh.get := by
  unfold fresh
  apply consModel
  · intro i hi; rw [hz _ (by unfold freshRegion; omega),UInt8.toNat_zero]; simp
  apply consModel
  · intro i hi; rw [hz _ (by unfold freshRegion; omega),UInt8.toNat_zero]; simp
  apply consModel
  · intro i hi; rw [hz _ (by unfold freshRegion; omega),UInt8.toNat_zero]; simp
  intro a v e; cases e

private instance (i : Nat) : Decidable (untouched i) := by unfold untouched; infer_instance

private def source : Model := fun i =>
  (written.get i).orElse (fun _ => if untouched i then
    (CatCommandConstructionReadback.output.get i).orElse
      (fun _ => (CatCommandParserStatic.seed.get i).orElse (fun _ => fresh.get i))
    else none)

private theorem sourceModel (m : Mem) (fit : 1703936 ≤ m.size)
    (h : Models m CatCommandConstructionReadback.output.get)
    (hs : Models m CatCommandParserStatic.seed.get)
    (hz : ∀ i, freshRegion i → m.byte i = 0) :
    Models (CatAppletParseSetup.before m) source := by
  intro i v e
  unfold source at e
  cases hw : written.get i with
  | some x => exact writtenModel m fit i v (by simpa [hw] using e)
  | none =>
    simp only [hw,Option.orElse_none] at e
    split at e
    · rename_i hi
      rw [setupFrame m fit i hi]
      cases hc : CatCommandConstructionReadback.output.get i with
      | some x => exact h i v (by simpa [hc] using e)
      | none =>
        simp only [hc,Option.orElse_none] at e
        cases hstatic : CatCommandParserStatic.seed.get i with
        | some x => exact hs i v (by simpa [hstatic] using e)
        | none => exact freshModel m fit hz i v (by simpa [hstatic] using e)
    · contradiction

private def chunk0 : Snapshot := [(981518, 2, 0), (982504, 4, 1), (982704, 4, 4294967295)]
private theorem project0 (m : Mem) (h : Models m source) : Models m chunk0.get :=
  CatLocaleTailSeed.project m source chunk0 h (by kernel_rfl)
private def chunk1 : Snapshot := [(982756, 36, 107839786668602559178668060349439652162232331544218709715945749741584)]
private theorem project1 (m : Mem) (h : Models m source) : Models m chunk1.get :=
  CatLocaleTailSeed.project m source chunk1 h (by kernel_rfl)
private def chunk2 : Snapshot := [(982800, 4, 0), (982864, 4, 4294967295), (982888, 4, 4294967295), (982912, 4, 4294967295)]
private theorem project2 (m : Mem) (h : Models m source) : Models m chunk2.get :=
  CatLocaleTailSeed.project m source chunk2 h (by kernel_rfl)
private def chunk3 : Snapshot := [(982996, 4, 1111444), (983004, 4, 0), (983012, 8, 584115552392), (983044, 4, 0)]
private theorem project3 (m : Mem) (h : Models m source) : Models m chunk3.get :=
  CatLocaleTailSeed.project m source chunk3 h (by kernel_rfl)
private def chunk4 : Snapshot := [(1060228, 16, 74484837202795168974482589160156483361)]
private theorem project4 (m : Mem) (h : Models m source) : Models m chunk4.get :=
  CatLocaleTailSeed.project m source chunk4 h (by kernel_rfl)
private def chunk5 : Snapshot := [(1060340, 16, 29547367099402182583134513069510804314), (1060759, 1, 104), (1062892, 10, 530904601567440744837712)]
private theorem project5 (m : Mem) (h : Models m source) : Models m chunk5.get :=
  CatLocaleTailSeed.project m source chunk5 h (by kernel_rfl)
private def chunk6 : Snapshot := [(1062980, 13, 8749578195052691395123241120336), (1063648, 8, 579820585094), (1063688, 4, 141)]
private theorem project6 (m : Mem) (h : Models m source) : Models m chunk6.get :=
  CatLocaleTailSeed.project m source chunk6 h (by kernel_rfl)
private def chunk7 : Snapshot := [(1063712, 8, 622770258064), (1068932, 4, 1), (1090228, 5, 435728179558), (1111440, 1, 45)]
private theorem project7 (m : Mem) (h : Models m source) : Models m chunk7.get :=
  CatLocaleTailSeed.project m source chunk7 h (by kernel_rfl)
private def chunk8 : Snapshot := [(1111756, 91, 636419672813990478588591649263471991885254678816251124533261231281777742775001599722013946349776040027871098159014994603030353497607741194307753134299890343222103361740074016732327447973565141862753617511177532785127795)]
private theorem project8 (m : Mem) (h : Models m source) : Models m chunk8.get :=
  CatLocaleTailSeed.project m source chunk8 h (by kernel_rfl)
private def chunk9 : Snapshot := [(1624160, 28, 10520171426879240615709594184776988603695786726606830947964813328)]
private theorem project9 (m : Mem) (h : Models m source) : Models m chunk9.get :=
  CatLocaleTailSeed.project m source chunk9 h (by kernel_rfl)
private def chunk10 : Snapshot := [(1624192, 4, 4294967287), (1624240, 4, 1657976), (1657984, 4, 1624232), (1658012, 4, 50)]
private theorem project10 (m : Mem) (h : Models m source) : Models m chunk10.get :=
  CatLocaleTailSeed.project m source chunk10 h (by kernel_rfl)
private def chunk11 : Snapshot := [(1668144, 8, 4296078736), (1670752, 12, 17179869184), (1670940, 4, 34), (1671032, 4, 0)]
private theorem project11 (m : Mem) (h : Models m source) : Models m chunk11.get :=
  CatLocaleTailSeed.project m source chunk11 h (by kernel_rfl)
private def chunk12 : Snapshot := [(1671044, 4, 0), (1671064, 20, 1461501637330902918124456670202018682062388592642), (1671116, 4, 0)]
private theorem project12 (m : Mem) (h : Models m source) : Models m chunk12.get :=
  CatLocaleTailSeed.project m source chunk12 h (by kernel_rfl)
private def chunk13 : Snapshot := [(1671140, 4, 0), (1671152, 4, 0), (1671164, 4, 0), (1671176, 4, 0)]
private theorem project13 (m : Mem) (h : Models m source) : Models m chunk13.get :=
  CatLocaleTailSeed.project m source chunk13 h (by kernel_rfl)
private def chunk14 : Snapshot := [(1671212, 4, 0), (1671220, 8, 4296635440), (1671236, 4, 0)]
private theorem project14 (m : Mem) (h : Models m source) : Models m chunk14.get :=
  CatLocaleTailSeed.project m source chunk14 h (by kernel_rfl)
private def chunk15 : Snapshot := [(1671300, 16, 73786976312019187450), (1671328, 1, 1), (1671340, 4, 0), (1671352, 4, 0)]
private theorem project15 (m : Mem) (h : Models m source) : Models m chunk15.get :=
  CatLocaleTailSeed.project m source chunk15 h (by kernel_rfl)
private def chunk16 : Snapshot := [(1671372, 4, 4294967295), (1671384, 8, 18446744069414584385), (1671424, 4, 0), (1671448, 4, 0)]
private theorem project16 (m : Mem) (h : Models m source) : Models m chunk16.get :=
  CatLocaleTailSeed.project m source chunk16 h (by kernel_rfl)
private def chunk17 : Snapshot := [(1671460, 4, 0), (1671472, 4, 0), (1671484, 4, 0), (1671496, 4, 0)]
private theorem project17 (m : Mem) (h : Models m source) : Models m chunk17.get :=
  CatLocaleTailSeed.project m source chunk17 h (by kernel_rfl)
private def chunk18 : Snapshot := [(1671508, 4, 0), (1671520, 8, 0), (1671532, 4, 0), (1671544, 8, 0)]
private theorem project18 (m : Mem) (h : Models m source) : Models m chunk18.get :=
  CatLocaleTailSeed.project m source chunk18 h (by kernel_rfl)
private def chunk19 : Snapshot := [(1671556, 4, 0), (1671596, 4, 4294967295), (1671608, 20, 2722347022189329016968705412775017510660), (1671636, 1, 2)]
private theorem project19 (m : Mem) (h : Models m source) : Models m chunk19.get :=
  CatLocaleTailSeed.project m source chunk19 h (by kernel_rfl)
private def chunk20 : Snapshot := [(1671648, 4, 0), (1671660, 4, 0), (1671680, 4, 4294967295), (1671692, 8, 18446744069414584418)]
private theorem project20 (m : Mem) (h : Models m source) : Models m chunk20.get :=
  CatLocaleTailSeed.project m source chunk20 h (by kernel_rfl)
private def chunk21 : Snapshot := [(1671732, 4, 0), (1671756, 4, 0), (1671768, 4, 0), (1671780, 4, 0)]
private theorem project21 (m : Mem) (h : Models m source) : Models m chunk21.get :=
  CatLocaleTailSeed.project m source chunk21 h (by kernel_rfl)
private def chunk22 : Snapshot := [(1671792, 4, 0), (1671804, 4, 0), (1671816, 4, 0), (1671828, 8, 0)]
private theorem project22 (m : Mem) (h : Models m source) : Models m chunk22.get :=
  CatLocaleTailSeed.project m source chunk22 h (by kernel_rfl)
private def chunk23 : Snapshot := [(1671840, 4, 0), (1671852, 8, 0), (1671864, 4, 0), (1671904, 4, 4294967295)]
private theorem project23 (m : Mem) (h : Models m source) : Models m chunk23.get :=
  CatLocaleTailSeed.project m source chunk23 h (by kernel_rfl)
private def chunk24 : Snapshot := [(1671916, 20, 5104323587229087273098961148305069897433), (1671944, 1, 2), (1671956, 4, 0), (1671968, 4, 0)]
private theorem project24 (m : Mem) (h : Models m source) : Models m chunk24.get :=
  CatLocaleTailSeed.project m source chunk24 h (by kernel_rfl)
private def chunk25 : Snapshot := [(1671988, 4, 4294967295), (1672000, 8, 18446744069414584421), (1672040, 4, 0), (1672064, 4, 0)]
private theorem project25 (m : Mem) (h : Models m source) : Models m chunk25.get :=
  CatLocaleTailSeed.project m source chunk25 h (by kernel_rfl)
private def chunk26 : Snapshot := [(1672076, 4, 0), (1672088, 4, 0), (1672100, 4, 0), (1672112, 4, 0)]
private theorem project26 (m : Mem) (h : Models m source) : Models m chunk26.get :=
  CatLocaleTailSeed.project m source chunk26 h (by kernel_rfl)
private def chunk27 : Snapshot := [(1672124, 4, 0), (1672136, 8, 0), (1672148, 4, 0), (1672160, 8, 0)]
private theorem project27 (m : Mem) (h : Models m source) : Models m chunk27.get :=
  CatLocaleTailSeed.project m source chunk27 h (by kernel_rfl)
private def chunk28 : Snapshot := [(1672172, 4, 0), (1672212, 4, 4294967295), (1672224, 16, 4296079096), (1672252, 1, 2)]
private theorem project28 (m : Mem) (h : Models m source) : Models m chunk28.get :=
  CatLocaleTailSeed.project m source chunk28 h (by kernel_rfl)
private def chunk29 : Snapshot := [(1672264, 4, 0), (1672276, 4, 0), (1672296, 4, 4294967295), (1672308, 8, 18446744069414584389)]
private theorem project29 (m : Mem) (h : Models m source) : Models m chunk29.get :=
  CatLocaleTailSeed.project m source chunk29 h (by kernel_rfl)
private def chunk30 : Snapshot := [(1672348, 4, 0), (1672372, 4, 0), (1672384, 4, 0), (1672396, 4, 0)]
private theorem project30 (m : Mem) (h : Models m source) : Models m chunk30.get :=
  CatLocaleTailSeed.project m source chunk30 h (by kernel_rfl)
private def chunk31 : Snapshot := [(1672408, 4, 0), (1672420, 4, 0), (1672432, 4, 0), (1672444, 8, 0)]
private theorem project31 (m : Mem) (h : Models m source) : Models m chunk31.get :=
  CatLocaleTailSeed.project m source chunk31 h (by kernel_rfl)
private def chunk32 : Snapshot := [(1672456, 4, 0), (1672468, 8, 0), (1672480, 4, 0), (1672520, 4, 4294967295)]
private theorem project32 (m : Mem) (h : Models m source) : Models m chunk32.get :=
  CatLocaleTailSeed.project m source chunk32 h (by kernel_rfl)
private def chunk33 : Snapshot := [(1672532, 20, 3062629390457146243174573759301327845141), (1672560, 1, 2), (1672572, 4, 0), (1672584, 4, 0)]
private theorem project33 (m : Mem) (h : Models m source) : Models m chunk33.get :=
  CatLocaleTailSeed.project m source chunk33 h (by kernel_rfl)
private def chunk34 : Snapshot := [(1672604, 4, 4294967295), (1672616, 8, 18446744069414584430), (1672656, 4, 0), (1672680, 4, 0)]
private theorem project34 (m : Mem) (h : Models m source) : Models m chunk34.get :=
  CatLocaleTailSeed.project m source chunk34 h (by kernel_rfl)
private def chunk35 : Snapshot := [(1672692, 4, 0), (1672704, 4, 0), (1672716, 4, 0), (1672728, 4, 0)]
private theorem project35 (m : Mem) (h : Models m source) : Models m chunk35.get :=
  CatLocaleTailSeed.project m source chunk35 h (by kernel_rfl)
private def chunk36 : Snapshot := [(1672740, 4, 0), (1672752, 8, 0), (1672764, 4, 0), (1672776, 8, 0)]
private theorem project36 (m : Mem) (h : Models m source) : Models m chunk36.get :=
  CatLocaleTailSeed.project m source chunk36 h (by kernel_rfl)
private def chunk37 : Snapshot := [(1672788, 4, 0), (1672828, 4, 4294967295), (1672840, 20, 2041782287872083114956370172341627451134), (1672868, 1, 2)]
private theorem project37 (m : Mem) (h : Models m source) : Models m chunk37.get :=
  CatLocaleTailSeed.project m source chunk37 h (by kernel_rfl)
private def chunk38 : Snapshot := [(1672880, 4, 0), (1672892, 4, 0), (1672912, 4, 4294967295), (1672924, 8, 18446744069414584435)]
private theorem project38 (m : Mem) (h : Models m source) : Models m chunk38.get :=
  CatLocaleTailSeed.project m source chunk38 h (by kernel_rfl)
private def chunk39 : Snapshot := [(1672964, 4, 0), (1672988, 4, 0), (1673000, 4, 0), (1673012, 4, 0)]
private theorem project39 (m : Mem) (h : Models m source) : Models m chunk39.get :=
  CatLocaleTailSeed.project m source chunk39 h (by kernel_rfl)
private def chunk40 : Snapshot := [(1673024, 4, 0), (1673036, 4, 0), (1673048, 4, 0), (1673060, 8, 0)]
private theorem project40 (m : Mem) (h : Models m source) : Models m chunk40.get :=
  CatLocaleTailSeed.project m source chunk40 h (by kernel_rfl)
private def chunk41 : Snapshot := [(1673072, 4, 0), (1673084, 8, 0), (1673096, 4, 0), (1673136, 4, 4294967295)]
private theorem project41 (m : Mem) (h : Models m source) : Models m chunk41.get :=
  CatLocaleTailSeed.project m source chunk41 h (by kernel_rfl)
private def chunk42 : Snapshot := [(1673148, 20, 4423758852357244233486775544716872185548), (1673176, 1, 2), (1673188, 4, 0), (1673200, 4, 0)]
private theorem project42 (m : Mem) (h : Models m source) : Models m chunk42.get :=
  CatLocaleTailSeed.project m source chunk42 h (by kernel_rfl)
private def chunk43 : Snapshot := [(1673220, 4, 4294967295), (1673232, 8, 18446744069414584436), (1673272, 4, 0), (1673296, 4, 0)]
private theorem project43 (m : Mem) (h : Models m source) : Models m chunk43.get :=
  CatLocaleTailSeed.project m source chunk43 h (by kernel_rfl)
private def chunk44 : Snapshot := [(1673308, 4, 0), (1673320, 4, 0), (1673332, 4, 0), (1673344, 4, 0)]
private theorem project44 (m : Mem) (h : Models m source) : Models m chunk44.get :=
  CatLocaleTailSeed.project m source chunk44 h (by kernel_rfl)
private def chunk45 : Snapshot := [(1673356, 4, 0), (1673368, 8, 0), (1673380, 4, 0), (1673392, 8, 0)]
private theorem project45 (m : Mem) (h : Models m source) : Models m chunk45.get :=
  CatLocaleTailSeed.project m source chunk45 h (by kernel_rfl)
private def chunk46 : Snapshot := [(1673404, 4, 0), (1673444, 4, 4294967295), (1673456, 16, 4296079097), (1673484, 1, 2)]
private theorem project46 (m : Mem) (h : Models m source) : Models m chunk46.get :=
  CatLocaleTailSeed.project m source chunk46 h (by kernel_rfl)
private def chunk47 : Snapshot := [(1673496, 4, 0), (1673508, 4, 0), (1673528, 4, 4294967295), (1673540, 8, 18446744069414584404)]
private theorem project47 (m : Mem) (h : Models m source) : Models m chunk47.get :=
  CatLocaleTailSeed.project m source chunk47 h (by kernel_rfl)
private def chunk48 : Snapshot := [(1673580, 4, 0), (1673604, 4, 0), (1673616, 4, 0), (1673628, 4, 0)]
private theorem project48 (m : Mem) (h : Models m source) : Models m chunk48.get :=
  CatLocaleTailSeed.project m source chunk48 h (by kernel_rfl)
private def chunk49 : Snapshot := [(1673640, 4, 0), (1673652, 4, 0), (1673664, 4, 0), (1673676, 8, 0)]
private theorem project49 (m : Mem) (h : Models m source) : Models m chunk49.get :=
  CatLocaleTailSeed.project m source chunk49 h (by kernel_rfl)
private def chunk50 : Snapshot := [(1673688, 4, 0), (1673700, 8, 0), (1673712, 4, 0), (1673752, 4, 4294967295)]
private theorem project50 (m : Mem) (h : Models m source) : Models m chunk50.get :=
  CatLocaleTailSeed.project m source chunk50 h (by kernel_rfl)
private def chunk51 : Snapshot := [(1673764, 20, 3062629391170199705802952797643223398174), (1673792, 1, 2), (1673804, 4, 0), (1673816, 4, 0)]
private theorem project51 (m : Mem) (h : Models m source) : Models m chunk51.get :=
  CatLocaleTailSeed.project m source chunk51 h (by kernel_rfl)
private def chunk52 : Snapshot := [(1673836, 4, 4294967295), (1673848, 8, 18446744069414584438), (1673888, 4, 0), (1673912, 4, 0)]
private theorem project52 (m : Mem) (h : Models m source) : Models m chunk52.get :=
  CatLocaleTailSeed.project m source chunk52 h (by kernel_rfl)
private def chunk53 : Snapshot := [(1673924, 4, 0), (1673936, 4, 0), (1673948, 4, 0), (1673960, 4, 0)]
private theorem project53 (m : Mem) (h : Models m source) : Models m chunk53.get :=
  CatLocaleTailSeed.project m source chunk53 h (by kernel_rfl)
private def chunk54 : Snapshot := [(1673972, 4, 0), (1673984, 8, 0), (1673996, 4, 0), (1674008, 8, 0)]
private theorem project54 (m : Mem) (h : Models m source) : Models m chunk54.get :=
  CatLocaleTailSeed.project m source chunk54 h (by kernel_rfl)
private def chunk55 : Snapshot := [(1674020, 4, 0), (1674060, 4, 4294967295), (1674072, 20, 5444605955338448174276300819644292331240), (1674100, 1, 2)]
private theorem project55 (m : Mem) (h : Models m source) : Models m chunk55.get :=
  CatLocaleTailSeed.project m source chunk55 h (by kernel_rfl)
private def chunk56 : Snapshot := [(1674112, 4, 0), (1674124, 4, 0), (1674144, 4, 4294967295), (1674156, 8, 18446744069414584437)]
private theorem project56 (m : Mem) (h : Models m source) : Models m chunk56.get :=
  CatLocaleTailSeed.project m source chunk56 h (by kernel_rfl)
private def chunk57 : Snapshot := [(1674196, 4, 0), (1674220, 4, 0), (1674232, 4, 0), (1674244, 4, 0)]
private theorem project57 (m : Mem) (h : Models m source) : Models m chunk57.get :=
  CatLocaleTailSeed.project m source chunk57 h (by kernel_rfl)
private def chunk58 : Snapshot := [(1674256, 4, 0), (1674268, 4, 0), (1674280, 4, 0), (1674292, 8, 0)]
private theorem project58 (m : Mem) (h : Models m source) : Models m chunk58.get :=
  CatLocaleTailSeed.project m source chunk58 h (by kernel_rfl)
private def chunk59 : Snapshot := [(1674304, 4, 0), (1674316, 8, 0), (1674328, 4, 0), (1674368, 4, 4294967295)]
private theorem project59 (m : Mem) (h : Models m source) : Models m chunk59.get :=
  CatLocaleTailSeed.project m source chunk59 h (by kernel_rfl)
private def chunk60 : Snapshot := [(1674380, 16, 38655817484), (1674408, 1, 2), (1676208, 12, 0)]
private theorem project60 (m : Mem) (h : Models m source) : Models m chunk60.get :=
  CatLocaleTailSeed.project m source chunk60 h (by kernel_rfl)
private def chunk61 : Snapshot := [(1677616, 12, 0), (1678112, 12, 0)]
private theorem project61 (m : Mem) (h : Models m source) : Models m chunk61.get :=
  CatLocaleTailSeed.project m source chunk61 h (by kernel_rfl)
theorem parserModel (m : Mem) (fit : 1703936 ≤ m.size)
    (h : Models m CatCommandConstructionReadback.output.get)
    (hs : Models m CatCommandParserStatic.seed.get)
    (hz : ∀ i, freshRegion i → m.byte i = 0) :
    Models (CatAppletParseSetup.before m) CatParseMatchesData.snapshot0.get := by
  let q := CatAppletParseSetup.before m
  have hs := sourceModel m fit h hs hz
  exact CatLocaleTailSeed.appendModels q chunk0 _ (project0 q hs) (CatLocaleTailSeed.appendModels q chunk1 _ (project1 q hs) (CatLocaleTailSeed.appendModels q chunk2 _ (project2 q hs) (CatLocaleTailSeed.appendModels q chunk3 _ (project3 q hs) (CatLocaleTailSeed.appendModels q chunk4 _ (project4 q hs) (CatLocaleTailSeed.appendModels q chunk5 _ (project5 q hs) (CatLocaleTailSeed.appendModels q chunk6 _ (project6 q hs) (CatLocaleTailSeed.appendModels q chunk7 _ (project7 q hs) (CatLocaleTailSeed.appendModels q chunk8 _ (project8 q hs) (CatLocaleTailSeed.appendModels q chunk9 _ (project9 q hs) (CatLocaleTailSeed.appendModels q chunk10 _ (project10 q hs) (CatLocaleTailSeed.appendModels q chunk11 _ (project11 q hs) (CatLocaleTailSeed.appendModels q chunk12 _ (project12 q hs) (CatLocaleTailSeed.appendModels q chunk13 _ (project13 q hs) (CatLocaleTailSeed.appendModels q chunk14 _ (project14 q hs) (CatLocaleTailSeed.appendModels q chunk15 _ (project15 q hs) (CatLocaleTailSeed.appendModels q chunk16 _ (project16 q hs) (CatLocaleTailSeed.appendModels q chunk17 _ (project17 q hs) (CatLocaleTailSeed.appendModels q chunk18 _ (project18 q hs) (CatLocaleTailSeed.appendModels q chunk19 _ (project19 q hs) (CatLocaleTailSeed.appendModels q chunk20 _ (project20 q hs) (CatLocaleTailSeed.appendModels q chunk21 _ (project21 q hs) (CatLocaleTailSeed.appendModels q chunk22 _ (project22 q hs) (CatLocaleTailSeed.appendModels q chunk23 _ (project23 q hs) (CatLocaleTailSeed.appendModels q chunk24 _ (project24 q hs) (CatLocaleTailSeed.appendModels q chunk25 _ (project25 q hs) (CatLocaleTailSeed.appendModels q chunk26 _ (project26 q hs) (CatLocaleTailSeed.appendModels q chunk27 _ (project27 q hs) (CatLocaleTailSeed.appendModels q chunk28 _ (project28 q hs) (CatLocaleTailSeed.appendModels q chunk29 _ (project29 q hs) (CatLocaleTailSeed.appendModels q chunk30 _ (project30 q hs) (CatLocaleTailSeed.appendModels q chunk31 _ (project31 q hs) (CatLocaleTailSeed.appendModels q chunk32 _ (project32 q hs) (CatLocaleTailSeed.appendModels q chunk33 _ (project33 q hs) (CatLocaleTailSeed.appendModels q chunk34 _ (project34 q hs) (CatLocaleTailSeed.appendModels q chunk35 _ (project35 q hs) (CatLocaleTailSeed.appendModels q chunk36 _ (project36 q hs) (CatLocaleTailSeed.appendModels q chunk37 _ (project37 q hs) (CatLocaleTailSeed.appendModels q chunk38 _ (project38 q hs) (CatLocaleTailSeed.appendModels q chunk39 _ (project39 q hs) (CatLocaleTailSeed.appendModels q chunk40 _ (project40 q hs) (CatLocaleTailSeed.appendModels q chunk41 _ (project41 q hs) (CatLocaleTailSeed.appendModels q chunk42 _ (project42 q hs) (CatLocaleTailSeed.appendModels q chunk43 _ (project43 q hs) (CatLocaleTailSeed.appendModels q chunk44 _ (project44 q hs) (CatLocaleTailSeed.appendModels q chunk45 _ (project45 q hs) (CatLocaleTailSeed.appendModels q chunk46 _ (project46 q hs) (CatLocaleTailSeed.appendModels q chunk47 _ (project47 q hs) (CatLocaleTailSeed.appendModels q chunk48 _ (project48 q hs) (CatLocaleTailSeed.appendModels q chunk49 _ (project49 q hs) (CatLocaleTailSeed.appendModels q chunk50 _ (project50 q hs) (CatLocaleTailSeed.appendModels q chunk51 _ (project51 q hs) (CatLocaleTailSeed.appendModels q chunk52 _ (project52 q hs) (CatLocaleTailSeed.appendModels q chunk53 _ (project53 q hs) (CatLocaleTailSeed.appendModels q chunk54 _ (project54 q hs) (CatLocaleTailSeed.appendModels q chunk55 _ (project55 q hs) (CatLocaleTailSeed.appendModels q chunk56 _ (project56 q hs) (CatLocaleTailSeed.appendModels q chunk57 _ (project57 q hs) (CatLocaleTailSeed.appendModels q chunk58 _ (project58 q hs) (CatLocaleTailSeed.appendModels q chunk59 _ (project59 q hs) (CatLocaleTailSeed.appendModels q chunk60 _ (project60 q hs) ((project61 q hs))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
#print axioms setupFrame
#print axioms write982504
#print axioms write1624160
#print axioms write1624168
#print axioms write1624180
#print axioms parserModel
end CatCommandParserSeed
