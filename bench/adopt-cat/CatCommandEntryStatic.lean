/- The input footprint of the exact locale construction. -/
import CatCommandSeedParts
import CatLocale660Seed
import CatCommandResidualFound

open Wasm2Lean CatByteTrace CatParseMemory CatFormatTimeline
namespace CatCommandEntryStatic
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

theorem staticModel (stdin : List UInt8) : Models (before stdin) CatCommandSeedParts.static.get := by
  unfold CatCommandSeedParts.static
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  intro a v e; cases e

private def sourceRegion (i : Nat) : Prop := i < 982068 ∨ (1623408 ≤ i ∧ i < 1623412) ∨ i = 1623420 ∨ (1623428 ≤ i ∧ i < 1623437) ∨ i = 1623728 ∨ i = 1623964 ∨ (1624016 ≤ i ∧ i < 1624020) ∨ (1624720 ≤ i ∧ i < 1624723) ∨ (1624740 ≤ i ∧ i < 1624748) ∨ i=1623796 ∨ (1624504 ≤ i ∧ i < 1624508) ∨ i=1623768 ∨ (1623752≤i ∧ i<1623760) ∨ (1623968≤i ∧ i<1623972) ∨ (1624684≤i ∧ i<1624688)

private theorem sourceParser (m : Mem) (fit : 1638400 ≤ m.size) (a : Nat)
    (h : sourceRegion a ∨ (1623660 ≤ a ∧ a < 1623664)) : (m44 m).byte a = m.byte a := by
  unfold sourceRegion at h
  simp (disch := omega) only [m44,m41,m40,m37,m36,m32,m31,m30,
    CatLocaleFree.first,CatLocaleFree.second,CatLocaleFree.t816_1624704,CatLocaleFree.t816_1624928,
    CatHeapTrace.Trace.effect,parseByte,copyByte m fit,m26,m25,m24,m12,
    CatLocaleAlloc.after13,CatLocaleAlloc.after26,CatLocaleSearch.after,CatLocaleSearch.prepared,
    Mem.byte_write32_of_disjoint,Mem.byte_write64_of_disjoint,Mem.byte_write16_of_disjoint,
    Mem.byte_write8_of_disjoint]

private theorem sourceUntouched (i : Nat) (h : sourceRegion i) : CatFormatData.t0.untouched i := by
  unfold sourceRegion at h
  open CatFormatData in
  simp only [true_and, and_true, Nat.reduceAdd, Path.untouched, Width.bytes, t10s0, t10s1, t10s2, t10s3, t10s4, t10g0_2, t10g3_5, t10g2_5, t10g0_5, t10, t9s0, t9s1, t9s2, t9s3, t9s4, t9s5, t9g1_3, t9g0_3, t9g4_6, t9g3_6, t9g0_6, t9, t8s0, t8s1, t8s2, t8g1_3, t8g0_3, t8, t7s0, t7s1, t7s2, t7g1_3, t7g0_3, t7, t6s0, t6s1, t6s2, t6g1_3, t6g0_3, t6, t5s0, t5s1, t5s2, t5g1_3, t5g0_3, t5, t4s0, t4s1, t4s2, t4s3, t4g0_2, t4g2_4, t4g0_4, t4, t3s0, t3s1, t3s2, t3s3, t3s4, t3s5, t3s6, t3s7, t3s8, t3s9, t3g0_2, t3g3_5, t3g2_5, t3g0_5, t3g5_7, t3g8_10, t3g7_10, t3g5_10, t3g0_10, t3, t2s0, t2s1, t2s2, t2s3, t2s4, t2s5, t2s6, t2g1_3, t2g0_3, t2g3_5, t2g5_7, t2g3_7, t2g0_7, t2, t1s0, t1, t0s0, t0s1, t0s2, t0s3, t0s4, t0s5, t0s6, t0s7, t0s8, t0s9, t0s10, t0s11, t0s12, t0g1_3, t0g0_3, t0g4_6, t0g3_6, t0g0_6, t0g7_9, t0g6_9, t0g9_11, t0g11_13, t0g9_13, t0g6_13, t0g0_13, t0]
  repeat' apply And.intro
  all_goals omega


private theorem sourceFound (stdin : List UInt8) (a : Nat)
    (h : sourceRegion a) (away : a < 1047400 ∨ 1047413 ≤ a) :
    (before stdin).byte a = (CatFound.found stdin).byte a := by
  rw [before, sourceParser _ (CatParseActual.fit stdin) _ (Or.inl h)]
  have eq := CatEnvironmentResult.frame (m10 stdin) (by rw [CatFormatTimeline.size10]; exact Nat.le_refl _)
  change (CatEnvironment.after (m10 stdin)).byte a = _
  have hr := h
  unfold sourceRegion at hr
  rw [eq.byte a (by unfold CatEnvironmentResult.region; omega)]
  simp (disch := omega) only [m10,m9,m8,Mem.byte_write32_of_disjoint,Mem.byte_write64_of_disjoint]
  rw [m7, CatByteTrace.Path.preserve _ _ _ (sourceUntouched a h)]
  simp (disch := omega) only [m6,CatFormatSeed.before,Mem.byte_write32_of_disjoint,Mem.byte_write64_of_disjoint]

theorem lowZero (stdin : List UInt8) (i : Nat) (hi : i < 982068) : (before stdin).byte i = 0 := by
  rw [sourceFound stdin i (by unfold sourceRegion; omega) (by omega)]
  exact CatZeroFound.zero stdin i (by unfold CatZeroFrame.region; omega)

def lowSeed : Snapshot := [(980585, 3, 0), (980591, 1, 0), (981348, 8, 0), (981360, 4, 0), (981368, 8, 0), (981380, 4, 0), (981592, 8, 0), (981604, 8, 0), (981628, 4, 0), (981636, 4, 0), (981641, 3, 0), (981724, 8, 0), (981848, 8, 0), (981860, 8, 0), (981884, 8, 0), (981896, 8, 0), (981908, 8, 0), (981920, 8, 0), (981932, 8, 0), (981956, 8, 0), (981968, 8, 0), (982000, 4, 0), (982008, 4, 0), (982024, 4, 0), (982040, 4, 0), (982048, 4, 0), (982056, 4, 0), (982065, 3, 0)]
theorem lowModel (stdin : List UInt8) : Models (before stdin) lowSeed.get := by
  unfold lowSeed
  apply consModel
  · intro i hi; rw [lowZero stdin _ (by omega), UInt8.toNat_zero]; simp
  apply consModel
  · intro i hi; rw [lowZero stdin _ (by omega), UInt8.toNat_zero]; simp
  apply consModel
  · intro i hi; rw [lowZero stdin _ (by omega), UInt8.toNat_zero]; simp
  apply consModel
  · intro i hi; rw [lowZero stdin _ (by omega), UInt8.toNat_zero]; simp
  apply consModel
  · intro i hi; rw [lowZero stdin _ (by omega), UInt8.toNat_zero]; simp
  apply consModel
  · intro i hi; rw [lowZero stdin _ (by omega), UInt8.toNat_zero]; simp
  apply consModel
  · intro i hi; rw [lowZero stdin _ (by omega), UInt8.toNat_zero]; simp
  apply consModel
  · intro i hi; rw [lowZero stdin _ (by omega), UInt8.toNat_zero]; simp
  apply consModel
  · intro i hi; rw [lowZero stdin _ (by omega), UInt8.toNat_zero]; simp
  apply consModel
  · intro i hi; rw [lowZero stdin _ (by omega), UInt8.toNat_zero]; simp
  apply consModel
  · intro i hi; rw [lowZero stdin _ (by omega), UInt8.toNat_zero]; simp
  apply consModel
  · intro i hi; rw [lowZero stdin _ (by omega), UInt8.toNat_zero]; simp
  apply consModel
  · intro i hi; rw [lowZero stdin _ (by omega), UInt8.toNat_zero]; simp
  apply consModel
  · intro i hi; rw [lowZero stdin _ (by omega), UInt8.toNat_zero]; simp
  apply consModel
  · intro i hi; rw [lowZero stdin _ (by omega), UInt8.toNat_zero]; simp
  apply consModel
  · intro i hi; rw [lowZero stdin _ (by omega), UInt8.toNat_zero]; simp
  apply consModel
  · intro i hi; rw [lowZero stdin _ (by omega), UInt8.toNat_zero]; simp
  apply consModel
  · intro i hi; rw [lowZero stdin _ (by omega), UInt8.toNat_zero]; simp
  apply consModel
  · intro i hi; rw [lowZero stdin _ (by omega), UInt8.toNat_zero]; simp
  apply consModel
  · intro i hi; rw [lowZero stdin _ (by omega), UInt8.toNat_zero]; simp
  apply consModel
  · intro i hi; rw [lowZero stdin _ (by omega), UInt8.toNat_zero]; simp
  apply consModel
  · intro i hi; rw [lowZero stdin _ (by omega), UInt8.toNat_zero]; simp
  apply consModel
  · intro i hi; rw [lowZero stdin _ (by omega), UInt8.toNat_zero]; simp
  apply consModel
  · intro i hi; rw [lowZero stdin _ (by omega), UInt8.toNat_zero]; simp
  apply consModel
  · intro i hi; rw [lowZero stdin _ (by omega), UInt8.toNat_zero]; simp
  apply consModel
  · intro i hi; rw [lowZero stdin _ (by omega), UInt8.toNat_zero]; simp
  apply consModel
  · intro i hi; rw [lowZero stdin _ (by omega), UInt8.toNat_zero]; simp
  apply consModel
  · intro i hi; rw [lowZero stdin _ (by omega), UInt8.toNat_zero]; simp
  intro a v e; cases e

#print axioms staticModel
#print axioms lowModel


open Wasm2Lean.Wasi CatArgvStartup CatArgvHeapState CatArgvColdIntegration CatArgvReturnDrop

private theorem initFound (stdin : List UInt8) (a : Nat) (h : CatCommandResidualFound.region a) :
    (before stdin).byte a = (Coreutils.module.initStore (catInitial stdin)).mem.byte a := by
  rw [sourceFound stdin a (by unfold CatCommandResidualFound.region at h; unfold sourceRegion; omega) (by unfold CatCommandResidualFound.region at h; omega)]
  exact CatCommandResidualFound.foundByte stdin a h

private theorem fieldFound (stdin : List UInt8) (a : Nat) (h : CatCommandResidualFound.fieldRegion a) :
    (before stdin).byte a = (published (readyMalloc stdin)).byte a := by
  rw [sourceFound stdin a (by unfold CatCommandResidualFound.fieldRegion at h; unfold sourceRegion; omega) (by unfold CatCommandResidualFound.fieldRegion at h; omega)]
  exact CatCommandResidualFound.fieldByte stdin a h

private theorem globalImage (stdin : List UInt8) (i : Nat) (hi : i < 4) :
    ((before stdin).byte (1623408+i)).toNat = 0x10d / 256^i % 256 := by
  rw [initFound stdin _ (by unfold CatCommandResidualFound.region; omega)]
  have c : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
  rcases c with rfl|rfl|rfl|rfl
  · rw [CatImage.secondByte (catInitial stdin) 1623408 13 (by decide) (by decide) (by kernel_rfl)]; decide
  · rw [CatImage.secondByte (catInitial stdin) 1623409 1 (by decide) (by decide) (by kernel_rfl)]; decide
  · rw [CatImage.secondByte (catInitial stdin) 1623410 0 (by decide) (by decide) (by kernel_rfl)]; decide
  · rw [CatImage.secondByte (catInitial stdin) 1623411 0 (by decide) (by decide) (by kernel_rfl)]; decide

private theorem globalImageZero (stdin : List UInt8) : (before stdin).byte 1623420 = 0 := by
  rw [initFound stdin _ (by unfold CatCommandResidualFound.region; omega)]
  exact CatImage.secondByte (catInitial stdin) _ 0 (by decide) (by decide) (by kernel_rfl)

private theorem globalZero (stdin : List UInt8) (a : Nat)
    (h : a = 1623728 ∨ a = 1623964 ∨ (1624016 ≤ a ∧ a < 1624020) ∨ a=1623796 ∨ (1624504 ≤ a ∧ a < 1624508) ∨ a=1623768 ∨ (1623968≤a ∧ a<1623972)) :
    (before stdin).byte a = 0 := by
  rw [initFound stdin _ (by unfold CatCommandResidualFound.region; omega)]
  unfold Mem.byte
  exact CatInitialMachine.zero_byte_after_data stdin a (by omega)

private theorem envPointer (stdin : List UInt8) (i : Nat) (hi : i < 4) :
    ((before stdin).byte (1623660+i)).toNat = 1624016 / 256^i % 256 := by
  rw [before, sourceParser _ (CatParseActual.fit stdin) _ (Or.inr (by omega))]
  change ((m11 stdin).byte (1623660+i)).toNat = _
  unfold m11 CatEnvironment.after CatEnvironment.initialized CatEnvironmentHost.initialized
  simp (disch := omega) only [Mem.byte_write32_of_disjoint]
  have fit : 1623660+4 ≤ (CatEnvironmentHost.sized (CatEnvironment.prepared (m10 stdin))).size := by
    simp only [CatEnvironmentHost.sized,CatEnvironment.prepared,CatEnvironment.copied,Mem.size_write32,Mem.size_write8]
    have hs := CatFormatTimeline.size10 stdin
    rw [Mem.size_copied _ _ _ _ (by omega) (by omega),hs]
    decide
  have b := Mem.byte_writeN_in (CatEnvironmentHost.sized (CatEnvironment.prepared (m10 stdin))) 1623660 4 1624016 i fit hi
  rw [Mem.write32]
  change ((Mem.writeN _ 1623660 4 1624016).byte (1623660+i)).toNat = _
  rw [b,UInt8.toNat_ofNat',Nat.mod_mod]

private theorem vectorPointer (stdin : List UInt8) (i : Nat) (hi : i < 4) :
    ((before stdin).byte (1623428+i)).toNat = 1624736 / 256^i % 256 := by
  rw [fieldFound stdin _ (by unfold CatCommandResidualFound.fieldRegion; omega)]
  unfold published savePair
  rw [Mem.byte_write8_of_disjoint (by omega)]
  have fit : 1623424+8 ≤ (saveCount (readyMalloc stdin)).size := by
    simp only [saveCount, Mem.size_write32, returned_size _ (fresh stdin), ready_malloc_size]; decide
  have b := Mem.byte_writeN_in (saveCount (readyMalloc stdin)) 1623424 8 vecFields.toNat (4+i) fit (by omega)
  rw [show 1623428+i = 1623424+(4+i) by omega, Mem.write64, b, UInt8.toNat_ofNat', Nat.mod_mod]
  have c : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
  rcases c with rfl|rfl|rfl|rfl <;> decide


private theorem vectorCount (stdin : List UInt8) (i : Nat) (hi : i < 4) :
    ((before stdin).byte (1623432+i)).toNat = 1 / 256^i % 256 := by
  rw [fieldFound stdin _ (by unfold CatCommandResidualFound.fieldRegion; omega)]
  unfold published savePair
  rw [Mem.byte_write8_of_disjoint (by omega),Mem.byte_write64_of_disjoint (by omega)]
  have fit : 1623432+4 ≤ (returned (readyMalloc stdin)).size := by
    rw [returned_size _ (fresh stdin), ready_malloc_size]; decide
  have b := Mem.byte_writeN_in (returned (readyMalloc stdin)) 1623432 4 1 i fit hi
  rw [saveCount, Mem.write32]
  change ((Mem.writeN _ 1623432 4 1).byte _).toNat = _
  rw [b,UInt8.toNat_ofNat',Nat.mod_mod]

private theorem vectorDone (stdin : List UInt8) : (before stdin).byte 1623436 = 3 := by
  rw [fieldFound stdin _ (by unfold CatCommandResidualFound.fieldRegion; omega)]
  have fit : 1623436+1 ≤ (savePair (readyMalloc stdin)).size := by
    simp only [savePair,saveCount,Mem.size_write64,Mem.size_write32,returned_size _ (fresh stdin),ready_malloc_size]; decide
  rw [published, Mem.write8]
  exact Mem.byte_writeN_in (savePair (readyMalloc stdin)) 1623436 1 3 0 fit (by decide)

private theorem stringFieldsBytes (stdin : List UInt8) (i : Nat) (hi : i < 8) :
    ((before stdin).byte (1624740+i)).toNat = 0x30018ca90 / 256^i % 256 := by
  rw [fieldFound stdin _ (by unfold CatCommandResidualFound.fieldRegion; omega)]
  simp (disch := omega) only [published,savePair,saveCount,returned,counted,dropped,releasedOldVector,filled,
    Mem.byte_write32_of_disjoint,Mem.byte_write64_of_disjoint,Mem.byte_write8_of_disjoint]
  have fit : 1624740+8 ≤ (allocated (readyMalloc stdin)).size := by
    rw [alloc_size _ (fresh stdin),ready_malloc_size]; decide
  have b := Mem.byte_writeN_in (allocated (readyMalloc stdin)) 1624740 8 stringFields.toNat i fit hi
  rw [Mem.write64]
  change ((Mem.writeN _ 1624740 8 stringFields.toNat).byte _).toNat = _
  rw [b,UInt8.toNat_ofNat',Nat.mod_mod]
  rfl

private theorem argumentBytes (stdin : List UInt8) (i : Nat) (hi : i < 3) :
    ((before stdin).byte (1624720+i)).toNat = 0x746163 / 256^i % 256 := by
  rw [sourceFound stdin _ (by unfold sourceRegion; omega) (by omega), CatCommandResidualFound.argumentByte stdin i hi]
  have c : i=0 ∨ i=1 ∨ i=2 := by omega
  rcases c with rfl|rfl|rfl <;> rfl



private theorem vectorHeader (stdin : List UInt8) (i : Nat) (hi : i < 9) :
    ((before stdin).byte (1623428+i)).toNat = 0x3000000010018caa0 / 256^i % 256 := by
  have c : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 := by omega
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact vectorPointer stdin 0 (by decide)
  · exact vectorPointer stdin 1 (by decide)
  · exact vectorPointer stdin 2 (by decide)
  · exact vectorPointer stdin 3 (by decide)
  · exact vectorCount stdin 0 (by decide)
  · exact vectorCount stdin 1 (by decide)
  · exact vectorCount stdin 2 (by decide)
  · exact vectorCount stdin 3 (by decide)
  · rw [show 1623428+8=1623436 by decide, vectorDone]; decide
theorem residualModel (stdin : List UInt8) : Models (before stdin) CatCommandSeedParts.residual.get := by
  unfold CatCommandSeedParts.residual
  apply consModel
  · exact modelRange (lowModel stdin) 980585 3 0 (by kernel_rfl)
  apply consModel
  · exact modelRange (lowModel stdin) 980591 1 0 (by kernel_rfl)
  apply consModel
  · exact modelRange (lowModel stdin) 981348 8 0 (by kernel_rfl)
  apply consModel
  · exact modelRange (lowModel stdin) 981360 4 0 (by kernel_rfl)
  apply consModel
  · exact modelRange (lowModel stdin) 981368 8 0 (by kernel_rfl)
  apply consModel
  · exact modelRange (lowModel stdin) 981380 4 0 (by kernel_rfl)
  apply consModel
  · exact modelRange (lowModel stdin) 981592 8 0 (by kernel_rfl)
  apply consModel
  · exact modelRange (lowModel stdin) 981604 8 0 (by kernel_rfl)
  apply consModel
  · exact modelRange (lowModel stdin) 981628 4 0 (by kernel_rfl)
  apply consModel
  · exact modelRange (lowModel stdin) 981636 4 0 (by kernel_rfl)
  apply consModel
  · exact modelRange (lowModel stdin) 981641 3 0 (by kernel_rfl)
  apply consModel
  · exact modelRange (lowModel stdin) 981724 8 0 (by kernel_rfl)
  apply consModel
  · exact modelRange (lowModel stdin) 981848 8 0 (by kernel_rfl)
  apply consModel
  · exact modelRange (lowModel stdin) 981860 8 0 (by kernel_rfl)
  apply consModel
  · exact modelRange (lowModel stdin) 981884 8 0 (by kernel_rfl)
  apply consModel
  · exact modelRange (lowModel stdin) 981896 8 0 (by kernel_rfl)
  apply consModel
  · exact modelRange (lowModel stdin) 981908 8 0 (by kernel_rfl)
  apply consModel
  · exact modelRange (lowModel stdin) 981920 8 0 (by kernel_rfl)
  apply consModel
  · exact modelRange (lowModel stdin) 981932 8 0 (by kernel_rfl)
  apply consModel
  · exact modelRange (lowModel stdin) 981956 8 0 (by kernel_rfl)
  apply consModel
  · exact modelRange (lowModel stdin) 981968 8 0 (by kernel_rfl)
  apply consModel
  · exact modelRange (lowModel stdin) 982000 4 0 (by kernel_rfl)
  apply consModel
  · exact modelRange (lowModel stdin) 982008 4 0 (by kernel_rfl)
  apply consModel
  · exact modelRange (lowModel stdin) 982024 4 0 (by kernel_rfl)
  apply consModel
  · exact modelRange (lowModel stdin) 982040 4 0 (by kernel_rfl)
  apply consModel
  · exact modelRange (lowModel stdin) 982048 4 0 (by kernel_rfl)
  apply consModel
  · exact modelRange (lowModel stdin) 982056 4 0 (by kernel_rfl)
  apply consModel
  · exact modelRange (lowModel stdin) 982065 3 0 (by kernel_rfl)
  apply consModel
  · exact globalImage stdin
  apply consModel
  · intro i hi
    have e : i=0 := by omega
    subst i
    rw [show 1623420+0=1623420 by decide, globalImageZero]
    decide
  apply consModel
  · exact vectorHeader stdin
  apply consModel
  · exact envPointer stdin
  apply consModel
  · intro i hi; rw [globalZero stdin _ (by omega),UInt8.toNat_zero]; simp
  apply consModel
  · intro i hi; rw [globalZero stdin _ (by omega),UInt8.toNat_zero]; simp
  apply consModel
  · intro i hi; rw [globalZero stdin _ (by omega),UInt8.toNat_zero]; simp
  apply consModel
  · exact argumentBytes stdin
  apply consModel
  · exact stringFieldsBytes stdin
  intro a v e; cases e
theorem parserColdFlag (stdin : List UInt8) : (before stdin).load8 1623796 = some 0#8 := by
  have sz : (before stdin).size = 1638400 := by
    rw [before,CatParseMemory.size44 _ (CatParseActual.fit stdin),CatFormatTimeline.size11]
  have b := globalZero stdin 1623796 (by omega)
  unfold Mem.byte at b
  exact CatInitialMachine.zero_load8_of_byte _ _ (by omega) b

theorem parserBin (stdin : List UInt8) : (before stdin).load32 1624504 = some 0#32 := by
  have sz : (before stdin).size = 1638400 := by
    rw [before,CatParseMemory.size44 _ (CatParseActual.fit stdin),CatFormatTimeline.size11]
  have b0 := globalZero stdin 1624504 (by omega)
  have b1 := globalZero stdin 1624505 (by omega)
  have b2 := globalZero stdin 1624506 (by omega)
  have b3 := globalZero stdin 1624507 (by omega)
  unfold Mem.byte at b0 b1 b2 b3
  rw [Mem.load32_eq]
  simp only [Mem.load32Impl,show 1624504+4≤(before stdin).size by omega,↓reduceIte,Mem.readLE,
    Nat.reduceAdd,b0,b1,b2,b3]
  rfl


theorem writerFlag (stdin : List UInt8) : (before stdin).load8 1623768 = some 0#8 := by
  have sz : (before stdin).size = 1638400 := by
    rw [before,CatParseMemory.size44 _ (CatParseActual.fit stdin),CatFormatTimeline.size11]
  have b := globalZero stdin 1623768 (by omega)
  unfold Mem.byte at b
  exact CatInitialMachine.zero_load8_of_byte _ _ (by omega) b

theorem exitStatus (stdin : List UInt8) : (before stdin).load32 1623968 = some 0#32 := by
  have sz : (before stdin).size = 1638400 := by
    rw [before,CatParseMemory.size44 _ (CatParseActual.fit stdin),CatFormatTimeline.size11]
  have b0 := globalZero stdin 1623968 (by omega)
  have b1 := globalZero stdin 1623969 (by omega)
  have b2 := globalZero stdin 1623970 (by omega)
  have b3 := globalZero stdin 1623971 (by omega)
  unfold Mem.byte at b0 b1 b2 b3
  rw [Mem.load32_eq]
  simp only [Mem.load32Impl,show 1623968+4≤(before stdin).size by omega,↓reduceIte,Mem.readLE,
    Nat.reduceAdd,b0,b1,b2,b3]
  rfl

theorem nameHeader (stdin : List UInt8) : (before stdin).load32 1624684 = some 19#32 := by
  have sz : (before stdin).size = 1638400 := by
    rw [before,CatParseMemory.size44 _ (CatParseActual.fit stdin),CatFormatTimeline.size11]
  refine Mem.load32_eq_some_iff.mpr ⟨by omega,?_⟩
  have eq : (before stdin).read32 1624684 = (CatFound.found stdin).read32 1624684 :=
    Mem.read32_congr (fun i hi => sourceFound stdin _ (by unfold sourceRegion; omega) (by omega))
  rw [eq]
  let m := CatUtilityName.result (CatPathComponent.componentMemory (copiedName (readyMalloc stdin)))
  have ms : m.size = 1638400 := by
    have h := CatFound.size stdin
    change (CatLookup.selected (CatLookup.reserve m)).size = _ at h
    simpa only [CatLookup.selected,CatLookup.reserve,CatLookup.withUtility,CatLookup.validated,
      CatUtilityName.descriptorAt,CatLookup.withName,CatLookup.withTail,
      Mem.size_write32,Mem.size_write16,Mem.size_write8] using h
  change (CatLookup.selected (CatLookup.reserve m)).read32 1624684 = _
  simp (disch := decide) only [CatLookup.selected,CatLookup.reserve,CatLookup.withUtility,CatLookup.validated,
      CatUtilityName.descriptorAt,CatLookup.withName,CatLookup.withTail,
      Mem.read32_write32_disjoint,Mem.read32_write16_disjoint,Mem.read32_write8_disjoint]
  exact Mem.read32_write32_same (by simp only [Mem.size_write32,ms]; decide)

theorem tidPreserved (stdin : List UInt8) (i : Nat) (hi : i < 8) :
    (before stdin).byte (1623752+i) = (CatFound.found stdin).byte (1623752+i) :=
  sourceFound stdin _ (by unfold sourceRegion; omega) (by omega)
#print axioms tidPreserved
#print axioms nameHeader
#print axioms writerFlag
#print axioms exitStatus
#print axioms parserColdFlag
#print axioms parserBin
#print axioms residualModel
end CatCommandEntryStatic
