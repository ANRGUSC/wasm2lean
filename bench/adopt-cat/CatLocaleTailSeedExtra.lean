/- Additional preserved pre-f660 words used by the exact caller tail. -/
import CatLocale660Seed
import CatLocaleTailMemory
import CatLocaleTailStatic
import CatGrowingUntouched

open Wasm2Lean CatByteTrace CatParseMemory CatFormatTimeline
namespace CatLocaleTailSeedExtra
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option Elab.async false
set_option linter.unusedSimpArgs false
attribute [local irreducible] Mem.writeN Mem.readN Mem.copied Mem.byte Mem.write32 Mem.write64 Mem.write16 Mem.write8

private theorem parseByte (m : Mem) (a : Nat)
    (away : (a < 1047768 ∨ 1047788 ≤ a) ∧ (a < 1048192 ∨ 1048216 ≤ a)) :
    (CatParse.after m).byte a = m.byte a := (CatParse.frame m).byte a away

private theorem copyByte (m : Mem) (fit : 1638400 ≤ m.size) (a : Nat)
    (away : a < 1624928 ∨ 1624933 ≤ a) : (m27 m).byte a = (m26 m).byte a := by
  have hfit : 1638400 ≤ (m26 m).size := by rw [CatParseMemory.size26]; exact fit
  rw [m27, Mem.byte_copied _ _ _ _ _ (by omega) (by omega), ite_eq_right (by omega)]

/-- The listed pre-f660 caller addresses are outside all parser stores. -/
def preservedRegion (a : Nat) : Prop :=
  (1047800 ≤ a ∧ a < 1047820) ∨ (1048288 ≤ a ∧ a < 1048380) ∨
  (1623456 ≤ a ∧ a < 1623464) ∨ (1623652 ≤ a ∧ a < 1623656) ∨
  (1623952 ≤ a ∧ a < 1623956) ∨ (1624796 ≤ a ∧ a < 1624800)

theorem parserFrame (m : Mem) (fit : 1638400 ≤ m.size) (a : Nat)
    (h : preservedRegion a) : (m44 m).byte a = m.byte a := by
  unfold preservedRegion at h
  simp (disch := omega) only [m44,m41,m40,m37,m36,m32,m31,m30,
    CatLocaleFree.first,CatLocaleFree.second,CatLocaleFree.t816_1624704,CatLocaleFree.t816_1624928,
    CatHeapTrace.Trace.effect,parseByte,copyByte m fit,m26,m25,m24,m12,
    CatLocaleAlloc.after13,CatLocaleAlloc.after26,CatLocaleSearch.after,CatLocaleSearch.prepared,
    Mem.byte_write32_of_disjoint,Mem.byte_write64_of_disjoint,Mem.byte_write16_of_disjoint,
    Mem.byte_write8_of_disjoint]

private theorem parserRead32 (stdin : List UInt8) (a : Nat)
    (h : ∀ i, i < 4 → preservedRegion (a+i)) :
    (CatLocale660Seed.before stdin).read32 a = (m11 stdin).read32 a := by
  apply Mem.read32_congr
  intro i hi
  exact parserFrame _ (CatParseActual.fit stdin) _ (h i hi)

private theorem byteFromWord (m : Mem) (a : Nat) (word : BitVec 32)
    (h : m.read32 a = word) (i : Nat) (hi : i < 4) :
    (m.byte (a+i)).toNat = word.toNat / 256^i % 256 := by
  unfold Mem.byte
  have lim := Mem.readN_lt m a 4
  have e := congrArg BitVec.toNat h
  simp only [Mem.read32, BitVec.toNat_ofNat, Nat.reducePow] at e lim
  rw [Nat.mod_eq_of_lt lim] at e
  unfold Mem.readN at e
  simp only [Mem.readLE] at e
  change (m.bytes.get! a).toNat + 256*((m.bytes.get! (a+1)).toNat + 256*((m.bytes.get! (a+1+1)).toNat +
      256*((m.bytes.get! (a+1+1+1)).toNat + 256*0))) = word.toNat at e
  have b0 := (m.bytes.get! a).toNat_lt
  have b1 := (m.bytes.get! (a+1)).toNat_lt
  have b2 := (m.bytes.get! (a+1+1)).toNat_lt
  have b3 := (m.bytes.get! (a+1+1+1)).toNat_lt
  have casesI : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
  rcases casesI with rfl|rfl|rfl|rfl
  all_goals simp only [Nat.reducePow, Nat.add_zero, Nat.div_one]
  all_goals first
    | omega
    | rw [show a+2 = a+1+1 by omega]; omega
    | rw [show a+3 = a+1+1+1 by omega]; omega

/-- The copied language record before the helper call. -/
def langSeed : Snapshot := [(1047856,8,28261),(1047864,8,91624537325823),(1047872,8,91624537325568)]

theorem langModel (stdin : List UInt8) : Models (CatLocale660Seed.before stdin) langSeed.get := by
  have fit := CatParseActual.fit stdin
  have size := CatParseMemory.size37 (m11 stdin) fit
  have h40 : Models (m40 (m11 stdin)) langSeed.get := by
    unfold m40 langSeed
    simp only [Snapshot.get,Mem.write64,BitVec.reduceToNat]
    iterate 3 apply put_ok
    · intro a v e; cases e
    all_goals simp only [Mem.size_writeN,size,CatFormatTimeline.size11]; decide
  have preserve (a : Nat) (ha : 1047856 ≤ a ∧ a < 1047880) :
      (CatLocale660Seed.before stdin).byte a = (m40 (m11 stdin)).byte a := by
    simp (disch := omega) only [CatLocale660Seed.before,m44,m41,parseByte,Mem.byte_write64_of_disjoint]
  unfold langSeed
  apply CatLocale660Seed.consModel
  · intro i hi; rw [preserve _ (by omega)]; exact CatLocale660Seed.modelRange h40 _ _ _ (by kernel_rfl) i hi
  apply CatLocale660Seed.consModel
  · intro i hi; rw [preserve _ (by omega)]; exact CatLocale660Seed.modelRange h40 _ _ _ (by kernel_rfl) i hi
  apply CatLocale660Seed.consModel
  · intro i hi; rw [preserve _ (by omega)]; exact CatLocale660Seed.modelRange h40 _ _ _ (by kernel_rfl) i hi
  intro a v e; cases e

private theorem read32_env (stdin : List UInt8) (a : Nat)
    (ha : ∀ i, i < 4 → CatEnvironmentResult.region (a+i)) :
    (m11 stdin).read32 a = (m10 stdin).read32 a :=
  (CatEnvironmentResult.frame (m10 stdin) (by rw [size10]; decide)).read32 a ha

/-- Saved argument record, caller-written words and the two static sentinel words. -/
def wordsSeed : Snapshot := [(1047800,4,1624688),(1047804,4,3),(1047808,4,7),
  (1047812,4,124),(1047816,4,1624800),(1623652,4,4294967295),(1623952,4,0),(1624796,4,131)]

private theorem words (stdin : List UInt8) :
    (CatLocale660Seed.before stdin).read32 1047800 = 1624688#32 ∧
    (CatLocale660Seed.before stdin).read32 1047804 = 3#32 ∧
    (CatLocale660Seed.before stdin).read32 1047808 = 7#32 ∧
    (CatLocale660Seed.before stdin).read32 1047812 = 124#32 ∧
    (CatLocale660Seed.before stdin).read32 1047816 = 1624800#32 ∧
    (CatLocale660Seed.before stdin).read32 1623652 = 4294967295#32 ∧
    (CatLocale660Seed.before stdin).read32 1623952 = 0#32 ∧
    (CatLocale660Seed.before stdin).read32 1624796 = 131#32 := by
  have args := CatParseActual.savedArgs stdin
  refine ⟨(Mem.load32_eq_some_iff.mp args.1).2, (Mem.load32_eq_some_iff.mp args.2).2, ?_,?_,?_,?_,?_,?_⟩
  · rw [parserRead32 _ _ (by intro i hi; unfold preservedRegion; omega), read32_env _ _ (by intro i hi; unfold CatEnvironmentResult.region; omega)]
    simp (disch := decide) only [m10,m9,m8,Mem.read32_write32_disjoint,Mem.read32_write64_disjoint]
    exact Mem.read32_write32_same (by rw [size7]; decide)
  · rw [parserRead32 _ _ (by intro i hi; unfold preservedRegion; omega), read32_env _ _ (by intro i hi; unfold CatEnvironmentResult.region; omega)]
    simp (disch := decide) only [m10,Mem.read32_write32_disjoint]
    have hm : Models (m9 stdin) (Snapshot.get [(1047812,8,6978462862540924)]) := by
      unfold m9
      simp only [Snapshot.get,Mem.write64,BitVec.reduceToNat]
      apply put_ok
      · intro a v e; cases e
      · rw [size8]; decide
    rw [Mem.read32, CatByteTrace.readLE_ok hm 1047812 4 124 (by kernel_rfl)]
  · rw [parserRead32 _ _ (by intro i hi; unfold preservedRegion; omega), read32_env _ _ (by intro i hi; unfold CatEnvironmentResult.region; omega)]
    simp (disch := decide) only [m10,Mem.read32_write32_disjoint]
    have hm : Models (m9 stdin) (Snapshot.get [(1047812,8,6978462862540924)]) := by
      unfold m9
      simp only [Snapshot.get,Mem.write64,BitVec.reduceToNat]
      apply put_ok
      · intro a v e; cases e
      · rw [size8]; decide
    rw [Mem.read32, CatByteTrace.readLE_ok hm 1047816 4 1624800 (by kernel_rfl)]
  · rw [parserRead32 _ _ (by intro i hi; unfold preservedRegion; omega), read32_env _ _ (by intro i hi; unfold CatEnvironmentResult.region; omega)]
    exact (Mem.load32_eq_some_iff.mp (sentinel10 stdin)).2
  · rw [parserRead32 _ _ (by intro i hi; unfold preservedRegion; omega), read32_env _ _ (by intro i hi; unfold CatEnvironmentResult.region; omega)]
    exact (Mem.load32_eq_some_iff.mp (flag10 stdin)).2
  · rw [parserRead32 _ _ (by intro i hi; unfold preservedRegion; omega), read32_11 _ _ (by decide)]
    have hm := CatFormatTimeline.models7 stdin
    exact BitVec.eq_of_toNat_eq (by
      have r := CatByteTrace.readLE_ok hm 1624796 4 131 (by kernel_rfl)
      simp only [Mem.read32, r, BitVec.reduceToNat])

theorem wordsModel (stdin : List UInt8) : Models (CatLocale660Seed.before stdin) wordsSeed.get := by
  obtain ⟨w0,w1,w2,w3,w4,w5,w6,w7⟩ := words stdin
  unfold wordsSeed
  apply CatLocale660Seed.consModel
  · intro j hj; exact byteFromWord _ _ _ w0 j hj
  apply CatLocale660Seed.consModel
  · intro j hj; exact byteFromWord _ _ _ w1 j hj
  apply CatLocale660Seed.consModel
  · intro j hj; exact byteFromWord _ _ _ w2 j hj
  apply CatLocale660Seed.consModel
  · intro j hj; exact byteFromWord _ _ _ w3 j hj
  apply CatLocale660Seed.consModel
  · intro j hj; exact byteFromWord _ _ _ w4 j hj
  apply CatLocale660Seed.consModel
  · intro j hj; exact byteFromWord _ _ _ w5 j hj
  apply CatLocale660Seed.consModel
  · intro j hj; exact byteFromWord _ _ _ w6 j hj
  apply CatLocale660Seed.consModel
  · intro j hj; exact byteFromWord _ _ _ w7 j hj
  intro a v e; cases e

/-- The formatting helper does not write either missing caller region. -/
def foundRanges : CatGrowingUntouched.Ranges := [(1048288,1048380),(1623456,1623464)]
private theorem foundCheck : CatGrowingUntouched.byteCheck foundRanges CatFormatData.t0 = true := by kernel_rfl

theorem foundFrame (stdin : List UInt8) (a : Nat)
    (h : (1048288 ≤ a ∧ a < 1048380) ∨ (1623456 ≤ a ∧ a < 1623464)) :
    (CatLocale660Seed.before stdin).byte a = (CatFound.found stdin).byte a := by
  rw [CatLocale660Seed.before,parserFrame _ (CatParseActual.fit stdin) _ (by unfold preservedRegion; omega)]
  have fr := CatEnvironmentResult.frame (m10 stdin) (by rw [size10]; decide)
  change (CatEnvironment.after (m10 stdin)).byte a = _
  rw [fr.byte a (by unfold CatEnvironmentResult.region; omega)]
  simp (disch := omega) only [m10,m9,m8,Mem.byte_write32_of_disjoint,Mem.byte_write64_of_disjoint]
  rw [m7,CatByteTrace.Path.preserve _ _ _ (CatGrowingUntouched.byte_ok foundRanges CatFormatData.t0 a foundCheck (by
    rcases h with h|h
    · exact ⟨(1048288,1048380),by unfold foundRanges; simp,h⟩
    · exact ⟨(1623456,1623464),by unfold foundRanges; simp,h⟩))]
  simp (disch := omega) only [m6,CatFormatSeed.before,Mem.byte_write32_of_disjoint,Mem.byte_write64_of_disjoint]

/-- Actual initial bytes of the locale lock/sentinel pair. -/
def staticSeed : Snapshot := [(1623456,4,0),(1623460,4,4294967295)]

theorem staticModel (stdin : List UInt8) : Models (CatLocale660Seed.before stdin) staticSeed.get := by
  unfold staticSeed
  apply CatLocale660Seed.consModel
  · intro i hi
    rw [foundFrame stdin _ (by omega),CatLocaleTailStatic.foundByte stdin _ (by unfold CatLocaleTailStatic.region; omega)]
    have casesI : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
    rcases casesI with rfl|rfl|rfl|rfl
    all_goals rw [CatImage.secondByte (Wasi.catInitial stdin) _ 0 (by decide) (by decide) (by kernel_rfl)]
    all_goals decide
  apply CatLocale660Seed.consModel
  · intro i hi
    rw [foundFrame stdin _ (by omega),CatLocaleTailStatic.foundByte stdin _ (by unfold CatLocaleTailStatic.region; omega)]
    have casesI : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
    rcases casesI with rfl|rfl|rfl|rfl
    all_goals rw [CatImage.secondByte (Wasi.catInitial stdin) _ 255 (by decide) (by decide) (by kernel_rfl)]
    all_goals decide
  intro a v e; cases e

#print axioms staticModel
#print axioms foundFrame
#print axioms wordsModel
#print axioms parserFrame
#print axioms langModel
end CatLocaleTailSeedExtra
