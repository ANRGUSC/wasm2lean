import CatLocaleTailSeedExtra
import CatLocaleTailDescriptorZero
import CatLocaleTailSeed
import Showcase.WasiFrameWrites
open Wasm2Lean CatByteTrace Wasi CatArgvColdIntegration CatArgvStartup CatArgvHeapState
open CatMainArgAllocate CatPathComponent CatUtilityName CatLookup
namespace CatLocaleTailDescriptor
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000
set_option Elab.async false
set_option linter.unusedSimpArgs false
attribute [local irreducible] Mem.writeN Mem.readN Mem.copied Mem.byte

def m0 (stdin : List UInt8) := copiedName (readyMalloc stdin)
private theorem size0 (stdin : List UInt8) : (m0 stdin).size = 1638400 := by
  rw [m0,(CatLocaleTailDescriptorZero.copied stdin).size,ready_malloc_size]

private theorem argc (stdin : List UInt8) : (m0 stdin).read32 1048364 = 1#32 := by
  have hp : (preparedArgv stdin).size = 1638400 := by
    have h := ready_malloc_size stdin
    simpa only [readyMalloc,CatArgvFirstStep.lengths,size_writeBytes] using h
  have h : (readyMalloc stdin).load32 1048364 = some 1#32 := by
    unfold readyMalloc CatArgvFirstStep.lengths
    rw [load32_after_away _ _ _ _ (Or.inr (by decide))]
    exact load_written_word _ _ 1#32 (by rw [hp]; decide)
  rw [m0,(CatLocaleTailDescriptorZero.copied stdin).read32 1048364 (by intro i hi; unfold CatLocaleTailDescriptorZero.region; omega)]
  exact (Mem.load32_eq_some_iff.mp h).2

private theorem vecModel (stdin : List UInt8) :
    Models (returned (readyMalloc stdin)) (Snapshot.get [(1048372,8,6978187984633860)]) := by
  have z := fresh stdin
  unfold returned
  simp only [vecFields,CatWordPairs.pair,Mem.write64,Snapshot.get]
  change Models ((counted (readyMalloc stdin)).writeN 1048372 8 6978187984633860) (put _ 1048372 8 6978187984633860)
  apply put_ok
  · intro a v e; cases e
  · simp only [counted,Mem.size_write32,dropped_size _ z,ready_malloc_size]; decide

private theorem vecByte (stdin : List UInt8) (i : Nat) (hi : i<8) :
    ((m0 stdin).byte (1048372+i)).toNat = 6978187984633860 / 256^i % 256 := by
  have z := fresh stdin
  have cp := CatReadOnly.copyFrame (readyMalloc stdin) z
  rw [m0,cp.byte _ (by omega)]
  simp (disch := omega) only [splitReusedArgv,published,savePair,saveCount,Mem.byte_write32_of_disjoint,
    Mem.byte_write64_of_disjoint,Mem.byte_write8_of_disjoint]
  exact CatLocale660Seed.modelRange (vecModel stdin) _ _ _ (by kernel_rfl) i hi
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

def seed0 : Snapshot := [(1048293,3,0),(1048304,20,0),(1048364,4,1),(1048368,4,0),(1048372,8,6978187984633860)]
private theorem model0 (stdin : List UInt8) : Models (m0 stdin) seed0.get := by
  unfold seed0
  apply CatLocale660Seed.consModel
  · intro i hi
    rw [m0,CatLocaleTailDescriptorZero.zero stdin _ (by unfold CatLocaleTailDescriptorZero.region; omega) (by omega)]
    simp
  apply CatLocale660Seed.consModel
  · intro i hi
    rw [m0,CatLocaleTailDescriptorZero.zero stdin _ (by unfold CatLocaleTailDescriptorZero.region; omega) (by omega)]
    simp
  apply CatLocale660Seed.consModel
  · intro i hi; exact byteFromWord _ _ _ (argc stdin) i hi
  apply CatLocale660Seed.consModel
  · intro i hi
    rw [m0,CatLocaleTailDescriptorZero.zero stdin _ (by unfold CatLocaleTailDescriptorZero.region; omega) (by omega)]
    simp
  apply CatLocale660Seed.consModel
  · exact vecByte stdin
  intro a v impossible; cases impossible
def seed1 : Snapshot := (1048360,1,255)::(1048380,2,513)::(1048352,4,1624672)::(1048356,4,3)::(1048382,1,0)::seed0
def seed2 : Snapshot := (1048288,4,3)::(1048292,1,9)::(1048296,4,1624672)::(1048300,4,3)::seed1
def seed3 : Snapshot := (1048324,8,6977913106726921)::seed2
def seed4 : Snapshot := (1048332,8,3)::seed3
def seed5 : Snapshot := (1048340,8,0)::seed4
def seed6 : Snapshot := (1048348,4,0)::seed5
def seed7 : Snapshot := (1048356,4,0)::seed6
def seed8 : Snapshot := (1048400,4,1624672)::(1048404,4,3)::(1048352,4,0)::(1048356,4,1624672)::(1048360,4,3)::seed7
local macro "desc_size" : tactic =>
  `(tactic| simp only [result,descriptor,descriptorAt,componentMemory,transferred,fourth,third,
    CatPathComponent.second,CatPathComponent.first,move,pathOut,CatUtilityName.frame,
    Mem.size_writeN,Mem.size_write32,Mem.size_write64,Mem.size_write16,Mem.size_write8,size0])

private theorem model1 (stdin : List UInt8) : Models (CatUtilityName.frame (m0 stdin)) seed1.get := by
  unfold CatUtilityName.frame seed1
  simp only [Mem.write8,Mem.write16,Mem.write32,BitVec.reduceToNat,Snapshot.get]
  iterate 5 apply put_ok
  · exact model0 stdin
  all_goals desc_size; decide
private theorem model2 (stdin : List UInt8) : Models (pathOut (CatUtilityName.frame (m0 stdin))) seed2.get := by
  unfold pathOut seed2
  simp only [Mem.write8,Mem.write32,BitVec.reduceToNat,Snapshot.get]
  iterate 4 apply put_ok
  · exact model1 stdin
  all_goals desc_size; decide
private theorem moveModel (m : Mem) (xs : Snapshot) (dst src value : Nat)
    (fit : dst+8 ≤ m.size) (vfit : value < 2^64) (h : Models m xs.get)
    (r : readLE xs.get src 8 = some value) : Models (move m dst src) (Snapshot.get ((dst,8,value)::xs)) := by
  unfold move
  rw [Mem.read64,readLE_ok h _ _ _ r]
  simp only [Mem.write64,BitVec.toNat_ofNat,Nat.mod_eq_of_lt vfit,Snapshot.get]
  exact put_ok h _ _ _ fit
private theorem model3 (stdin : List UInt8) : Models (CatPathComponent.first (CatUtilityName.frame (m0 stdin))) seed3.get := by
  exact moveModel _ seed2 1048324 1048292 6977913106726921 (by desc_size; decide) (by decide) (model2 stdin) (by kernel_rfl)
private theorem model4 (stdin : List UInt8) : Models (CatPathComponent.second (CatUtilityName.frame (m0 stdin))) seed4.get := by
  exact moveModel _ seed3 1048332 1048300 3 (by desc_size; decide) (by decide) (model3 stdin) (by kernel_rfl)
private theorem model5 (stdin : List UInt8) : Models (third (CatUtilityName.frame (m0 stdin))) seed5.get := by
  exact moveModel _ seed4 1048340 1048308 0 (by desc_size; decide) (by decide) (model4 stdin) (by kernel_rfl)
private theorem model6 (stdin : List UInt8) : Models (fourth (CatUtilityName.frame (m0 stdin))) seed6.get := by
  unfold fourth seed6
  have h := readLE_ok (model5 stdin) 1048316 4 0 (by kernel_rfl)
  rw [Mem.read32,h]
  simp only [Mem.write32,BitVec.reduceToNat,Snapshot.get]
  exact put_ok (model5 stdin) _ _ _ (by desc_size; decide)
private theorem model7 (stdin : List UInt8) : Models (componentMemory (m0 stdin)) seed7.get := by
  unfold componentMemory transferred seed7
  simp only [Mem.write32,BitVec.reduceToNat,Snapshot.get]
  exact put_ok (model6 stdin) _ _ _ (by desc_size; decide)
private theorem model8 (stdin : List UInt8) : Models (result (componentMemory (m0 stdin))) seed8.get := by
  unfold result descriptor descriptorAt seed8
  simp only [Mem.write32,BitVec.reduceToNat,Snapshot.get,Nat.reduceAdd]
  iterate 5 apply put_ok
  · exact model7 stdin
  all_goals desc_size; decide

/-- The 92 exact descriptor bytes before localization, including the
    untouched padding and the two argv return fields. -/
def descriptorSeed : Snapshot := [(1048288,16,0x30018ca600000000900000003), (1048304,16,0), (1048320,16,0x30018ca600000000900000000), (1048336,16,0), (1048352,16,0x1000000030018ca6000000000), (1048368,12,0x18caa00000000400000000)]

theorem model (stdin : List UInt8) : Models (CatLocale660Seed.before stdin) descriptorSeed.get := by
  have hm := CatLocaleTailSeed.project _ _ descriptorSeed (model8 stdin) (by kernel_rfl)
  have frame (a : Nat) (hi : 1048288 ≤ a ∧ a < 1048380) :
      (CatLocale660Seed.before stdin).byte a = (result (componentMemory (m0 stdin))).byte a := by
    rw [CatLocaleTailSeedExtra.foundFrame stdin _ (Or.inl hi)]
    simp (disch := omega) only [CatFound.found,CatFound.allocatedName,selected,withUtility,validated,
      descriptorAt,withName,withTail,reserve,Nat.reduceAdd,Mem.byte_write32_of_disjoint,
      Mem.byte_write16_of_disjoint,Mem.byte_write8_of_disjoint]
    rfl
  unfold descriptorSeed
  repeat' apply CatLocale660Seed.consModel
  all_goals first
    | (intro i hi; rw [frame _ (by omega)]; exact CatLocale660Seed.modelRange hm _ _ _ (by kernel_rfl) i hi)
    | (intro a v impossible; cases impossible)

theorem residualModel (stdin : List UInt8) :
    Models (CatLocale660Seed.before stdin) CatLocaleTailSeed.residual.get := by
  have h1 := CatLocaleTailSeed.appendModels _ _ _ (CatLocaleTailSeedExtra.wordsModel stdin) (CatLocaleTailSeedExtra.langModel stdin)
  have h2 := CatLocaleTailSeed.appendModels _ _ _ (CatLocaleTailSeedExtra.staticModel stdin) (model stdin)
  have h := CatLocaleTailSeed.appendModels _ _ _ h1 h2
  exact CatLocaleTailSeed.project _ _ _ h (by kernel_rfl)

#print axioms model
#print axioms residualModel
end CatLocaleTailDescriptor
