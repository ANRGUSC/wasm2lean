import CatCommandResidualFound
import CatCommandEntryStatic
open Wasm2Lean Wasi CatStartupPrefix CatThreadBootstrap CatMainFirstStep CatArgvFirstStep
open CatArgvColdIntegration CatFirstAllocation CatArgvWarmIntegration CatArgvStringAllocation
open CatArgvFinishMemory CatArgvRelease CatArgvReturnAllocate CatArgvReturnDrop
open CatArgvHeapState CatArgvStartup CatMainArgAllocate CatUtilityName CatPathComponent CatLookup
namespace CatCommandTid
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000
set_option Elab.async false
set_option linter.unusedSimpArgs false
attribute [local irreducible] Mem.write8 Mem.write16 Mem.write32 Mem.write64 Mem.writeN Mem.readN Mem.byte Coreutils.module
theorem foundTid (stdin : List UInt8) (i : Nat) (hi : i < 8) :
    (CatFound.found stdin).byte (1623752+i) = (readyMalloc stdin).byte (1623752+i) := by
  simp (disch := omega) only [CatFound.found, CatFound.allocatedName, selected, withUtility, validated,
    descriptorAt, withName, withTail, reserve, result, descriptor, CatPathComponent.componentMemory,
    transferred, fourth, third, CatPathComponent.second, CatPathComponent.first, move, pathOut,
    CatUtilityName.frame, Mem.byte_write64_of_disjoint, Mem.byte_write32_of_disjoint,
    Mem.byte_write16_of_disjoint, Mem.byte_write8_of_disjoint]
  rw [(CatCommandResidualFound.copyFrame _ (fresh stdin)).byte _ (by omega)]
  simp (disch := omega) only [splitReusedArgv,published,savePair,saveCount,returned,counted,dropped,
    releasedOldVector,filled,allocated,exactReturnVectorHeap,CatArgvHeapState.second,releasedArgvTemp,
    CatArgvHeapState.first,releasedPointers,beforeArgvFree,Mem.byte_write32_of_disjoint,
    Mem.byte_write64_of_disjoint,Mem.byte_write8_of_disjoint]
  have fit := (fresh stdin).fit
  rw [copiedArgvString, Mem.byte_copied _ _ _ _ _ (by rw [with_payload_size]; omega)
    (by rw [with_payload_size]; omega), ite_eq_right (by omega)]
  simp (disch := omega) only [withPayload,vectorBuilderReady,withVectorSlot,withWrittenArgv,initialPair,
    splitWarm16,splitSecond,splitFirst,topReady,coldBins,binBatch,prepare,
    BitVec.reduceAdd,BitVec.reduceToNat,Nat.reduceAdd,byte_writeBytes,Mem.byte_write32_of_disjoint,
    Mem.byte_write64_of_disjoint,Mem.byte_write8_of_disjoint]

private theorem wordsAway (m : Mem) (i a : Nat) (v : BitVec 32) (h : i<a ∨ a+4≤i) :
    (word m a v).byte i = m.byte i := by
  unfold word
  apply byte_writeBytes
  simpa only [le,List.length_map,List.length_range] using h

private theorem oneAway (m : Mem) (i a : Nat) (h : i<a ∨ a+8≤i) :
    (oneStore m a).byte i = m.byte i := by
  apply byte_writeBytes
  simpa only [oneBytes,List.length_cons,List.length_nil,Nat.reduceAdd] using h


private theorem genericReadyTid (m : Mem) (fit : 1638400 ≤ m.size) (i : Nat) (hi : i < 8) :
    (lengths (oncePrepared (argsCallback (mainThreadMem m)))).byte (1623752+i) =
      UInt8.ofNat (1 / 256^i % 256) := by
  unfold lengths oncePrepared argsCallback
  have below (q : Mem) (a : Nat) (xs : List UInt8) (h : a+xs.length ≤ 1623752) :
      (writeBytes q a xs).byte (1623752+i) = q.byte (1623752+i) :=
    byte_writeBytes _ _ _ _ (Or.inr (by omega))
  rw [below _ _ _ (by decide),below _ _ _ (by decide),below _ _ _ (by decide),
      below _ _ _ (by decide),below _ _ _ (by decide)]
  unfold mainThreadMem
  rw [oneAway _ _ 1623736 (by omega)]
  let base := oneStore m 1623760
  have fb : 1623752+8 ≤ base.size := by
    simp only [base,oneStore,size_writeBytes]
    omega
  have eq : oneStore base 1623752 = base.write64 1623752 1#64 :=
    Option.some.inj ((one_store base 1623752 fb).symm.trans (Mem.store64_eq_some fb))
  rw [eq,Mem.write64]
  exact Mem.byte_writeN_in base 1623752 8 1 i fb hi

theorem readyTid (stdin : List UInt8) (i : Nat) (hi : i < 8) :
    (readyMalloc stdin).byte (1623752+i) = UInt8.ofNat (1 / 256^i % 256) := by
  apply genericReadyTid _ _ i hi
  let raw := (Coreutils.module.initStore (catInitial stdin)).mem
  have sz : raw.size = 1638400 := by
    rw [show raw.size = _ from init_memory_size _ _,CatInitialMachine.exact_mem_pages]
    rfl
  change 1638400 ≤ (initAlloc (initGuarded raw)).size
  simp only [initAlloc,initGuarded,word,size_writeBytes,sz,Nat.le_refl]

theorem writerTidByte (stdin : List UInt8) (i : Nat) (hi : i < 8) :
    (CatLocale660Seed.before stdin).byte (1623752+i) = UInt8.ofNat (1 / 256^i % 256) := by
  rw [CatCommandEntryStatic.tidPreserved stdin i hi,
    foundTid stdin i hi]
  exact readyTid stdin i hi

theorem writerTid (stdin : List UInt8) : (CatLocale660Seed.before stdin).load64 1623752 = some 1#64 := by
  have sz : (CatLocale660Seed.before stdin).size = 1638400 := by
    rw [CatLocale660Seed.before,CatParseMemory.size44 _ (CatParseActual.fit stdin),CatFormatTimeline.size11]
  rw [Mem.load64_eq]
  have b0 := writerTidByte stdin 0 (by decide)
  have b1 := writerTidByte stdin 1 (by decide)
  have b2 := writerTidByte stdin 2 (by decide)
  have b3 := writerTidByte stdin 3 (by decide)
  have b4 := writerTidByte stdin 4 (by decide)
  have b5 := writerTidByte stdin 5 (by decide)
  have b6 := writerTidByte stdin 6 (by decide)
  have b7 := writerTidByte stdin 7 (by decide)
  unfold Mem.byte at b0 b1 b2 b3 b4 b5 b6 b7
  simp only [Nat.reduceAdd] at b0 b1 b2 b3 b4 b5 b6 b7
  simp only [Mem.load64Impl,show 1623752+8≤(CatLocale660Seed.before stdin).size by omega,↓reduceIte,Mem.readLE,
    Nat.reduceAdd,b0,b1,b2,b3,b4,b5,b6,b7]
  rfl

#print axioms writerTid
#print axioms foundTid
#print axioms readyTid
end CatCommandTid
