/- Derive the main-entry argv state directly from the frozen initial store.
   Only the later utility lookup and locale steps enter the interface. -/
import CatArgvComplete
import CatDefaultArguments

open Wasm2Lean Wasm2Lean.Wasi CatWordPairs CatArgvHeapState CatFirstAllocation
open CatArgvColdIntegration CatDefaultArguments CatMainArgAllocate
namespace CatArgvStartup
set_option maxHeartbeats 350000
set_option maxRecDepth 20000

def saveCount (m : Mem) := (returned m).write32 1623432 1#32
def savePair (m : Mem) := (saveCount m).write64 1623424 vecFields
def published (m : Mem) := (savePair m).write8 1623436 3#8
def copiedName (m : Mem) := (splitReusedArgv (published m)).copied 1624672 1624720 3

theorem published_size (m : Mem) (z : Fresh m) : (published m).size = m.size := by
  simp only [published, savePair, saveCount, Mem.size_write8, Mem.size_write64, Mem.size_write32,
    returned_size m z]

structure PublishedFacts (m : Mem) : Prop where
  countOut : (returned m).load32 1048380 = some 1#32
  storedCount : (returned m).store32 1623432 1#32 = some (saveCount m)
  loadVec : (saveCount m).load64 1048372 = some vecFields
  saveVec : (saveCount m).store64 1623424 vecFields = some (savePair m)
  markDone : (savePair m).store8 1623436 3#8 = some (published m)
  count : (published m).load32 1623432 = some 1#32
  ptr : (published m).load32 1623428 = some 1624736#32
  len : (published m).load32 1624744 = some 3#32
  src : (published m).load32 1624740 = some 1624720#32
  top : (published m).load32 1624184 = some 1624792#32
  bitmap : (published m).load32 1624160 = some 64#32
  dv : (published m).load32 1624168 = some 0#32
  head : (published m).load32 1624256 = some 1624664#32
  link : (published m).load32 1624672 = some 1624248#32
  fit : 1624716 ≤ (published m).size
  copy : (splitReusedArgv (published m)).copy 1624672 1624720 3 = some (copiedName m)

theorem publication (m : Mem) (z : Fresh m) : PublishedFacts m := by
  have fit := z.fit
  obtain ⟨count, fields, len, src, top, bitmap, dv, head, link⟩ := return_fields m z
  have a : (saveCount m).size = m.size := by unfold saveCount; rw [Mem.size_write32, returned_size m z]
  have b : (savePair m).size = m.size := by unfold savePair; rw [Mem.size_write64, a]
  have s : (splitReusedArgv (published m)).size = m.size := by
    simp only [splitReusedArgv, Mem.size_write32, published_size m z]
  refine ⟨count, Mem.store32_eq_some (by rw [returned_size m z]; omega), ?_,
    Mem.store64_eq_some (by rw [a]; omega), Mem.store8_eq_some (by rw [b]; omega),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by rw [published_size m z]; omega,
    Mem.copy_eq_some (by rw [s]; omega) (by rw [s]; omega)⟩
  · obtain ⟨lo, hi⟩ := split_pair fields
    apply load_pair
    · exact (load32_after_write32_away (returned m) _ 1623432 1#32 (by decide : 1048372+4 ≤ 1623432 ∨
        1623432+4 ≤ 1048372)).trans lo
    · exact (load32_after_write32_away (returned m) _ 1623432 1#32 (by decide : 1048376+4 ≤ 1623432 ∨
        1623432+4 ≤ 1048376)).trans hi
  · unfold published savePair saveCount
    rw [word_byte_away _ _ _ _ (by decide), word_long_away _ _ _ _ (by decide)]
    exact load32_written_exact _ _ _ (by rw [returned_size m z]; omega)
  · unfold published
    rw [word_byte_away _ _ _ _ (by decide)]
    exact (split_pair (long_written (saveCount m) 1623424 vecFields (by rw [a]; omega))).2
  all_goals simp (disch := decide) only [published, savePair, saveCount, word_byte_away,
    word_long_away, load32_after_write32_away, len, src, top, bitmap, dv, head, link]

theorem fresh (stdin : List UInt8) : Fresh (readyMalloc stdin) := by
  refine ⟨by rw [ready_malloc_size]; decide, ?_, ?_, ?_, ?_⟩
  all_goals exact ready_malloc_heap_word stdin _ (by decide) (by decide)

theorem copied_byte (m : Mem) (z : Fresh m) (i : Nat) (hi : i < 3) :
    (copiedName m).load8 (1624672+i) =
      some (BitVec.ofNat 8 ([99,97,116] : List UInt8)[i].toNat) := by
  have fit := z.fit
  have sz : (splitReusedArgv (published m)).size = m.size := by
    simp only [splitReusedArgv, Mem.size_write32, published_size m z]
  have src : 1624720+3 ≤ (splitReusedArgv (published m)).size := by rw [sz]; omega
  have dst : 1624672+3 ≤ (splitReusedArgv (published m)).size := by rw [sz]; omega
  have bound : 1624672+i+1 ≤ (copiedName m).size := by
    unfold copiedName
    rw [Mem.size_copied _ _ _ _ src dst, sz]
    omega
  have w32 (q : Mem) (a : Nat) (v : BitVec 32) (h : a+4 ≤ 1624720 ∨ 1624723 ≤ a) :
      (q.write32 a v).byte (1624720+i) = q.byte (1624720+i) :=
    Mem.byte_write32_of_disjoint (by omega)
  have w64 (q : Mem) (a : Nat) (v : BitVec 64) (h : a+8 ≤ 1624720 ∨ 1624723 ≤ a) :
      (q.write64 a v).byte (1624720+i) = q.byte (1624720+i) :=
    Mem.byte_write64_of_disjoint (by omega)
  have w8 (q : Mem) (a : Nat) (v : BitVec 8) (h : a+1 ≤ 1624720 ∨ 1624723 ≤ a) :
      (q.write8 a v).byte (1624720+i) = q.byte (1624720+i) :=
    Mem.byte_write8_of_disjoint (by omega)
  have e : (copiedName m).byte (1624672+i) = ([99,97,116] : List UInt8)[i] := by
    unfold copiedName
    rw [Mem.byte_copied _ _ _ _ _ src dst, ite_eq_left (by omega), Nat.add_sub_cancel_left]
    simp (disch := decide) only [splitReusedArgv, published, savePair, saveCount, returned,
      counted, dropped, CatArgvReturnDrop.releasedOldVector, filled, allocated,
      CatArgvReturnAllocate.exactReturnVectorHeap, second, CatArgvRelease.releasedArgvTemp,
      first, CatArgvRelease.releasedPointers, CatArgvFinishMemory.beforeArgvFree, w32, w64, w8]
    exact CatArgvStringAllocation.copied_payload_byte m i fit hi
  unfold Mem.byte at e
  simp only [Mem.load8_eq, Mem.load8Impl, bound, ↓reduceIte, Mem.readLE, Nat.mul_zero,
    Nat.add_zero, e]

theorem name_bytes (stdin : List UInt8) :
    (copiedName (readyMalloc stdin)).load8 1624672 = some 99#8 ∧
    (copiedName (readyMalloc stdin)).load8 1624673 = some 97#8 ∧
    (copiedName (readyMalloc stdin)).load8 1624674 = some 116#8 :=
  ⟨copied_byte _ (fresh stdin) 0 (by decide), copied_byte _ (fresh stdin) 1 (by decide),
   copied_byte _ (fresh stdin) 2 (by decide)⟩

#print axioms name_bytes

attribute [local irreducible] Coreutils.f99.n6 Coreutils.f99.n52 Coreutils.f105
  Coreutils.f658.n9 Coreutils.module

def startup (strict : Bool) (nan : NanChoice) (fuel : Nat) (stdin : List UInt8)
    (found mem : Mem) (wf w : World State) (b c h i j k l p slot temp : BitVec 32) (q : BitVec 64)
    (lookup : Coreutils.f99.n6 (Wasi.host Coreutils.module nan strict) (fuel+12)
      (copiedName (readyMalloc stdin)) (argWorld stdin) 1048384#32 0#32 1048384#32
      1#32 1624736#32 3#32 1624672#32 1624720#32 0#32 0#32 0#32 0#32 0#32 0#32 0#32 0#64 =
      Coreutils.f99.n52 (Wasi.host Coreutils.module nan strict) (fuel+12) found wf
        1048384#32 0#32 1048384#32 b c 3#32 1624672#32 slot temp h i j k l p q)
    (select : found.load32 slot.toNat = some 96#32)
    (locale : Coreutils.f105 (Wasi.host Coreutils.module nan strict) (fuel+12) found wf
      1048384#32 0#32 1048432#32 c b = .ok [] ⟨mem, [.i32 1048384#32, .i32 0#32], w⟩)
    (sentinel : mem.load32 1048432 = some 4294967295#32) :
    Startup strict nan fuel stdin mem w b c h i j k l p q := by
  let m := readyMalloc stdin
  have z := fresh stdin
  have a := publication m z
  exact ⟨returned m, saveCount m, savePair m, published m, copiedName m, found, wf,
    vecFields, slot, temp, CatArgvComplete.vector_tail _ fuel m _ _ z,
    a.countOut, a.storedCount, a.loadVec, a.saveVec, a.markDone, a.count, a.ptr, a.len, a.src,
    a.top, a.bitmap, a.dv, a.head, a.link, a.fit, a.copy, lookup, select, locale, sentinel⟩

#print axioms publication
#print axioms startup
end CatArgvStartup
