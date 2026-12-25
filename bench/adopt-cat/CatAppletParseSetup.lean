/- Exact argument descriptors and chunk header used across f26. The only
   older metadata read by the two post-parse frees is the name chunk and
   the adjacent chunk header, from the earlier command construction. -/
import CatAppletParseFrame
open Wasm2Lean CatAppletPrefix
namespace CatAppletParseSetup
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option Elab.async false
set_option linter.all false
attribute [local irreducible] Mem.write32 Mem.write64 Mem.write8 Mem.write16 Mem.copied

def initial (command : Mem) : Mem :=
  args (CatAppletFree.released (copiedArg (CatAppletAlloc.reserveVector command)))

def buf (command : Mem) : Mem :=
  CatAppletAlloc.reserveName (CatAppletName.validated (initial command))

def before (command : Mem) : Mem := commandName (buf command)

theorem sizeInitial (m : Mem) : (initial m).size = m.size := by
  simp only [initial, args, CatAppletFree.released, CatAppletFree.t816_1658992,
    CatHeapTrace.Trace.effect, copiedArg, vector, CatAppletAlloc.reserveVector, Mem.size_write32, Mem.size_write64]

theorem sizeBuf (m : Mem) : (buf m).size = m.size := by
  simp only [buf, CatAppletAlloc.reserveName, CatAppletName.validated, CatUtilityName.descriptorAt,
    Mem.size_write32, (CatAppletName.preserved (initial m)).size, sizeInitial]

theorem sizeBefore (m : Mem) (fit : 1670940 ≤ m.size) : (before m).size = m.size := by
  have size := sizeBuf m
  have hs : 1624688+3 ≤ (buf m).size := by omega
  have hd : 1658992+3 ≤ (buf m).size := by omega
  simp only [before, commandName, Mem.size_write32, Mem.size_copied _ _ _ _ hs hd, size]

-- Only the seven aligned caller words are needed; they are disjoint from
-- all three final descriptor stores and the command-name copy destination.
private theorem beforeWord (m : Mem) (fit : 1670940 ≤ m.size) (a : Nat)
    (away : a+4 ≤ 982840 ∨ 982852 ≤ a)
    (copyAway : a+4 ≤ 1658992 ∨ 1658995 ≤ a)
    (fitWord : a+4 ≤ m.size) :
    (before m).read32 a = (buf m).read32 a := by
  have bsize := sizeBuf m
  have hs : 1624688+3 ≤ (buf m).size := by omega
  have hd : 1658992+3 ≤ (buf m).size := by omega
  unfold before commandName
  simp (disch := omega) only [Mem.read32_write32_disjoint]
  apply Mem.read32_congr
  intro i hi
  rw [Mem.byte_copied _ _ _ _ _ hs hd, ite_eq_right (by omega)]

private theorem bufHeap (m : Mem) (a : Nat) (lo : 1048260 ≤ a)
    (avoid1 : a+4 ≤ 1624160 ∨ 1624164 ≤ a)
    (avoid2 : a+4 ≤ 1658988 ∨ 1658992 ≤ a)
    (avoid3 : a+4 ≤ 1659004 ∨ 1659008 ≤ a) :
    (buf m).read32 a = (initial m).read32 a := by
  unfold buf CatAppletAlloc.reserveName CatAppletName.validated CatUtilityName.descriptorAt
  simp (disch := omega) only [Mem.read32_write32_disjoint, Nat.reduceAdd]
  exact (CatAppletName.preserved (initial m)).read32 lo

private theorem initialPair (m : Mem) (fit : 1670940 ≤ m.size) :
    (initial m).load32 982496 = some 1#32 ∧
    (initial m).load32 982500 = some 1669904#32 := by
  let n := CatAppletFree.released (copiedArg (CatAppletAlloc.reserveVector m))
  have hs : n.size = m.size := by
    simp only [n, CatAppletFree.released, CatAppletFree.t816_1658992,
      CatHeapTrace.Trace.effect, copiedArg, vector, CatAppletAlloc.reserveVector, Mem.size_write32, Mem.size_write64]
  have pair : (n.write64 982496 7172183067459585#64).load64 982496 =
      some (CatWordPairs.pair 1#32 1669904#32) :=
    CatWordPairs.long_written _ _ _ (by omega)
  obtain ⟨h1,h2⟩ := CatWordPairs.split_pair pair
  have a := (Mem.load32_eq_some_iff.mp h1).2
  have b := (Mem.load32_eq_some_iff.mp h2).2
  simp only [Nat.reduceAdd] at b
  constructor
  all_goals
    rw [Mem.load32_eq_some (by rw [sizeInitial]; omega)]
    unfold initial args
    simp (disch := decide) only [Mem.read32_write32_disjoint]
  · exact congrArg some a
  · exact congrArg some b

private theorem bufArgs (m : Mem) (a : Nat) (ha : a = 982496 ∨ a = 982500) :
    (buf m).read32 a = (initial m).read32 a := by
  rcases ha with rfl | rfl <;>
    simp (disch := decide) only [buf, CatAppletAlloc.reserveName, CatAppletName.validated,
      CatUtilityName.descriptorAt, CatAppletName.componentMemory, CatAppletName.transferred,
      CatAppletName.fourth, CatAppletName.third, CatAppletName.second, CatAppletName.first,
      CatPathComponent.move, CatAppletName.pathOut, CatAppletName.frame, Nat.reduceAdd,
      Mem.read32_write32_disjoint, Mem.read32_write8_disjoint, Mem.read32_write16_disjoint,
      Mem.read32_write64_disjoint]

private theorem pairWord (m : Mem) (fit : 1670940 ≤ m.size) :
    (initial m).load32 1669904 = some 3#32 ∧ (initial m).load32 1669908 = some 1624688#32 := by
  let n := (vector (CatAppletAlloc.reserveVector m)).write32 1669912 3#32
  have hs : n.size = m.size := by simp only [n, vector, CatAppletAlloc.reserveVector, Mem.size_write32]
  have pair : (n.write64 1669904 6977981826203651#64).load64 1669904 =
      some (CatWordPairs.pair 3#32 1624688#32) :=
    CatWordPairs.long_written _ _ _ (by omega)
  obtain ⟨h1,h2⟩ := CatWordPairs.split_pair pair
  have a := (Mem.load32_eq_some_iff.mp h1).2
  have b := (Mem.load32_eq_some_iff.mp h2).2
  simp only [Nat.reduceAdd] at b
  constructor
  all_goals
    rw [Mem.load32_eq_some (by rw [sizeInitial]; omega)]
    unfold initial args CatAppletFree.released
    simp (disch := decide) only [CatAppletFree.t816_1658992, CatHeapTrace.Trace.effect,
      Mem.read32_write32_disjoint, Mem.read32_write64_disjoint]
  · exact congrArg some a
  · exact congrArg some b

private theorem vectorWord (m : Mem) (fit : 1670940 ≤ m.size) :
    (initial m).load32 1669900 = some 19#32 := by
  rw [Mem.load32_eq_some (by rw [sizeInitial]; omega)]
  unfold initial args CatAppletFree.released copiedArg vector CatAppletAlloc.reserveVector
  simp (disch := decide) only [CatAppletFree.t816_1658992, CatHeapTrace.Trace.effect,
    Mem.read32_write32_disjoint, Mem.read32_write64_disjoint]
  apply congrArg some
  exact Mem.read32_write32_same (by try simp only [Mem.size_write32]; omega)

private theorem oldNameWord (m : Mem) (fit : 1670940 ≤ m.size) (a : Nat)
    (ha : a = 1624684 ∨ a = 1624700) (h : m.load32 a = some 19#32) :
    (initial m).load32 a = some 19#32 := by
  obtain ⟨_, e⟩ := Mem.load32_eq_some_iff.mp h
  rw [Mem.load32_eq_some (by rw [sizeInitial]; omega)]
  rcases ha with rfl | rfl <;>
    simp (disch := decide) only [initial, args, CatAppletFree.released, CatAppletFree.t816_1658992,
      CatHeapTrace.Trace.effect, copiedArg, vector, CatAppletAlloc.reserveVector,
      Mem.read32_write32_disjoint, Mem.read32_write64_disjoint, e]

private theorem transport (m : Mem) (fit : 1670940 ≤ m.size) (a : Nat) (v : BitVec 32)
    (away : a+4 ≤ 982840 ∨ 982852 ≤ a) (copyAway : a+4 ≤ 1658992 ∨ 1658995 ≤ a)
    (hbuf : (buf m).read32 a = (initial m).read32 a)
    (h : (initial m).load32 a = some v) :
    (before m).load32 a = some v := by
  obtain ⟨bound, eq⟩ := Mem.load32_eq_some_iff.mp h
  rw [sizeInitial] at bound
  rw [Mem.load32_eq_some (by rw [sizeBefore m fit]; exact bound),
    beforeWord m fit a away copyAway bound, hbuf, eq]

theorem descriptor (m : Mem) (fit : 1670940 ≤ m.size) :
    (before m).load32 982496 = some 1#32 ∧
    (before m).load32 982500 = some 1669904#32 ∧
    (before m).load32 1669904 = some 3#32 ∧
    (before m).load32 1669908 = some 1624688#32 ∧
    (before m).load32 1669900 = some 19#32 := by
  have h := initialPair m fit
  have hp := pairWord m fit
  refine ⟨transport m fit _ _ (by decide) (by decide) (bufArgs m _ (by decide)) h.1,
    transport m fit _ _ (by decide) (by decide) (bufArgs m _ (by decide)) h.2,
    transport m fit _ _ (by decide) (by decide) (bufHeap m _ (by decide) (by decide) (by decide) (by decide)) hp.1,
    transport m fit _ _ (by decide) (by decide) (bufHeap m _ (by decide) (by decide) (by decide) (by decide)) hp.2,
    transport m fit _ _ (by decide) (by decide) (bufHeap m _ (by decide) (by decide) (by decide) (by decide)) (vectorWord m fit)⟩

theorem nameMetadata (m : Mem) (fit : 1670940 ≤ m.size)
    (name : m.load32 1624684 = some 19#32) (nextName : m.load32 1624700 = some 19#32) :
    (before m).load32 1624684 = some 19#32 ∧ (before m).load32 1624700 = some 19#32 :=
  ⟨transport m fit _ _ (by decide) (by decide) (bufHeap m _ (by decide) (by decide) (by decide) (by decide))
    (oldNameWord m fit _ (by decide) name),
    transport m fit _ _ (by decide) (by decide) (bufHeap m _ (by decide) (by decide) (by decide) (by decide))
    (oldNameWord m fit _ (by decide) nextName)⟩

theorem resultDescriptor (m : Mem) (fit : 1670940 ≤ m.size) :
    (CatAppletParseWords.after (before m)).load32 982496 = some 1#32 ∧
    (CatAppletParseWords.after (before m)).load32 982500 = some 1669904#32 ∧
    (CatAppletParseWords.after (before m)).load32 1669904 = some 3#32 ∧
    (CatAppletParseWords.after (before m)).load32 1669908 = some 1624688#32 ∧
    (CatAppletParseWords.after (before m)).load32 1669900 = some 19#32 := by
  have h := descriptor m fit
  exact ⟨CatAppletParseFrame.count _ h.1, CatAppletParseFrame.vectorPtr _ h.2.1,
    CatAppletParseFrame.length _ h.2.2.1, CatAppletParseFrame.namePtr _ h.2.2.2.1,
    CatAppletParseFrame.vectorChunk _ h.2.2.2.2⟩

theorem parsedLayout (m : Mem) (fit : 1703936 ≤ m.size)
    (name : m.load32 1624684 = some 19#32) (nextName : m.load32 1624700 = some 19#32)
    (seed : CatByteTrace.Models (before m) CatParseMatchesData.snapshot0.get) :
    CatAppletFree.Parsed (CatAppletParseWords.after (before m)) := by
  have fit' : 1670940 ≤ m.size := by omega
  have hf : 1703936 ≤ (before m).size := by rw [sizeBefore m fit']; exact fit
  have sz : 1703936 ≤ (CatAppletParseWords.after (before m)).size := by rw [CatAppletParseWords.sizeAfter]; exact hf
  have hn := nameMetadata m fit' name nextName
  exact CatAppletParseWords.parsedLayout _ sz (CatAppletParseWords.byteModel _ hf seed)
    (CatAppletParseFrame.nameChunk _ hn.1) (CatAppletParseFrame.nextName _ hn.2)
    (resultDescriptor m fit').2.2.2.2

#print axioms parsedLayout
#print axioms resultDescriptor
#print axioms nameMetadata
end CatAppletParseSetup
