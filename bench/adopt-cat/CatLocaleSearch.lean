/- The compiled CharSearcher scans the five-byte locale for a period. -/
import CatSearchLift
import Showcase.AbstractCalls

open Wasm2Lean Coreutils CatSearchLift

namespace CatLocaleSearch

set_option maxHeartbeats 1000000
set_option maxRecDepth 100000
set_option Elab.async false
set_option linter.unusedSimpArgs false

/-- The memory fields that the short-string path actually reads. -/
structure Layout (m : Mem) : Prop where
  fit : 1638400 ≤ m.size
  finish : m.load32 1048208 = some 5#32
  start : m.load32 1048204 = some 0#32
  length : m.load32 1048200 = some 5#32
  data : m.load32 1048196 = some 1624704#32
  width : m.load8 1048216 = some 1#8
  period : m.load8 1048212 = some 46#8
  b0 : m.load8 1624704 = some 101#8
  b1 : m.load8 1624705 = some 110#8
  b2 : m.load8 1624706 = some 45#8
  b3 : m.load8 1624707 = some 85#8
  b4 : m.load8 1624708 = some 83#8

/-- The writes of f105 that prepare the locale string and its searcher. -/
def prepared (m : Mem) : Mem :=
  let m := m.write8 1624708 83#8
  let m := m.write32 1624704 1429040741#32
  let m := m.write16 1048228 1#16
  let m := m.write32 1048224 5#32
  let m := m.write32 1048220 0#32
  let m := m.write8 1048216 1#8
  let m := m.write32 1048212 46#32
  let m := m.write32 1048208 5#32
  let m := m.write32 1048204 0#32
  let m := m.write32 1048200 5#32
  let m := m.write32 1048196 1624704#32
  m.write32 1048192 46#32

private theorem byteOfWord (m : Mem) (a : Nat) (v : BitVec 32) (i : Nat)
    (h : a + 4 ≤ m.size) (hi : i < 4) :
    (m.write32 a v).read8 (a + i) =
      BitVec.ofNat 8 (UInt8.ofNat (v.toNat / 256 ^ i % 256)).toNat :=
  congrArg (fun b : UInt8 => BitVec.ofNat 8 b.toNat) (Mem.byte_writeN_in m a 4 v.toNat i h hi)

private theorem byteOfHalf (m : Mem) (a : Nat) (v : BitVec 16) (i : Nat)
    (h : a + 2 ≤ m.size) (hi : i < 2) :
    (m.write16 a v).read8 (a + i) =
      BitVec.ofNat 8 (UInt8.ofNat (v.toNat / 256 ^ i % 256)).toNat :=
  congrArg (fun b : UInt8 => BitVec.ofNat 8 b.toNat) (Mem.byte_writeN_in m a 2 v.toNat i h hi)

local macro "fitSearch" : tactic =>
  `(tactic| ((try simp only [Mem.size_write8, Mem.size_write16, Mem.size_write32]); omega))

/-- The preceding initializer supplies every load. No pre-existing byte
    of the allocator's output needs to be assumed. -/
theorem prepared_layout (m : Mem) (fit : 1638400 ≤ m.size) : Layout (prepared m) := by
  constructor
  all_goals
    simp (disch := decide) only [prepared, Mem.load32_eq_some_iff, Mem.load8_eq_some_iff,
      Mem.size_write8, Mem.size_write16, Mem.size_write32,
      Mem.read32_write32_disjoint, Mem.read8_write32_disjoint,
      Mem.read8_write16_disjoint, Mem.read8_write8_disjoint]
  · exact fit
  all_goals refine ⟨by omega, ?_⟩
  · exact Mem.read32_write32_same (by fitSearch)
  · exact Mem.read32_write32_same (by fitSearch)
  · exact Mem.read32_write32_same (by fitSearch)
  · exact Mem.read32_write32_same (by fitSearch)
  · exact Mem.read8_write8_same (by fitSearch)
  · exact byteOfWord _ 1048212 46#32 0 (by fitSearch) (by decide)
  · exact byteOfWord _ 1624704 1429040741#32 0 (by fitSearch) (by decide)
  · exact byteOfWord _ 1624704 1429040741#32 1 (by fitSearch) (by decide)
  · exact byteOfWord _ 1624704 1429040741#32 2 (by fitSearch) (by decide)
  · exact byteOfWord _ 1624704 1429040741#32 3 (by fitSearch) (by decide)
  · exact Mem.read8_write8_same (by fitSearch)

/-- The exhausted search cursor and the None discriminant. -/
def after (m : Mem) : Mem := (m.write32 1048204 5#32).write32 1048048 0#32

theorem size (m : Mem) : (after m).size = m.size := by
  rw [after, Mem.size_write32, Mem.size_write32]

/-- The six reads consumed by f105 after the search follow from the
    initialized record and the two writes. -/
theorem post (m : Mem) (fit : 1638400 ≤ m.size) :
    (after (prepared m)).load32 1048048 = some 0#32 ∧
    (after (prepared m)).load8 1048229 = some 0#8 ∧
    (after (prepared m)).load8 1048228 = some 1#8 ∧
    (after (prepared m)).load32 1048224 = some 5#32 ∧
    (after (prepared m)).load32 1048220 = some 0#32 ∧
    (after (prepared m)).load32 1048196 = some 1624704#32 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    simp (disch := decide) only [after, prepared, Mem.load32_eq_some_iff, Mem.load8_eq_some_iff,
      Mem.size_write8, Mem.size_write16, Mem.size_write32, Mem.read32_write32_disjoint,
      Mem.read32_write8_disjoint, Mem.read8_write32_disjoint, Mem.read8_write8_disjoint]
    refine ⟨by omega, ?_⟩
  · exact Mem.read32_write32_same (by fitSearch)
  · exact byteOfHalf _ 1048228 1#16 1 (by fitSearch) (by decide)
  · exact byteOfHalf _ 1048228 1#16 0 (by fitSearch) (by decide)
  · exact Mem.read32_write32_same (by fitSearch)
  · exact Mem.read32_write32_same (by fitSearch)
  · exact Mem.read32_write32_same (by fitSearch)

@[local congr] theorem lazyCond {α : Type} (b b' : Bool) (h : b = b') (x y : α) :
    (bif b then x else y) = (bif b' then x else y) := by rw [h]

@[local congr] theorem lazyOpt {α β : Type} (x x' : Option β) (h : x = x') (f : β → α) (e : α) :
    optK x f e = optK x' f e := by rw [h]

/-- Running the actual f86 on en-US skips the long-string branch. None of
    the five bytes equals the period. The compiled code sets the cursor
    to five before returning None and restoring the stack pointer. -/
theorem search_eq {σ : Type} (host : Host σ) (fuel : Nat) (m : Mem) (w : World σ)
    (h : Layout m) :
    f86 host (fuel+11) m w 1047792#32 0#32 1048048#32 1048192#32 =
    .ok [] ⟨after m, [.i32 1047792#32, .i32 0#32], w⟩ := by
  have cursor : m.store32 1048204 5#32 = some (m.write32 1048204 5#32) :=
    Mem.store32_eq_some (Nat.le_trans (by decide : 1048204+4 ≤ 1638400) h.fit)
  have result : (m.write32 1048204 5#32).store32 1048048 0#32 = some (after m) :=
    Mem.store32_eq_some (by
      rw [Mem.size_write32]
      exact Nat.le_trans (by decide : 1048048+4 ≤ 1638400) h.fit)
  abstract_calls [@search.eq_succ, @search.n0.eq, @search.n2.eq, @search.n4.eq_succ,
    @search.n8.eq, @search.n15.eq, @search.n21.eq, @search.n27.eq, @search.n32.eq,
    @search.n35.eq, @search.n12.eq, @search.n1.eq, h.finish, h.start, h.length,
    h.data, h.width, h.period, h.b0, h.b1, h.b2, h.b3, h.b4, cursor, result]
  as_aux_lemma =>
    simp only [*, optK, I32.isZero_eq, I32.ofBool, Bool.cond_false, Bool.cond_true,
      Nat.reduceAdd, Nat.add_zero, BitVec.reduceToNat, BitVec.reduceSetWidth,
      BitVec.reduceAdd, BitVec.reduceSub, BitVec.reduceMul, BitVec.reduceBEq,
      BitVec.reduceBNe, BitVec.reduceULT]

#print axioms prepared_layout
#print axioms post
#print axioms search_eq

end CatLocaleSearch
