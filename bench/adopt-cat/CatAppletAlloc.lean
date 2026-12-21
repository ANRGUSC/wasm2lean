/- Allocations on the default applet path. The argument vector splits
   the designated victim, the command name reuses the freed small chunk,
   and the stdin buffer takes a new chunk from the top of the heap. -/
import Coreutils
import Showcase.AbstractCalls
import CatAppletInit

open Wasm2Lean Coreutils
namespace CatAppletAlloc
set_option maxHeartbeats 350000
set_option maxRecDepth 30000
set_option Elab.async false
set_option linter.unusedSimpArgs false
attribute [local irreducible] Coreutils.module f813 f814 Mem.load32 Mem.write32 Mem.store32

def reserveVector (m : Mem) : Mem :=
  let remainder := (m.write32 1669916 1025#32).write32 1670936 1024#32
  ((remainder.write32 1669900 19#32).write32 1624168 1024#32).write32 1624180 1669912#32

def reserveName (m : Mem) : Mem :=
  ((m.write32 1624160 16#32).write32 1658988 19#32).write32 1659004 51#32

def reserveBuffer (m : Mem) : Mem :=
  let nextTop := (m.write32 1689132 14753#32).write32 1624184 1689128#32
  (nextTop.write32 1624172 14752#32).write32 1680924 8211#32

theorem vectorSize (m : Mem) : (reserveVector m).size = m.size := by
  simp only [reserveVector, Mem.size_write32]

theorem nameSize (m : Mem) : (reserveName m).size = m.size := by
  simp only [reserveName, Mem.size_write32]

theorem bufferSize (m : Mem) : (reserveBuffer m).size = m.size := by
  simp only [reserveBuffer, Mem.size_write32]

private theorem writeBound {n : Nat} {m : Mem} (fit : n ≤ m.size) (q : Mem)
    (a : Nat) (v : BitVec 32) (same : q.size = m.size) (small : a+4 ≤ n) :
    q.store32 a v = some (q.write32 a v) :=
  Mem.store32_eq_some (by rw [same]; exact Nat.le_trans small fit)

local macro "allocate_step" : tactic =>
  `(tactic| simp (disch := first | rfl | decide | simp only [Mem.size_write32]) only
    [callRetK, decodeTuple, decodeVal, optK, I32.ofBool, I32.isZero_eq,
     I32.shrU, I32.shl, I32.rotl, I32.clz, BitVec.reduceClz,
     BitVec.reduceHShiftRight, BitVec.reduceHShiftLeft, BitVec.reduceHShiftRight',
     BitVec.reduceHShiftLeft', BitVec.reduceShiftLeft, BitVec.reduceBEq, BitVec.reduceBNe,
     BitVec.reduceAnd, BitVec.reduceOr, BitVec.reduceXOr, BitVec.reduceAdd, BitVec.reduceSub,
     BitVec.reduceToNat, Nat.zero_add, Nat.add_zero, Nat.reduceAdd,
     BitVec.reduceULT, BitVec.reduceULE, Bool.cond_false, Bool.cond_true, *])

variable {σ : Type} (host : Host σ) (fuel : Nat) (m : Mem) (w : World σ)

/-- A 12-byte request takes 16 bytes from the 1040-byte designated victim. -/
theorem vector (fit : 1670940 ≤ m.size)
    (top : m.load32 1624184 = some 1675960#32)
    (bitmap : m.load32 1624160 = some 16#32)
    (dvSize : m.load32 1624168 = some 1040#32)
    (dv : m.load32 1624180 = some 1669896#32) :
    f813 host (fuel+11) m w 982368#32 0#32 12#32 =
    .ok [.i32 1669904#32] ⟨reserveVector m, [.i32 982368#32, .i32 0#32], w⟩ := by
  have wr := writeBound fit
  abstract_calls [@f813.eq_succ, @f813.n0.eq, @f814.eq_succ, @f814.n0.eq, @f814.n1.eq,
    @f814.n4.eq, @f814.n9.eq, @f814.n18.eq, @f814.n14.eq]
  rename_i malloc enter alloc body one four nine split finish
  as_aux_lemma =>
    rw [malloc, enter, alloc, body]
    allocate_step
    all_goals rfl

/-- The list contains just the freed vector. Unlinking it clears the
    bitmap bit and sets PINUSE in the following chunk's header. -/
theorem name (fit : 1659008 ≤ m.size)
    (top : m.load32 1624184 = some 1675960#32)
    (bitmap : m.load32 1624160 = some 20#32)
    (headPtr : m.load32 1624224 = some 1658984#32)
    (link : m.load32 1658992 = some 1624216#32)
    (next : m.load32 1659004 = some 50#32) :
    f813 host (fuel+10) m w 982352#32 0#32 3#32 =
    .ok [.i32 1658992#32] ⟨reserveName m, [.i32 982352#32, .i32 0#32], w⟩ := by
  have wr := writeBound fit
  have header : ((m.write32 1624160 16#32).write32 1658988 19#32).load32 1659004 = some 50#32 := by
    rw [Mem.load32_eq_some (by simp only [Mem.size_write32]; omega)]
    simp (disch := decide) only [Mem.read32_write32_disjoint, (Mem.load32_eq_some_iff.mp next).2]
  abstract_calls [@f813.eq_succ, @f813.n0.eq, @f814.eq_succ, @f814.n0.eq, @f814.n1.eq,
    @f814.n6.eq, @f814.n14.eq]
  rename_i malloc enter alloc body one six finish
  as_aux_lemma =>
    rw [malloc, enter, alloc, body]
    allocate_step
    all_goals rfl

/-- Tree bin 10 and all larger bins are empty. The large request therefore
    splits the 22960-byte top chunk, consuming 8208 bytes including overhead. -/
theorem buffer (fit : 1689136 ≤ m.size)
    (top : m.load32 1624184 = some 1680920#32)
    (trees : m.load32 1624164 = some 273#32)
    (bin : m.load32 1624504 = some 0#32)
    (dvSize : m.load32 1624168 = some 0#32)
    (topSize : m.load32 1624172 = some 22960#32) :
    f813 host (fuel+10) (CatAppletInit.initializing m) w 982368#32 0#32 8192#32 =
    .ok [.i32 1680928#32] ⟨reserveBuffer (CatAppletInit.initializing m),
      [.i32 982368#32, .i32 0#32], w⟩ := by
  have bound : 1689136 ≤ (CatAppletInit.initializing m).size := by
    rw [CatAppletInit.initializing, Mem.size_write8]
    exact fit
  have wr := writeBound bound
  have same (a : Nat) (v : BitVec 32) (lower : 1623797 ≤ a)
      (h : m.load32 a = some v) : (CatAppletInit.initializing m).load32 a = some v := by
    obtain ⟨le, eq⟩ := Mem.load32_eq_some_iff.mp h
    rw [CatAppletInit.initializing, Mem.load32_eq_some (by rw [Mem.size_write8]; exact le),
      Mem.read32_write8_disjoint (Or.inr lower), eq]
  have r1 := same _ _ (by decide) top
  have r2 := same _ _ (by decide) trees
  have r3 := same _ _ (by decide) bin
  have r4 := same _ _ (by decide) dvSize
  have r5 := same _ _ (by decide) topSize
  clear same
  abstract_calls [@f813.eq_succ, @f813.n0.eq, @f814.eq_succ, @f814.n0.eq, @f814.n1.eq,
    @f814.n3.eq, @f814.n10.eq, @f814.n20.eq, @f814.n9.eq, @f814.n16.eq, @f814.n14.eq]
  rename_i malloc enter alloc body one three ten twenty nine sixteen finish
  as_aux_lemma =>
    rw [malloc, enter, alloc, body]
    allocate_step
    all_goals rfl

#print axioms vector
#print axioms name
#print axioms buffer
end CatAppletAlloc
