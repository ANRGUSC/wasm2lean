/- The three small allocations in the locale helper select three different
   paths through dlmalloc. The node numbers below refer to the caller f105.
   The two distinct allocations at address 1624704 occur on opposite sides
   of a free. Their header writes agree, but their metadata updates differ. -/
import CatFirstAllocation

open Wasm2Lean Coreutils
open CatFirstAllocation (load32_after_write32_away warm_malloc_with_room splitWarm16)

namespace CatLocaleAlloc
set_option maxHeartbeats 300000
set_option maxRecDepth 20000
set_option Elab.async false
set_option linter.unusedSimpArgs false
attribute [local irreducible] Coreutils.f813 Coreutils.f814

/-- The first five-byte request consumes the entire designated victim. -/
structure Layout13 (m : Mem) : Prop where
  top : m.load32 1624184 = some 1624920#32
  bitmap : m.load32 1624160 = some 0#32
  victimSize : m.load32 1624168 = some 16#32
  victim : m.load32 1624180 = some 1624696#32
  next : m.load32 1624716 = some 18#32

def after13 (m : Mem) : Mem :=
  (((m.write32 1624700 19#32).write32 1624716 19#32).write32 1624168 0#32).write32 1624180 0#32

theorem size13 (m : Mem) : (after13 m).size = m.size := by
  simp only [after13, Mem.size_write32]

/-- Empty bins and no remaining victim. The second five-byte request
    splits a sixteen-byte chunk from the top. -/
structure Layout26 (m : Mem) : Prop where
  fit : 1624944 ≤ m.size
  top : m.load32 1624184 = some 1624920#32
  bitmap : m.load32 1624160 = some 0#32
  tree : m.load32 1624164 = some 0#32
  victimSize : m.load32 1624168 = some 0#32
  cap : m.load32 1624172 = some 13424#32

def after26 (m : Mem) : Mem :=
  (((m.write32 1624940 13409#32).write32 1624184 1624936#32).write32 1624172 13408#32).write32
    1624924 19#32

theorem size26 (m : Mem) : (after26 m).size = m.size := by
  simp only [after26, Mem.size_write32]

/-- The three-byte name allocation takes the sole member of small bin 2.
    The link points back to the sentinel, so the allocator clears bit 2. -/
structure Layout49 (m : Mem) : Prop where
  top : m.load32 1624184 = some 1668136#32
  bitmap : m.load32 1624160 = some 20#32
  head : m.load32 1624224 = some 1624696#32
  link : m.load32 1624704 = some 1624216#32
  next : m.load32 1624716 = some 18#32

def after49 (m : Mem) : Mem :=
  ((m.write32 1624160 16#32).write32 1624700 19#32).write32 1624716 19#32

theorem size49 (m : Mem) : (after49 m).size = m.size := by
  simp only [after49, Mem.size_write32]

private theorem store {m : Mem} (read : m.load32 1624716 = some 18#32)
    (q : Mem) (a : Nat) (v : BitVec 32) (same : q.size = m.size) (le : a+4 ≤ 1624720) :
    q.store32 a v = some (q.write32 a v) := by
  have fit := (Mem.load32_eq_some_iff.mp read).1
  exact Mem.store32_eq_some (by rw [same]; omega)

private theorem next_header {m : Mem} (read : m.load32 1624716 = some 18#32) :
    (m.write32 1624700 19#32).load32 1624716 = some 18#32 :=
  (load32_after_write32_away _ _ _ _ (Or.inr (by decide))).trans read

variable {σ : Type} (host : Host σ) (fuel : Nat) (m : Mem) (w : World σ)

private theorem victim (h : Layout13 m) :
    f814 host (fuel+1) m w 1047792#32 0#32 5#32 =
      .ok [.i32 1624704#32] ⟨after13 m, [.i32 1047792#32, .i32 0#32], w⟩ := by
  have wr := store h.next
  have following := next_header h.next
  rw [f814.eq_succ, f814.n0.eq]
  simp (disch := first | rfl | decide | simp only [Mem.size_write32]) only
    [f814.n1.eq, f814.n4.eq, f814.n9.eq, f814.n17.eq, f814.n18.eq, f814.n14.eq,
     optK, h.top, h.bitmap, h.victimSize, h.victim, wr, following, I32.ofBool, I32.isZero_eq,
     Bool.cond_true, Bool.cond_false, BitVec.reduceBEq, BitVec.reduceAnd, BitVec.reduceOr,
     BitVec.reduceAdd, BitVec.reduceSub, BitVec.reduceToNat, Nat.zero_add, Nat.add_zero,
     Nat.reduceAdd, BitVec.reduceULT, BitVec.reduceULE,
     show I32.shrU 16#32 3#32 = 2#32 from by decide,
     show I32.shrU 0#32 2#32 = 0#32 from by decide]
  all_goals rfl

theorem alloc13 (h : Layout13 m) :
    f813 host (fuel+11) m w 1047792#32 0#32 5#32 =
      .ok [.i32 1624704#32] ⟨after13 m, [.i32 1047792#32, .i32 0#32], w⟩ := by
  change f813 host ((fuel+9+1)+1) m w 1047792#32 0#32 5#32 = _
  rw [f813.eq_succ, f813.n0.eq, victim host (fuel+9) m w h]
  simp only [callRetK, decodeTuple, decodeVal]

theorem alloc26 (h : Layout26 m) :
    f813 host (fuel+11) m w 1047792#32 0#32 5#32 =
      .ok [.i32 1624928#32] ⟨after26 m, [.i32 1047792#32, .i32 0#32], w⟩ := by
  have fit := h.fit
  have split := warm_malloc_with_room host (fuel+9) m w 1047792#32 0#32 5#32 1624920#32 13424#32
    (by decide) (by decide) (by decide) h.top h.bitmap h.tree h.victimSize h.cap (by decide)
    (by simp only [BitVec.reduceToNat]; omega) (by exact fit) (by omega)
  simpa only [splitWarm16, after26, BitVec.reduceAdd, BitVec.reduceSub, BitVec.reduceOr,
    BitVec.reduceToNat, Nat.reduceAdd] using split

private theorem small_bin (h : Layout49 m) :
    f814 host (fuel+1) m w 1047792#32 0#32 3#32 =
      .ok [.i32 1624704#32] ⟨after49 m, [.i32 1047792#32, .i32 0#32], w⟩ := by
  have wr := store h.next
  have saved : (m.write32 1624160 16#32).load32 1624716 = some 18#32 :=
    (load32_after_write32_away _ _ _ _ (Or.inr (by decide))).trans h.next
  have following := next_header saved
  rw [f814.eq_succ, f814.n0.eq]
  simp (disch := first | rfl | decide | simp only [Mem.size_write32]) only
    [f814.n1.eq, f814.n6.eq, f814.n14.eq, optK, h.top, h.bitmap, h.head, h.link, wr, following,
     I32.ofBool, I32.isZero_eq, Bool.cond_true, Bool.cond_false, BitVec.reduceBEq, BitVec.reduceBNe,
     BitVec.reduceAnd, BitVec.reduceOr, BitVec.reduceXOr, BitVec.reduceAdd, BitVec.reduceSub,
     BitVec.reduceToNat, Nat.zero_add, Nat.add_zero, Nat.reduceAdd, BitVec.reduceULT,
     show I32.shrU 16#32 3#32 = 2#32 from by decide,
     show I32.shrU 20#32 2#32 = 5#32 from by decide,
     show I32.shl 2#32 3#32 = 16#32 from by decide,
     show I32.rotl 4294967294#32 2#32 = 4294967291#32 from by decide]
  all_goals rfl

theorem alloc49 (h : Layout49 m) :
    f813 host (fuel+11) m w 1047792#32 0#32 3#32 =
      .ok [.i32 1624704#32] ⟨after49 m, [.i32 1047792#32, .i32 0#32], w⟩ := by
  change f813 host ((fuel+9+1)+1) m w 1047792#32 0#32 3#32 = _
  rw [f813.eq_succ, f813.n0.eq, small_bin host (fuel+9) m w h]
  simp only [callRetK, decodeTuple, decodeVal]

#print axioms alloc13
#print axioms alloc26
#print axioms alloc49
end CatLocaleAlloc
