/- Post-locale allocation of the dispatch Vec. The 16-byte designated
   victim is an exact fit. The next header is 50 before setting PINUSE. -/
import Coreutils
import CatFirstAllocation

open Wasm2Lean
namespace CatDispatchAllocation
set_option maxHeartbeats 170000
set_option maxRecDepth 16000
attribute [local irreducible] Coreutils.f813 Coreutils.f814

structure Layout (m : Mem) : Prop where
  fit : 1659008 ≤ m.size
  top : m.load32 1624184 = some 1668136#32
  bitmap : m.load32 1624160 = some 65552#32
  victimSize : m.load32 1624168 = some 16#32
  victim : m.load32 1624180 = some 1658984#32
  next : m.load32 1659004 = some 50#32

def reserved (m : Mem) : Mem :=
  (((m.write32 1658988 19#32).write32 1659004 51#32).write32 1624168 0#32).write32 1624180 0#32

theorem size (m : Mem) : (reserved m).size = m.size := by
  simp only [reserved, Mem.size_write32]

theorem victim_body {σ : Type} (host : Host σ) (fuel : Nat) (m : Mem)
    (w : World σ) (h : Layout m) :
    Coreutils.f814 host (fuel+1) m w 1048384#32 0#32 12#32 =
      .ok [.i32 1658992#32] ⟨reserved m, [.i32 1048384#32, .i32 0#32], w⟩ := by
  have fit := h.fit
  have wr (q : Mem) (a : Nat) (v : BitVec 32) (same : q.size = m.size) (le : a+4 ≤ 1659008) :
      q.store32 a v = some (q.write32 a v) := Mem.store32_eq_some (by rw [same]; omega)
  have next : (m.write32 1658988 19#32).load32 1659004 = some 50#32 :=
    (CatFirstAllocation.load32_after_write32_away _ _ _ _ (Or.inr (by decide))).trans h.next
  rw [Coreutils.f814.eq_succ, Coreutils.f814.n0.eq]
  simp (disch := first | rfl | decide | simp only [Mem.size_write32]) only
    [Coreutils.f814.n1.eq, Coreutils.f814.n4.eq, Coreutils.f814.n9.eq, Coreutils.f814.n17.eq,
     Coreutils.f814.n18.eq, Coreutils.f814.n14.eq, optK, h.top, h.bitmap, h.victimSize, h.victim,
     wr, next, I32.ofBool, I32.isZero_eq, Bool.cond_true, Bool.cond_false, BitVec.reduceBEq,
     BitVec.reduceAnd, BitVec.reduceOr, BitVec.reduceAdd, BitVec.reduceSub, BitVec.toNat_ofNat,
     Nat.reducePow, Nat.reduceMod, Nat.zero_add, Nat.add_zero, Nat.reduceAdd, BitVec.reduceULT,
     BitVec.reduceULE, show I32.shrU 16#32 3#32 = 2#32 from by decide,
     show I32.shrU 65552#32 2#32 = 16388#32 from by decide]
  all_goals rfl

theorem allocate {σ : Type} (host : Host σ) (fuel : Nat) (m : Mem)
    (w : World σ) (h : Layout m) :
    Coreutils.f813 host (fuel+2) m w 1048384#32 0#32 12#32 =
      .ok [.i32 1658992#32] ⟨reserved m, [.i32 1048384#32, .i32 0#32], w⟩ := by
  change Coreutils.f813 host ((fuel+1)+1) m w 1048384#32 0#32 12#32 = _
  rw [Coreutils.f813.eq_succ, Coreutils.f813.n0.eq, victim_body _ _ _ _ h]
  simp only [callRetK, decodeTuple, decodeVal]

#print axioms allocate
end CatDispatchAllocation
