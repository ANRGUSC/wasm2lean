import Coreutils
import Wasm2Lean.MemLemmas
open Wasm2Lean
namespace CatArgvReturnDrop
set_option maxHeartbeats 35000
set_option maxRecDepth 100000
set_option linter.all false

def releasedOldVector (m : Mem) : Mem :=
  let a1 := m.write32 1624160 0#32
  let a2 := a1.write32 1624716 18#32
  let a3 := a2.write32 1624712 48#32
  let a4 := a3.write32 1624668 49#32
  let a5 := a4.write32 1624160 64#32
  let a6 := a5.write32 1624260 1624664#32
  let a7 := a6.write32 1624256 1624664#32
  let a8 := a7.write32 1624676 1624248#32
  a8.write32 1624672 1624248#32

theorem old_vector_drop_body {σ : Type} (host : Host σ) (fuel : Nat)
    (m : Mem) (w : World σ) (sp g1 : BitVec 32)
    (current : m.load32 1624700 = some 18#32)
    (prevSize : m.load32 1624696 = some 32#32)
    (limit : m.load32 1624176 = some 1624656#32)
    (dvPointer : m.load32 1624180 = some 0#32)
    (bk : m.load32 1624676 = some 1624232#32)
    (fd : m.load32 1624672 = some 1624232#32)
    (bitmap : m.load32 1624160 = some 16#32)
    (next : (m.write32 1624160 0#32).load32 1624716 = some 19#32)
    (fit : 1624720 ≤ m.size) :
    Coreutils.f817 host (fuel+1) m w sp g1 1624704#32 =
      .ok [] ⟨releasedOldVector m, [.i32 sp, .i32 g1], w⟩ := by
  have wr (n : Mem) (a : Nat) (v : BitVec 32) (eq : n.size = m.size) (b : a+4 ≤ 1624720) :
      n.store32 a v = some (n.write32 a v) :=
    Mem.store32_eq_some (by rw [eq]; omega)
  have keep (n : Mem) (a : Nat) (v : BitVec 32) (lo : 1624164 ≤ a) :
      (n.write32 a v).read32 1624160 = n.read32 1624160 :=
    Mem.read32_write32_disjoint (Or.inl lo)
  have newBitmap :
      ((((m.write32 1624160 0#32).write32 1624716 18#32).write32 1624712 48#32).write32 1624668 49#32).load32
        1624160 = some 0#32 := by
    rw [Mem.load32_eq_some (by simp only [Mem.size_write32]; omega)]
    simp (disch := decide) only [keep]
    rw [Mem.read32_write32_same (by omega)]
  rw [Coreutils.f817.eq_succ, Coreutils.f817.n0.eq]
  simp (disch := first | rfl | decide | simp only [Mem.size_write32]) only
    [Coreutils.f817.n2.eq, Coreutils.f817.n6.eq, Coreutils.f817.n10.eq, Coreutils.f817.n18.eq,
     optK, wr, current, prevSize, limit, dvPointer, bk, fd, bitmap, next, newBitmap, I32.ofBool,
     I32.isZero_eq, Bool.cond_false, Bool.cond_true, BitVec.reduceBEq, BitVec.reduceAnd,
     BitVec.reduceOr, BitVec.reduceSub, BitVec.reduceAdd, BitVec.toNat_ofNat, Nat.reducePow,
     Nat.reduceMod, Nat.zero_add, Nat.add_zero, Nat.reduceAdd,
     show BitVec.ult 1624664#32 1624656#32 = false from by decide,
     show BitVec.ule 1624712#32 1624664#32 = false from by decide,
     show BitVec.ult 255#32 32#32 = false from by decide,
     show BitVec.ult 255#32 48#32 = false from by decide,
     show ((1624232#32) != 1624232#32) = false from by decide,
     show I32.shrU 32#32 3#32 = 4#32 from by decide,
     show I32.rotl 4294967294#32 4#32 = 4294967279#32 from by decide,
     show I32.shrU 48#32 3#32 = 6#32 from by decide,
     show I32.shl 1#32 6#32 = 64#32 from by decide]
  all_goals rfl

theorem old_vector_drop {σ : Type} (host : Host σ) (fuel : Nat)
    (m : Mem) (w : World σ) (sp g1 : BitVec 32)
    (current : m.load32 1624700 = some 18#32)
    (prevSize : m.load32 1624696 = some 32#32)
    (limit : m.load32 1624176 = some 1624656#32)
    (dvPointer : m.load32 1624180 = some 0#32)
    (bk : m.load32 1624676 = some 1624232#32)
    (fd : m.load32 1624672 = some 1624232#32)
    (bitmap : m.load32 1624160 = some 16#32)
    (next : (m.write32 1624160 0#32).load32 1624716 = some 19#32)
    (fit : 1624720 ≤ m.size) :
    Coreutils.f816 host (fuel+2) m w sp g1 1624704#32 =
      .ok [] ⟨releasedOldVector m, [.i32 sp, .i32 g1], w⟩ := by
  change Coreutils.f816 host ((fuel+1)+1) m w sp g1 1624704#32 = _
  rw [Coreutils.f816.eq_succ, Coreutils.f816.n0.eq,
      old_vector_drop_body _ _ _ _ _ _ current prevSize limit dvPointer bk fd bitmap next fit]
  simp only [callRetK, decodeTuple, decodeVal]

#print axioms old_vector_drop_body
#print axioms old_vector_drop
end CatArgvReturnDrop
