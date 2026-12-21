import Coreutils
import Wasm2Lean.MemLemmas
open Wasm2Lean
namespace CatArgvReturnAllocate
set_option maxHeartbeats 100000
set_option maxRecDepth 100000
set_option linter.all false

theorem warm_top_split_return_vector_at_stack {σ : Type} (host : Host σ) (fuel : Nat)
    (m m1 m2 m3 m4 : Mem) (w : World σ) (sp g1 request top cap : BitVec 32)
    (reqSmall : BitVec.ult 236#32 request = false)
    (class64 : (if BitVec.ult request 11#32 then 16#32 else (request + 19#32) &&& 496#32) = 64#32)
    (topNonzero : top ≠ 0#32)
    (hTop : m.load32 1624184 = some top)
    (small : m.load32 1624160 = some 16#32)
    (tree : m.load32 1624164 = some 0#32)
    (dv : m.load32 1624168 = some 0#32)
    (topsize : m.load32 1624172 = some cap)
    (room : BitVec.ule cap 64#32 = false)
    (s1 : m.store32 ((top+64#32).toNat+4) ((cap-64#32) ||| 1#32) = some m1)
    (s2 : m1.store32 1624184 (top+64#32) = some m2)
    (s3 : m2.store32 1624172 (cap-64#32) = some m3)
    (s4 : m3.store32 (top.toNat+4) 67#32 = some m4) :
    Coreutils.f814 host (fuel+1) m w sp g1 request =
      .ok [.i32 (top+8#32)] ⟨m4, [.i32 sp, .i32 g1], w⟩ := by
  have notZero : (top == 0#32) = false := beq_eq_false_iff_ne.mpr topNonzero
  have actual64 : (bif ((bif BitVec.ult request 11#32 then 1#32 else 0#32) == 0#32)
      then (request + 19#32) &&& 496#32 else 16#32) = 64#32 := by
    cases h : BitVec.ult request 11#32 <;>
      simpa [h, I32.ofBool, I32.isZero_eq] using class64
  have spBack : sp - 16#32 + 16#32 = sp := by bv_decide
  rw [Coreutils.f814.eq_succ, Coreutils.f814.n0.eq]
  simp only [Coreutils.f814.n1.eq, Coreutils.f814.n4.eq, Coreutils.f814.n11.eq,
     Coreutils.f814.n9.eq, Coreutils.f814.n16.eq, Coreutils.f814.n14.eq,
     actual64, reqSmall, I32.ofBool, I32.isZero_eq, BitVec.reduceBEq, Bool.cond_true, Bool.cond_false,
     BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.zero_add, Nat.add_zero,
     BitVec.reduceAdd, BitVec.reduceSub, BitVec.reduceOr, BitVec.reduceAnd,
     optK, hTop, notZero, small, tree, dv, topsize, room, s1, s2, s3, s4, spBack,
     show I32.shrU 64#32 3#32 = 8#32 from by decide,
     show I32.shrU 16#32 8#32 = 0#32 from by decide,
     show BitVec.ule 64#32 0#32 = false from by decide,
     show BitVec.ult 0#32 64#32 = true from by decide]

#print axioms warm_top_split_return_vector_at_stack

def exactReturnVectorHeap (m : Mem) : Mem :=
  (((m.write32 1624796 13553#32).write32 1624184 1624792#32).write32
    1624172 13552#32).write32 1624732 67#32

/-- The actual Rust vector request bypasses the two smaller free chunks and
returns the next top-chunk payload. This theorem states the output heap exactly. -/
theorem allocates_actual_return_vector {σ : Type} (host : Host σ) (fuel : Nat)
    (m : Mem) (w : World σ) (g1 : BitVec 32)
    (top : m.load32 1624184 = some 1624728#32)
    (small : m.load32 1624160 = some 16#32)
    (tree : m.load32 1624164 = some 0#32)
    (dv : m.load32 1624168 = some 0#32)
    (cap : m.load32 1624172 = some 13616#32)
    (fit : 1638352 ≤ m.size) :
    Coreutils.f813 host (fuel+2) m w 1048352#32 g1 48#32 =
      .ok [.i32 1624736#32] ⟨exactReturnVectorHeap m, [.i32 1048352#32, .i32 g1], w⟩ := by
  let m1 := m.write32 1624796 13553#32
  let m2 := m1.write32 1624184 1624792#32
  let m3 := m2.write32 1624172 13552#32
  have s1 : m.store32 1624796 13553#32 = some m1 := Mem.store32_eq_some (by omega)
  have s2 : m1.store32 1624184 1624792#32 = some m2 := Mem.store32_eq_some
    (by simp only [m1, Mem.size_write32]; omega)
  have s3 : m2.store32 1624172 13552#32 = some m3 := Mem.store32_eq_some
    (by simp only [m2, m1, Mem.size_write32]; omega)
  have s4 : m3.store32 1624732 67#32 = some (exactReturnVectorHeap m) := Mem.store32_eq_some
    (by simp only [m3, m2, m1, Mem.size_write32]; omega)
  have mid := warm_top_split_return_vector_at_stack host fuel m m1 m2 m3 (exactReturnVectorHeap m)
    w 1048352#32 g1 48#32 1624728#32 13616#32 (by decide) (by decide) (by decide)
    top small tree dv cap (by decide) s1 s2 s3 s4
  change Coreutils.f813 host ((fuel+1)+1) m w 1048352#32 g1 48#32 = _
  rw [Coreutils.f813.eq_succ, Coreutils.f813.n0.eq, mid]
  simp only [callRetK, decodeTuple, decodeVal, BitVec.reduceAdd]

#print axioms allocates_actual_return_vector
end CatArgvReturnAllocate
