/- Actual two small-bin releases during canonical argv cleanup. -/
import Coreutils
import Wasm2Lean.MemLemmas

open Wasm2Lean
namespace CatArgvRelease
set_option linter.all false
set_option maxRecDepth 100000
set_option maxHeartbeats 35000

def releasedPointers (m : Mem) : Mem :=
  let a1 := m.write32 1624684 18#32
  let a2 := a1.write32 1624680 16#32
  let a3 := a2.write32 1624668 17#32
  let a4 := a3.write32 1624160 4#32
  let a5 := a4.write32 1624228 1624664#32
  let a6 := a5.write32 1624224 1624664#32
  let a7 := a6.write32 1624676 1624216#32
  a7.write32 1624672 1624216#32

theorem first_pointer_entry {σ : Type} (host : Host σ) (fuel : Nat)
    (m : Mem) (w : World σ) (sp g1 : BitVec 32)
    (before : m.load32 1624668 = some 19#32) :
    Coreutils.f817 host (fuel+1) m w sp g1 1624672#32 =
      Coreutils.f817.n2 host fuel m w sp g1
        16#32 1624664#32 19#32 1624680#32 0#32 0#32 0#32 0#32 0#32 := by
  rw [Coreutils.f817.eq_succ, Coreutils.f817.n0.eq]
  rw [show I32.isZero (I32.ofBool ((1624672#32) == 0#32)) = true from by
        simp only [I32.ofBool, I32.isZero_eq, BitVec.reduceBEq, Bool.cond_false],
      Bool.cond_true]
  rw [show ((1624672#32 + 4294967292#32).toNat + 0) = 1624668 from by decide, before]
  change (bif I32.isZero ((19#32) &&& 1#32) then _ else _) = _
  rw [show I32.isZero ((19#32) &&& 1#32) = false from by
        simp only [I32.isZero_eq, BitVec.reduceAnd, BitVec.reduceBEq], Bool.cond_false]
  rfl

theorem first_pointer_release_body {σ : Type} (host : Host σ) (fuel : Nat)
    (m : Mem) (w : World σ) (sp g1 : BitVec 32)
    (before : m.load32 1624668 = some 19#32)
    (next : m.load32 1624684 = some 19#32)
    (bitmap : m.load32 1624160 = some 0#32)
    (fit : 1624688 ≤ m.size) :
    Coreutils.f817 host (fuel+1) m w sp g1 1624672#32 =
      .ok [] ⟨releasedPointers m, [.i32 sp, .i32 g1], w⟩ := by
  have s32 (n : Mem) (a : Nat) (v : BitVec 32) (eq : n.size = m.size) (b : a+4 ≤ 1624688) :
      n.store32 a v = some (n.write32 a v) :=
    Mem.store32_eq_some (by rw [eq]; omega)
  have keep (n : Mem) (p : Nat) (v : BitVec 32) (h : 1624164 ≤ p) :
      (n.write32 p v).read32 1624160 = n.read32 1624160 :=
    Mem.read32_write32_disjoint (Or.inl h)
  let a1 := m.write32 1624684 18#32
  let a2 := a1.write32 1624680 16#32
  let a3 := a2.write32 1624668 17#32
  have fit32 : 1624164 ≤ m.size := by omega
  have loaded : (a3.load32 1624160) = some 0#32 := by
    rw [Mem.load32_eq_some (by simp only [a3,a2,a1, Mem.size_write32]; omega)]
    simp (disch := decide) only [a3,a2,a1,keep]
    simpa only [Mem.load32_eq_some fit32] using bitmap
  have bmp :
      (((m.write32 1624684 18#32).write32 1624680 16#32).write32 1624668 17#32).load32
        1624160 = some 0#32 := loaded
  rw [first_pointer_entry _ _ _ _ _ _ before]
  simp (disch := first | rfl | decide | simp only [Mem.size_write32]) only
    [Coreutils.f817.n2.eq, Coreutils.f817.n6.eq, Coreutils.f817.n10.eq, Coreutils.f817.n18.eq,
    optK, s32, before, next, bmp, I32.ofBool, I32.isZero_eq, Bool.cond_true, Bool.cond_false,
    BitVec.reduceBEq, BitVec.reduceAnd, BitVec.reduceOr, BitVec.reduceAdd, BitVec.toNat_ofNat,
    Nat.reducePow, Nat.reduceMod, Nat.zero_add, Nat.add_zero, Nat.reduceAdd,
    show BitVec.ule 1624680#32 1624664#32 = false from by decide,
    show BitVec.ult 255#32 16#32 = false from by decide,
    show I32.shrU 16#32 3#32 = 2#32 from by decide,
    show I32.shl 1#32 2#32 = 4#32 from by decide]
  simp only [releasedPointers]

theorem first_pointer_release {σ : Type} (host : Host σ) (fuel : Nat)
    (m : Mem) (w : World σ) (sp g1 : BitVec 32)
    (before : m.load32 1624668 = some 19#32)
    (next : m.load32 1624684 = some 19#32)
    (bitmap : m.load32 1624160 = some 0#32)
    (fit : 1624688 ≤ m.size) :
    Coreutils.f816 host (fuel+2) m w sp g1 1624672#32 =
      .ok [] ⟨releasedPointers m, [.i32 sp, .i32 g1], w⟩ := by
  change Coreutils.f816 host ((fuel+1)+1) m w sp g1 1624672#32 = _
  rw [Coreutils.f816.eq_succ, Coreutils.f816.n0.eq,
      first_pointer_release_body _ _ _ _ _ _ before next bitmap fit]
  simp only [callRetK, decodeTuple, decodeVal]

#print axioms first_pointer_release_body
#print axioms first_pointer_release
def releasedArgvTemp (m : Mem) : Mem :=
  let a1 := m.write32 1624160 0#32
  let a2 := a1.write32 1624700 18#32
  let a3 := a2.write32 1624696 32#32
  let a4 := a3.write32 1624668 33#32
  let a5 := a4.write32 1624160 16#32
  let a6 := a5.write32 1624244 1624664#32
  let a7 := a6.write32 1624240 1624664#32
  let a8 := a7.write32 1624676 1624232#32
  a8.write32 1624672 1624232#32

theorem second_string_release_body {σ : Type} (host : Host σ) (fuel : Nat)
    (m : Mem) (w : World σ) (sp g1 : BitVec 32)
    (current : m.load32 1624684 = some 18#32)
    (prevSize : m.load32 1624680 = some 16#32)
    (limit : m.load32 1624176 = some 1624656#32)
    (dvPointer : m.load32 1624180 = some 0#32)
    (bk : m.load32 1624676 = some 1624216#32)
    (fd : m.load32 1624672 = some 1624216#32)
    (bitmap : m.load32 1624160 = some 4#32)
    (next : (m.write32 1624160 0#32).load32 1624700 = some 19#32)
    (fit : 1624704 ≤ m.size) :
    Coreutils.f817 host (fuel+1) m w sp g1 1624688#32 =
      .ok [] ⟨releasedArgvTemp m, [.i32 sp, .i32 g1], w⟩ := by
  have wr (n : Mem) (a : Nat) (v : BitVec 32) (eq : n.size = m.size) (b : a+4 ≤ 1624704) :
      n.store32 a v = some (n.write32 a v) :=
    Mem.store32_eq_some (by rw [eq]; omega)
  have keep (n : Mem) (a : Nat) (v : BitVec 32) (lo : 1624164 ≤ a) :
      (n.write32 a v).read32 1624160 = n.read32 1624160 :=
    Mem.read32_write32_disjoint (Or.inl lo)
  have newBitmap :
      ((((m.write32 1624160 0#32).write32 1624700 18#32).write32 1624696 32#32).write32 1624668 33#32).load32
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
     show BitVec.ule 1624696#32 1624664#32 = false from by decide,
     show BitVec.ult 255#32 16#32 = false from by decide,
     show BitVec.ult 255#32 32#32 = false from by decide,
     show ((1624216#32) != 1624216#32) = false from by decide,
     show I32.shrU 16#32 3#32 = 2#32 from by decide,
     show I32.rotl 4294967294#32 2#32 = 4294967291#32 from by decide,
     show I32.shrU 32#32 3#32 = 4#32 from by decide,
     show I32.shl 1#32 4#32 = 16#32 from by decide]
  all_goals rfl

theorem second_string_release {σ : Type} (host : Host σ) (fuel : Nat)
    (m : Mem) (w : World σ) (sp g1 : BitVec 32)
    (current : m.load32 1624684 = some 18#32)
    (prevSize : m.load32 1624680 = some 16#32)
    (limit : m.load32 1624176 = some 1624656#32)
    (dvPointer : m.load32 1624180 = some 0#32)
    (bk : m.load32 1624676 = some 1624216#32)
    (fd : m.load32 1624672 = some 1624216#32)
    (bitmap : m.load32 1624160 = some 4#32)
    (next : (m.write32 1624160 0#32).load32 1624700 = some 19#32)
    (fit : 1624704 ≤ m.size) :
    Coreutils.f816 host (fuel+2) m w sp g1 1624688#32 =
      .ok [] ⟨releasedArgvTemp m, [.i32 sp, .i32 g1], w⟩ := by
  change Coreutils.f816 host ((fuel+1)+1) m w sp g1 1624688#32 = _
  rw [Coreutils.f816.eq_succ, Coreutils.f816.n0.eq,
      second_string_release_body _ _ _ _ _ _ current prevSize limit dvPointer bk fd bitmap next fit]
  simp only [callRetK, decodeTuple, decodeVal]

#print axioms second_string_release_body
#print axioms second_string_release
end CatArgvRelease
