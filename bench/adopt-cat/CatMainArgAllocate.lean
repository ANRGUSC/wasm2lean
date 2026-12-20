import Coreutils
import Wasm2Lean.MemLemmas
open Wasm2Lean
namespace CatMainArgAllocate
set_option maxHeartbeats 65000
set_option linter.all false

def splitReusedArgv (m : Mem) : Mem :=
  (((((m.write32 1624160 0#32).write32 1624668 19#32).write32 1624712 32#32).write32
    1624684 33#32).write32 1624180 1624680#32).write32 1624168 32#32

theorem smallbin_return_to_main_body {σ : Type} (host : Host σ) (fuel : Nat)
    (m : Mem) (w : World σ) (g1 : BitVec 32)
    (top : m.load32 1624184 = some 1624792#32)
    (bitmap : m.load32 1624160 = some 64#32)
    (dvSize : m.load32 1624168 = some 0#32)
    (head : m.load32 1624256 = some 1624664#32)
    (link : m.load32 1624672 = some 1624248#32)
    (fit : 1624716 ≤ m.size) :
    Coreutils.f814 host (fuel+1) m w 1048384#32 g1 3#32 =
      .ok [.i32 1624672#32] ⟨splitReusedArgv m, [.i32 1048384#32, .i32 g1], w⟩ := by
  have wr (q : Mem) (a : Nat) (v : BitVec 32) (same : q.size = m.size) (h : a+4 ≤ 1624716) :
      q.store32 a v = some (q.write32 a v) := Mem.store32_eq_some (by rw [same]; omega)
  rw [Coreutils.f814.eq_succ, Coreutils.f814.n0.eq]
  simp (disch := first | rfl | decide | simp only [Mem.size_write32]) only
    [Coreutils.f814.n1.eq, Coreutils.f814.n4.eq, Coreutils.f814.n13.eq, Coreutils.f814.n22.eq,
     Coreutils.f814.n14.eq, optK, wr, top, bitmap, dvSize, head, link,
     I32.ofBool, I32.isZero_eq, Bool.cond_true, Bool.cond_false, BitVec.reduceBEq,
     BitVec.reduceAnd, BitVec.reduceOr, BitVec.reduceAdd, BitVec.reduceSub, BitVec.toNat_ofNat,
     Nat.reducePow, Nat.reduceMod, Nat.zero_add, Nat.add_zero, Nat.reduceAdd,
     show BitVec.ult 236#32 3#32 = false from by decide,
     show BitVec.ult 3#32 11#32 = true from by decide,
     show I32.shrU 16#32 3#32 = 2#32 from by decide,
     show I32.shrU 64#32 2#32 = 16#32 from by decide,
     show BitVec.ule 16#32 0#32 = false from by decide,
     show I32.shl 16#32 2#32 = 64#32 from by decide,
     show I32.shl 2#32 2#32 = 8#32 from by decide,
     show I32.ctz 64#32 = 6#32 from by decide,
     show I32.shl 6#32 3#32 = 48#32 from by decide,
     show ((1624248#32) != 1624248#32) = false from by decide,
     show I32.rotl 4294967294#32 6#32 = 4294967231#32 from by decide]
  all_goals rfl

theorem smallbin_return_to_main {σ : Type} (host : Host σ) (fuel : Nat)
    (m : Mem) (w : World σ) (g1 : BitVec 32)
    (top : m.load32 1624184 = some 1624792#32)
    (bitmap : m.load32 1624160 = some 64#32)
    (dvSize : m.load32 1624168 = some 0#32)
    (head : m.load32 1624256 = some 1624664#32)
    (link : m.load32 1624672 = some 1624248#32)
    (fit : 1624716 ≤ m.size) :
    Coreutils.f813 host (fuel+2) m w 1048384#32 g1 3#32 =
      .ok [.i32 1624672#32] ⟨splitReusedArgv m, [.i32 1048384#32, .i32 g1], w⟩ := by
  change Coreutils.f813 host ((fuel+1)+1) m w 1048384#32 g1 3#32 = _
  rw [Coreutils.f813.eq_succ, Coreutils.f813.n0.eq,
      smallbin_return_to_main_body _ _ _ _ _ top bitmap dvSize head link fit]
  simp only [callRetK, decodeTuple, decodeVal]

#print axioms smallbin_return_to_main_body
#print axioms smallbin_return_to_main
end CatMainArgAllocate
