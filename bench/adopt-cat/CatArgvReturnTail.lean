import Coreutils
open Wasm2Lean
namespace CatArgvReturnTail
set_option maxHeartbeats 35000
set_option linter.all false
attribute [local irreducible] Coreutils.f816 Coreutils.f813
  Coreutils.f658.n27 Coreutils.f658.n30 Coreutils.f658.n33

theorem return_allocation_success {σ : Type} (host : Host σ) (fuel : Nat)
    (m allocated : Mem) (w : World σ) (g1 : BitVec 32) (data : BitVec 64)
    (h : Coreutils.f813 host fuel m w 1048352#32 g1 48#32 =
      .ok [.i32 1624736#32] ⟨allocated, [.i32 1048352#32, .i32 g1], w⟩) :
    Coreutils.f658.n26 host fuel m w 1048352#32 g1
      1048372#32 1048352#32 3#32 1624704#32 4#32 1624716#32 1#32 1624688#32
      1#32 12#32 1624704#32 1#32 48#32 4#32 data =
    Coreutils.f658.n27 host fuel allocated w 1048352#32 g1
      1048372#32 1048352#32 3#32 1624704#32 4#32 1624716#32 1#32 1624688#32
      1#32 12#32 1624736#32 1#32 48#32 4#32 data := by
  rw [Coreutils.f658.n26.eq, h]
  change (bif I32.isZero (I32.ofBool ((1624736#32) == 0#32)) then _ else _) = _
  rw [show I32.isZero (I32.ofBool ((1624736#32) == 0#32)) = true from by
        simp only [I32.ofBool, I32.isZero_eq, BitVec.reduceBEq, Bool.cond_false], Bool.cond_true]

theorem one_item_return_stores {σ : Type} (host : Host σ) (fuel : Nat)
    (m a b c d e : Mem) (w : World σ) (g1 : BitVec 32) (data : BitVec 64)
    (dataStore : m.store64 1624740 data = some a)
    (stringCap : a.store32 1624736 3#32 = some b)
    (vecPtr : b.store32 1048356 1624736#32 = some c)
    (vecCap : c.store32 1048352 4#32 = some d)
    (vecLen : d.store32 1048360 1#32 = some e) :
    Coreutils.f658.n27 host fuel m w 1048352#32 g1
      1048372#32 1048352#32 3#32 1624704#32 4#32 1624716#32 1#32 1624688#32
      1#32 12#32 1624736#32 1#32 48#32 4#32 data =
    Coreutils.f658.n30 host fuel e w 1048352#32 g1
      1048372#32 1048352#32 3#32 1624704#32 4#32 1624716#32 1#32 1624688#32
      1#32 12#32 1624736#32 1#32 48#32 4#32 data := by
  rw [Coreutils.f658.n27.eq]
  simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.reduceAdd, Nat.add_zero,
    optK, dataStore, stringCap, vecPtr, vecCap, vecLen, I32.ofBool, I32.isZero_eq,
    BitVec.reduceBEq, Bool.cond_true, Bool.cond_false]

theorem drops_prior_vec_and_returns {σ : Type} (host : Host σ) (fuel : Nat)
    (m dealloc countOut ret : Mem) (w : World σ) (g1 : BitVec 32) (data capPtr : BitVec 64)
    (freed : Coreutils.f816 host fuel m w 1048352#32 g1 1624704#32 =
      .ok [] ⟨dealloc, [.i32 1048352#32, .i32 g1], w⟩)
    (count : dealloc.load32 1048360 = some 1#32)
    (countStore : dealloc.store32 1048380 1#32 = some countOut)
    (capAndPtr : countOut.load64 1048352 = some capPtr)
    (outStore : countOut.store64 1048372 capPtr = some ret) :
    Coreutils.f658.n30 host fuel m w 1048352#32 g1
      1048372#32 1048352#32 3#32 1624704#32 4#32 1624716#32 1#32 1624688#32
      1#32 12#32 1624736#32 1#32 48#32 4#32 data =
    .ok [] ⟨ret, [.i32 1048368#32, .i32 g1], w⟩ := by
  rw [Coreutils.f658.n30.eq]
  simp only [I32.ofBool, I32.isZero_eq, BitVec.reduceBEq, Bool.cond_true, Bool.cond_false,
    freed, callRetK, decodeTuple, decodeVal, Coreutils.f658.n33.eq,
    BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.reduceAdd, Nat.add_zero,
    count, countStore, capAndPtr, outStore, optK, Coreutils.f658.n5.eq, BitVec.reduceAdd]

#print axioms return_allocation_success
#print axioms one_item_return_stores
#print axioms drops_prior_vec_and_returns
end CatArgvReturnTail
