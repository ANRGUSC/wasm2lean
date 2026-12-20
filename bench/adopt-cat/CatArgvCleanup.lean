import Coreutils
open Wasm2Lean
namespace CatArgvCleanup
set_option linter.all false
set_option maxHeartbeats 35000
attribute [local irreducible] Coreutils.f816 Coreutils.f658.n19

/-- The actual one-string construction releases the original pointer-array
and raw string allocations before entering the return-vector phase. -/
theorem releases_temporary_argv {σ : Type} (host : Host σ) (fuel : Nat)
    (m m1 m2 : Mem) (w : World σ) (g1 : BitVec 32)
    (freePtr : Coreutils.f816 host fuel m w 1048352#32 g1 1624672#32 =
      .ok [] ⟨m1, [.i32 1048352#32, .i32 g1], w⟩)
    (vec : m1.load32 1048356 = some 1624704#32)
    (cap : m1.load32 1048352 = some 1#32)
    (freeRaw : Coreutils.f816 host fuel m1 w 1048352#32 g1 1624688#32 =
      .ok [] ⟨m2, [.i32 1048352#32, .i32 g1], w⟩) :
    Coreutils.f658.n14 host fuel m w 1048352#32 g1
      1048372#32 1048352#32 3#32 0#32 4#32 1624672#32 1#32 1624688#32
      1#32 20#32 1624704#32 1624676#32 1624720#32 1624712#32 0#64 =
    Coreutils.f658.n19 host fuel m2 w 1048352#32 g1
      1048372#32 1048352#32 3#32 1624704#32 4#32 1624672#32 1#32 1624688#32
      1#32 20#32 1624704#32 1#32 1624720#32 1624712#32 0#64 := by
  rw [Coreutils.f658.n14.eq]
  simp only [I32.ofBool, I32.isZero_eq, BitVec.reduceBEq, Bool.cond_false, Bool.cond_true,
    freePtr, callRetK, decodeTuple, decodeVal, Coreutils.f658.n16.eq,
    BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.add_zero, Nat.reduceAdd,
    vec, cap, optK, freeRaw]

#print axioms releases_temporary_argv
/-- A live String enters the return-vector copy instead of the empty/sentinel path. -/
theorem live_string_selects_return_vector {σ : Type} (host : Host σ) (fuel : Nat)
    (m : Mem) (w : World σ) (g1 : BitVec 32)
    (cap : m.load32 1624704 = some 3#32) :
    Coreutils.f658.n19 host fuel m w 1048352#32 g1
      1048372#32 1048352#32 3#32 1624704#32 4#32 1624672#32 1#32 1624688#32
      1#32 20#32 1624704#32 1#32 1624720#32 1624712#32 0#64 =
    Coreutils.f658.n22 host fuel m w 1048352#32 g1
      1048372#32 1048352#32 3#32 1624704#32 4#32 1624716#32 1#32 1624688#32
      1#32 12#32 1624704#32 1#32 1624720#32 1624712#32 0#64 := by
  have one (b : Bool) : I32.isZero (I32.ofBool b) = !b := by
    cases b <;> simp only [I32.ofBool, I32.isZero_eq, BitVec.reduceBEq,
      Bool.cond_true, Bool.cond_false, Bool.not_true, Bool.not_false]
  rw [Coreutils.f658.n19.eq, show ((1#32) == 4294967295#32) = false from by decide,
      one false, Bool.not_false, Bool.cond_true]
  rw [show ((1#32) == 0#32) = false from by decide,
      one false, Bool.not_false, Bool.cond_true]
  rw [show (1624704#32).toNat + 0 = 1624704 from by decide, cap]
  change (bif I32.isZero (I32.ofBool ((3#32) != 4294967295#32)) then _ else _) = _
  rw [show ((3#32) != 4294967295#32) = true from by decide,
      one true, Bool.not_true, Bool.cond_false]
  rfl

#print axioms live_string_selects_return_vector
/-- The copied one-element vector is reallocated at Rust's minimum capacity, four Strings. -/
theorem return_vector_requests_48 {σ : Type} (host : Host σ) (fuel : Nat)
    (m : Mem) (w : World σ) (g1 : BitVec 32) (data : BitVec 64)
    (loaded : m.load64 1624708 = some data) :
    Coreutils.f658.n22 host fuel m w 1048352#32 g1
      1048372#32 1048352#32 3#32 1624704#32 4#32 1624716#32 1#32 1624688#32
      1#32 12#32 1624704#32 1#32 1624720#32 1624712#32 0#64 =
    Coreutils.f658.n26 host fuel m w 1048352#32 g1
      1048372#32 1048352#32 3#32 1624704#32 4#32 1624716#32 1#32 1624688#32
      1#32 12#32 1624704#32 1#32 48#32 4#32 data := by
  rw [Coreutils.f658.n22.eq]
  simp only [I32.ofBool, I32.isZero_eq, BitVec.reduceBEq, Bool.cond_false, Bool.cond_true,
    BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.add_zero, Nat.reduceAdd,
    BitVec.reduceMul, BitVec.reduceAdd, loaded, optK,
    show (0#32 / 12#32) = 0#32 from by decide,
    show BitVec.ule 2147483629#32 0#32 = false from by decide,
    show BitVec.ult 3#32 0#32 = false from by decide]

#print axioms return_vector_requests_48
end CatArgvCleanup
