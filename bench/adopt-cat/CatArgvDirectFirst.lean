import Coreutils
open Wasm2Lean
namespace CatArgvDirectFirst
set_option maxHeartbeats 30000
set_option maxRecDepth 100000
attribute [local irreducible] Coreutils.f813 Coreutils.f658.n4 Coreutils.f658.n6

theorem allocator_return_continues {σ : Type} (host : Host σ) (fuel : Nat)
    (m out : Mem) (w : World σ) (g1 : BitVec 32)
    (h : Coreutils.f813 host fuel m w 1048352#32 g1 4#32 =
      .ok [.i32 1624672#32] ⟨out, [.i32 1048352#32, .i32 g1], w⟩) :
    Coreutils.f658.n3 host fuel m w 1048352#32 g1
      1048372#32 1048352#32 1#32 4#32 4#32
      0#32 0#32 0#32 0#32 0#32 0#32 0#32 0#32 0#32 0#64 =
    Coreutils.f658.n4 host fuel out w 1048352#32 g1
      1048372#32 1048352#32 1#32 4#32 4#32
      1624672#32 1#32 0#32 0#32 0#32 0#32 0#32 0#32 0#32 0#64 := by
  rw [Coreutils.f658.n3.eq, h]
  change (bif I32.isZero (I32.ofBool ((1624672#32) == 0#32)) then _ else _) = _
  rw [show I32.isZero (I32.ofBool ((1624672#32) == 0#32)) = true from by
        simp only [I32.ofBool, I32.isZero_eq, BitVec.reduceBEq, Bool.cond_false], Bool.cond_true]
#print axioms allocator_return_continues
theorem second_return_and_argument_bytes {σ : Type} (host : Host σ) (fuel : Nat)
    (m out args : Mem) (w returned : World σ) (g1 : BitVec 32)
    (h : Coreutils.f813 host fuel m w 1048352#32 g1 4#32 =
      .ok [.i32 1624688#32] ⟨out, [.i32 1048352#32, .i32 g1], w⟩)
    (argv : hostCall host 1 [.i32 1624672#32, .i32 1624688#32]
      ⟨out, [.i32 1048352#32, .i32 g1], w⟩ =
      .ok [.i32 0#32] ⟨args, [.i32 1048352#32, .i32 g1], returned⟩) :
    Coreutils.f658.n4 host fuel m w 1048352#32 g1
      1048372#32 1048352#32 1#32 4#32 4#32
      1624672#32 1#32 0#32 0#32 0#32 0#32 0#32 0#32 0#32 0#64 =
    Coreutils.f658.n9 host fuel args returned 1048352#32 g1
      1048372#32 1048352#32 1#32 4#32 4#32
      1624672#32 1#32 1624688#32 0#32 0#32 0#32 0#32 0#32 0#32 0#64 := by
  rw [Coreutils.f658.n4.eq,
      show BitVec.sle 4#32 4294967295#32 = false from by decide]
  have one (b : Bool) : I32.isZero (I32.ofBool b) = !b := by
    cases b <;> simp only [I32.ofBool, I32.isZero_eq, BitVec.reduceBEq,
      Bool.cond_true, Bool.cond_false, Bool.not_true, Bool.not_false]
  rw [one false, Bool.not_false, Bool.cond_true]
  rw [show ((4#32) == 0#32) = false from by decide, one false, Bool.not_false, Bool.cond_true,
      h]
  change (bif I32.isZero (I32.ofBool ((1624688#32) == 0#32)) then _ else _) = _
  rw [show ((1624688#32) == 0#32) = false from by decide, one false, Bool.not_false,
      Bool.cond_true, argv]
  change (bif I32.isZero (I32.ofBool ((0#32) == 0#32)) then _ else _) = _
  rw [show ((0#32) == 0#32) = true from by decide, one true, Bool.not_true, Bool.cond_false]

#print axioms second_return_and_argument_bytes
end CatArgvDirectFirst
