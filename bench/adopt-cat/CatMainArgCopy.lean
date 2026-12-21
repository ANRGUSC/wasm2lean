import Coreutils
open Wasm2Lean
namespace CatMainArgCopy
set_option maxHeartbeats 35000
attribute [local irreducible] Coreutils.f813 Coreutils.f99.n5 Coreutils.f99.n6

/-- f99 makes its own copy of the actual three-byte command name before
selecting the linked applet. The allocation and bounded copy are explicit. -/
theorem main_copies_argv0 {σ : Type} (host : Host σ) (fuel : Nat)
    (m allocated copied : Mem) (w : World σ) (g1 dst : BitVec 32)
    (nonzero : dst ≠ 0#32)
    (src : m.load32 1624740 = some 1624720#32)
    (alloc : Coreutils.f813 host fuel m w 1048384#32 g1 3#32 =
      .ok [.i32 dst] ⟨allocated, [.i32 1048384#32, .i32 g1], w⟩)
    (copy : allocated.copy dst.toNat 1624720 3 = some copied) :
    Coreutils.f99.n3 host fuel m w 1048384#32 g1 1048384#32
      1#32 1624736#32 3#32 0#32 0#32 0#32 0#32 0#32 0#32 0#32 0#32 0#32 0#64 =
    Coreutils.f99.n6 host fuel copied w 1048384#32 g1 1048384#32
      1#32 1624736#32 3#32 dst 1624720#32 0#32 0#32 0#32 0#32 0#32 0#32 0#32 0#64 := by
  have nz : (dst == 0#32) = false := beq_eq_false_iff_ne.mpr nonzero
  have one (b : Bool) : I32.isZero (I32.ofBool b) = !b := by
    cases b <;> simp only [I32.ofBool, I32.isZero_eq, BitVec.reduceBEq,
      Bool.cond_true, Bool.cond_false, Bool.not_true, Bool.not_false]
  rw [Coreutils.f99.n3.eq, show (1624736#32 + 4#32).toNat + 0 = 1624740 from by decide,
      src]
  simp only [optK]
  change callRetK [.i32] [.i32,.i32] (Coreutils.f813 host fuel m w 1048384#32 g1 3#32) _ _ _ _ _ _ = _
  rw [alloc]
  change (bif I32.isZero (I32.ofBool (dst == 0#32)) then _ else _) = _
  rw [nz, one false, Bool.not_false, Bool.cond_true,
      show ((3#32) == 0#32) = false from by decide, one false, Bool.not_false, Bool.cond_true]
  rw [show (1624720#32).toNat = 1624720 from by decide,
      show (3#32).toNat = 3 from by decide, copy]

#print axioms main_copies_argv0
end CatMainArgCopy
