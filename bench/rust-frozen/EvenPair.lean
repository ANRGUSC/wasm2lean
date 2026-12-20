import EvenO1
import EvenO3
open Wasm2Lean
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace EvenPair

section
variable {σ : Type} (h : Host σ) (m : Mem) (w : World σ) (g0 g1 : BitVec 32) (f : Nat)

local notation "A4" => EvenO1.f5.n4 h f
local notation "B4" => EvenO3.f5.n4 h f

theorem tail_eq : ∀ lf (i r acc d1 d2 d3 d4 d6 cap : BitVec 32),
    A4 lf m w g0 g1 i d1 d2 d3 d4 r d6 acc =
    B4 lf m w g0 g1 cap r acc i := by
  intro lf
  induction lf with
  | zero => intros; rw [EvenO1.f5.n4.eq_zero, EvenO3.f5.n4.eq_zero]
  | succ lf ih =>
    intro i r acc d1 d2 d3 d4 d6 cap
    let update := (bif I32.isZero (i &&& 1#32) then i else 0#32) + acc
    let r' := r + 4294967295#32
    let i' := i + 1#32
    have doneEq : EvenO1.f5.n6 h f m w g0 g1 i' d1 d2 d3 update r' r' update =
        EvenO3.f5.n6 h f m w g0 g1 cap r' update i' := by
      rw [EvenO1.f5.n6.eq, EvenO3.f5.n6.eq, EvenO1.f5.n7.eq, EvenO3.f5.n7.eq]
    have again := ih i' r' update d1 d2 d3 update r' cap
    have splitEq :=
      (congrArg (fun result => bif I32.isZero r' then result else
        A4 lf m w g0 g1 i' d1 d2 d3 update r' r' update) doneEq).trans
      (congrArg (fun result => bif I32.isZero r' then
        EvenO3.f5.n6 h f m w g0 g1 cap r' update i' else result) again)
    exact (EvenO1.f5.n4.eq_succ h f lf m w g0 g1 i d1 d2 d3 d4 r d6 acc).trans
      (splitEq.trans (EvenO3.f5.n4.eq_succ h f lf m w g0 g1 cap r acc i).symm)

theorem tail_entry (cap r acc i d0 d4 d5 d6 d7 : BitVec 32) :
    EvenO1.f5.n2 h f m w g0 g1 d0 r acc i d4 d5 d6 d7 =
    EvenO3.f5.n2 h f m w g0 g1 cap r acc i := by
  rw [EvenO1.f5.n2.eq, EvenO3.f5.n2.eq]
  exact tail_eq h m w g0 g1 f f i r acc r acc i d4 d6 cap

theorem head_exit (cap r acc i d0 d2 d3 d4 d5 : BitVec 32) :
    EvenO1.f5.n5 h f m w g0 g1 d0 r d2 d3 d4 d5 acc i =
    EvenO3.f5.n5 h f m w g0 g1 cap r acc i := by
  have matchedTail := tail_entry h m w g0 g1 f cap r acc i d0 acc d5 acc i
  have matchedEnd : EvenO1.f5.n7 h f m w g0 g1 d0 r acc i acc d5 acc i =
      EvenO3.f5.n7 h f m w g0 g1 cap r acc i := by rw [EvenO1.f5.n7.eq, EvenO3.f5.n7.eq]
  have splitEq :=
    (congrArg (fun result => bif I32.isZero (I32.ofBool (r == 0#32)) then result else
      EvenO1.f5.n7 h f m w g0 g1 d0 r acc i acc d5 acc i) matchedTail).trans
    (congrArg (fun result => bif I32.isZero (I32.ofBool (r == 0#32)) then
      EvenO3.f5.n2 h f m w g0 g1 cap r acc i else result) matchedEnd)
  exact (EvenO1.f5.n5.eq h f m w g0 g1 d0 r d2 d3 d4 d5 acc i).trans
    (splitEq.trans (EvenO3.f5.n5.eq h f m w g0 g1 cap r acc i).symm)

theorem head_eq : ∀ lf (cap r acc i d2 d3 d6 d7 : BitVec 32),
    EvenO1.f5.n3 h f lf m w g0 g1 i r d2 d3 cap acc d6 d7 =
    EvenO3.f5.n3 h f lf m w g0 g1 cap r acc i := by
  intro lf
  induction lf with
  | zero => intros; rw [EvenO1.f5.n3.eq_zero, EvenO3.f5.n3.eq_zero]
  | succ lf ih =>
    intro cap r acc i d2 d3 d6 d7
    let add := i + (i + acc) + 2#32
    let i' := i + 4#32
    have matchedExit := head_exit h m w g0 g1 f cap r add i' i' d2 d3 cap add
    have matchedNext := ih cap r add i' d2 d3 add i'
    let cond := I32.isZero (I32.ofBool (cap != i'))
    have splitEq :=
      (congrArg (fun result => bif cond then result else
        EvenO1.f5.n3 h f lf m w g0 g1 i' r d2 d3 cap add add i') matchedExit).trans
      (congrArg (fun result => bif cond then EvenO3.f5.n5 h f m w g0 g1 cap r add i'
        else result) matchedNext)
    exact (EvenO1.f5.n3.eq_succ h f lf m w g0 g1 i r d2 d3 cap acc d6 d7).trans
      (splitEq.trans (EvenO3.f5.n3.eq_succ h f lf m w g0 g1 cap r acc i).symm)

end

/-- This synchronized proof covers both compiler-generated loops, their
    control transfer, and all values of the input, globals, and memory. -/
theorem identical_fuel {σ : Type} (h : Host σ) (m : Mem) (w : World σ)
    (g0 g1 n : BitVec 32) (fuel : Nat) :
    EvenO1.f5 h fuel m w g0 g1 n = EvenO3.f5 h fuel m w g0 g1 n := by
  cases fuel with
  | zero => rw [EvenO1.f5.eq_zero, EvenO3.f5.eq_zero]
  | succ f =>
    rw [EvenO1.f5.eq_succ, EvenO3.f5.eq_succ, EvenO1.f5.n0.eq, EvenO3.f5.n0.eq]
    have fast := head_eq h m w g0 g1 f f
      (n &&& 4294967292#32) (n &&& 3#32) 0#32 0#32 0#32 0#32 0#32 0#32
    have slow := tail_entry h m w g0 g1 f n (n &&& 3#32) 0#32 0#32 n 0#32 0#32 0#32 0#32
    have normalized : EvenO1.f5.n1 h f m w g0 g1 n 0#32 0#32 0#32 0#32 0#32 0#32 0#32 =
        EvenO3.f5.n1 h f m w g0 g1 n 0#32 0#32 0#32 := by
      rw [EvenO1.f5.n1.eq, EvenO3.f5.n1.eq, fast, slow]
    rw [normalized]

#print axioms identical_fuel
end EvenPair
