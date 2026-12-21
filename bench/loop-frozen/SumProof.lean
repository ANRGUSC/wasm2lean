import SumO0
import SumO3
open Wasm2Lean
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

namespace SumProof

private theorem lockstep {σ : Type} (host : Host σ) (w : World σ) (f : Nat) :
    ∀ lf m p n acc i,
      SumO0.f0.n1 host f lf m w p n acc i = SumO3.f1.n1 host f lf m w p n i acc := by
  intro lf
  induction lf with
  | zero =>
    intro m p n acc i
    exact (SumO0.f0.n1.eq_zero host f m w p n acc i).trans
      (SumO3.f1.n1.eq_zero host f m w p n i acc).symm
  | succ lf ih =>
    intro m p n acc i
    have retEq : SumO0.f0.n2 host f lf m w p n acc i = SumO3.f1.n2 host f lf m w p n i acc :=
      (SumO0.f0.n2.eq host f lf m w p n acc i).trans
        ((SumO0.f0.n3.eq host f m w p n acc i).trans
          ((SumO3.f1.n3.eq host f m w p n i acc).symm.trans
            (SumO3.f1.n2.eq host f lf m w p n i acc).symm))
    let nextA := fun x : BitVec 32 => SumO0.f0.n1 host f lf m w p n (acc+x) (i+1#32)
    let nextB := fun x : BitVec 32 => SumO3.f1.n1 host f lf m w p n (i+1#32) (acc+x)
    have nextEq : nextA = nextB := funext fun x => ih m p n (acc+x) (i+1#32)
    let cond := I32.isZero (I32.ofBool (BitVec.slt i n))
    let load := m.load32 ((p + I32.shl i 2#32).toNat+0)
    let trap := FRes.trap ⟨m, [], w⟩
    have stepEq :
        (bif cond then SumO0.f0.n2 host f lf m w p n acc i else optK load nextA trap) =
        (bif cond then SumO3.f1.n2 host f lf m w p n i acc else optK load nextB trap) :=
      (congrArg (fun res => bif cond then res else optK load nextA trap) retEq).trans
        (congrArg (fun next => bif cond then SumO3.f1.n2 host f lf m w p n i acc
                             else optK load next trap) nextEq)
    exact (SumO0.f0.n1.eq_succ host f lf m w p n acc i).trans
      (stepEq.trans (SumO3.f1.n1.eq_succ host f lf m w p n i acc).symm)

/-- Whole-result equality even though O3 swaps the counter and the accumulator
    locals of the O0 loop. The proof includes an out-of-bounds load. -/
theorem sum_same_fuel {σ : Type} (host : Host σ) (w : World σ) (m : Mem)
    (p n : BitVec 32) (fuel : Nat) :
    SumO0.f0 host fuel m w p n = SumO3.f1 host fuel m w p n := by
  cases fuel with
  | zero => rw [SumO0.f0.eq_zero, SumO3.f1.eq_zero]
  | succ f =>
    rw [SumO0.f0.eq_succ, SumO3.f1.eq_succ, SumO0.f0.n0.eq, SumO3.f1.n0.eq]
    exact lockstep host w f f m p n 0#32 0#32

#print axioms sum_same_fuel

end SumProof
