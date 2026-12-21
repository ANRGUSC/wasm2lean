import FillO0
import FillO3
open Wasm2Lean
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

namespace FillProof

private theorem lockstep {σ : Type} (host : Host σ) (w : World σ) (f : Nat) :
    ∀ lf m p n v i,
      FillO0.f1.n1 host f lf m w p n v i = FillO3.f3.n1 host f lf m w p n v i := by
  intro lf
  induction lf with
  | zero =>
    intro m p n v i
    exact (FillO0.f1.n1.eq_zero host f m w p n v i).trans
      (FillO3.f3.n1.eq_zero host f m w p n v i).symm
  | succ lf ih =>
    intro m p n v i
    have retEq : FillO0.f1.n2 host f lf m w p n v i = FillO3.f3.n2 host f lf m w p n v i :=
      (FillO0.f1.n2.eq host f lf m w p n v i).trans
        ((FillO0.f1.n3.eq host f m w p n v i).trans
          ((FillO3.f3.n3.eq host f m w p n v i).symm.trans
            (FillO3.f3.n2.eq host f lf m w p n v i).symm))
    let nextA := fun m' : Mem => FillO0.f1.n1 host f lf m' w p n v (i+1#32)
    let nextB := fun m' : Mem => FillO3.f3.n1 host f lf m' w p n v (i+1#32)
    have nextEq : nextA = nextB := funext fun m' => ih m' p n v (i+1#32)
    let cond := I32.isZero (I32.ofBool (BitVec.slt i n))
    let stored := m.store32 ((p + I32.shl i 2#32).toNat+0) (v+i)
    let trap := FRes.trap ⟨m, [], w⟩
    have stepEq :
        (bif cond then FillO0.f1.n2 host f lf m w p n v i else optK stored nextA trap) =
        (bif cond then FillO3.f3.n2 host f lf m w p n v i else optK stored nextB trap) :=
      (congrArg (fun res => bif cond then res else optK stored nextA trap) retEq).trans
        (congrArg (fun next => bif cond then FillO3.f3.n2 host f lf m w p n v i
                             else optK stored next trap) nextEq)
    exact (FillO0.f1.n1.eq_succ host f lf m w p n v i).trans
      (stepEq.trans (FillO3.f3.n1.eq_succ host f lf m w p n v i).symm)

/-- Exact frozen development pair. Complete result equality at common fuel,
    including in-bounds stores, traps and memory left behind by a trap. -/
theorem fillInc_same_fuel {σ : Type} (host : Host σ) (w : World σ) (m : Mem)
    (p n v : BitVec 32) (fuel : Nat) :
    FillO0.f1 host fuel m w p n v = FillO3.f3 host fuel m w p n v := by
  cases fuel with
  | zero => rw [FillO0.f1.eq_zero, FillO3.f3.eq_zero]
  | succ f =>
    rw [FillO0.f1.eq_succ, FillO3.f3.eq_succ, FillO0.f1.n0.eq, FillO3.f3.n0.eq]
    exact lockstep host w f f m p n v 0#32

#print axioms fillInc_same_fuel

end FillProof
