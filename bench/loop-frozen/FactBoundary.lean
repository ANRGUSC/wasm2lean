import AsloopsO0
open Wasm2Lean
namespace FactBoundary

private theorem signedMaxGuard (i : BitVec 32) : BitVec.sle i 2147483647#32 = true := by
  apply BitVec.sle_iff_toInt_le.mpr
  have upper : i.toInt < 2147483648 := BitVec.toInt_lt
  change i.toInt ≤ 2147483647
  omega

private theorem spins {σ : Type} (host : Host σ) (m : Mem) (w : World σ) (f : Nat) :
    ∀ lf (acc : BitVec 64) (i : BitVec 32),
      AsloopsO0.f1.n1 host f lf m w 2147483647#32 acc i = .oof := by
  intro lf
  induction lf with
  | zero => exact AsloopsO0.f1.n1.eq_zero host f m w 2147483647#32
  | succ lf ih =>
    intro a i
    refine (AsloopsO0.f1.n1.eq_succ host f lf m w 2147483647#32 a i).trans ?_
    simp only [signedMaxGuard, I32.isZero_ofBool, Bool.not_true, Bool.cond_false]
    exact ih _ _

/-- At the signed maximum the exact frozen unit-increment loop has a
    true guard on every representable signed counter value. There is no
    adequate fuel budget at this input; the rank premise is substantive. -/
theorem cannot_claim_unconditional_completion {σ : Type} (host : Host σ)
    (m : Mem) (w : World σ) (fuel : Nat) :
    AsloopsO0.f1 host fuel m w 2147483647#32 = .oof := by
  cases fuel with
  | zero => exact AsloopsO0.f1.eq_zero host m w 2147483647#32
  | succ f =>
    simp only [AsloopsO0.f1.eq_succ, AsloopsO0.f1.n0.eq]
    exact spins host m w f f 1#64 2#32

#print axioms cannot_claim_unconditional_completion
private theorem sumSpins {σ : Type} (host : Host σ) (m : Mem) (w : World σ) (f : Nat) :
    ∀ lf (acc i : BitVec 32),
      AsloopsO0.f0.n1 host f lf m w 2147483647#32 acc i = .oof := by
  intro lf
  induction lf with
  | zero => exact AsloopsO0.f0.n1.eq_zero host f m w 2147483647#32
  | succ lf ih =>
    intro a i
    refine (AsloopsO0.f0.n1.eq_succ host f lf m w 2147483647#32 a i).trans ?_
    simp only [signedMaxGuard, I32.isZero_ofBool, Bool.not_true, Bool.cond_false]
    exact ih _ _

/-- sumTo also has an inclusive guard at signed maximum. The proof
    covers every possible accumulated word, including after overflow. -/
theorem sumTo_exhausts {σ : Type} (host : Host σ)
    (m : Mem) (w : World σ) (fuel : Nat) :
    AsloopsO0.f0 host fuel m w 2147483647#32 = .oof := by
  cases fuel with
  | zero => exact AsloopsO0.f0.eq_zero host m w 2147483647#32
  | succ f =>
    simp only [AsloopsO0.f0.eq_succ, AsloopsO0.f0.n0.eq]
    exact sumSpins host m w f f 0#32 1#32

#print axioms sumTo_exhausts
end FactBoundary
