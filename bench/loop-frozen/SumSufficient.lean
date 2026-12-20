import SumProof
import SignedLoopRank
open Wasm2Lean
namespace SumSufficient
open SignedLoopRank

private def step {σ : Type} (w : World σ) (m : Mem) (p n : BitVec 32) :
    BitVec 32 × BitVec 32 → LoopSimulation.Action (BitVec 32 × BitVec 32) (FRes σ)
  | (acc, i) =>
    if i.slt n then
      match m.load32 ((p + I32.shl i 2#32).toNat+0) with
      | none => .done (.trap ⟨m, [], w⟩)
      | some value => .next (acc+value, i+1#32)
    else .done (.ok [.i32 acc] ⟨m, [], w⟩)

private theorem exactLoop {σ : Type} (host : Host σ) (w : World σ) (f : Nat)
    (m : Mem) (p n : BitVec 32) :
    ∀ lf acc i, SumO0.f0.n1 host f lf m w p n acc i =
      (LoopSimulation.run (step w m p n) lf (acc, i)).getD .oof := by
  intro lf
  induction lf with
  | zero => intro acc i; exact SumO0.f0.n1.eq_zero host f m w p n acc i
  | succ lf ih =>
    intro acc i
    refine (SumO0.f0.n1.eq_succ host f lf m w p n acc i).trans ?_
    rw [branch]
    cases ht : i.slt n with
    | false => simpa only [ht, Bool.not_false, Bool.cond_true, step, LoopSimulation.run,
        ite_false, Bool.false_eq_true, Option.getD_some] using
        (SumO0.f0.n2.eq host f lf m w p n acc i).trans (SumO0.f0.n3.eq host f m w p n acc i)
    | true =>
      simp only [ht, Bool.not_true, Bool.cond_false, step, LoopSimulation.run, ite_true]
      cases hm : m.load32 ((p + I32.shl i 2#32).toNat+0) with
      | none => rfl
      | some value => exact ih (acc+value) (i+1#32)

private theorem boundedRun {σ : Type} (w : World σ) (m : Mem) (p n : BitVec 32) :
    ∀ fuel acc i, rank n i < fuel →
      ∃ res, LoopSimulation.run (step w m p n) fuel (acc, i) = some res ∧ res ≠ .oof := by
  intro fuel
  induction fuel with
  | zero => intro acc i lt; omega
  | succ fuel ih =>
    intro acc i lt
    rw [LoopSimulation.run]
    by_cases hs : i.slt n = true
    · simp only [step, hs, ite_true]
      cases hm : m.load32 ((p+I32.shl i 2#32).toNat+0) with
      | none => exact ⟨.trap ⟨m, [], w⟩, rfl, by intro bad; cases bad⟩
      | some value =>
        have rank_lt := rank_down n i hs
        exact ih (acc+value) (i+1#32) (by omega)
    · have hfalse : i.slt n = false := by cases ht : i.slt n <;> simp_all
      simp only [step, hfalse, Bool.false_eq_true, ite_false]
      exact ⟨.ok [.i32 acc] ⟨m, [], w⟩, rfl, by intro bad; cases bad⟩

/-- Independent sufficiently large budgets agree on the non-exhausted
    result, including matching memory and any infeasible-address trap. -/
theorem sum_independent_fuel {σ : Type} (host : Host σ) (w : World σ)
    (m : Mem) (p n : BitVec 32) (extraA extraB : Nat) :
    ∃ res : FRes σ, res ≠ .oof ∧
      SumO0.f0 host ((n.toInt.toNat+1)+extraA+1) m w p n = res ∧
      SumO3.f1 host ((n.toInt.toNat+1)+extraB+1) m w p n = res := by
  let guardBudget := n.toInt.toNat + 1
  have enough : rank n 0#32 < guardBudget := by simp [rank, guardBudget]
  obtain ⟨r, measured, not_oof⟩ := boundedRun w m p n guardBudget 0#32 0#32 enough
  have general : ∀ extra, SumO0.f0 host (guardBudget+extra+1) m w p n = r := by
    intro extra
    rw [SumO0.f0.eq_succ, SumO0.f0.n0.eq, exactLoop]
    rw [LoopSimulation.persists _ _ _ _ _ measured]
    rfl
  exact ⟨r, not_oof, general extraA,
    (SumProof.sum_same_fuel host w m p n _).symm.trans (general extraB)⟩

#print axioms sum_independent_fuel

end SumSufficient
