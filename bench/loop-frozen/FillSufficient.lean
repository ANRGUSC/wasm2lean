import FillProof
open Wasm2Lean
namespace FillSufficient

private def rank (n i : BitVec 32) : Nat := (n.toInt - i.toInt).toNat

private theorem rank_down (n i : BitVec 32) (h : i.slt n = true) :
    rank n (i + 1#32) < rank n i := by
  have lt : i.toInt < n.toInt := BitVec.slt_iff_toInt_lt.mp h
  have upper : n.toInt < 2147483648 := BitVec.toInt_lt
  have low : -2147483648 ≤ i.toInt := by
    have bound := BitVec.le_toInt (x := i)
    exact bound
  have inc : (i + 1#32).toInt = i.toInt + 1 := by
    rw [BitVec.toInt_add]
    change (i.toInt + 1).bmod 4294967296 = i.toInt + 1
    apply Int.bmod_eq_of_le <;> omega
  unfold rank
  rw [inc]
  omega

private def step {σ : Type} (w : World σ) (p n v : BitVec 32) :
    Mem × BitVec 32 → LoopSimulation.Action (Mem × BitVec 32) (FRes σ)
  | (m, i) =>
    if i.slt n then
      match m.store32 ((p + I32.shl i 2#32).toNat+0) (v+i) with
      | none => .done (.trap ⟨m, [], w⟩)
      | some m' => .next (m', i+1#32)
    else .done (.ok [] ⟨m, [], w⟩)

private theorem branch (b : Bool) : I32.isZero (I32.ofBool b) = !b := by
  cases b <;> simp [I32.isZero, I32.ofBool, sealv_eq]

private theorem exactLoop {σ : Type} (host : Host σ) (w : World σ) (f : Nat)
    (p n v : BitVec 32) :
    ∀ lf m i, FillO0.f1.n1 host f lf m w p n v i =
      (LoopSimulation.run (step w p n v) lf (m, i)).getD .oof := by
  intro lf
  induction lf with
  | zero => intro m i; exact FillO0.f1.n1.eq_zero host f m w p n v i
  | succ lf ih =>
    intro m i
    refine (FillO0.f1.n1.eq_succ host f lf m w p n v i).trans ?_
    rw [branch]
    cases ht : i.slt n with
    | false => simpa only [ht, Bool.not_false, Bool.cond_true, step, LoopSimulation.run,
        ite_false, Bool.false_eq_true, Option.getD_some] using
        (FillO0.f1.n2.eq host f lf m w p n v i).trans (FillO0.f1.n3.eq host f m w p n v i)
    | true =>
      simp only [ht, Bool.not_true, Bool.cond_false, step, LoopSimulation.run, ite_true]
      cases sm : m.store32 ((p + I32.shl i 2#32).toNat+0) (v+i) with
      | none => rfl
      | some m' => exact ih m' (i+1#32)

private theorem boundedRun {σ : Type} (w : World σ) (p n v : BitVec 32) :
    ∀ fuel m i, rank n i < fuel →
      ∃ res, LoopSimulation.run (step w p n v) fuel (m, i) = some res ∧ res ≠ .oof := by
  intro fuel
  induction fuel with
  | zero => intro m i lt; omega
  | succ fuel ih =>
    intro m i lt
    rw [LoopSimulation.run]
    by_cases hs : i.slt n = true
    · simp only [step, hs, ite_true]
      cases hm : m.store32 ((p+I32.shl i 2#32).toNat+0) (v+i) with
      | none => exact ⟨.trap ⟨m, [], w⟩, rfl, by intro bad; cases bad⟩
      | some m' =>
        have rank_lt := rank_down n i hs
        exact ih m' (i+1#32) (by omega)
    · have hfalse : i.slt n = false := by cases ht : i.slt n <;> simp_all
      simp only [step, hfalse, Bool.false_eq_true, ite_false]
      exact ⟨.ok [] ⟨m, [], w⟩, rfl, by intro bad; cases bad⟩

/-- A signed loop rank gives independent sufficient fuel and rules out fuel
    exhaustion. Any trap still preserves the same whole memory on both builds. -/
theorem fillInc_independent_fuel {σ : Type} (host : Host σ) (w : World σ)
    (m : Mem) (p n v : BitVec 32) (extraA extraB : Nat) :
    ∃ res : FRes σ, res ≠ .oof ∧
      FillO0.f1 host ((n.toInt.toNat+1)+extraA+1) m w p n v = res ∧
      FillO3.f3 host ((n.toInt.toNat+1)+extraB+1) m w p n v = res := by
  let guardBudget := n.toInt.toNat + 1
  have enough : rank n 0#32 < guardBudget := by simp [rank, guardBudget]
  obtain ⟨r, measured, not_oof⟩ := boundedRun w p n v guardBudget m 0#32 enough
  have general : ∀ extra, FillO0.f1 host (guardBudget+extra+1) m w p n v = r := by
    intro extra
    rw [FillO0.f1.eq_succ, FillO0.f1.n0.eq, exactLoop]
    rw [LoopSimulation.persists _ _ _ _ _ measured]
    rfl
  exact ⟨r, not_oof, general extraA,
    (FillProof.fillInc_same_fuel host w m p n v _).symm.trans (general extraB)⟩

#print axioms fillInc_independent_fuel

end FillSufficient
