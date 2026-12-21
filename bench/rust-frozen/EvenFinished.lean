import EvenO3
import EvenArithmetic
open Wasm2Lean EvenArithmetic
namespace EvenFinished

set_option maxRecDepth 4096
set_option maxHeartbeats 180000
attribute [local irreducible] EvenO3.f5 EvenO3.f5.n0 EvenO3.f5.n1 EvenO3.f5.n2
attribute [local irreducible] EvenO3.f5.n3 EvenO3.f5.n4 EvenO3.f5.n5 EvenO3.f5.n6 EvenO3.f5.n7

variable {σ : Type} (host : Host σ) (m : Mem) (w : World σ) (g0 g1 : BitVec 32) (f : Nat)

theorem tail (cap : BitVec 32) :
    ∀ lf r acc i, 0 < r.toNat → r.toNat ≤ lf →
      FRes.isOof (EvenO3.f5.n4 host f lf m w g0 g1 cap r acc i) = false := by
  intro lf
  induction lf with
  | zero => intro r acc i hr fuelOk; omega
  | succ lf ih =>
    intro r acc i hr fuelOk
    let r' := r + 4294967295#32
    let i' := i + 1#32
    let a' := (bif I32.isZero (i &&& 1#32) then i else 0#32) + acc
    let done := EvenO3.f5.n6 host f m w g0 g1 cap r' a' i'
    let next := EvenO3.f5.n4 host f lf m w g0 g1 cap r' a' i'
    let lhs := EvenO3.f5.n4 host f (lf + 1) m w g0 g1 cap r acc i
    have dec : r'.toNat = r.toNat - 1 := minusOne hr
    have eq : lhs = (bif I32.isZero r' then done else next) :=
      EvenO3.f5.n4.eq_succ host f lf m w g0 g1 cap r acc i
    have step : FRes.isOof lhs = FRes.isOof (bif I32.isZero r' then done else next) :=
      congrArg (fun z : FRes σ => FRes.isOof z) eq
    by_cases hz : r' = 0#32
    · have test := (I32.isZero_true_iff _).2 hz
      have chosen : (bif I32.isZero r' then done else next) = done :=
        congrArg (fun c : Bool => bif c then done else next) test
      have exitEq : done = .ok [.i32 a'] ⟨m, [.i32 g0, .i32 g1], w⟩ :=
        (EvenO3.f5.n6.eq host f m w g0 g1 cap r' a' i').trans
          (EvenO3.f5.n7.eq host f m w g0 g1 cap r' a' i')
      exact step.trans (congrArg (fun z : FRes σ => FRes.isOof z) (chosen.trans exitEq))
    · have test := (I32.isZero_false_iff _).2 hz
      have rp : 0 < r'.toNat := by
        apply Nat.pos_of_ne_zero
        intro hn
        exact hz (BitVec.eq_of_toNat_eq (by simpa using hn))
      have chosen : (bif I32.isZero r' then done else next) = next :=
        congrArg (fun c : Bool => bif c then done else next) test
      have smaller : r'.toNat ≤ lf := by omega
      have finished : FRes.isOof next = false := ih r' a' i' rp smaller
      exact step.trans ((congrArg (fun z : FRes σ => FRes.isOof z) chosen).trans finished)

private theorem exit_head (cap r acc i : BitVec 32) (hf : r.toNat ≤ f) :
    FRes.isOof (EvenO3.f5.n5 host f m w g0 g1 cap r acc i) = false := by
  refine (congrArg FRes.isOof (EvenO3.f5.n5.eq host f m w g0 g1 cap r acc i)).trans ?_
  rw [cond_ne]
  by_cases hz : r = 0#32
  · subst r; simp only [bne_self_eq_false, Bool.cond_false, EvenO3.f5.n7.eq, FRes.isOof]
  · have test : (r != 0#32) = true := by simp [hz]
    simp only [test, Bool.cond_true, EvenO3.f5.n2.eq]
    exact tail host m w g0 g1 f cap f r acc i
      (Nat.pos_of_ne_zero (fun h => hz (BitVec.eq_of_toNat_eq (by simpa using h)))) hf

theorem head (cap r : BitVec 32) (hr : r.toNat ≤ f) (hm : cap.toNat % 4 = 0) :
    ∀ lf acc i, i.toNat < cap.toNat → i.toNat % 4 = 0 → (cap.toNat - i.toNat) / 4 ≤ lf →
      FRes.isOof (EvenO3.f5.n3 host f lf m w g0 g1 cap r acc i) = false := by
  intro lf
  induction lf with
  | zero => intro a i h1 h2 h3; omega
  | succ lf ih =>
    intro a i hi hm' enough
    have hcap := cap.isLt
    have nextLe : i.toNat + 4 ≤ cap.toNat := by omega
    have nextNat := plusFour (show i.toNat + 4 < 4294967296 by omega)
    refine (congrArg FRes.isOof (EvenO3.f5.n3.eq_succ host f lf m w g0 g1 cap r a i)).trans ?_
    simp only [cond_eq]
    by_cases eq : cap = i + 4#32
    · have test : (cap == i + 4#32) = true := by simp [eq]
      simp only [test, Bool.cond_true]
      exact exit_head host m w g0 g1 f _ _ _ _ hr
    · have test : (cap == i + 4#32) = false := by simp [eq]
      have ne : cap.toNat ≠ (i + 4#32).toNat := fun h => eq (BitVec.eq_of_toNat_eq h)
      simp only [test, Bool.cond_false]
      exact ih _ _ (by omega) (by omega) (by omega)

/-- One invocation plus enough loop fuel for whichever of the vector
    iterations or scalar remainder is longer. The phases get separate
    copies of the available loop fuel in the reference semantics. -/
def bound (n : BitVec 32) : Nat := max (n.toNat / 4) (n.toNat % 4) + 1

theorem no_exhaustion {fuel : Nat} (n : BitVec 32) (enough : bound n ≤ fuel) :
    EvenO3.f5 host fuel m w g0 g1 n ≠ .oof := by
  have heq : FRes.isOof (EvenO3.f5 host fuel m w g0 g1 n) = false := by
    unfold bound at enough
    cases fuel with
    | zero => omega
    | succ f =>
      have vecBound : n.toNat / 4 ≤ f :=
        Nat.le_trans (Nat.le_max_left _ _) (by omega : max (n.toNat / 4) (n.toNat % 4) ≤ f)
      have remBound : n.toNat % 4 ≤ f :=
        Nat.le_trans (Nat.le_max_right _ _) (by omega : max (n.toNat / 4) (n.toNat % 4) ≤ f)
      rw [EvenO3.f5.eq_succ, EvenO3.f5.n0.eq]
      by_cases nz : n = 0#32
      · simp only [(I32.isZero_true_iff _).2 nz, Bool.cond_true, FRes.isOof]
      · have test := (I32.isZero_false_iff _).2 nz
        simp only [test, Bool.cond_false, EvenO3.f5.n1.eq, cond_count]
        have rem := tailCount n
        have round := roundDown n
        by_cases big : 4 ≤ n.toNat
        · simp only [big, decide_true, Bool.cond_true]
          exact head host m w g0 g1 f _ _ (by omega) (by omega) f 0#32 0#32
            (by change 0 < (n &&& 4294967292#32).toNat; omega) (by decide)
            (by change (n &&& 4294967292#32).toNat / 4 ≤ f; omega)
        · simp only [big, decide_false, Bool.cond_false, EvenO3.f5.n2.eq]
          have pos : 0 < n.toNat := Nat.pos_of_ne_zero
            (fun h => nz (BitVec.eq_of_toNat_eq (by simpa using h)))
          exact tail host m w g0 g1 f n f _ 0#32 0#32 (by omega) (by omega)
  intro hf
  rw [hf] at heq
  contradiction

#print axioms no_exhaustion
end EvenFinished
