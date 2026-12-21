import EvenPair
import EvenFinished
import Wasm2Lean.Fuel

open Wasm2Lean
namespace EvenPair

/-- The independently budgeted exact binaries agree when both actual
    runs are non-exhausted. This is not a proof of a universal fuel bound. -/
theorem independent_completed {σ : Type} (h : Host σ) (m : Mem) (w : World σ)
    (g0 g1 n : BitVec 32) (a b : Nat)
    (ha : EvenO1.f5 h a m w g0 g1 n ≠ .oof)
    (hb : EvenO3.f5 h b m w g0 g1 n ≠ .oof) :
    EvenO1.f5 h a m w g0 g1 n = EvenO3.f5 h b m w g0 g1 n :=
  Fuel.equivalent_if_completed h h EvenO1.module EvenO3.module 5 5
    [.i32 n] [.i32 n] ⟨m, [.i32 g0, .i32 g1], w⟩ ⟨m, [.i32 g0, .i32 g1], w⟩
    (identical_fuel h m w g0 g1 n) a b ha hb

/-- Both independently chosen fuel budgets at or above the proved
    input-dependent bound yield the same entire result for the exact builds. -/
theorem independent_sufficient {σ : Type} (h : Host σ) (m : Mem) (w : World σ)
    (g0 g1 n : BitVec 32) (a b : Nat)
    (ha : EvenFinished.bound n ≤ a) (hb : EvenFinished.bound n ≤ b) :
    EvenO1.f5 h a m w g0 g1 n = EvenO3.f5 h b m w g0 g1 n :=
  (Fuel.equivalent_above h h EvenO3.module EvenO1.module 5 5
    [.i32 n] [.i32 n] ⟨m, [.i32 g0, .i32 g1], w⟩ ⟨m, [.i32 g0, .i32 g1], w⟩
    (fun q => (identical_fuel h m w g0 g1 n q).symm)
    (EvenFinished.bound n) b a hb ha
    (EvenFinished.no_exhaustion h m w g0 g1 n (Nat.le_refl _))).symm

theorem no_exhaustion_O1 {σ : Type} (h : Host σ) (m : Mem) (w : World σ)
    (g0 g1 n : BitVec 32) (fuel : Nat) (enough : EvenFinished.bound n ≤ fuel) :
    EvenO1.f5 h fuel m w g0 g1 n ≠ .oof := by
  rw [identical_fuel]
  exact EvenFinished.no_exhaustion h m w g0 g1 n enough

#print axioms independent_completed
#print axioms independent_sufficient
#print axioms no_exhaustion_O1
end EvenPair
