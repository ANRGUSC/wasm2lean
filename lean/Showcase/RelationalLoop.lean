/- Two loop bodies use different accumulator representations.  The proof is
   parametric over the initial counter and budget, not a finite sample. -/
import Wasm2Lean.LoopSimulation

namespace Wasm2Lean.RelationalLoopExample
open LoopSimulation

def stepA (s : Nat × Nat) : Action (Nat × Nat) Nat :=
  if s.1 = 0 then .done s.2 else .next (s.1-1, s.2+2)

def stepB (s : Nat × Nat) : Action (Nat × Nat) Nat :=
  if s.1 = 0 then .done (2*s.2) else .next (s.1-1, s.2+1)

def invariant (a b : Nat × Nat) : Prop := a.1 = b.1 ∧ a.2 = 2*b.2

theorem body_ok (a b : Nat × Nat) (h : invariant a b) :
    StepRel invariant Eq (stepA a) (stepB b) := by
  obtain ⟨hn, ha⟩ := h
  by_cases h0 : b.1 = 0
  · simp only [stepA, stepB, hn, h0, if_true]
    exact .done ha
  · simp only [stepA, stepB, hn, h0, if_false]
    apply StepRel.next
    constructor
    · simp [hn]
    · simp only [Prod.snd]
      omega

theorem results (fuel n : Nat) :
    ResultRel Eq (run stepA fuel (n, 0)) (run stepB fuel (n, 0)) :=
  run_synchronous stepA stepB invariant Eq body_ok fuel _ _ (by simp [invariant])

#print axioms results

end Wasm2Lean.RelationalLoopExample
