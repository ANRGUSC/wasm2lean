import Wasm2Lean.Props

namespace Wasm2Lean.ProjectionExample

theorem closed.holds {σ : Type} (result : FRes σ) :
    result.state 0 0 [] [] = result.state 0 0 [] [] := rfl

w2l_project_obs closed as closedObs

example {σ : Type} (result : FRes σ) : result.obs = result.obs := closedObs result

theorem conditional.holds {σ : Type} (a b : FRes σ)
    (stateEvidence : a.state 0 0 [] [] = b.state 0 0 [] []) :
    a.state 0 0 [] [] = b.state 0 0 [] [] := stateEvidence

w2l_project_obs conditional as conditionalObs

example {σ : Type} (a b : FRes σ)
    (stateEvidence : a.state 0 0 [] [] = b.state 0 0 [] []) :
    a.obs = b.obs := conditionalObs a b stateEvidence

w2l_project_obs missingSource as missingObs

open Lean Elab Command in
run_cmd do
  if (← getEnv).contains ``Wasm2Lean.ProjectionExample.closedObs &&
      (← getEnv).contains `Wasm2Lean.ProjectionExample.missingObs then
    throwError "a missing source must not generate a projection"

example {σ : Type} (_a _b : FRes σ) : True := by
  fail_if_success have h : _a.obs = _b.obs := conditionalObs _a _b
  trivial

-- Use the same tuple reducibility as generated summaries. The call simplifier
-- must consume both tags while preserving the exact bits, including NaNs.
section
set_option allowUnsafeReducibility true in
attribute [local reducible] Wasm2Lean.Tuple Wasm2Lean.ValType.denote

theorem float_return_bits (x : BitVec 32) (y : BitVec 64) :
    decodeTuple [.f32, .f64] [.f32 x, .f64 y] = some (x, y, ()) := by
  simp only [w2l_call]

example (x : BitVec 32) : decodeVal .i32 (.f32 x) = none := rfl
example (x : BitVec 64) : decodeVal .i64 (.f64 x) = none := rfl
#print axioms float_return_bits
end

end Wasm2Lean.ProjectionExample
