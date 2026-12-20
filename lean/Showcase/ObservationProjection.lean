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

end Wasm2Lean.ProjectionExample
