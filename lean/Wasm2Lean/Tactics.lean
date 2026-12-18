import Lean
/-
  `kernel_rfl` closes `a = b` with `Eq.refl a` *without* asking the elaborator's
  unifier; the Lean kernel alone decides definitional equality when the
  declaration is added.  Every lifted equation and the decode certificate use it.
-/
namespace Wasm2Lean
open Lean Elab Tactic Meta

elab "kernel_rfl" : tactic => do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let some (ty, lhs, _) := t.eq? | throwError "kernel_rfl: goal is not an equality"
  let u ← getLevel ty
  g.assign (mkApp2 (mkConst ``Eq.refl [u]) ty lhs)

end Wasm2Lean
