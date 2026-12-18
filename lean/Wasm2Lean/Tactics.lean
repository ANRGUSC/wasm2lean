import Lean
/-
  `kernel_rfl` closes `a = b` with `Eq.refl a` *without* asking the elaborator's
  unifier; the Lean kernel alone decides definitional equality when the
  declaration is added.  Every lifted equation and the decode certificate use it.
-/
namespace Wasm2Lean
open Lean Elab Tactic Meta

/-- `kernel_rfl` closes `lhs = rhs` by `Eq.refl lhs'`, where `lhs'` is `lhs` with its
    head constant unfolded once.  The elaborator's unifier is not consulted: the
    kernel alone decides the definitional equality when the declaration is added. -/
elab "kernel_rfl" : tactic => do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let some (ty, lhs, _) := t.eq? | throwError "kernel_rfl: goal is not an equality"
  let u ← getLevel ty
  let lhs' ← do
    match lhs.getAppFn with
    | .const n ls =>
      match (← getEnv).find? n with
      | some (.defnInfo d) =>
        pure ((d.value.instantiateLevelParams d.levelParams ls).beta lhs.getAppArgs)
      | _ => pure lhs
    | _ => pure lhs
  g.assign (mkApp2 (mkConst ``Eq.refl [u]) ty lhs')

open Lean.Elab.Command in
/-- `defnode f (x : A) ... : T := v` — a definition whose kernel reducibility hint is
    `opaque`: the kernel unfolds it only when the other side of a definitional
    equality cannot be unfolded.  Lifted program points are declared this way so
    that checking an equation runs the semantics on its left-hand side first and
    opens the node calls on the right-hand side last.  (Hints steer the kernel's
    unfolding order only; they have no logical content.) -/
elab "defnode " id:ident bs:bracketedBinder* " : " ty:term " := " val:term : command => do
  let ns ← getCurrNamespace
  liftTermElabM do
    Term.elabBinders bs fun xs => do
      let ty ← Term.elabType ty
      let v ← Term.elabTermEnsuringType val ty
      Term.synthesizeSyntheticMVarsNoPostponing
      let v ← instantiateMVars (← mkLambdaFVars xs v)
      let t ← instantiateMVars (← mkForallFVars xs ty)
      addDecl (.defnDecl { name := ns ++ id.getId, levelParams := [], type := t, value := v,
                           hints := .opaque, safety := .safe })

end Wasm2Lean

namespace Wasm2Lean
open Lean Elab Command

/-- `#w2l_audit Ns` — union of the axioms used by every theorem of namespace `Ns`
    declared in the current file; the decode certificate `Ns.decode_eq` is reported
    separately.  The benchmark requires the equations to stay within Lean's three
    standard axioms (no `sorryAx`, no compiler trust). -/
elab "#w2l_audit " ns:ident : command => do
  let env ← getEnv
  let nsName := ns.getId
  let mut axs : NameSet := {}
  let mut daxs : NameSet := {}
  let mut n : Nat := 0
  for (c, info) in env.constants.map₂.toList do
    if nsName.isPrefixOf c then
      if let .thmInfo _ := info then
        n := n + 1
        for a in (← Lean.collectAxioms c) do
          if c == nsName ++ `decode_eq then daxs := daxs.insert a else axs := axs.insert a
  logInfo m!"w2l_audit theorems={n} axioms={axs.toList} decode_axioms={daxs.toList}"

end Wasm2Lean
