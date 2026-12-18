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

/-- `kernel_exact t` closes the goal with the term `t` without asking the elaborator
    whether the type of `t` matches the goal: the kernel decides that when the
    declaration is added.  Node equations are instances of segment lemmas; their
    statements are equal only after unfolding definitions, which the kernel does in a
    controlled order and the elaborator's unifier does not. -/
elab "kernel_exact " t:term : tactic => do
  let g ← getMainGoal
  let e ← Term.withSynthesize <| Term.elabTerm t none
  g.assign (← instantiateMVars e)

/-- `kernel_trans h₁ via b with h₂` closes `a = c` with `Eq.trans (h₁ : a = b) (h₂ : b = c)`;
    as with `kernel_exact`, only the kernel checks that the statements fit. -/
elab "kernel_trans " h1:term " via " b:term " with " h2:term : tactic => do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let some (ty, a, c) := t.eq? | throwError "kernel_trans: goal is not an equality"
  let u ← getLevel ty
  let b ← Term.withSynthesize <| Term.elabTerm b (some ty)
  let e1 ← Term.withSynthesize <| Term.elabTerm h1 none
  let e2 ← Term.withSynthesize <| Term.elabTerm h2 none
  let b ← instantiateMVars b
  g.assign (mkApp6 (mkConst ``Eq.trans [u]) ty a b c (← instantiateMVars e1) (← instantiateMVars e2))

open Lean.Elab.Command in
/-- `defnode f (x : A) ... : T := v` — a definition whose kernel reducibility hint is
    `abbrev`: when the kernel compares a term with an application of `f`, it unfolds
    `f` before it unfolds the interpreter.  Lifted program points and their
    continuations are declared this way, so that a jump to a program point is checked
    by one unfolding and a comparison of arguments, without running the code behind
    it.  For the elaborator the definition has ordinary (not `@[reducible]`)
    transparency.  (Hints steer the kernel's unfolding order only; they have no
    logical content.) -/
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
                           hints := .abbrev, safety := .safe })

end Wasm2Lean

namespace Wasm2Lean
open Lean Elab Command

/-- `#w2l_audit Ns` — union of the axioms used by every theorem of namespace `Ns`,
    in the current file and in the files it imports; the decode certificate
    (`Ns.decode_eq` and the theorems under `Ns.decode`) is reported separately.  The benchmark requires the equations to stay within Lean's three
    standard axioms (no `sorryAx`, no compiler trust). -/
elab "#w2l_audit " ns:ident : command => do
  let env ← getEnv
  let nsName := ns.getId
  let mut axs : NameSet := {}
  let mut daxs : NameSet := {}
  let mut n : Nat := 0
  -- constants of this file and of the files it imports (a module may be split)
  let thms : Array Name := env.constants.fold (init := #[]) fun acc c info =>
    if nsName.isPrefixOf c then
      match info with
      | .thmInfo _ => acc.push c
      | _ => acc
    else acc
  for c in thms do
    n := n + 1
    for a in (← Lean.collectAxioms c) do
      if (`decode).isPrefixOf (c.replacePrefix nsName .anonymous) || c == nsName ++ `decode_eq then
        daxs := daxs.insert a
      else axs := axs.insert a
  logInfo m!"w2l_audit theorems={n} axioms={axs.toList} decode_axioms={daxs.toList}"

end Wasm2Lean
