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

/-- `kernel_refl` closes `lhs = rhs` by `Eq.refl rhs`, again leaving the check to the
    kernel.  Used for side conditions on numeric literals (`Nat.ble 12 40 = true`): the
    left-hand side is not unfolded, so the kernel's arithmetic on literals applies. -/
elab "kernel_refl" : tactic => do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let some (ty, _, rhs) := t.eq? | throwError "kernel_refl: goal is not an equality"
  let u ← getLevel ty
  g.assign (mkApp2 (mkConst ``Eq.refl [u]) ty rhs)

/-- `krfl%` is `kernel_refl` as a term: for the expected type `lhs = rhs` it is
    `Eq.refl rhs`, and the kernel alone checks that `lhs` reduces to `rhs`.  The leaves
    of the decode certificate use it (a parser run on a byte range of the file). -/
elab "krfl%" : term <= expectedType => do
  let t ← instantiateMVars expectedType
  if t.hasExprMVar then Term.tryPostpone
  let t ← instantiateMVars expectedType
  let some (ty, _, rhs) := t.eq? | throwError "krfl%: the expected type is not an equality{indentExpr t}"
  if t.hasExprMVar then throwError "krfl%: the expected type is not known{indentExpr t}"
  let u ← getLevel ty
  -- `id` carries the expected type, so that the elaborator has nothing to unify
  return mkApp2 (mkConst ``id [Level.zero]) t (mkApp2 (mkConst ``Eq.refl [u]) ty rhs)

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

structure AuditState where
  seen   : NameSet := {}
  axioms : NameSet := {}

/-- Axioms reachable from `c`, with one visited set shared by a whole audit
    (calling `Lean.collectAxioms` once per theorem is quadratic in the module). -/
partial def auditCollect (kenv : Lean.Kernel.Environment) (c : Name) : StateM AuditState Unit := do
  if (← get).seen.contains c then return
  modify fun s => { s with seen := s.seen.insert c }
  let go (e : Expr) : StateM AuditState Unit := e.getUsedConstants.forM (auditCollect kenv)
  match kenv.find? c with
  | some (.axiomInfo v)  => modify (fun s => { s with axioms := s.axioms.insert c }); go v.type
  | some (.defnInfo v)   => go v.type *> go v.value
  | some (.thmInfo v)    => go v.type *> go v.value
  | some (.opaqueInfo v) => go v.type *> go v.value
  | some (.quotInfo _)   => pure ()
  | some (.ctorInfo v)   => go v.type
  | some (.recInfo v)    => go v.type
  | some (.inductInfo v) => go v.type *> v.ctors.forM (auditCollect kenv)
  | none                 => pure ()

/-- `#w2l_audit Ns` — union of the axioms used by every theorem of namespace `Ns`,
    in the current file and in the files it imports; the decode certificate
    (`Ns.decode_eq`) is reported separately.  The benchmark requires both to stay
    within Lean's three standard axioms (no `sorryAx`, no compiler trust).

    Constants are read from the kernel environment.  Lean keeps a declaration that the
    kernel rejected as an axiom, so that later declarations still elaborate; such a
    declaration is an axiom of namespace `Ns` here and is reported as one, whether or
    not anything depends on it. -/
elab "#w2l_audit " ns:ident : command => do
  let env ← getEnv
  let kenv := env.checked.get
  let nsName := ns.getId
  let isDecode (c : Name) : Bool :=
    (`decode).isPrefixOf (c.replacePrefix nsName .anonymous) || c == nsName ++ `decode_eq
  -- constants of this file and of the files it imports (a module may be split)
  let (thms, own) : Array Name × Array Name :=
    kenv.constants.fold (init := (#[], #[])) fun (acc : Array Name × Array Name) c info =>
      if nsName.isPrefixOf c then
        match info with
        | .thmInfo _ => (acc.1.push c, acc.2)
        | .axiomInfo _ => (acc.1, acc.2.push c)
        | _ => acc
      else acc
  let run (cs : Array Name) : NameSet := ((cs.forM (auditCollect kenv)).run {}).2.axioms
  let axs := run ((thms ++ own).filter (!isDecode ·))
  let daxs := run ((thms ++ own).filter isDecode)
  logInfo m!"w2l_audit theorems={thms.size} axioms={axs.toList} decode_axioms={daxs.toList}"

end Wasm2Lean
