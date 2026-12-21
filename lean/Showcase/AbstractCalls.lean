import Lean

/- Prove a step with the callee and successor functions abstracted, then
   specialize it to their actual definitions and the actual lifted equations.
   No reduction of recursive continuations is needed to check the step. -/
open Lean Elab Tactic Meta

private def generalStep (names : List Name) (goal : Expr) (hyps : Array Expr)
    (binders : Array Expr := #[]) : MetaM Expr := do
  match names with
  | [] =>
    let mut goal := goal
    for h in hyps.reverse do goal ← mkArrow h goal
    mkForallFVars binders goal
  | name :: tail =>
    withLocalDeclD name (← inferType (mkConst name)) fun x => do
      let subst (e : Expr) := e.replace fun v => if v.isConstOf name then some x else none
      generalStep tail (subst goal) (hyps.map subst) (binders.push x)

/-- Abstract the functions in the lift named by the first equation, then
    make the equation and the other supplied facts local hypotheses. Use
    `as_aux_lemma` to check the parametric proof independently before
    specializing it. For example:

    ```
    abstract_calls [@Coreutils.f105.n2.eq, h.store32_n2_0]
    as_aux_lemma => simp only [*, optK, BitVec.reduceToNat, Nat.reduceAdd]
    ```

    The kernel checks the application to the original functions and proofs.
    This tactic never assumes the truth of an additional equation. -/
elab "abstract_calls " "[" hs:term,+ "]" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let mut args := #[]
  for h in hs.getElems do
    let a ← Term.withSynthesize <| Term.elabTerm h none
    args := args.push (← instantiateMVars a)
  let some eqName := args[0]!.getAppFn.constName?
    | throwError "the first argument must name a lifted equation"
  let root := eqName.getRoot
  let types ← args.mapM (fun a => do inferType a)
  let mut names : Array Name := #[]
  for ty in types.push t do
    for name in ty.getUsedConstants do
      if name.getRoot == root && !names.contains name then
        names := names.push name
  let proof ← mkFreshExprSyntheticOpaqueMVar (← generalStep names.toList t types)
  g.assign (mkAppN (mkAppN proof (names.map (fun n => mkConst n))) args)
  let (_, sub) ← proof.mvarId!.introN (names.size + args.size)
  replaceMainGoal [sub]
