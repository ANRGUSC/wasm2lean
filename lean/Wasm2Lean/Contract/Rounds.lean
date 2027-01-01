/-
  Wasm2Lean.Contract.Rounds — a contract that walks through rounds, evaluated as far as a path has come.

  Some contracts say what a loop does by a recursive definition: a state, a step, and a test whether to go on.  The code computes
  the same step in its own words, round after round.  Unfolded, such a contract is one term with all its rounds nested, and no
  normal form compares that with the values of the code.  Here it is evaluated from the outside in, and only as far as the facts of
  the path decide it:
  - a conditional between cases is replaced by one of them if the facts decide its condition.  If not, it stays whole and nothing
    inside it is looked at, so rounds that the path has not seen are never unfolded.
  - a number that the contract computes is replaced by the name (`Names.Nm`) of a value of the code that has the same value.  Which
    name that is, is guessed: both are computed on a few made-up inputs.  The guess is then proved as a closed theorem about one
    round: names from the round before are plain unknowns in it, with their bounds, and what a name of this round stands for is a
    hypothesis.  All rounds and all ways out of the loop use that theorem.

  The method comes from RV2Lean (`ContractRounds.lean`), and the evaluation (`evaluate`, `equal?`) from ARM2Lean
  (`Arm64/Prove/Rounds.lean`), whose words are bit vectors; here a word is a number with a bound.  Nothing here knows the machine, and
  nothing is trusted: every replacement carries a proof.
-/
import Wasm2Lean.Contract.Names
import Lean
open Lean Meta Elab
namespace Wasm2Lean.Contract.Lp

theorem Kept.mk {p : Prop} (h : p) : Kept p := h
theorem Kept.step {p q : Prop} (h : Kept p) (e : p = q) : Kept q := e ▸ h
theorem case_yes {α : Sort u} {c : Prop} {d : Decidable c} (a b : α) (h : c = True) : (if c then a else b) = a := by subst h; simp
theorem case_no {α : Sort u} {c : Prop} {d : Decidable c} (a b : α) (h : c = False) : (if c then a else b) = b := by subst h; simp

theorem or_yes {a b : Bool} (h : a = true) : (a || b) = true := by rw [h]; rfl
theorem or_no {a b : Bool} (h : a = false) : (a || b) = b := by rw [h]; rfl
theorem bool_ext {a b : Bool} (h : (a = true) = (b = true)) : a = b := by
  cases a <;> cases b <;> simp_all
theorem and_yes {a b : Bool} (h : a = true) : (a && b) = b := by rw [h]; rfl
theorem and_no {a b : Bool} (h : a = false) : (a && b) = false := by rw [h]; rfl

namespace Rounds

private def NatT : Expr := mkConst ``Nat
private def lit? (e : Expr) : Option Nat := e.nat? <|> e.rawNatLit?
private def ltE (a b : Expr) : Expr := mkApp4 (mkConst ``LT.lt [0]) NatT (mkConst ``instLTNat) a b
private def leE (a b : Expr) : Expr := mkNatLE a b
private def eqE (a b : Expr) : Expr := mkApp3 (mkConst ``Eq [1]) NatT a b

/-- What the evaluation needs. -/
structure Walk where
  simp : Simp.Context
  procs : Simp.SimprocsArray
  /-- the recursive definitions of the contract: a value under a condition that is open is not looked at if it calls one -/
  defs : Array Name
  /-- for the log -/
  say : MessageData → MetaM Unit

/-- a name with its value, its bound and the fact -/
structure Name1 where
  x : Expr
  v : Expr
  B : Expr
  h : Expr
def ofFact? (ty h : Expr) : Option Name1 :=
  if ty.isAppOfArity ``Nm 3 && ty.appFn!.appFn!.appArg!.isFVar then some ⟨ty.appFn!.appFn!.appArg!, ty.appFn!.appArg!, ty.appArg!, h⟩ else none
/-- the names, first ones first -/
def names : MetaM (Array Name1) := do
  let mut out := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    if let some n := ofFact? (← instantiateMVars d.type) d.toExpr then out := out.push n
  return out

/-- Equations between a number of the contract and a name that are proved, and other goals of this kind, as closed statements; `none`: not proved. -/
initialize proved : IO.Ref (Std.HashMap Expr (Option Name)) ← IO.mkRef {}

/-- the statement that was not proved last, for the log -/
initialize failed : IO.Ref Expr ← IO.mkRef default

/-- linear arithmetic with the facts `hs` alone -/
def linear (hs : Array Expr) (p : Expr) : MetaM (Option Expr) := do
  let g ← mkFreshExprSyntheticOpaqueMVar p
  let st ← saveState
  try
    let n := (← getLCtx).numIndices
    if let some g' ← g.mvarId!.falseOrByContra then
      g'.withContext do
        let mut hs := hs.toList
        for d in ← getLCtx do if d.index ≥ n && !d.isImplementationDetail then hs := d.toExpr :: hs
        Tactic.Omega.omega hs g'
    return some (← instantiateMVars g)
  catch _ => st.restore; return none

/-! ### made-up inputs -/

/-- A made-up number of `w` bits, the same on every run. -/
def madeUp (k i w : Nat) : Nat := Id.run do
  let mut x := (k + 1) * 0x9E3779B97F4A7C15 + (i + 1) * 0xD1B54A32D192ED03
  let mut r := 0
  for _ in [0:(w + 63) / 64] do
    x := (x ^^^ (x >>> 29)) * 0xBF58476D1CE4E5B9 % 2 ^ 64
    x := (x ^^^ (x >>> 32)) * 0x94D049BB133111EB % 2 ^ 64
    r := r * 2 ^ 64 + (x ^^^ (x >>> 29))
  return r % 2 ^ w
/-- Two inputs can hide a carry; with eight, a wrong guess is rare. -/
def samples : Nat := 8

/-- the environment at the start of the run: to compute in the current one would wait for the kernel to finish the proofs that it checks -/
initialize envRef : IO.Ref (Option Environment) ← IO.mkRef none
def compute (e : Expr) : MetaM (Option Expr) := do
  match Kernel.whnf ((← envRef.get).getD (← getEnv)) {} e with
  | .ok r => return some r
  | .error _ => return none
/-- a closed number, computed by the kernel -/
def number? (e : Expr) : MetaM (Option Nat) := do
  return (← compute e).bind lit?

/-- a made-up value for an input: a word, or the bytes of a region -/
def input? (k i : Nat) (ty : Expr) (B : Option Nat := none) : Option Expr :=
  let bv (w v : Expr) := mkApp2 (mkConst ``BitVec.ofNat) w v
  match ty with
  | .app (.const ``BitVec _) w => (lit? w).map fun n => bv w (mkRawNatLit (match B with | some b => madeUp k i n % (b+1) | none => madeUp k i n))
  | .forallE _ (.const ``Nat _) (.app (.const ``BitVec _) w) _ => (lit? w).map fun _ =>
    -- `fun j => (big >>> (8 * (j % 256))) % 2^w`
    .lam `j NatT (bv w (mkApp2 (mkConst ``Nat.shiftRight) (mkRawNatLit (madeUp k i 2048))
      (mkApp2 (mkConst ``Nat.mul) (mkRawNatLit 8) (mkApp2 (mkConst ``Nat.mod) (.bvar 0) (mkRawNatLit 256))))) .default
  | _ => none

/-- The inputs and the names with their values on the made-up inputs. -/
def inputs (ns : Array Name1) : MetaM (Array Expr × Array (Array Expr)) := do
  let mut xs := #[]
  let mut vals : Array (Array Expr) := Array.replicate samples #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if ty.isConstOf ``Nat then
      let some n := ns.find? (·.x == d.toExpr) | continue
      let mut new := #[]
      for s in vals do
        let v := n.v.replaceFVars xs s
        if v.hasFVar then break
        let some r ← number? v | break
        new := new.push (mkRawNatLit r)
      if new.size < samples then continue
      xs := xs.push d.toExpr
      vals := (vals.zip new).map fun (s, n) => s.push n
    else
      -- an argument of a narrow type keeps its bound
      let B := (ns.find? fun n => n.v.isAppOfArity ``BitVec.toNat 2 && n.v.appArg! == d.toExpr).bind fun n => lit? n.B
      let new := (Array.range samples).filterMap fun k => input? k xs.size ty B
      if new.size < samples then continue
      xs := xs.push d.toExpr
      vals := (vals.zip new).map fun (s, n) => s.push n
  return (xs, vals)

/-- The values of a number on the made-up inputs.  `none` if they can't be computed, or if they tell little: a number with few values can be
    equal to another one by chance. -/
def values (xs : Array Expr) (vals : Array (Array Expr)) (e : Expr) : MetaM (Option (List Nat)) := do
  let mut out := []
  for s in vals do
    let t := e.replaceFVars xs s
    if t.hasFVar then return none
    let some n ← number? t | return none
    out := n :: out
  if out.eraseDups.length < 4 then return none
  return some out

/-! ### one round, as a closed statement -/

/-- a comparison of two numbers, or its negation -/
def isComparison (t : Expr) : Bool :=
  let u := match t.getAppFnArgs with | (``Not, #[u]) => u | _ => t
  match u.getAppFnArgs with
  | (``LE.le, #[ty, _, _, _]) | (``LT.lt, #[ty, _, _, _]) | (``Eq, #[ty, _, _]) => ty.isConstOf ``Nat
  | _ => false
/-- comparisons put together -/
partial def isTest (t : Expr) : Bool := match t.getAppFnArgs with
  | (``And, #[a, b]) | (``Or, #[a, b]) => isTest a && isTest b
  | (``Not, #[a]) => isTest a
  | _ => isComparison t
/-- facts for linear arithmetic from the names in the context: a comparison that only finds a carry is an equation without a case -/
def roundFacts : MetaM (Array Expr) := do
  let ns ← names
  let find (x : Expr) := ns.find? (·.x == x)
  let below (x M : Expr) : MetaM (Option Expr) := do
    let ub? : Option (Expr × Expr) ← (do
      if let some n := find x then return some (n.B, mkApp4 (mkConst ``Nm.ub) n.x n.v n.B n.h)
      if (lit? x).isSome then return some (x, mkApp (mkConst ``Nat.le_refl) x)
      for d in ← getLCtx do
        if let (``LE.le, #[_, _, a, b]) := (← instantiateMVars d.type).getAppFnArgs then
          if a == x && (lit? b).isSome then return some (b, d.toExpr)
      return none)
    let some (B, h) := ub? | return none
    let (some b, some m) := (lit? B, lit? M) | return none
    unless b < m do return none
    return some (mkApp5 (mkConst ``lt_of_ub) x B M h (← mkDecideProof (ltE B M)))
  let mut out := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    if isComparison t then out := out.push d.toExpr
  for n in ns do
    out := out.push (mkApp4 (mkConst ``Nm.ub) n.x n.v n.B n.h)
    let e := mkApp4 (mkConst ``Nm.val) n.x n.v n.B n.h
    match n.v.getAppFnArgs with
    | (``ite, #[_, p, d, a, b]) =>
      let carry ← (do
        unless lit? a == some 1 && lit? b == some 0 do return none
        let (``LT.lt, #[_, _, s, y]) := p.getAppFnArgs | return none
        let some sn := find s | return none
        if let (``HSub.hSub, #[_, _, _, _, K, a]) := sn.v.getAppFnArgs then
          let some k := lit? K | return none
          let M := mkNatLit (k+1)
          let some ha ← below a M | return none
          let some hb ← below y M | return none
          let hK ← mkExpectedTypeHint (← mkEqRefl M) (eqE (mkNatAdd K (mkNatLit 1)) M)
          return some (mkAppN (mkConst ``carry_not) #[a, y, s, n.x, K, M, ha, hb, hK, mkApp4 (mkConst ``Nm.val) sn.x sn.v sn.B sn.h, e])
        let (``HMod.hMod, #[_, _, _, _, u, M]) := sn.v.getAppFnArgs | return none
        let (``HAdd.hAdd, #[_, _, _, _, l, r]) := u.getAppFnArgs | return none
        unless y == l || y == r do return none
        let some hl ← below l M | return none
        let some hr ← below r M | return none
        let hs := mkApp4 (mkConst ``Nm.val) sn.x sn.v sn.B sn.h
        return some (mkAppN (mkConst (if y == l then ``carry_left else ``carry_right)) #[l, r, s, n.x, M, hl, hr, hs, e]))
      out := out.push (carry.getD (mkApp6 (mkConst ``ite_cases) p d n.x a b e))
    | (f, #[_, _, _, _, a, b]) =>
      out := out.push e
      -- a product of two unknowns, in either order
      for t in [n.v, a, b] do
        if let (``HMul.hMul, #[_, _, _, _, c, d]) := t.getAppFnArgs then
          if (lit? c).isNone && (lit? d).isNone then out := out.push (mkApp2 (mkConst ``Nat.mul_comm) c d)
      if f == ``HXor.hXor then out := out.push (mkApp2 (mkConst ``Nat.xor_comm) a b)
      if f == ``HAnd.hAnd then out := out.push (mkApp2 (mkConst ``Nat.and_comm) a b)
      if f == ``HOr.hOr then out := out.push (mkApp2 (mkConst ``Nat.or_comm) a b)
    | _ => out := out.push e
  return out

/-- the bytes of the words that were read from inputs; the words themselves are plain numbers here -/
def digitFacts (tails : Bool := false) : MetaM (Option (Array Expr)) := do
  let mut out := #[]
  for n in ← names do
    let mut e := n.v
    let mut bs := #[]
    while e.isAppOfArity ``HAdd.hAdd 6 do
      let r := e.appArg!
      unless r.isAppOfArity ``HMul.hMul 6 && r.appArg!.isAppOfArity ``BitVec.toNat 2 do break
      bs := bs.push r.appArg!.appArg!
      e := e.appFn!.appArg!
    unless e.isAppOfArity ``BitVec.toNat 2 do continue
    bs := (bs.push e.appArg!).reverse
    let some l := (match bs.size with | 4 => some (if tails then ``tails4 else ``digits4) | 8 => some (if tails then ``tails8 else ``digits8) | _ => none) | continue
    try
      let h ← mkAppM l #[mkApp4 (mkConst ``Nm.val) n.x n.v n.B n.h]
      out := out.push h
    catch _ => pure ()
  return if out.isEmpty then none else some out

/-- a goal about one name with at most `lim` values once every other name is replaced by what it stands for: by computation -/
def fewValues (g : MVarId) (lim : Nat := 4096) : MetaM Bool := do
  let mut g := g
  repeat
    let some n := (← g.withContext names).back? | break
    g ← g.withContext do
      let e := mkApp4 (mkConst ``Nm.val) n.x n.v n.B n.h
      let (f, g) ← (← g.assert `he (eqE n.x n.v) e).intro1P
      let g ← g.clear n.h.fvarId!
      subst g f
  g.withContext do
    let t := (← instantiateMVars (← g.getType)).consumeMData
    let #[x] := (collectFVars {} t).fvarIds | return false
    unless (← x.getType).isConstOf ``Nat do return false
    for d in ← getLCtx do
      let (``LE.le, #[_, _, a, B]) := (← instantiateMVars d.type).getAppFnArgs | continue
      unless a == .fvar x do continue
      let some b := lit? B | continue
      if b ≥ lim then return false
      let p ← mkLambdaFVars #[.fvar x] t
      let i ← synthInstance (← withLocalDeclD `x NatT fun y => do mkForallFVars #[y] (mkApp (mkConst ``Decidable) (p.beta #[y])))
      let bp := mkApp2 (mkConst ``allUnder) (.lam `i NatT (mkApp2 (mkConst ``Decidable.decide) (.app p (.bvar 0)) (.app i (.bvar 0))) .default) (mkRawNatLit (b+1))
      let some r ← compute bp | return false
      unless r.isConstOf ``Bool.true do return false
      g.assign (mkApp6 (mkConst ``few) p i B (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)) (.fvar x) d.toExpr)
      return true
    return false

/-- Proves `goal` as a closed theorem of its own: about the names in it, with the equations of those that are not `plain` and of the names that these
    are made of, and the bounds of all; with `path` also the conditions of the path that speak about these names alone.  A statement is proved once. -/
def share (ns : Array Name1) (goal : Expr) (plain : FVarIdSet) (path : Bool := false) : MetaM (Option Expr) := do
  let mut hyps : Array (Expr × Expr) := #[]
  let mut seen := (collectFVars {} goal).fvarSet
  for n in ns.reverse do
    unless seen.contains n.x.fvarId! do continue
    if plain.contains n.x.fvarId! then
      hyps := hyps.push (leE n.x n.B, mkApp4 (mkConst ``Nm.ub) n.x n.v n.B n.h)
    else
      hyps := hyps.push (mkApp3 (mkConst ``Nm) n.x n.v n.B, n.h)
      for y in (collectFVars {} n.v).fvarIds do seen := seen.insert y
  -- more than a few rounds at once: linear arithmetic would not come back
  if hyps.size > 40 then return none
  if path then
    let n := hyps.size
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let t ← instantiateMVars d.type
      if isComparison t && t.hasFVar && !(t.hasAnyFVar fun f => !seen.contains f) then hyps := hyps.push (t, d.toExpr)
    if hyps.size == n then return none
  let mut used : CollectFVars.State := collectFVars {} goal
  for (p, _) in hyps do used := collectFVars used p
  let lctx ← getLCtx
  let vs := (used.fvarIds.qsort fun a b => (lctx.get! a).index < (lctx.get! b).index).map Expr.fvar
  let body ← hyps.foldlM (fun b (p, _) => mkArrow p b) goal
  let stmt ← instantiateMVars (← mkForallFVars vs body)
  let args := vs ++ hyps.reverse.map (·.2)
  if stmt.hasFVar || stmt.hasMVar then return none
  match (← proved.get)[stmt]? with
  | some none => return none
  | some (some c) => if (← getEnv).contains c then return some (mkAppN (mkConst c) args)
  | none => pure ()
  let saved ← saveState
  let r ← tryCatchRuntimeEx (withLCtx {} {} do
      let m ← mkFreshExprSyntheticOpaqueMVar stmt
      let (_, g) ← m.mvarId!.intros
      let ok ← g.withContext <| Core.withCurrHeartbeats <| withTheReader Core.Context ({ · with maxHeartbeats := 40000000 }) do
        let t ← instantiateMVars (← g.getType)
        if t.isAppOf ``Eq && (t.getArg! 0).isConstOf ``Nat then
          -- the bytes of an input beside a name of its upper half
          if (t.find? fun e => e.isAppOfArity ``BitVec.toNat 2 && e.appArg!.isApp).isSome then if let some ds ← digitFacts true then
            if let some h ← linear (ds ++ (← roundFacts)) t then g.assign h; return true
          -- a number of the contract with a condition, as two cases
          let mut two := #[]
          for e in [t.getArg! 1, t.getArg! 2] do
            if let (``ite, #[_, p, d, a, b]) := e.getAppFnArgs then
              two := two.push (mkApp6 (mkConst ``ite_cases) p d e a b (← mkEqRefl e))
          if let some h ← linear (two ++ (← roundFacts)) t then g.assign h; return true
        -- equal words: equal numbers
        if let (``Eq, #[ty, a, b]) := t.getAppFnArgs then
          if let some w := (ty.app1? ``BitVec).bind lit? then
            let num (e : Expr) : Expr := match e.getAppFnArgs with
              | (``BitVec.ofNat, #[_, n]) => mkApp6 (mkConst ``HMod.hMod [0,0,0]) NatT NatT NatT (mkApp2 (mkConst ``instHMod [0]) NatT (mkConst ``Nat.instMod)) n (mkNatLit (2 ^ w))
              | _ => mkApp2 (mkConst ``BitVec.toNat) (mkNatLit w) e
            let mut h? : Option Expr := none
            if let some ds ← digitFacts then h? ← linear ds (eqE (num a) (num b))
            if h?.isNone then h? ← linear (← roundFacts) (eqE (num a) (num b))
            if let some h := h? then
              let nat (e : Expr) := mkApp2 (mkConst ``BitVec.toNat) (mkNatLit w) e
              g.assign (mkApp4 (mkConst ``BitVec.eq_of_toNat_eq) (mkNatLit w) a b (← mkExpectedTypeHint h (eqE (nat a) (nat b))))
              return true
        let st ← saveState
        if ← fewValues g then return true
        st.restore
        return false
      unless ok do return none
      let h ← instantiateMVars m
      if h.hasMVar || h.hasFVar then return none
      return some h) fun _ => return none
  let some h := r | do
    saved.restore
    proved.modify (·.insert stmt none)
    failed.set stmt
    return none
  let c ← mkAuxTheorem stmt h (zetaDelta := true)
  let some c := c.getAppFn.constName? | return none
  proved.modify (·.insert stmt (some c))
  return some (mkAppN (mkConst c) args)

/-! ### the contract as far as the path has come -/

/-- Numbers of a contract that may be the value of a word. -/
def isNumber (e : Expr) : Bool :=
  [``HAdd.hAdd, ``HMul.hMul, ``HMod.hMod, ``HDiv.hDiv, ``HSub.hSub, ``HXor.hXor, ``HAnd.hAnd, ``HOr.hOr, ``HShiftRight.hShiftRight, ``HShiftLeft.hShiftLeft].any (e.isAppOfArity · 6) ||
    (e.isAppOfArity ``ite 5 && (e.getArg! 0).isConstOf ``Nat)

/-- A proof of `c = True` or of `c = False` from the conditions of the path about the same numbers and the bounds of the names in them; then also from
    conditions about names that are one operation away from these numbers, and about names of the same value (`same`). -/
def decide? (ns : Array Name1) (same : Expr → MetaM (Array (Expr × Expr))) (c : Expr) : MetaM (Option (Bool × Expr)) := do
  unless isTest c do return none
  let tests ← (← getLCtx).foldlM (init := #[]) fun a d => do
    if d.isImplementationDetail then return a
    let t ← instantiateMVars d.type
    return if isComparison t then a.push (t, d.toExpr) else a
  let ask (vars : FVarIdSet) (more : Array Expr) : MetaM (Option (Bool × Expr)) := do
    let mut vars := vars
    let mut hs := more
    for (t, h) in tests do
      if t.hasAnyFVar vars.contains then
        hs := hs.push h
        for y in (collectFVars {} t).fvarIds do vars := vars.insert y
    for n in ns do if vars.contains n.x.fvarId! then hs := hs.push (mkApp4 (mkConst ``Nm.ub) n.x n.v n.B n.h)
    if let some h ← linear hs c then return some (true, ← mkEqTrue h)
    if let some h ← linear hs (mkApp (mkConst ``Not) c) then return some (false, ← mkEqFalse h)
    return none
  let vars := (collectFVars {} c).fvarSet
  if let some r ← ask vars #[] then return some r
  let mut more := #[]
  let mut vars' := vars
  for n in ns do
    if vars.contains n.x.fvarId! then
      for (y, h) in ← same n.x do
        more := more.push h
        vars' := vars'.insert y.fvarId!
  let near := vars'
  for n in ns do
    unless near.contains n.x.fvarId! || !n.v.hasFVar || n.v.hasAnyFVar (fun f => !near.contains f) do
      if tests.any fun (t, _) => t.containsFVar n.x.fvarId! then
        vars' := vars'.insert n.x.fvarId!
        more := more.push (mkApp4 (mkConst ``Nm.val) n.x n.v n.B n.h)
  if more.isEmpty then return none
  ask vars' more

/-- the names that `p` reaches in `d` steps from a name to what it stands for: they stay plain numbers, those before them keep their equations -/
def beyond (ns : Array Name1) (p : Expr) (d : Nat) : FVarIdSet := Id.run do
  let mut seen := (collectFVars {} p).fvarSet
  let mut last := seen
  for _ in [0:d] do
    let mut next : FVarIdSet := {}
    for n in ns do
      if last.contains n.x.fvarId! then
        for y in (collectFVars {} n.v).fvarIds do
          unless seen.contains y do next := next.insert y; seen := seen.insert y
    last := next
  return last

/-- An equation between numbers: about one round, where the names that the contract's side speaks of are plain unknowns, then with the conditions of
    the path, then with all that is known of every name. -/
def equal? (ns : Array Name1) (p : Expr) : MetaM (Option Expr) := do
  let plain := (collectFVars {} (p.getArg! 1)).fvarSet
  if let some h ← share ns p plain then return some h
  -- a part of another name in it keeps what it stands for: `x / 8` beside `x`
  let parts := ns.filter fun n => plain.contains n.x.fvarId! && n.v.hasFVar && !(n.v.hasAnyFVar fun f => !plain.contains f)
  let rest := parts.foldl (init := plain) fun s n => s.erase n.x.fvarId!
  if !parts.isEmpty then if let some h ← share ns p rest then return some h
  if let some h ← share ns p rest true then return some h
  unless ns.any fun n => plain.contains n.x.fvarId! do return none
  -- two names of one value can come from a third: what the names stand for, a few steps back
  for d in [2, 5] do if let some h ← share ns p (beyond ns p d) then return some h
  if let some h ← share ns p {} then return some h
  share ns p {} true

/-- A statement of a contract, evaluated as far as the facts go.  With `tests` every comparison of numbers in it is decided, not only those that a
    conditional waits for. -/
def evaluate (cx : Walk) (e : Expr) (tests : Bool := false) : MetaM Simp.Result := do
  let ns ← names
  let (xs, vals) ← inputs ns
  -- the later one of two names with the same values first: an earlier one may lack a carry
  let mut words : Std.HashMap (List Nat) (Array Name1) := {}
  for n in ns.reverse do
    let some v ← values xs vals n.x | continue
    words := words.alter v fun a => let a := a.getD #[]; some (if a.size < 4 then a.push n else a)
  let table := words
  let same (x : Expr) : MetaM (Array (Expr × Expr)) := do
    let some v ← values xs vals x | return #[]
    let mut out := #[]
    for n in (table[v]?).getD #[] do
      if n.x != x then if let some h ← equal? ns (eqE x n.x) then out := out.push (n.x, h)
    return out
  let stuck ← IO.mkRef ({} : Std.HashSet Expr)
  let asked ← IO.mkRef ({} : Std.HashMap Expr (Option (Bool × Expr)))
  let base := Simp.mkDefaultMethodsCore cx.procs
  let simple (α : Expr) : Bool := α.isConstOf ``Nat || α.isAppOf ``BitVec || α.isConstOf ``Int
  let decided (c : Expr) : SimpM (Option (Bool × Expr)) := do
    if let some r := (← asked.get)[c]? then return r
    let r ← decide? ns same c
    asked.modify (·.insert c r)
    return r
  let walks (x : Expr) : Bool := (x.find? fun u => u.isConst && cx.defs.contains u.constName!).isSome
  -- the name of a number of the contract
  let named (e : Expr) : SimpM (Option Simp.Result) := do
    let word := e.isAppOfArity ``BitVec.toNat 2 && e.appArg!.isFVar      -- an argument, which has a name in the run
    unless word || (isNumber e && e.hasFVar && !e.hasLooseBVars && (e.isAppOf ``ite || (e.getArg! 2).isConstOf ``Nat)) do return none
    let some v ← values xs vals e | return none
    for n in (table[v]?).getD #[] do
      if let some h ← equal? ns (eqE e n.x) then return some { expr := n.x, proof? := some h }
    if table.contains v then cx.say m!"rounds: a value of the code that was not proved: {← failed.get}"
    if table.contains v && (← IO.getEnv "W2L_GOALS").isSome then
      let plain := (collectFVars {} e).fvarSet
      cx.say m!"candidates {(table[v]?.getD #[]).map (·.x)} for {e}, where {(ns.filter fun n => plain.contains n.x.fvarId!).map fun n => (n.x, n.v)}"
    return none
  let bool (v : Bool) := mkConst (if v then ``Bool.true else ``Bool.false)
  -- `(v, proof of a = v)` for a test of the contract that the path decides
  let truth' (r : Simp.Result) : SimpM (Option (Bool × Expr)) := do
    let (v, h) ← if r.expr.isConstOf ``True then pure (true, ← r.getProof) else if r.expr.isConstOf ``False then pure (false, ← r.getProof) else
      let some (v, h) ← decided r.expr | return none
      pure (v, ← mkEqTrans (← r.getProof) h)
    return some (v, ← if v then mkAppM ``of_eq_true #[h] else mkAppM ``eq_false_of_ne_true #[← mkAppM ``of_eq_false #[h]])
  let truth (a : Expr) : SimpM (Option (Bool × Expr)) := do truth' (← Simp.simp (mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) a (bool true)))
  let pre (e : Expr) : SimpM Simp.Step := do
    -- `a || b`, `a && b` where `b` walks on: only if `a` leaves it open
    if (e.isAppOfArity ``or 2 || e.isAppOfArity ``and 2) && !e.hasLooseBVars && walks e.appArg! then
      let a := e.appFn!.appArg!
      let b := e.appArg!
      let ans? ← truth a
      let or := e.isAppOfArity ``or 2
      match ans? with
      | some (v, h) =>
        let pf := mkApp3 (mkConst (match or, v with | true, true => ``or_yes | true, false => ``or_no | false, true => ``and_yes | false, false => ``and_no)) a b h
        if v == or then return .done { expr := bool v, proof? := some pf }
        -- the next round of a premise: decided, or its part that is open, or as it is
        if b.getAppFn.constName?.any cx.defs.contains then
          -- once: each round inside is evaluated by the same call
          let r ← Simp.simp (mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) b (bool true))
          if let some (w, hb) ← truth' r then return .done { expr := bool w, proof? := some (← mkEqTrans pf hb) }
          if let some (_, c, _) := r.expr.eq? then
            if (← stuck.get).contains c then return .done { expr := c, proof? := some (← mkEqTrans pf (mkApp3 (mkConst ``bool_ext) b c (← r.getProof))) }
          stuck.modify (·.insert b)
          return .done { expr := b, proof? := some pf }
        return .visit { expr := b, proof? := some pf }
      | none =>
        stuck.modify (·.insert e)
        return .done { expr := e }
    if e.isAppOfArity ``ite 5 && !e.hasLooseBVars then
      let #[α, c, d, a, b] := e.getAppArgs | return .continue
      do
        let r ← Simp.simp c
        let ans? ← if r.expr.isConstOf ``True then pure (some (true, ← r.getProof)) else if r.expr.isConstOf ``False then pure (some (false, ← r.getProof)) else
          (← decided r.expr).mapM fun (b, h) => do return (b, ← mkEqTrans (← r.getProof) h)
        let us := e.getAppFn.constLevels!
        match ans? with
        | some (true, h) => return .visit { expr := a, proof? := some (mkAppN (mkConst ``case_yes us) #[α, c, d, a, b, h]) }
        | some (false, h) => return .visit { expr := b, proof? := some (mkAppN (mkConst ``case_no us) #[α, c, d, a, b, h]) }
        | none =>
          -- a value with a condition, such as a character by its number, is looked at whole, and so is a state; not so one that walks on
          if walks a || walks b || α.isAppOf ``Option then
            stuck.modify (·.insert e)
            return .done { expr := e }
    -- a component of a state with a condition is a number with a condition
    if let some c := e.getAppFn.constName? then
      if e.getAppNumArgs > 0 && e.appArg!.isAppOfArity ``ite 5 && !e.hasLooseBVars then
        if let some info ← getProjectionFnInfo? c then
          if e.getAppNumArgs == info.numParams + 1 && !info.fromClass then
            let #[_, p, d, a, b] := e.appArg!.getAppArgs | return .continue
            let h ← mkAppOptM ``apply_ite #[none, none, e.appFn!, p, d, a, b]
            let some (_, _, r) := (← instantiateMVars (← inferType h)).eq? | return .continue
            return .visit { expr := r, proof? := some h }
    base.pre e
  let logic : List Name := [``and, ``or, ``not, ``And, ``Or, ``Not, ``Eq]
  let post (e : Expr) : SimpM Simp.Step := do
    let st ← stuck.get
    if !st.isEmpty then
      if st.contains e then return .done { expr := e }
      -- what waits for a later round keeps its form: simplified, its numbers could not be recognized any more
      let held := e.isAppOfArity ``Eq 3 && (e.getArg! 0).isConstOf ``Bool && st.contains (e.getArg! 1)
      if held || (e.isApp && !(e.getAppFn.constName?.any logic.contains) && e.getAppArgs.any st.contains) then
        stuck.modify (·.insert e)
        return .done { expr := e }
    if let some r ← named e then return .done r
    if tests && isComparison e && e.hasFVar && !e.hasLooseBVars then
      if let some (v, h) ← decided e then return .done { expr := mkConst (if v then ``True else ``False), proof? := some h }
    base.post e
  let (r, _) ← Simp.main e cx.simp (methods := { base with pre, post })
  return r

/-- the precondition at the head of a round: evaluated a round further.  `none`: it contradicts the path, and `g` is proved. -/
def head (cx : Walk) (g : MVarId) : MetaM (Option MVarId) := g.withContext do
  let mut last? := none
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    if t.isAppOfArity ``Kept 1 then last? := some (d, t.appArg!)
  let some (d, p) := last? | return some g
  let r ← evaluate cx p true
  if (← IO.getEnv "W2L_GOALS").isSome then cx.say m!"left: {r.expr} {(← getLCtx).foldl (init := #[]) fun a d => if isComparison d.type || d.type.isAppOf ``Nm then a.push d.type else a}"
  if r.expr.isConstOf ``False then
    let h := mkApp4 (mkConst ``Kept.step) p r.expr d.toExpr (← r.getProof)
    g.assign (← mkFalseElim (← g.getType) h)
    return none
  if r.expr == p then return some g
  let h := mkApp4 (mkConst ``Kept.step) p r.expr d.toExpr (← r.getProof)
  let (_, g) ← (← g.assert `hk (mkApp (mkConst ``Kept) r.expr) h).intro1P
  return some (← g.tryClear d.fvarId)

/-- the postcondition at the end of a path -/
partial def last (cx : Walk) (g : MVarId) : MetaM Unit := g.withContext do
  let t ← instantiateMVars (← g.getType)
  let r ← evaluate cx t
  let g ← applySimpResultToTarget g t r
  if r.expr.isConstOf ``True then g.assign (mkConst ``True.intro); return
  let ns ← names
  let rec parts (g : MVarId) : MetaM Unit := do
    let t := (← instantiateMVars (← g.getType)).consumeMData
    if let (``And, #[a, b]) := t.getAppFnArgs then
      let x ← mkFreshExprSyntheticOpaqueMVar a
      let y ← mkFreshExprSyntheticOpaqueMVar b
      g.assign (mkApp4 (mkConst ``And.intro) a b x y)
      parts x.mvarId!
      return ← parts y.mvarId!
    -- first with the names in it as plain numbers, then with what they stand for
    if let some h ← share ns t (collectFVars {} t).fvarSet then g.assign h; return
    if let some h ← share ns t (ns.foldl (init := {}) fun s n =>
        if (lit? n.B).any (· < 4096) && !(n.v.find? (·.isConstOf ``tab)).isSome then s.insert n.x.fvarId! else s) then g.assign h; return
    if let some h ← share ns t {} then g.assign h; return
    if let some h ← share ns t {} true then g.assign h; return
    throwError "postcondition: {t}"
  parts g

end Rounds
end Wasm2Lean.Contract.Lp
