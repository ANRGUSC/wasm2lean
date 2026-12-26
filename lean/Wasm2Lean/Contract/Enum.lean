/-
  Wasm2Lean.Contract.Enum — statements about a few bytes, by trying all of their values.

  Each largest part of the statement that depends on one byte alone takes few values.  The kernel
  checks which ones these are (256 cases for a byte), and then the statement for every combination
  of them.  Before that, quotients and remainders of sums are taken apart by bit fields.
-/
import Wasm2Lean.Contract.Arith
open Lean Meta Elab
namespace Wasm2Lean.Contract

def allN (f : Nat → Bool) (n : Nat) : Bool := @Nat.rec (fun _ => Bool) true (fun n ih => _root_.cond (f n) ih false) n
theorem allN_ok {f : Nat → Bool} : ∀ {n}, allN f n = true → ∀ i, i < n → f i = true
  | n+1, h, i, hi => by
    have h : (_root_.cond (f n) (allN f n) false) = true := h
    cases hf : f n with
    | false => rw [hf] at h; cases h
    | true =>
      rw [hf] at h
      by_cases e : i = n
      · subst e; exact hf
      · exact allN_ok h i (by omega)
def cover {β : Type} [DecidableEq β] (f : BitVec 8 → β) (D : List β) : Bool :=
  allN (fun n => D.any fun d => decide (f (BitVec.ofNat 8 n) = d)) 256
theorem cover_ok {β : Type} [DecidableEq β] {f : BitVec 8 → β} {D : List β} (h : cover f D = true) (y : BitVec 8) : f y ∈ D := by
  have := allN_ok h y.toNat y.isLt
  rw [List.any_eq_true] at this
  obtain ⟨d, hd, e⟩ := this
  have e := of_decide_eq_true e
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at e
  exact e ▸ hd
theorem byte_all {f : BitVec 8 → Bool} (h : allN (fun n => f (BitVec.ofNat 8 n)) 256 = true) (y : BitVec 8) : f y = true := by
  have := allN_ok h y.toNat y.isLt
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
theorem bound8 {f : BitVec 8 → Nat} (n : Nat) (h : allN (fun k => Nat.ble (f (BitVec.ofNat 8 k)) n) 256 = true) (y : BitVec 8) : f y ≤ n :=
  Nat.le_of_ble_eq_true (byte_all (f := fun y => Nat.ble (f y) n) h y)
theorem enum1 {β : Type} [DecidableEq β] (G : β → Prop) [∀ a, Decidable (G a)] (f : BitVec 8 → β) (D : List β)
    (h1 : cover f D = true) (h : D.all (fun a => decide (G a)) = true) (y : BitVec 8) : G (f y) :=
  of_decide_eq_true (List.all_eq_true.mp h _ (cover_ok h1 y))
theorem enum2 {β γ : Type} [DecidableEq β] [DecidableEq γ] (G : β → γ → Prop) [∀ a b, Decidable (G a b)] (f : BitVec 8 → β) (D : List β)
    (f' : BitVec 8 → γ) (D' : List γ)
    (h1 : cover f D = true) (h2 : cover f' D' = true) (h : D.all (fun a => D'.all fun b => decide (G a b)) = true) (y y' : BitVec 8) : G (f y) (f' y') :=
  enum1 (G (f y)) f' D' h2 (List.all_eq_true.mp h _ (cover_ok h1 y)) y'
theorem enum3 {β γ δ : Type} [DecidableEq β] [DecidableEq γ] [DecidableEq δ] (G : β → γ → δ → Prop) [∀ a b c, Decidable (G a b c)] (f : BitVec 8 → β) (D : List β)
    (f' : BitVec 8 → γ) (D' : List γ) (f'' : BitVec 8 → δ) (D'' : List δ)
    (h1 : cover f D = true) (h2 : cover f' D' = true) (h3 : cover f'' D'' = true)
    (h : D.all (fun a => D'.all fun b => D''.all fun c => decide (G a b c)) = true) (y y' y'' : BitVec 8) : G (f y) (f' y') (f'' y'') :=
  enum2 (G (f y)) f' D' f'' D'' h2 h3 (List.all_eq_true.mp h _ (cover_ok h1 y)) y' y''
theorem enum4 {β γ δ ε : Type} [DecidableEq β] [DecidableEq γ] [DecidableEq δ] [DecidableEq ε] (G : β → γ → δ → ε → Prop) [∀ a b c d, Decidable (G a b c d)] (f : BitVec 8 → β) (D : List β)
    (f' : BitVec 8 → γ) (D' : List γ) (f'' : BitVec 8 → δ) (D'' : List δ) (f3 : BitVec 8 → ε) (D3 : List ε)
    (h1 : cover f D = true) (h2 : cover f' D' = true) (h3 : cover f'' D'' = true) (h4 : cover f3 D3 = true)
    (h : D.all (fun a => D'.all fun b => D''.all fun c => D3.all fun d => decide (G a b c d)) = true) (y y' y'' y3 : BitVec 8) : G (f y) (f' y') (f'' y'') (f3 y3) :=
  enum3 (G (f y)) f' D' f'' D'' f3 D3 h2 h3 h4 (List.all_eq_true.mp h _ (cover_ok h1 y)) y' y'' y3

theorem or_div' (a b n k : Nat) (h : n = 2 ^ k) : (a ||| b) / n = a / n ||| b / n := by subst h; exact Nat.or_div_two_pow
theorem or_mod' (a b n k : Nat) (h : n = 2 ^ k) : (a ||| b) % n = a % n ||| b % n := by subst h; exact Nat.or_mod_two_pow

theorem ite_toNat (p : Prop) [Decidable p] {w : Nat} (a b : BitVec w) : (if p then a else b).toNat = if p then a.toNat else b.toNat := by split <;> rfl
theorem xor_div' (a b n k : Nat) (h : n = 2 ^ k) : (a ^^^ b) / n = a / n ^^^ b / n := by subst h; exact Nat.xor_div_two_pow
theorem xor_mod' (a b n k : Nat) (h : n = 2 ^ k) : (a ^^^ b) % n = a % n ^^^ b % n := by subst h; exact Nat.xor_mod_two_pow
theorem and_div' (a b n k : Nat) (h : n = 2 ^ k) : (a &&& b) / n = a / n &&& b / n := by subst h; exact Nat.and_div_two_pow
theorem and_mod' (a b n k : Nat) (h : n = 2 ^ k) : (a &&& b) % n = a % n &&& b % n := by subst h; exact Nat.and_mod_two_pow
def blit? (e : Expr) : Option Nat := e.nat? <|> e.rawNatLit? <|> match e.getAppFnArgs with
  | (``HPow.hPow, #[_, _, _, _, a, b]) => do
    let a ← a.nat?
    let b ← b.nat?
    if a.log2 * b ≤ 512 then some (a ^ b) else none
  | _ => none
def log2? (n : Nat) : Option Nat := if n > 0 && 2 ^ n.log2 == n then some n.log2 else none

/-- the bytes in an expression -/
def bytesIn (e : Expr) (ys : Array Expr) : Array Expr := ys.filter fun y => (e.find? (· == y)).isSome

/-- the values of a function of a byte, by compiled code -/
unsafe def valsOfU (f : Expr) : MetaM (List Nat) := do
  let nat := mkConst ``Nat
  let body ← withLocalDeclD `n nat fun n => do mkLambdaFVars #[n] (f.beta #[mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 8) n])
  let e ← mkAppM ``List.map #[body, ← mkAppM ``List.range #[mkNatLit 256]]
  evalExpr (List Nat) (mkApp (mkConst ``List [0]) nat) e
@[implemented_by valsOfU] opaque valsOf (f : Expr) : MetaM (List Nat)

unsafe def isTrueU (b : Expr) : MetaM Bool := evalExpr Bool (mkConst ``Bool) b
/-- compiled evaluation of a closed truth value -/
@[implemented_by isTrueU] opaque isTrue? (b : Expr) : MetaM Bool

structure Fld where
  e : Expr
  y : Expr
  hi : Nat      -- largest value of `e`
  lo : Nat
  w : Nat
  pos : Nat

/-- a sum of bit fields, each of one byte -/
partial def fields (ys : Array Expr) (e : Expr) : MetaM (Option (Array Fld)) := do
  if let some 0 := blit? e then return some #[]
  let bs := bytesIn e ys
  if bs.size == 0 then
    if let some 0 := ((← whnf e).nat? <|> (← whnf e).rawNatLit?) then return some #[]
    return none
  let mulBy := match e.getAppFnArgs with
    | (``HMul.hMul, #[_, _, _, _, a, b]) => ((blit? a <|> blit? b).bind log2?).isSome
    | _ => false
  if h : bs.size = 1 ∧ !mulBy then
    have h := h.1
    let y := bs[0]
    let vs ← valsOf (← mkLambdaFVars #[y] e)
    let hi := vs.foldl max 0
    return some #[⟨e, y, hi, 0, (if hi == 0 then 0 else hi.log2 + 1), 0⟩]
  match e.getAppFnArgs with
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) =>
    let some x ← fields ys a | return none
    let some z ← fields ys b | return none
    for f in x do for g in z do
      if f.pos < g.pos + g.w && g.pos < f.pos + f.w then return none
    return some (x ++ z)
  | (``HMul.hMul, #[_, _, _, _, a, b]) =>
    let (n, a) := match blit? a with | some n => (n, b) | none => ((blit? b).getD 0, a)
    let some k := log2? n | return none
    let some x ← fields ys a | return none
    return some (x.map fun f => { f with pos := f.pos + k })
  | (``HDiv.hDiv, #[_, _, _, _, a, b]) =>
    let some k := (blit? b).bind log2? | return none
    let some x ← fields ys a | return none
    return some (x.filterMap fun f => if f.pos ≥ k then some { f with pos := f.pos - k } else if f.pos + f.w ≤ k then none
      else some { f with lo := f.lo + (k - f.pos), w := f.w - (k - f.pos), pos := 0 })
  | (``HMod.hMod, #[_, _, _, _, a, b]) =>
    let some k := (blit? b).bind log2? | return none
    let some x ← fields ys a | return none
    return some (x.filterMap fun f => if f.pos ≥ k then none else if f.pos + f.w ≤ k then some f else some { f with w := k - f.pos })
  | _ => return none

def fldE (fs : Array Fld) : MetaM Expr := do
  let mut r := none
  for f in fs do
    let mut e := f.e
    if f.lo > 0 then e ← mkAppM ``HDiv.hDiv #[e, mkNatLit (2 ^ f.lo)]
    if f.hi / 2 ^ f.lo ≥ 2 ^ f.w then e ← mkAppM ``HMod.hMod #[e, mkNatLit (2 ^ f.w)]
    if f.pos > 0 then e ← mkAppM ``HMul.hMul #[e, mkNatLit (2 ^ f.pos)]
    r ← match r with | none => pure (some e) | some r0 => some <$> mkAppM ``HAdd.hAdd #[r0, e]
  return r.getD (mkNatLit 0)

def eqT : Expr := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)

/-- the parts of one byte, before `/` and `%` -/
partial def fields0 (ys : Array Expr) (e : Expr) : MetaM (Option (Array Fld)) := do
  let bs := bytesIn e ys
  if bs.size ≤ 1 && !e.isAppOf ``HMul.hMul then return ← fields ys e
  match e.getAppFnArgs with
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) => return some ((← fields0 ys a).getD #[] ++ (← fields0 ys b).getD #[])
  | (``HMul.hMul, #[_, _, _, _, a, b]) => return some ((← fields0 ys a).getD #[] ++ (← fields0 ys b).getD #[])
  | (``HDiv.hDiv, #[_, _, _, _, a, _]) => fields0 ys a
  | (``HMod.hMod, #[_, _, _, _, a, _]) => fields0 ys a
  | _ => return none

/-- quotients and remainders of sums over several bytes -/
def fieldStep (ys : Array Expr) (e : Expr) : MetaM (Option (Expr × Expr)) := do
  unless e.isAppOf ``HDiv.hDiv || e.isAppOf ``HMod.hMod do return none
  if (bytesIn e ys).size < 2 then return none
  if e.hasLooseBVars then return none
  -- over `|||` in any case
  if let (op, #[_, _, _, _, a, b]) := e.getAppFnArgs then
    if a.isAppOf ``HOr.hOr || a.isAppOf ``HXor.hXor || a.isAppOf ``HAnd.hAnd then
      let some n := blit? b | return none
      let some k := log2? n | return none
      let #[_, _, _, _, x, y] := a.getAppArgs | return none
      let pf := mkAppN (mkConst (match a.getAppFn.constName!, op == ``HDiv.hDiv with
        | ``HOr.hOr, true => ``or_div' | ``HOr.hOr, false => ``or_mod' | ``HXor.hXor, true => ``xor_div' | ``HXor.hXor, false => ``xor_mod'
        | _, true => ``and_div' | _, false => ``and_mod')) #[x, y, b, mkNatLit k, ← mkDecideProof (← mkEq b (← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit k]))]
      let some (_, _, r) := (← inferType pf).eq? | return none
      return some (r, pf)
  let some fs ← fields ys e | return none
  let r ← fldE fs
  if r == e then return none
  -- bounds of the fields, then linear arithmetic
  let mut pfs := #[]
  let mut p ← mkEq e r
  let mut seen : Array Expr := #[]
  let some all ← fields0 ys e | return none
  for f in all do
    if seen.contains f.e then continue
    seen := seen.push f.e
    let fn ← mkLambdaFVars #[f.y] f.e
    let pf := mkApp4 (mkConst ``bound8) fn (mkNatLit f.hi) eqT f.y
    pfs := pfs.push pf
    p ← mkArrow (← mkAppM ``LE.le #[f.e, mkNatLit f.hi]) p
  let some pf ← (do
    let m ← mkFreshExprSyntheticOpaqueMVar p
    let (_, g) ← m.mvarId!.introN pfs.size
    -- the goal has no hypotheses of its own but the bounds
    let old ← scopeRef.get
    let ok ← g.withContext do
      scopeRef.set none
      let r ← try byOmega (← g.getType) finally scopeRef.set old
      match r with
      | some q => g.assign q; return true
      | none => return false
    if ok then return some (← instantiateMVars m) else return none) | return none
  return some (r, mkAppN pf pfs.reverse)
/-- `P` (a proposition over the bytes `ys` alone), by the values of its parts -/
def enumProp (ys : Array Expr) (P : Expr) (note : MessageData → MetaM Unit) : MetaM (Option Expr) := do
  let ys := bytesIn P ys
  if ys.isEmpty || ys.size > 4 then return none
  -- the parts of each byte
  let mut parts : Array (Array Expr) := ys.map fun _ => #[]
  let mut todo := [P]
  let mut n := 0
  while !todo.isEmpty do
    n := n + 1
    if n > 50000 then return none
    let e :: q := todo | break
    todo := q
    let bs := bytesIn e ys
    if bs.size == 0 then continue
    let mut leafT := false
    if bs.size == 1 && !e.hasLooseBVars && !e.isLambda then
      let t ← try whnfR (← inferType e) catch _ => pure (mkConst ``True)
      if t.isConstOf ``Nat || t.isConstOf ``Bool || (e == bs[0]!) then
        leafT := true
        let i := (ys.findIdx? (· == bs[0]!)).get!
        unless parts[i]!.contains e do parts := parts.modify i (·.push e)
    unless leafT do
      match e with
      | .app f x => todo := x :: f :: todo
      | .lam _ t b _ | .forallE _ t b _ => todo := t :: b :: todo
      | .mdata _ e | .proj _ _ e => todo := e :: todo
      | .letE .. => return none
      | _ => pure ()
  -- tuples of the parts and their values
  let bt := mkConst ``Bool
  let nt := mkConst ``Nat
  let b8t := mkApp (mkConst ``BitVec) (mkNatLit 8)
  let mut fs := #[]
  let mut Ds := #[]
  let mut tys := #[]
  let mut size := 1
  for (y, ps) in ys.zip parts do
    if ps.isEmpty then return none
    let mut cols : Array (List Nat) := #[]
    let mut ts := #[]
    for p in ps do
      let t ← whnfR (← inferType p)
      ts := ts.push t
      let num ← if t.isConstOf ``Bool then mkAppM ``_root_.cond #[p, mkNatLit 1, mkNatLit 0] else if t.isConstOf ``Nat then pure p else mkAppM ``BitVec.toNat #[p]
      cols := cols.push (← valsOf (← mkLambdaFVars #[y] num))
    let rows := (List.range 256).map fun i => cols.toList.map fun c => c.getD i 0
    let rows := rows.eraseDups
    size := size * rows.length
    let mut ty := ts.back!
    let mut v := ps.back!
    let lit (t : Expr) (n : Nat) : Expr := if t.isConstOf ``Bool then mkConst (if n == 1 then ``Bool.true else ``Bool.false) else if t.isConstOf ``Nat then mkRawNatLit n else mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 8) (mkRawNatLit n)
    let mut rs := rows.map fun r => lit ts.back! (r.getLastD 0)
    for i in (List.range (ps.size - 1)).reverse do
      v := mkApp4 (mkConst ``Prod.mk [0, 0]) ts[i]! ty ps[i]! v
      rs := (rows.zip rs).map fun (r, x) => mkApp4 (mkConst ``Prod.mk [0, 0]) ts[i]! ty (lit ts[i]! (r.getD i 0)) x
      ty := mkApp2 (mkConst ``Prod [0, 0]) ts[i]! ty
    fs := fs.push (← mkLambdaFVars #[y] v)
    Ds := Ds.push (rs.foldr (fun a r => mkApp3 (mkConst ``List.cons [0]) ty a r) (mkApp (mkConst ``List.nil [0]) ty))
    tys := tys.push ty
  note m!"enum: {ys.size} bytes, {parts.map (·.size)} parts, {size} cases"
  if size > 70000 then return none
  let rec go (i : Nat) (P : Expr) (ds : Array Expr) : MetaM Expr := do
    if i < ys.size then
      withLocalDeclD `d tys[i]! fun d => do
        let ps := parts[i]!
        let mut projs := #[]
        let mut c := d
        for k in List.range ps.size do
          if k + 1 == ps.size then projs := projs.push c
          else
            projs := projs.push (.proj ``Prod 0 c)
            c := .proj ``Prod 1 c
        let P := P.replace fun e => (ps.findIdx? (· == e)).map fun k => projs[k]!
        go (i+1) P (ds.push d)
    else mkLambdaFVars ds P
  let G ← go 0 P #[]
  if G.hasAnyFVar fun f => ys.any (· == .fvar f) then return none
  let _ := (bt, nt, b8t)
  let ens := [``enum1, ``enum2, ``enum3, ``enum4]
  let mut args : Array (Option Expr) := #[]
  args := (tys.map some) ++ (← tys.mapM fun t => do return some (← synthInstance (← mkAppM ``DecidableEq #[t]))) ++ #[some G]
  let decT ← lambdaTelescope G fun ds b => do mkForallFVars ds (mkApp (mkConst ``Decidable) b)
  let decI ← forallTelescope decT fun ds t => do mkLambdaFVars ds (← synthInstance t)
  args := args.push (some decI)
  for (f, D) in fs.zip Ds do args := args ++ #[some f, some D]
  for _ in ys do args := args.push (some eqT)
  args := args.push (some eqT)
  -- true at all?  (the kernel checks it again, but later)
  let all ← (do
    let rec nest (i : Nat) (ds : Array Expr) : MetaM Expr := do
      if i < ys.size then
        withLocalDeclD `d tys[i]! fun d => do
          mkAppM ``List.all #[Ds[i]!, ← mkLambdaFVars #[d] (← nest (i+1) (ds.push d))]
      else return mkApp2 (mkConst ``Decidable.decide) (G.beta ds) (decI.beta ds)
    nest 0 #[])
  unless ← isTrue? all do note m!"enum: false"; return none
  for y in ys do args := args.push (some y)
  return some (mkAppN (mkConst (ens[ys.size - 1]!)) (args.filterMap id))

initialize ysRef : IO.Ref (Array Expr) ← IO.mkRef #[]
simproc_decl fieldD ((_ : Nat) / _) := fun e => do return res (← fieldStep (← ysRef.get) e)
simproc_decl fieldM ((_ : Nat) % _) := fun e => do return res (← fieldStep (← ysRef.get) e)
def enumSimprocs : MetaM Simprocs := do
  let s ← ({} : Simprocs).add ``fieldD false
  s.add ``fieldM false

end Wasm2Lean.Contract
