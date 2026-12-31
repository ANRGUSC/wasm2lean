/-
  Wasm2Lean.Contract.TruthTac — reads a goal about few input bits as truth tables, see `Truth.lean`.

  From ARM2Lean (Arm64/Prove/TruthTac.lean).
-/
import Wasm2Lean.Contract.Blocks
import Wasm2Lean.Contract.Runs
import Lean
namespace Wasm2Lean.Contract.Truth
open Lean Meta

/-- where to compute: the environment before the first case, as `compEnv` in `Auto` -/
initialize envRef : IO.Ref (Option Environment) ← IO.mkRef none
def quickWhnf (e : Expr) : MetaM (Except Kernel.Exception Expr) := do
  if let some env ← envRef.get then
    if let .ok r := Kernel.whnf env {} e then return .ok r
  return Kernel.whnf (← getEnv) {} e
def ttLog (s : Unit → MetaM String) : MetaM Unit := do
  if let some f ← IO.getEnv "W2L_LOG" then
    let h ← IO.FS.Handle.mk f .append
    h.putStrLn (← s ()); h.flush

/-- A fold over a list of runs: the element type, start and value of a run as functions, the value before the first run, the
list (one list, after nested folds are joined), and the proof that the term is `List.foldl (runStep lo v c) k0 L`. -/
structure RunsFold where
  α : Expr
  lo : Expr
  v : Expr
  k0 : Expr
  L : Expr
  prf : Expr
  /-- stretches of the list: the runs, and what follows them as the list is written -/
  parts : Array (Expr × Expr × Expr)
  deriving Inhabited

inductive TK where
  | lit (n : Nat)
  | atom (i : Nat)
  | add | mul | and | or | xor | sub | shl | shr | ite
  | mod (k : Nat) | div (k : Nat)
  | tab (f : Expr) (get : Expr) (vals : Array Nat) (k w : Nat)
  | runs (r : RunsFold)      -- the last run that starts at or before the argument
  | cast (h : Expr)          -- the expression equals that of the argument
  | same                     -- equal by evaluation
  | peq | plt | ple | pnot | pand | por | pimp | piff | ptrue | pfalse
  deriving Inhabited

structure TN where
  k : TK
  args : Array Nat
  e : Expr
  prop : Bool
  /-- depends on input bits (bit set of atoms) -/
  sup : Nat := 0
  deriving Inhabited

structure TAtom where
  e : Expr  -- a number
  w : Nat
  h : Expr  -- `e < 2 ^ w`
  deriving Inhabited

structure TSt where
  nodes : Array TN := #[]
  cache : Std.HashMap Expr Nat := {}
  atoms : Array TAtom := #[]
  fixed : Bool := false
  narrow : Expr → MetaM (Option (Nat × Expr)) := fun _ => return none
  /-- proves a side condition about few bits -/
  prove : Expr → MetaM (Option Expr) := fun _ => return none
  bits : Nat := 0
  limit : Nat := 40
  /-- a read of several bytes from a constant table is one read (`rdP`): for the block rule and for bounds -/
  packed : Bool := false
  /-- read a fold over many sorted runs as one step function -/
  runs : Bool := false

abbrev TM := StateRefT TSt MetaM

def TM.push (n : TN) : TM Nat := do
  let s ← get
  let sup := n.args.foldl (fun x i => x ||| s.nodes[i]!.sup) n.sup
  set { s with nodes := s.nodes.push { n with sup } }
  return s.nodes.size

def natLitT (n : Nat) : Expr := mkRawNatLit n
def closedNat? (e : Expr) : MetaM (Option Nat) := do
  if let some n := e.nat? <|> e.rawNatLit? then return some n
  if e.hasFVar || e.hasMVar then return none
  match ← quickWhnf e with
  | .ok r => return r.rawNatLit? <|> r.nat?
  | .error _ => return none
def log2? (n : Nat) : Option Nat := if n != 0 && 2 ^ n.log2 == n then some n.log2 else none

def isBV? (ty : Expr) : MetaM (Option Nat) := do
  let ty ← whnfR ty
  let_expr BitVec w := ty | return none
  closedNat? w

/-- Right side of an equation. -/
def eqRhs (h : Expr) : MetaM Expr := do
  let some (_, _, r) := (← instantiateMVars (← inferType h)).eq? | throwError "equation"
  return r

/-- One step of evaluation of a term that no rule covers. -/
def tStep? (e : Expr) : MetaM (Option Expr) := do
  let r ← whnfCore e
  if r != e then return some r
  if let .const n _ := e.getAppFn then
    if [`BitVec, `Nat, `Int].contains n.getPrefix && n != ``Nat.repeat then return none
  let some r ← unfoldDefinition? e | return none
  let r := (← whnfCore r)
  if r == e then return none else return some r

/-- An integer that a contract gives by a function of its own, as the signed value of an argument: that function is unfolded, so that the operations on
integers and `BitVec.toInt` show. The result is equal by evaluation. -/
def seeInts (e : Expr) : MetaM Expr := Meta.transform e (pre := fun t => do
  let .const n _ := t.getAppFn | return .continue
  if t.hasLooseBVars || [`Int, `BitVec, `Nat].contains n.getPrefix then return .continue
  if [``OfNat.ofNat, ``HAdd.hAdd, ``HSub.hSub, ``HMul.hMul, ``HDiv.hDiv, ``HMod.hMod, ``Neg.neg, ``Nat.cast, ``IntCast.intCast, ``ite].contains n then return .continue
  unless t.isApp && !(← isProof t) && (← whnfR (← inferType t)).isConstOf ``Int do return .continue
  let some t' ← unfoldDefinition? t | return .continue
  return .visit t'.headBeta)

def boolEqT (e : Expr) : MetaM Expr := do return mkExpectedPropHint (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``true)) (← mkEq e (mkConst ``true))
def litEq (a : Expr) (n : Nat) : MetaM Expr := do
  let two ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit n]
  boolEqT (mkApp2 (mkConst ``Nat.beq) a two)
def litLe (a b : Nat) : MetaM Expr := boolEqT (mkApp2 (mkConst ``Nat.ble) (mkNatLit a) (mkNatLit b))

theorem sum_flip (a c r : Nat) : r * c + a = a + c * r := by rw [Nat.add_comm, Nat.mul_comm]

/-- Write a number as `a + c * r` with `a < c = 2 ^ j`. Gives `a`, `c`, `j`, `r`, the proof of `x = a + c * r` and of `a < 2 ^ j`. -/
partial def asSum (prove : Expr → MetaM (Option Expr)) (x : Expr) (fuel : Nat := 4) : MetaM (Option (Expr × Expr × Nat × Expr × Expr × Expr)) := do
  let x := x.consumeMData
  let fin (a c r h : Expr) : MetaM (Option (Expr × Expr × Nat × Expr × Expr × Expr)) := do
    let some n ← closedNat? c | return none
    let some j := log2? n | return none
    let lt ← mkAppM ``LT.lt #[a, ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit j]]
    if let (``BitVec.toNat, #[w, b]) := a.getAppFnArgs then
      if let some w := ← closedNat? w then
        if w ≤ j then return some (a, c, j, r, h, mkExpectedPropHint (← mkAppM ``tn_lt #[b, mkNatLit j, ← litLe w j]) lt)
    let some hl ← prove lt | return none
    return some (a, c, j, r, h, hl)
  match x.getAppFnArgs with
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) =>
    if let (``HMul.hMul, #[_, _, _, _, c, r]) := b.getAppFnArgs then
      if (← closedNat? c).isSome then return ← fin a c r (← mkEqRefl x)
    if let (``HMul.hMul, #[_, _, _, _, r, c]) := a.getAppFnArgs then
      if (← closedNat? c).isSome then return ← fin b c r (mkApp3 (mkConst ``sum_flip) b c r)
    return none
  | (``BitVec.toNat, #[_, y]) =>
    let (``HAppend.hAppend, #[_, _, _, _, u, v]) := y.getAppFnArgs | return none
    let h ← mkAppM ``tn_app #[u, v]
    let some (a, c, j, r, h', hl) ← asSum prove (← eqRhs h) | return none
    return some (a, c, j, r, ← mkEqTrans h h', hl)
  | (n, _) =>
    if fuel == 0 || n == .anonymous || [``HMul.hMul, ``HDiv.hDiv, ``HMod.hMod, ``HSub.hSub, ``ite, ``List.getD, ``HAnd.hAnd, ``HOr.hOr, ``HXor.hXor].contains n then return none
    let some x' ← tStep? x | return none
    asSum prove x' (fuel - 1)

theorem ite_eq_left_side {α : Type} {c : Prop} [Decidable c] (a b d : α) : ((if c then a else b) = d) = if c then a = d else b = d := by split <;> rfl
theorem eq_comm' {α : Type} (a b : α) : (a = b) = (b = a) := propext ⟨Eq.symm, Eq.symm⟩
theorem some_none {α : Type} (x : α) : (some x = none) = False := by simp
theorem none_some {α : Type} (x : α) : (none = some x) = False := by simp

/-- The cells of a list that is written out: each suffix with its first element, and what the list ends with. -/
partial def listCells (l : Expr) (max : Nat := 100000) : MetaM (Array (Expr × Expr)) := do
  let mut out := #[]
  let mut l := l.consumeMData
  while out.size < max do
    match l.getAppFnArgs with
    | (``List.cons, #[_, x, xs]) => out := out.push (l, x); l := xs.consumeMData
    | (``List.nil, _) => return out
    | _ =>
      let l' ← whnf l
      if l' == l then throwError "runs: a list that is not written out"
      l := l'
  throwError "runs: too long"

/-- Reads `List.foldl f k0 L` with values in `Nat` as a fold over runs `(start, value)`: `f k p` is `v p` when `lo p ≤ c` and `k`
otherwise. A fold over a list of lists of runs counts as one over all of them. `none` if the term has another shape or fewer than
`least` runs. Gives the number `c` and the fold. -/
partial def runsFold? (e : Expr) (least : Nat) : MetaM (Option (Expr × RunsFold)) := do
  let_expr List.foldl β α f k0 L := e | return none
  unless β.isConstOf ``Nat do return none
  if L.hasFVar || k0.hasFVar || L.hasMVar then return none
  let natTy := mkConst ``Nat
  -- the body of a step with names for the value so far and the run
  let step (f α : Expr) (k : Expr → Expr → Expr → MetaM (Option (Expr × RunsFold))) : MetaM (Option (Expr × RunsFold)) :=
    withLocalDeclD `k natTy fun kv => withLocalDeclD `p α fun p => do
      -- a step that is a function of its own is unfolded
      let mut body := (← whnfCore (mkApp2 f kv p)).consumeMData
      for _ in [0:4] do
        if body.isAppOf ``ite || body.isAppOf ``List.foldl then break
        let some body' ← unfoldDefinition? body | break
        body := (← whnfCore body').consumeMData
      k kv p body
  step f α fun kv p body => do
    if body.isAppOfArity ``List.foldl 5 then
      let #[_, α', g, k', L'] := body.getAppArgs | return none
      -- a list of lists
      unless k' == kv && !g.containsFVar kv.fvarId! && !g.containsFVar p.fvarId! do return none
      unless L' == p do return none
      let flat := mkApp2 (mkConst ``List.flatten [Level.zero]) α' L
      let e' := mkApp5 (mkConst ``List.foldl [Level.zero, Level.zero]) natTy α' g k0 flat
      let some (c, r) ← one e' natTy α' g k0 flat (some L) step | return none
      let h := mkExpectedPropHint (mkAppN (mkConst ``foldl_flat) #[α', natTy, g, L, k0]) (← mkEq e e')
      return some (c, { r with prf := ← mkEqTrans h r.prf })
    else one e natTy α f k0 L none step
where
  /-- One fold whose steps are conditional values. `outer` is the list of lists when `L` is its flattening. -/
  one (e natTy α f k0 L : Expr) (outer : Option Expr)
      (step : Expr → Expr → (Expr → Expr → Expr → MetaM (Option (Expr × RunsFold))) → MetaM (Option (Expr × RunsFold))) : MetaM (Option (Expr × RunsFold)) := do
    step f α fun kv p body => do
      -- a run that is taken apart by a match: its parts are projections
      let body ← (if body.isAppOfArity ``ite 5 then pure body else do
        let_expr Prod a b := ← whnfR α | pure body
        let us := α.getAppFn.constLevels!
        let pr := mkApp4 (mkConst ``Prod.mk us) a b (mkApp3 (mkConst ``Prod.fst us) a b p) (mkApp3 (mkConst ``Prod.snd us) a b p)
        whnfCore (mkApp2 f kv pr))
      let_expr ite _ cond inst x y := body.consumeMData | return none
      let cond ← whnfR cond
      let some (l, r, lt) := (match cond.getAppFnArgs with
        | (``LE.le, #[t, _, l, r]) => if t.isConstOf ``Nat then some (l, r, false) else none
        | (``LT.lt, #[t, _, l, r]) => if t.isConstOf ``Nat then some (l, r, true) else none
        | (``Nat.le, #[l, r]) => some (l, r, false)
        | (``Nat.lt, #[l, r]) => some (l, r, true)
        | _ => none : Option (Expr × Expr × Bool)) | return none
      let has (z : Expr) : Bool := z.containsFVar p.fvarId!
      let hasK (z : Expr) : Bool := z.containsFVar kv.fvarId!
      if hasK l || hasK r then return none
      -- `flip`: the condition is `c < start`, and its first case keeps the value
      let some (start, c, flip) ← (do
        if has l && !has r then
          if lt then return some (← mkAdd l (mkNatLit 1), r, false) else return some (l, r, false)
        if has r && !has l then
          if lt then return some (r, l, true) else return some (← mkAdd r (mkNatLit 1), l, true)
        return none : MetaM (Option (Expr × Expr × Bool))) | return none
      let (val, keep) := if flip then (y, x) else (x, y)
      unless keep == kv && !hasK val do return none
      let lo ← mkLambdaFVars #[p] start
      let v ← mkLambdaFVars #[p] val
      if lo.hasFVar || v.hasFVar then return none
      let stepE := mkAppN (mkConst ``runStep) #[α, lo, v, c, kv, p]
      let condE ← if flip then mkAppM ``LT.lt #[c, (mkApp lo p).headBeta] else mkAppM ``LE.le #[(mkApp lo p).headBeta, c]
      let inst ← mkExpectedTypeHint inst (mkApp (mkConst ``Decidable) condE)
      let hs := mkAppN (mkConst (if flip then ``runStep_flip else ``runStep_ite)) #[α, lo, v, c, kv, p, inst]
      let hf ← mkLambdaFVars #[kv, p] (mkExpectedPropHint hs (← mkEq (mkApp2 f kv p) stepE))
      let e' := mkApp5 (mkConst ``List.foldl [Level.zero, Level.zero]) natTy α (mkAppN (mkConst ``runStep) #[α, lo, v, c]) k0 L
      let prf := mkExpectedPropHint (mkAppN (mkConst ``foldl_step) #[α, f, lo, v, c, hf, L, k0]) (← mkEq e e')
      -- the stretches, at most 128 runs each: the runs, the rest, and the whole as it is written
      let mut parts := #[]
      let mut total := 0
      let append (a b : Expr) : Expr := mkApp6 (mkConst ``HAppend.hAppend [Level.zero, Level.zero, Level.zero]) (mkApp (mkConst ``List [Level.zero]) α)
        (mkApp (mkConst ``List [Level.zero]) α) (mkApp (mkConst ``List [Level.zero]) α)
        (mkApp2 (mkConst ``instHAppendOfAppend [Level.zero]) (mkApp (mkConst ``List [Level.zero]) α) (mkApp (mkConst ``List.instAppend [Level.zero]) α)) a b
      -- one written list with `after` behind it
      let cut (l : Expr) (after : Option Expr) : MetaM (Array (Expr × Expr × Expr) × Nat) := do
        let cells ← listCells l
        let withRest (x : Expr) : Expr := match after with | some a => append x a | none => x
        if cells.size ≤ 128 && after.isSome then return (#[(l, after.get!, withRest l)], cells.size)
        let nil := mkApp (mkConst ``List.nil [Level.zero]) α
        let mut out := #[]
        let mut i := 0
        while i < cells.size do
          let m := min 128 (cells.size - i)
          let mut c := nil
          for j in (List.range m).reverse do c := mkApp3 (mkConst ``List.cons [Level.zero]) α cells[i + j]!.2 c
          let rest := if i + m < cells.size then cells[i + m]!.1 else nil
          out := out.push (c, withRest rest, withRest (if i == 0 then l else cells[i]!.1))
          i := i + m
        return (out, cells.size)
      match outer with
      | none =>
        let (ps, n) ← cut L none
        parts := ps; total := n
      | some Ls =>
        let flatE (x : Expr) : Expr := mkApp2 (mkConst ``List.flatten [Level.zero]) α x
        let cells ← listCells Ls
        for i in [0:cells.size] do
          let listNil := mkApp (mkConst ``List.nil [Level.zero]) (mkApp (mkConst ``List [Level.zero]) α)
          let after := flatE (if i + 1 < cells.size then cells[i + 1]!.1 else listNil)
          let (ps, n) ← cut cells[i]!.2 (some after)
          parts := parts ++ ps; total := total + n
      if total < least then return none
      return some (c, { α, lo, v, k0, L, prf, parts })

/-- A number that a contract gives by sorted runs: a fold over the runs, or the last run that fits, looked for from the end of the list
(`((L.reverse.find? fun p => decide (lo p ≤ c)).map v).getD d`). -/
def runsTerm? (e : Expr) (least : Nat) : MetaM (Option (Expr × RunsFold)) := do
  if e.isAppOf ``List.foldl then return ← runsFold? e least
  let_expr Option.getD ty o d := e | return none
  unless ty.isConstOf ``Nat do return none
  let_expr Option.map α _ v o := o | return none
  let_expr List.find? _ q R := o | return none
  let_expr List.reverse _ L := R | return none
  let some (P, inst) ← withLocalDeclD `p α fun p => do
      let_expr Decidable.decide c inst := (← whnfCore (mkApp q p)) | return none
      return some (← mkLambdaFVars #[p] c, ← mkLambdaFVars #[p] inst) | return none
  let h := mkAppN (mkConst ``find_last) #[α, P, inst, v, L, d]
  let e' := (← eqRhs h)
  let some (c, r) ← runsFold? e' least | return none
  return some (c, { r with prf := ← mkEqTrans (mkExpectedPropHint h (← mkEq e e')) r.prf })

/-- A read of `n` bytes at index `i` from a constant table, written byte by byte: the table, `i`, `n`, and the proof of `e = rdP T i n`. -/
partial def readOf (e : Expr) : MetaM (Option (Expr × Expr × Nat × Expr)) := do
  let rflB := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``true)
  let is (T i : Expr) (n : Nat) (h : Expr) : MetaM (Option (Expr × Expr × Nat × Expr)) := do
    return some (T, i, n, mkExpectedPropHint h (← mkEq e (mkApp3 (mkConst ``rdP) T i (mkNatLit n))))
  match e.getAppFnArgs with
  | (``HMod.hMod, #[_, _, _, _, a, b]) =>
    let some k := (b.nat? <|> b.rawNatLit?).bind log2? | do
      -- the modulus as a power
      let (``HPow.hPow, _) := b.getAppFnArgs | return none
      let some k := (← closedNat? b).bind log2? | return none
      let some (T, i, n, h) ← readOf a | return none
      unless 8 * n ≤ k do return none
      return ← is T i n (mkAppN (mkConst ``rd_mod) #[a, b, T, i, mkNatLit n, mkNatLit k, h, rflB, rflB])
    if let (``Nat.shiftRight, #[t, s]) := a.getAppFnArgs then
      let some T := t.nat? <|> t.rawNatLit? | return none
      let (``HMul.hMul, #[_, _, _, _, c, i]) := s.getAppFnArgs | return none
      unless k == 8 && (c.nat? <|> c.rawNatLit?) == some 8 && i.hasFVar do return none
      return ← is (mkRawNatLit T) i 1 (mkApp2 (mkConst ``rd_one) (mkRawNatLit T) i)
    let some (T, i, n, h) ← readOf a | return none
    unless 8 * n ≤ k do return none
    is T i n (mkAppN (mkConst ``rd_mod) #[a, b, T, i, mkNatLit n, mkNatLit k, h, rflB, rflB])
  | (``HAdd.hAdd, #[_, _, _, _, x, r]) =>
    let (``HMul.hMul, #[_, _, _, _, c, y]) := r.getAppFnArgs | return none
    unless (c.nat? <|> c.rawNatLit?) == some 256 do return none
    let some (T, i, 1, hx) ← readOf x | return none
    let some (U, i', n, hy) ← readOf y | return none
    unless i == i' do return none
    let some t := T.rawNatLit? | return none
    unless U.rawNatLit? == some (t >>> 8) do return none
    is T i (n + 1) (mkAppN (mkConst ``rd_cat) #[x, y, T, U, i, mkNatLit n, hx, hy, rflB])
  | _ => return none

/-- `m = 2 ^ j * (2 ^ k - 1)` with `j > 0`: `j` and `k` -/
def midMask? (m : Nat) : Option (Nat × Nat) := do
  if m == 0 || m % 2 == 1 then none
  let mut j := 0
  let mut r := m
  while r % 2 == 0 do r := r / 2; j := j + 1
  let k ← log2? (r + 1)
  return (j, k)

mutual
partial def rNat (e : Expr) : TM Nat := do
  let e := e.consumeMData
  if let some i := (← get).cache[e]? then return i
  let i ← go e
  modify fun s => { s with cache := s.cache.insert e i }
  return i
where
  bin (k : TK) (a b : Expr) (e : Expr) : TM Nat := do
    let x ← rNat a; let y ← rNat b
    TM.push { k, args := #[x, y], e, prop := false }
  viaEq (e : Expr) (h : Expr) : TM Nat := do
    let r ← rNat (← eqRhs h)
    TM.push { k := .cast h, args := #[r], e, prop := false }
  atom (e x : Expr) (w : Nat) : TM Nat := do
    if let some i := (← get).nodes.findIdx? fun n => n.k matches .atom _ && n.e.appArg! == x then
      return ← TM.push { k := .same, args := #[i], e, prop := false }
    if (← get).fixed then throwError "new atom {e}"
    let (w, h) ← match ← (← get).narrow e with
      | some (k, h) => if k < w then pure (k, h) else pure (w, ← mkAppM ``BitVec.isLt #[x])
      | none => pure (w, ← mkAppM ``BitVec.isLt #[x])
    let s ← get
    if s.bits + w > s.limit then throwError "too many input bits: {e}"
    set { s with atoms := s.atoms.push { e, w, h }, bits := s.bits + w }
    TM.push { k := .atom s.atoms.size, args := #[], e, prop := false, sup := 1 <<< s.atoms.size }
  /-- `f i` for a closed `f` where `i` has few bits. -/
  table (e f i : Expr) : TM Nat := do
    let x ← rNat i
    -- the width of the index is known after evaluation, so all of its bits up to 12
    TM.push { k := .tab f f #[] 0 0, args := #[x], e, prop := false }
  go (e : Expr) : TM Nat := do
    if let some n ← closedNat? e then return ← TM.push { k := .lit n, args := #[], e, prop := false }
    if (← get).packed then
      if let some (T, i, n, h) ← readOf e then
        let x ← rNat i
        let nE := mkNatLit n
        let f := mkLambda `i .default (mkConst ``Nat) (mkApp3 (mkConst ``rdP) T (.bvar 0) nE)
        let t ← TM.push { k := .tab f f #[] 0 0, args := #[x], e := mkApp3 (mkConst ``rdP) T i nE, prop := false }
        return ← TM.push { k := .cast h, args := #[t], e, prop := false }
      if let (``HAnd.hAnd, #[_, _, _, _, a, b]) := e.getAppFnArgs then
        if let some m ← closedNat? b then
          if let some (j, k) := midMask? m then
            -- a mask in the middle: the bits, moved back
            let two (n : Nat) := mkNatLit (2 ^ n)
            let rhs ← mkAppM ``HMul.hMul #[two j, ← mkAppM ``HMod.hMod #[← mkAppM ``HDiv.hDiv #[a, two j], two k]]
            return ← viaEq e (mkExpectedPropHint (mkAppN (mkConst ``and_mid) #[a, b, mkNatLit j, mkNatLit k,
              mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``true)]) (← mkEq e rhs))
    match e.getAppFnArgs with
    | (``HAdd.hAdd, #[_, _, _, _, a, b]) => bin .add a b e
    | (``HMul.hMul, #[_, _, _, _, a, b]) =>
      if (← closedNat? b).isNone then
        if let (``HPow.hPow, #[_, _, _, _, two, y]) := b.getAppFnArgs then
          if (← closedNat? two) == some 2 then
            let x ← rNat a; let y ← rNat y
            return ← TM.push { k := .shl, args := #[x, y], e, prop := false }
      bin .mul a b e
    | (``HSub.hSub, #[_, _, _, _, a, b]) => bin .sub a b e
    | (``HAnd.hAnd, #[_, _, _, _, a, b]) => bin .and a b e
    | (``HOr.hOr, #[_, _, _, _, a, b]) => bin .or a b e
    | (``HXor.hXor, #[_, _, _, _, a, b]) => bin .xor a b e
    | (``HShiftLeft.hShiftLeft, #[_, _, _, _, a, b]) => viaEq e (← mkAppM ``pow_shl #[a, b])
    | (``HShiftRight.hShiftRight, #[_, _, _, _, a, b]) => viaEq e (← mkAppM ``pow_shr #[a, b])
    | (``HMod.hMod, #[_, _, _, _, a, b]) =>
      let some n ← closedNat? b | throwError "mod {e}"
      let some k := log2? n | throwError "mod {e}"
      if let (``Nat.shiftRight, #[t, s]) := a.getAppFnArgs then
        if let (``HMul.hMul, #[_, _, _, _, c, i]) := s.getAppFnArgs then
          if (← closedNat? t).isSome && (← closedNat? c).isSome && (← closedNat? i).isNone then
            let f ← withLocalDeclD `i (mkConst ``Nat) fun x => do mkLambdaFVars #[x] (e.replace fun u => if u == i then some x else none)
            return ← table e f i
      let f ← withLocalDeclD `x (mkConst ``Nat) fun x => do mkLambdaFVars #[x] (← mkAppM ``HMod.hMod #[x, b])
      if let (``HDiv.hDiv, #[_, _, _, _, x, d]) := a.getAppFnArgs then
        if let some q := (← closedNat? d).bind log2? then
          if let some (u, c, j, r, h, hl) ← asSum (← get).prove x then
            if j ≤ q then
              let f ← withLocalDeclD `x (mkConst ``Nat) fun x => do mkLambdaFVars #[x] (← mkAppM ``HMod.hMod #[← mkAppM ``HDiv.hDiv #[x, d], b])
              let g ← withLocalDeclD `x (mkConst ``Nat) fun x => do mkLambdaFVars #[x] (← mkAppM ``HMod.hMod #[x, b])
              let h2 ← mkAppOptM ``sum_div #[some u, some r, some c, some d, some (mkNatLit j), some (mkNatLit q), some hl, some (← litEq c j), some (← litEq d q), some (← litLe j q)]
              let h ← mkEqTrans (← mkCongrArg f h) (← mkCongrArg g h2)
              let some (_, _, rhs) := (← instantiateMVars (← inferType h)).eq? | throwError "sum"
              return ← viaEq e (mkExpectedPropHint h (← mkEq e rhs.headBeta))
            return ← viaEq e (← mkAppOptM ``div_low #[some x, some d, some b, some (mkNatLit q), some (mkNatLit k), some (← litEq d q), some (← litEq b k)])
      if let some (u, c, j, r, h, hl) ← asSum (← get).prove a then
        if j ≤ k then
          return ← viaEq e (← mkEqTrans (← mkCongrArg f h) (← mkAppOptM ``sum_mod #[some u, some r, some c, some b, some (mkNatLit j), some (mkNatLit k), some hl, some (← litEq c j), some (← litEq b k), some (← litLe j k)]))
        else return ← viaEq e (← mkEqTrans (← mkCongrArg f h) (← mkAppOptM ``sum_low #[some u, some r, some c, some b, some (mkNatLit j), some (mkNatLit k), some (← litEq c j), some (← litEq b k), some (← litLe k j)]))
      let x ← rNat a
      TM.push { k := .mod k, args := #[x], e, prop := false }
    | (``HDiv.hDiv, #[_, _, _, _, a, b]) =>
      match ← closedNat? b with
      | some n =>
        if let (``HDiv.hDiv, #[_, _, _, _, x, c]) := a.getAppFnArgs then
          if (← closedNat? c).isSome then return ← viaEq e (mkApp3 (mkConst ``Nat.div_div_eq_div_mul) x c b)
        let some k := log2? n | throwError "div {e}"
        if let some (u, c, j, r, h, hl) ← asSum (← get).prove a then
          if j ≤ k then
            let f ← withLocalDeclD `x (mkConst ``Nat) fun x => do mkLambdaFVars #[x] (← mkAppM ``HDiv.hDiv #[x, b])
            return ← viaEq e (← mkEqTrans (← mkCongrArg f h) (← mkAppOptM ``sum_div #[some u, some r, some c, some b, some (mkNatLit j), some (mkNatLit k), some hl, some (← litEq c j), some (← litEq b k), some (← litLe j k)]))
        let x ← rNat a
        TM.push { k := .div k, args := #[x], e, prop := false }
      | none =>
        let (``HPow.hPow, #[_, _, _, _, two, y]) := b.getAppFnArgs | throwError "div {e}"
        unless (← closedNat? two) == some 2 do throwError "div {e}"
        let x ← rNat a; let y ← rNat y
        TM.push { k := .shr, args := #[x, y], e, prop := false }
    | (``Min.min, #[_, _, a, b]) => viaEq e (← mkAppM ``Nat.min_def #[] >>= fun h => return mkApp2 h a b)
    | (``Max.max, #[_, _, a, b]) => viaEq e (← mkAppM ``Nat.max_def #[] >>= fun h => return mkApp2 h a b)
    | (``ite, #[_, p, _, a, b]) =>
      let c ← rProp p
      match (← get).nodes[c]!.k with
      | _ =>
        let x ← rNat a; let y ← rNat b
        TM.push { k := .ite, args := #[c, x, y], e, prop := false }
    | (``cond, #[_, b, x, y]) => viaEq e (← mkAppM ``cond_ite #[b, x, y])
    | (``List.foldl, _) | (``Option.getD, _) =>
      if (← get).runs then
        if let some (c, r) ← runsTerm? e 256 then
          let x ← rNat c
          return ← TM.push { k := .runs r, args := #[x], e, prop := false }
      unfold e
    | (``Bool.toNat, #[b]) => viaEq e (← mkAppM ``tn_boolNat #[b])
    | (``Int.toNat, #[y]) =>
      if y.isAppOfArity ``BitVec.toInt 2 then viaEq e (← mkAppM ``tn_toInt_toNat #[y.appArg!]) else
      let y' ← seeInts y
      if y' == y then unfold e else
      let r ← rNat (mkApp e.appFn! y')
      TM.push { k := .same, args := #[r], e, prop := false }
    | (``List.getD, #[_, l, i, d]) =>
      if !l.hasFVar && !d.hasFVar && (← closedNat? i).isNone then
        let f := mkLambda `i .default (mkConst ``Nat) (mkApp4 e.getAppFn (mkConst ``Nat) l (.bvar 0) d)
        table e f i
      else unfold e
    | (``BitVec.toNat, #[w, x]) =>
      let x := x.consumeMData
      let some wn ← closedNat? w | throwError "width {w}"
      match x.getAppFnArgs with
      | (``BitVec.ofNat, #[_, n]) => viaEq e (← mkAppM ``BitVec.toNat_ofNat #[n, w])
      | (``BitVec.ofNatLT, #[_, n, _]) =>
        let r ← rNat n
        TM.push { k := .same, args := #[r], e, prop := false }
      | (``HAdd.hAdd, #[_, _, _, _, a, b]) => viaEq e (← mkAppM ``BitVec.toNat_add #[a, b])
      | (``HSub.hSub, #[_, _, _, _, a, b]) => viaEq e (← mkAppM ``tn_sub #[a, b])
      | (``HMul.hMul, #[_, _, _, _, a, b]) => viaEq e (← mkAppM ``BitVec.toNat_mul #[a, b])
      | (``Neg.neg, #[_, _, a]) => viaEq e (← mkAppM ``tn_neg #[a])
      | (``HAnd.hAnd, #[_, _, _, _, a, b]) => viaEq e (← mkAppM ``BitVec.toNat_and #[a, b])
      | (``HOr.hOr, #[_, _, _, _, a, b]) => viaEq e (← mkAppM ``BitVec.toNat_or #[a, b])
      | (``HXor.hXor, #[_, _, _, _, a, b]) => viaEq e (← mkAppM ``BitVec.toNat_xor #[a, b])
      | (``Complement.complement, #[_, _, a]) => viaEq e (← mkAppM ``tn_not #[a])
      | (``HShiftLeft.hShiftLeft, #[_, t, _, _, a, n]) =>
        if (← whnfR t).isAppOf ``BitVec then viaEq e (← mkAppM ``tn_shl #[a, ← mkAppM ``BitVec.toNat #[n]]) else viaEq e (← mkAppM ``tn_shl #[a, n])
      | (``HShiftRight.hShiftRight, #[_, t, _, _, a, n]) =>
        if (← whnfR t).isAppOf ``BitVec then viaEq e (← mkAppM ``tn_shr #[a, ← mkAppM ``BitVec.toNat #[n]]) else viaEq e (← mkAppM ``tn_shr #[a, n])
      | (``BitVec.sshiftRight, #[_, a, n]) => viaEq e (← mkAppM ``tn_asr #[a, n])
      | (``BitVec.rotateRight, #[_, a, n]) => viaEq e (← mkAppM ``tn_ror #[a, n])
      | (``BitVec.extractLsb', #[_, o, n, a]) => viaEq e (← mkAppM ``tn_ext #[a, o, n])
      | (``BitVec.setWidth, #[_, v, a]) => viaEq e (← mkAppM ``BitVec.toNat_setWidth #[v, a])
      | (``BitVec.zeroExtend, #[_, v, a]) => viaEq e (← mkAppM ``BitVec.toNat_setWidth #[v, a])
      | (``BitVec.truncate, #[_, v, a]) => viaEq e (← mkAppM ``BitVec.toNat_setWidth #[v, a])
      | (``BitVec.signExtend, #[_, v, a]) => viaEq e (← mkAppOptM ``tn_sext #[none, some v, some a])
      | (``HAppend.hAppend, #[_, _, _, _, a, b]) => viaEq e (← mkAppM ``tn_app #[a, b])
      | (``BitVec.append, #[_, _, a, b]) => viaEq e (← mkAppM ``tn_app #[a, b])
      | (``BitVec.ofBool, #[b]) => viaEq e (← mkAppM ``tn_ofBool #[b])
      | (``ite, #[_, p, inst, a, b]) => viaEq e (← mkAppOptM ``tn_ite #[none, some a, some b, some p, some inst])
      | (``cond, #[_, b, u, v]) =>
        let r ← rNat (← mkAppM ``BitVec.toNat #[← mkAppM ``ite #[← mkEq b (mkConst ``true), u, v]])
        TM.push { k := .cast (← mkCongrArg (mkApp (mkConst ``BitVec.toNat) w) (← mkAppM ``cond_ite #[b, u, v])), args := #[r], e, prop := false }
      | (``List.getD, #[t, l, i, d]) =>
        if !l.hasFVar && !d.hasFVar && (← closedNat? i).isNone then
          let f := mkLambda `i .default (mkConst ``Nat) (mkApp2 e.getAppFn w (mkApp4 x.getAppFn t l (.bvar 0) d))
          table e f i
        else if (← closedNat? i).isSome && !l.isFVar then
          let l' ← whnfList l ((← closedNat? i).get! + 1)
          let some x' := nth l' ((← closedNat? i).get!) d | atom e x wn
          let r ← rNat (mkApp2 e.getAppFn w x')
          TM.push { k := .same, args := #[r], e, prop := false }
        else atom e x wn
      | _ =>
        if x.isFVar then atom e x wn else
        match ← tStep? x with
        | some x' =>
          let r ← rNat (mkApp2 e.getAppFn w x')
          TM.push { k := .same, args := #[r], e, prop := false }
        | none => atom e x wn
    | _ => unfold e
  bvW (a : Expr) : MetaM Expr := do
    let_expr BitVec w := ← whnfR (← inferType a) | throwError "width"
    return w
  unfold (e : Expr) : TM Nat := do
    let some e' ← tStep? e | throwError "number {e}"
    let r ← rNat e'
    TM.push { k := .same, args := #[r], e, prop := false }
  whnfList (l : Expr) (n : Nat) : MetaM Expr := do
    if n == 0 then return l
    let l ← whnf l
    let_expr List.cons t x xs := l | return l
    return mkApp3 l.getAppFn t x (← whnfList xs (n - 1))
  nth (l : Expr) (i : Nat) (d : Expr) : Option Expr :=
    match l.getAppFnArgs with
    | (``List.cons, #[_, x, xs]) => if i == 0 then some x else nth xs (i - 1) d
    | (``List.nil, _) => some d
    | _ => none

partial def rProp (e : Expr) : TM Nat := do
  let e := e.consumeMData
  if let some i := (← get).cache[e]? then return i
  let i ← go e
  modify fun s => { s with cache := s.cache.insert e i }
  return i
where
  viaEq (e : Expr) (h : Expr) : TM Nat := do
    let r ← rProp (← eqRhs h)
    TM.push { k := .cast h, args := #[r], e, prop := true }
  same (e e' : Expr) : TM Nat := do
    let r ← rProp e'
    TM.push { k := .same, args := #[r], e, prop := true }
  binN (k : TK) (a b : Expr) (e : Expr) : TM Nat := do
    let x ← rNat a; let y ← rNat b
    TM.push { k, args := #[x, y], e, prop := true }
  binP (k : TK) (a b : Expr) (e : Expr) : TM Nat := do
    let x ← rProp a; let y ← rProp b
    TM.push { k, args := #[x, y], e, prop := true }
  toN (a : Expr) : MetaM Expr := mkAppM ``BitVec.toNat #[a]
  isNat (t : Expr) : MetaM Bool := return (← whnfR t).isConstOf ``Nat
  go (e : Expr) : TM Nat := do
    if let .forallE _ p q _ := e then
      if q.hasLooseBVars then throwError "quantifier"
      return ← binP .pimp p q e
    match e.getAppFnArgs with
    | (``True, _) => TM.push { k := .ptrue, args := #[], e, prop := true }
    | (``False, _) => TM.push { k := .pfalse, args := #[], e, prop := true }
    | (``And, #[p, q]) => binP .pand p q e
    | (``Or, #[p, q]) => binP .por p q e
    | (``Not, #[p]) => do let x ← rProp p; TM.push { k := .pnot, args := #[x], e, prop := true }
    | (``Ne, #[t, a, b]) => same e (mkNot (mkApp3 (mkConst ``Eq [1]) t a b))
    | (``Iff, #[p, q]) => do
      let r ← rProp (← mkEq p q)
      TM.push { k := .cast (← mkAppM ``propext #[← mkAppM ``Iff.intro #[← mkAppM ``propext #[], ← mkAppM ``Eq.to_iff #[]]]), args := #[r], e, prop := true }
    | (``LT.lt, #[t, _, a, b]) =>
      if ← isNat t then binN .plt a b e else if (← isBV? t).isSome then same e (← mkAppM ``LT.lt #[← toN a, ← toN b])
      else if (← whnfR t).isConstOf ``Int then intOrder e a b true else throwError "order {e}"
    | (``LE.le, #[t, _, a, b]) =>
      if ← isNat t then binN .ple a b e else if (← isBV? t).isSome then same e (← mkAppM ``LE.le #[← toN a, ← toN b])
      else if (← whnfR t).isConstOf ``Int then intOrder e a b false else throwError "order {e}"
    | (``GT.gt, #[_, _, a, b]) => same e (← mkAppM ``LT.lt #[b, a])
    | (``GE.ge, #[_, _, a, b]) => same e (← mkAppM ``LE.le #[b, a])
    | (``ite, #[_, p, inst, a, b]) => viaEq e (mkApp4 (mkConst ``itep) p a b inst)
    | (``Eq, #[t, a, b]) =>
      if ← isNat t then return ← binN .peq a b e
      if (← isBV? t).isSome then return ← viaEq e (← mkAppM ``bv_eq #[a, b])
      let t ← whnfR t
      if t.isProp then return ← binP .piff a b e
      if t.isConstOf ``Int then
        if a.isAppOf ``BitVec.toInt && b.isAppOf ``BitVec.toInt then return ← viaEq e (← mkAppM ``tint_eq #[a.appArg!, b.appArg!])
      if t.isAppOfArity ``Option 1 then
        -- a value that may be missing
        match a.getAppFnArgs, b.getAppFnArgs with
        | (``ite, #[_, p, inst, x, y]), _ => return ← viaEq e (← mkAppOptM ``ite_eq_left_side #[none, some p, some inst, some x, some y, some b])
        | _, (``ite, _) => return ← viaEq e (← mkAppOptM ``eq_comm' #[none, some a, some b])
        | (``Option.none, _), (``Option.none, _) => return ← viaEq e (← mkAppM ``eq_self #[a])
        | (``Option.some, #[_, x]), (``Option.none, _) => return ← viaEq e (← mkAppM ``some_none #[x])
        | (``Option.none, _), (``Option.some, #[_, x]) => return ← viaEq e (← mkAppM ``none_some #[x])
        | (``Option.some, #[_, x]), (``Option.some, #[_, y]) => return ← viaEq e (← mkAppM ``Option.some.injEq #[x, y])
        | _, _ => throwError "equation {e}"
      unless t.isConstOf ``Bool do throwError "equation {e}"
      if b.isConstOf ``false then return ← viaEq e (← mkAppM ``eq_ff #[a])
      unless b.isConstOf ``true do return ← viaEq e (← mkAppM ``bool_eq #[a, b])
      match a.getAppFnArgs with
      | (``Bool.true, _) => same' e (mkConst ``True) (← mkDecideProof (← mkEq e (mkConst ``True)))
      | (``Bool.false, _) => same' e (mkConst ``False) (← mkDecideProof (← mkEq e (mkConst ``False)))
      | (``Bool.and, #[x, y]) => viaEq e (mkApp2 (mkConst ``and_tt) x y)
      | (``Bool.or, #[x, y]) => viaEq e (mkApp2 (mkConst ``or_tt) x y)
      | (``Bool.not, #[x]) => viaEq e (mkApp (mkConst ``not_tt) x)
      | (``Bool.xor, #[x, y]) => viaEq e (mkApp2 (mkConst ``xor_tt) x y)
      | (``Decidable.decide, #[p, inst]) => viaEq e (mkApp2 (mkConst ``dec_tt) p inst)
      | (``BEq.beq, #[_, _, x, y]) => viaEq e (← mkAppM ``beq_tt #[x, y])
      | (``bne, #[_, _, x, y]) => viaEq e (← mkAppM ``bne_tt #[x, y])
      | (``ite, #[_, p, inst, x, y]) => viaEq e (mkApp4 (mkConst ``ite_tt) p inst x y)
      | (``cond, #[_, c, x, y]) => viaEq e (← mkAppM ``congrArg #[← withLocalDeclD `b (mkConst ``Bool) fun b => do mkLambdaFVars #[b] (← mkEq b (mkConst ``true)), ← mkAppM ``cond_ite #[c, x, y]])
      | (``BitVec.msb, #[_, x]) => viaEq e (← mkAppM ``msb_true #[x])
      | (``BitVec.getLsbD, #[_, x, i]) => viaEq e (← mkAppM ``bit_true #[x, i])
      | (``Nat.testBit, #[x, i]) => viaEq e (← mkAppM ``test_tt #[x, i])
      | (``BitVec.ult, #[_, x, y]) => viaEq e (← mkAppM ``ult_true #[x, y])
      | (``BitVec.ule, #[_, x, y]) => viaEq e (← mkAppM ``ule_true #[x, y])
      | (``BitVec.slt, #[_, x, y]) => viaEq e (← mkAppM ``slt_tt #[x, y])
      | (``BitVec.sle, #[_, x, y]) => viaEq e (← mkAppM ``sle_tt #[x, y])
      | _ =>
        let some a' ← tStep? a | throwError "condition {e}"
        same e (mkApp3 e.getAppFn (mkConst ``Bool) a' b)
    | _ =>
      let some e' ← tStep? e | throwError "proposition {e}"
      same e e'
  same' (e e' h : Expr) : TM Nat := do
    let r ← rProp e'
    TM.push { k := .cast h, args := #[r], e, prop := true }
  /-- A signed value of a word against an integer literal. -/
  intOrder (e a b : Expr) (isLt : Bool) : TM Nat := do
    let e' ← seeInts e
    if e' != e then return ← same e e'
    let (x, c, left) ← (match a.isAppOfArity ``BitVec.toInt 2, b.isAppOfArity ``BitVec.toInt 2, a.int?, b.int? with
      | true, _, _, some c => pure (a.appArg!, c, true)
      | _, true, some c, _ => pure (b.appArg!, c, false)
      | _, _, _, _ => throwError "order {e}" : TM (Expr × Int × Bool))
    let some w ← isBV? (← inferType x) | throwError "order {e}"
    if w == 0 || c + 2 ^ (w - 1) < 0 then throwError "order {e}"
    let n := (c + 2 ^ (w - 1)).toNat
    let wE := (if left then a else b).appFn!.appArg!
    let hw ← mkDecideProof (← mkAppM ``Ne #[wE, mkNatLit 0])
    let intTy := mkConst ``Int
    let nE := mkNatLit n
    let hn := mkApp2 (mkConst ``Eq.refl [1]) intTy (← mkAppOptM ``Nat.cast #[some intTy, none, some nE])
    let lem := match left, isLt with
      | true, true => ``tint_lt_lit | true, false => ``tint_le_lit | false, true => ``lit_lt_tint | false, false => ``lit_le_tint
    viaEq e (mkAppN (mkConst lem) #[wE, hw, x, if left then b else a, nE, hn])
end

/-- Value of a node: tables, the same as an expression, the proof. -/
structure TVal where
  l : List Nat := []
  le : Expr
  h : Expr
  deriving Inhabited

def listE (l : List Nat) : Expr :=
  l.foldr (fun n e => mkApp3 (mkConst ``List.cons [0]) (mkConst ``Nat) (mkRawNatLit n) e) (mkApp (mkConst ``List.nil [0]) (mkConst ``Nat))
def tRfl : Expr := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``true)

def trimL (l : List Nat) : List Nat := (l.reverse.dropWhile (· == 0)).reverse

/-! ### Tables at an index of many bits: the block rule of `Blocks.lean` -/

/-- A number of the node graph as `c + ch * (t / 2 ^ o) + cl * (t % 2 ^ o) + cr * R`, where `t` is the only input and `R` the
value of the table node `r`, whose index the low bits do not reach. `rm` bounds `R`. A guess: it is proved afterwards. -/
structure Aff where
  c : Nat := 0
  ch : Nat := 0
  cl : Nat := 0
  cr : Nat := 0
  r : Option Nat := none
  rm : Nat := 0
  /-- not 0: the number is `t / 2 ^ sh` instead, on the way to `t / 2 ^ o` -/
  sh : Nat := 0
  deriving Inhabited

/-- The shape `fun i => rdP T i n` of a read from a table: the number `T` and how many bytes are read. -/
def romTable? (f : Expr) : Option (Expr × Nat) :=
  match f with
  | .lam _ _ b _ =>
    match b.getAppFnArgs with
    | (``rdP, #[T, i, n]) => if i == .bvar 0 && T.rawNatLit?.isSome then (n.nat? <|> n.rawNatLit?).map (T, ·) else none
    | _ => none
  | _ => none

/-- The guess for every node, for blocks of `2 ^ o` assignments of `N` input bits. -/
def affOf (st : TSt) (N o : Nat) : Array (Option Aff) := Id.run do
  let two := 2 ^ o
  let ub (f : Aff) : Nat := f.c + f.ch * (2 ^ (N - o) - 1) + f.cl * (two - 1) + f.cr * f.rm
  let isConst (f : Aff) : Bool := f.ch == 0 && f.cl == 0 && f.cr == 0 && f.sh == 0
  let isAtom (f : Aff) : Bool := f.c == 0 && f.ch == two && f.cl == 1 && f.cr == 0
  let scale (m : Nat) (f : Aff) : Aff := { f with c := m * f.c, ch := m * f.ch, cl := m * f.cl, cr := m * f.cr }
  let modk (k : Nat) (f : Aff) : Option Aff :=
    if f.sh != 0 then (if N - f.sh ≤ k then some f else none) else
    if ub f < 2 ^ k then some f else if isAtom f && k == o then some { cl := 1 } else none
  let mut out : Array (Option Aff) := #[]
  for i in [0:st.nodes.size] do
    let n := st.nodes[i]!
    let arg (j : Nat) : Option Aff := (out[n.args[j]!]?).getD none
    let r : Option Aff :=
      if n.prop then none else
      match n.k with
      | .lit k => some { c := k }
      | .atom _ => some { ch := two, cl := 1 }
      | .add =>
        match arg 0, arg 1 with
        | some x, some y =>
          if x.sh != 0 || y.sh != 0 || (x.cr != 0 && y.cr != 0 && x.r != y.r) then none
          else some { c := x.c + y.c, ch := x.ch + y.ch, cl := x.cl + y.cl, cr := x.cr + y.cr, r := x.r <|> y.r, rm := max x.rm y.rm }
        | _, _ => none
      | .mul =>
        match arg 0, arg 1 with
        | some x, some y => if x.sh != 0 || y.sh != 0 then none else if isConst x then some (scale x.c y) else if isConst y then some (scale y.c x) else none
        | _, _ => none
      | .mod k => (arg 0).bind (modk k)
      | .div k =>
        match arg 0 with
        | some x =>
          if k == 0 then some x else
          let below := if x.sh != 0 then some x.sh else if isAtom x then some 0 else none
          if let some j := below then (if j + k == o then some { ch := 1 } else if j + k < o then some { sh := j + k } else none) else if isConst x then some { c := x.c / 2 ^ k } else none
        | none => none
      | .and =>
        match arg 0, arg 1 with
        | some x, some y => if isConst y then (log2? (y.c + 1)).bind fun k => modk k x else none
        | _, _ => none
      | .or =>
        -- parts that share no bit: a sum
        match arg 0, arg 1 with
        | some x, some y =>
          let apart (x y : Aff) : Bool := let m := 2 ^ ((ub y).log2 + 1); x.c % m == 0 && x.ch % m == 0 && x.cl % m == 0 && x.cr % m == 0
          if (x.cr == 0 || y.cr == 0) && (apart x y || apart y x) then
            some { c := x.c + y.c, ch := x.ch + y.ch, cl := x.cl + y.cl, cr := x.cr + y.cr, r := x.r <|> y.r, rm := max x.rm y.rm } else none
        | _, _ => none
      | .cast _ => arg 0
      | .same => arg 0
      | .tab f _ _ _ _ =>
        match arg 0, romTable? f with
        | some x, some (_, sz) =>
          if x.cl != 0 || x.cr != 0 || x.sh != 0 then none else some { cr := 1, r := some i, rm := 2 ^ (8 * sz) - 1 }
        | _, _ => none
      | _ => none
    out := out.push r
  return out

/-- `f₁ → … → goal` by linear arithmetic, for `n` facts. -/
def omegaArrow (n : Nat) (ty : Expr) : MetaM Expr := do
  let m ← mkFreshExprMVar ty
  let known := (← getLCtx).getFVarIds
  let (_, g) ← m.mvarId!.introN n
  let g? ← g.withContext g.falseOrByContra
  if let some g := g? then
    let new ← g.withContext do return (← getLCtx).foldl (init := []) fun l d => if known.contains d.fvarId then l else d.toExpr :: l
    g.withContext do Lean.Elab.Tactic.Omega.omega new g {}
  instantiateMVars m

/-- The same with the signed values (`BitVec.toInt`) and their numbers (`Int.toNat`) as unknowns: `omega` has rules of its own for them,
and with several cases it loses facts. -/
partial def omegaGen (n : Nat) (ty : Expr) : MetaM Expr := do
  for (nm, k, α) in [(``Int.toNat, 1, mkConst ``Nat), (``BitVec.toInt, 2, mkConst ``Int)] do
    if let some t := ty.find? fun t => t.isAppOfArity nm k && !t.hasLooseBVars then
      let h ← withLocalDeclD `n α fun x => do
        mkLambdaFVars #[x] (← omegaGen n (ty.replace fun u => if u == t then some x else none))
      return mkApp h t
  omegaArrow n ty

/-- Linear arithmetic over the given facts only. -/
def omegaFacts (facts : Array Expr) (goal : Expr) : MetaM (Option Expr) := do
  let saved ← saveState
  try
    let tys ← facts.mapM fun f => do instantiateMVars (← inferType f)
    let ty ← tys.foldrM (fun t ty => mkArrow t ty) goal
    let signed := (ty.find? fun t => t.isAppOfArity ``BitVec.toInt 2).isSome
    let h ← if signed then (try omegaGen facts.size ty catch _ => do saved.restore; omegaArrow facts.size ty) else omegaArrow facts.size ty
    return some (mkAppN h facts)
  catch ex =>
    saved.restore
    if (← IO.getEnv "W2L_SYNC").isSome then
      ttLog fun _ => return s!"omega over facts: {((← ex.toMessageData.toString).replace "\n" " ").take 1500}"
    return none

/-- For linear arithmetic: a remainder that changes nothing is said so. The node facts `l = r % m` (a node before its
arguments) are read from the arguments up; where `r < m` follows from the facts read so far, `r % m = r` joins them. A chain of
several remainders with a product in between is otherwise beyond `omega`, which eliminates exactly only at coefficient one. -/
def modFree (base nf : Array Expr) : MetaM (Array Expr) := do
  let mut below := base
  let mut extra := #[]
  for f in nf.reverse do
    below := below.push f
    let ty ← instantiateMVars (← inferType f)
    let some (α, _, r) := ty.eq? | continue
    unless α.isConstOf ``Nat do continue
    let (``HMod.hMod, #[_, _, _, _, x, m]) := r.getAppFnArgs | continue
    if let some h ← omegaFacts below (← mkAppM ``LT.lt #[x, m]) then
      let same := mkExpectedPropHint (← mkAppM ``Nat.mod_eq_of_lt #[h]) (← mkEq r x)
      below := below.push same
      extra := extra.push same
  return nf ++ extra

/-- A theorem of its own. With `W2L_SYNC` the kernel's check is waited for and its time is logged. -/
def auxThm (what : String) (ty h : Expr) : MetaM Expr := do
  let r ← mkAuxTheorem ty h (zetaDelta := true)
  if (← IO.getEnv "W2L_SYNC").isSome then
    let t0 ← IO.monoMsNow
    let _ ← IO.wait (← getEnv).checked
    ttLog fun _ => return s!"kernel {(← IO.monoMsNow) - t0} ms {what}"
  return r

def kernelNat (e : Expr) : MetaM Nat := do
  match ← quickWhnf e with
  | .ok r =>
    match r.rawNatLit? <|> r.nat? with
    | some n => return n
    | none => throwError "block: no number"
  | .error _ => throwError "block: evaluation failed"

/-- the bytes of a table for the search: a read from the number copies all of it -/
def tableBytes (T len : Nat) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity len
  let mut b := 0
  while 1024 * b < len do
    let part := (T >>> (8192 * b)) % 2 ^ 8192
    for i in [0:min 1024 (len - 1024 * b)] do out := out.push (UInt8.ofNat (part >>> (8 * i) % 256))
    b := b + 1
  return out
def readBytes (t : ByteArray) (i n : Nat) : Nat := Id.run do
  let mut v := 0
  for k in (List.range n).reverse do v := 256 * v + (if h : i + k < t.size then t[i + k].toNat else 0)
  return v
def tableSize (T : Nat) : Nat := if T == 0 then 1 else T.log2 / 8 + 1

/-- `∀ j, j < n → Q j` from stretches of `step` indices. `part j0 m` proves `∀ i, i < m → Q (j0 + i)`. -/
def uptoParts (Q : Expr) (n step : Nat) (part : Nat → Nat → MetaM Expr) : MetaM Expr := do
  let mut h := mkApp (mkConst ``upto_zero) Q
  let mut j := 0
  while j < n do
    let m := min step (n - j)
    let p ← part j m
    h := mkAppN (mkConst ``upto_more) #[Q, mkRawNatLit j, mkRawNatLit m, h, p]
    j := j + m
  return h

/-- The first `len` bytes of the table `U` as a number `T`, with the proof of `Packed U len T`, a theorem of its own. -/
def packedTable (U : Expr) (len : Nat) : MetaM (Expr × Expr) := do
  let some u := U.rawNatLit? | throwError "block: table"
  let TE := mkRawNatLit (u % 2 ^ (8 * len))
  let stmt := mkApp3 (mkConst ``Packed) U (mkRawNatLit len) TE
  let h ← auxThm "packed" stmt (mkApp4 (mkConst ``packed_of) U (mkRawNatLit len) TE (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``true)))
  return (TE, h)
/-- the read `rdT U len T n i` -/
def rdTE (U : Expr) (len : Nat) (T : Expr) (n : Nat) (i : Expr) : Expr := mkAppN (mkConst ``rdT) #[U, mkRawNatLit len, T, mkNatLit n, i]
/-- the proof of `rdP U i n = rdT U len T n i` -/
def rdTEq (U : Expr) (len : Nat) (T h : Expr) (n : Nat) (i : Expr) : Expr := mkAppN (mkConst ``rdT_eq) #[U, mkRawNatLit len, T, h, mkNatLit n, i]

/-- The equations of the nodes below `root` that linear arithmetic can use: what a node equals in terms of its
arguments where that is not visible in the term, and the bound of a value read from a table. Tables are not entered. -/
partial def nodeFacts (st : TSt) (root : Nat) : MetaM (Array Expr) := do
  let mut out := #[]
  let mut seen : Std.HashSet Nat := {}
  let mut todo := #[root]
  while !todo.isEmpty do
    let i := todo.back!
    todo := todo.pop
    if seen.contains i then continue
    seen := seen.insert i
    let n := st.nodes[i]!
    if n.prop then
      todo := todo ++ n.args
      continue
    let ce (j : Nat) : Expr := st.nodes[n.args[j]!]!.e
    match n.k with
    | .tab f _ _ _ _ =>
      if let some (T, sz) := romTable? f then
        out := out.push (mkExpectedPropHint (mkApp3 (mkConst ``rdP_lt) T (ce 0) (mkNatLit sz)) (← mkAppM ``LT.lt #[n.e, mkNatLit (2 ^ (8 * sz))]))
    | .cast h =>
      -- the equation about the node as it is written: linear arithmetic compares terms by their form
      out := out.push (mkExpectedPropHint h (← mkEq n.e (ce 0)))
      todo := todo.push n.args[0]!
    | .same =>
      out := out.push (mkExpectedPropHint (← mkEqRefl n.e) (← mkEq n.e (ce 0)))
      todo := todo.push n.args[0]!
    | .ite =>
      -- a conditional value is an unknown for linear arithmetic: its two cases
      if let #[α, c, inst, x, y] := n.e.getAppArgs then
        out := out.push (mkAppN (mkConst ``ite_imp_pos) #[α, c, inst, x, y])
        out := out.push (mkAppN (mkConst ``ite_imp_neg) #[α, c, inst, x, y])
      todo := todo ++ n.args
    | .and =>
      if let .lit c := st.nodes[n.args[1]!]!.k then
        if let some k := log2? (c + 1) then
          let rhs ← mkAppM ``HMod.hMod #[ce 0, mkNatLit (2 ^ k)]
          out := out.push (mkExpectedPropHint (mkApp2 (mkConst ``Nat.and_two_pow_sub_one_eq_mod) (ce 0) (mkNatLit k)) (← mkEq n.e rhs))
      todo := todo ++ n.args
    | .div k | .mod k =>
      -- a divisor that is a number, but not written as one
      let args := n.e.getAppArgs
      if args.size == 6 && (args[5]!.nat? <|> args[5]!.rawNatLit?).isNone then
        out := out.push (mkExpectedPropHint (← mkEqRefl n.e) (← mkEq n.e (mkApp2 (mkAppN n.e.getAppFn (args.extract 0 4)) (ce 0) (mkNatLit (2 ^ k)))))
      todo := todo ++ n.args
    | _ =>
      -- a factor or a summand that is a number, but not written as one: linear arithmetic needs the number
      if (n.k matches .add | .mul | .sub) && n.args.size == 2 then
        let args := n.e.getAppArgs
        if args.size == 6 then
          let litOf (j : Nat) : Option Nat := match st.nodes[n.args[j]!]!.k with | .lit k => some k | _ => none
          let plain (x : Expr) : Bool := (x.nat? <|> x.rawNatLit?).isSome
          let a' := match litOf 0 with | some k => if plain args[4]! then args[4]! else mkNatLit k | none => args[4]!
          let b' := match litOf 1 with | some k => if plain args[5]! then args[5]! else mkNatLit k | none => args[5]!
          if a' != args[4]! || b' != args[5]! then
            let e' := mkAppN n.e.getAppFn (((args.extract 0 4).push a').push b')
            out := out.push (mkExpectedPropHint (← mkEqRefl n.e) (← mkEq n.e e'))
      todo := todo ++ n.args
  return out

/-- For linear arithmetic: each `a ||| b` below `root` whose parts share no bit, as the sum, with what the facts prove about the parts. -/
def orSums (st : TSt) (root : Nat) (facts : Array Expr) : MetaM (Array Expr) := do
  let mut out := #[]
  let mut below : Std.HashSet Nat := {root}
  for i in (List.range (root + 1)).reverse do
    if below.contains i then
      if st.nodes[i]!.k matches .tab .. then continue
      for j in st.nodes[i]!.args do below := below.insert j
  for i in [0:root + 1] do
    unless below.contains i do continue
    let n := st.nodes[i]!
    unless n.k matches .or do continue
    let a := st.nodes[n.args[0]!]!.e; let b := st.nodes[n.args[1]!]!.e
    let multiple (x y : Nat) : MetaM (Option (Nat × Expr × Expr)) := do
      let xe := st.nodes[x]!.e; let ye := st.nodes[y]!.e
      -- the number of low bits that are free in `x`: from the least width that holds `y`
      for i in [1:17] do
        let p ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit i]
        let some hy ← omegaFacts (facts ++ out) (← mkAppM ``LT.lt #[ye, p]) | continue
        let some hx ← omegaFacts (facts ++ out) (← mkEq (← mkAppM ``HMod.hMod #[xe, p]) (mkNatLit 0)) | return none
        return some (i, hx, hy)
      return none
    if let some (i, ha, hb) ← multiple n.args[0]! n.args[1]! then
      out := out.push (mkExpectedPropHint (mkAppN (mkConst ``or_eq_sum) #[a, b, mkNatLit i, ha, hb]) (← mkEq n.e (← mkAdd a b)))
    else if let some (i, hb, ha) ← multiple n.args[1]! n.args[0]! then
      out := out.push (mkExpectedPropHint (mkAppN (mkConst ``or_eq_sum') #[a, b, mkNatLit i, ha, hb]) (← mkEq n.e (← mkAdd a b)))
  return out

/-- Bit planes of the values: plane `b` has bit `j` set when bit `b` of `vs[j]` is set. -/
def planesOf (vs : Array Nat) : List Nat := Id.run do
  let w := vs.foldl (fun w v => max w (if v == 0 then 0 else v.log2 + 1)) 1
  let mut out := []
  for b in (List.range w).reverse do
    let mut p := 0
    for j in (List.range vs.size).reverse do
      p := 2 * p + (if vs[j]!.testBit b then 1 else 0)
    out := p :: out
  return out

/-- A fact about a word as a fact about its number, for linear arithmetic: `(x >>> c).toNat ≤ n`, `n ≤ (x >>> c).toNat`
(also with `<`) and `x >>> c = v` become facts about `x.toNat / 2 ^ c`; `x.toNat ≤ n` and `n ≤ x.toNat` stay. Gives the word `x`,
the upper and the lower bound of `x.toNat` that the fact implies, and the proof of the fact in the new form. -/
def wordFact (h : Expr) : MetaM (Option (Expr × Option Nat × Option Nat × Expr)) := do
  let ty ← instantiateMVars (← inferType h)
  let lit (e : Expr) : Option Nat := e.nat? <|> e.rawNatLit?
  let word (e : Expr) : Option (Expr × Option Nat) :=
    if e.isAppOfArity ``BitVec.toNat 2 then
      match e.appArg!.getAppFnArgs with
      | (``HShiftRight.hShiftRight, #[_, cTy, _, _, y, c]) => if cTy.isConstOf ``Nat then (lit c).map fun cn => (y, some cn) else none
      | _ => some (e.appArg!, none)
    else none
  match ty.getAppFnArgs with
  | (``Eq, #[α, l, r]) =>
    let (``HShiftRight.hShiftRight, #[_, cTy, _, _, y, c]) := l.getAppFnArgs | return none
    unless cTy.isConstOf ``Nat && (← isBV? α).isSome && !r.hasFVar do return none
    let some cn := lit c | return none
    let some n ← closedNat? (← mkAppM ``BitVec.toNat #[r]) | return none
    let stmt ← mkEq (← mkAppM ``HDiv.hDiv #[← mkAppM ``BitVec.toNat #[y], ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit cn]]) (mkNatLit n)
    return some (y, some ((n + 1) * 2 ^ cn - 1), some (n * 2 ^ cn), mkExpectedPropHint (← mkAppM ``shr_eq #[h]) stmt)
  | (``LE.le, #[_, _, l, r]) | (``LT.lt, #[_, _, l, r]) =>
    let isLe := ty.isAppOf ``LE.le
    match word l, lit r, lit l, word r with
    | some (y, c?), some n, _, _ =>
      if !isLe && n == 0 then return none
      let hi := if isLe then n else n - 1
      match c? with
      | some cn => return some (y, some ((hi + 1) * 2 ^ cn - 1), none, ← mkAppM (if isLe then ``shr_le else ``shr_lt) #[h])
      | none => return some (y, some hi, none, h)
    | _, _, some n, some (y, c?) =>
      let lo := if isLe then n else n + 1
      match c? with
      | some cn => return some (y, none, some (lo * 2 ^ cn), ← mkAppM (if isLe then ``shr_ge else ``shr_gt) #[h])
      | none => return some (y, none, some lo, h)
    | _, _, _, _ => return none
  | _ => return none

/-- Truth tables for values that are read from a table of the image at an index of many bits (`TV.blk`).
There is one input `t` of `N` bits, `a` is the assignment with `hN : a < 2 ^ N` and `hat : a / 2 ^ 0 % 2 ^ N = t`.
For a table node whose index is `q0 + S * (base (t / 2 ^ o) + t % 2 ^ o)`, where `base` may read a first table at an
index that depends on `t / 2 ^ o` only, every node above it that is a function of its value alone gets its tables here:
the answer maps such nodes (those that other nodes use) to their tables, and the nodes below are not needed any more. -/
def blockVals (st : TSt) (N : Nat) (a hN hat : Expr) (hyps : Array Expr) (roots : Array Nat) : MetaM (Std.HashMap Nat TVal) := do
  let mut out : Std.HashMap Nat TVal := {}
  if st.atoms.size != 1 then return out
  let at_ := st.atoms[0]!
  let t := at_.e
  unless t.isAppOfArity ``BitVec.toNat 2 do return out
  let x := t.appArg!
  let natTy := mkConst ``Nat
  let need0 : Std.HashSet Nat := Id.run do
    let mut need : Std.HashSet Nat := {}
    for r in roots do need := need.insert r
    for i in (List.range st.nodes.size).reverse do
      if need.contains i then for j in st.nodes[i]!.args do need := need.insert j
    return need
  -- what the facts say about the size of the input
  let mut U := 2 ^ N - 1
  let mut facts : Array Expr := #[mkExpectedPropHint at_.h (← mkAppM ``LT.lt #[t, mkNatLit (2 ^ N)])]
  for h in hyps do
    let some (y, up?, _, prf) ← wordFact h | continue
    unless y == x do continue
    facts := facts.push prf
    if let some u := up? then U := min U u
  let two (k : Nat) : MetaM Expr := mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit k]
  let mut cands : Array Nat := #[]
  for n in st.nodes do
    match n.k with
    | .div k => if 0 < k && k < N && !cands.contains k then cands := cands.push k
    | .mod k => if 0 < k && k < N && !cands.contains k then cands := cands.push k
    | .and =>
      if let .lit c := st.nodes[n.args[1]!]!.k then
        if let some k := log2? (c + 1) then if 0 < k && k < N && !cands.contains k then cands := cands.push k
    | _ => pure ()
  if 8 < N && !cands.contains 8 then cands := cands.push 8
  let tRfl' := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``true)
  let mut planned : Std.HashSet Nat := {}
  ttLog fun _ => return s!"tt: block: {need0.size} nodes, stretches {cands}, tables {(st.nodes.zipIdx.filter (·.1.k matches .tab ..)).map (·.2)}"
  for o in cands do
    let aff := affOf st N o
    for ti in [0:st.nodes.size] do
      unless need0.contains ti do continue
      if planned.contains ti then continue
      let .tab f _ _ _ _ := st.nodes[ti]!.k | continue
      let idxN := st.nodes[ti]!.args[0]!
      let some ix := aff[idxN]! | continue
      ttLog fun _ => return s!"tt: block: 2^{o}, table {ti}: index {ix.c} + {ix.ch} high + {ix.cl} low + {ix.cr} entry, shift {ix.sh}"
      if ix.sh != 0 || ix.cl == 0 || (ix.cr == 0 && ix.ch == 0) then continue
      let S := ix.cl
      if ix.cr % S != 0 || ix.ch % S != 0 then continue
      let some (U2, bytes) := romTable? f | continue
      let q0 := ix.c % S; let d' := ix.c / S; let A' := ix.cr / S; let B' := ix.ch / S
      let saved ← saveState
      try
        let H := min (2 ^ (N - o)) (U / 2 ^ o + 1)
        ttLog fun _ => return s!"{← IO.monoMsNow} tt: block: start, table node {ti}"
        let xh ← mkAppM ``HDiv.hDiv #[t, ← two o]
        let xl ← mkAppM ``HMod.hMod #[t, ← two o]
        let cond ← mkAppM ``LT.lt #[xh, mkNatLit H]
        let facts' := facts
        let withSums (root : Nat) : MetaM (Array Expr) := do
          let fs := facts' ++ (← modFree facts' (← nodeFacts st root))
          return fs ++ (← orSums st root fs)
        let some hH ← omegaFacts facts cond | throwError "block: bound of the high part"
        let idxE := st.nodes[idxN]!.e
        -- `A' * R + B' * h + d'`, the first entry of the block
        let lin (R hv : Expr) : MetaM Expr := do
          let s ← mkMul (mkNatLit B') hv
          let s ← if A' == 0 then pure s else mkAdd (← mkMul (mkNatLit A') R) s
          mkAdd s (mkNatLit d')
        let full (R : Expr) : MetaM Expr := do
          mkAdd (mkNatLit q0) (← mkMul (mkNatLit S) (← mkAdd (← lin R xh) xl))
        -- the first table
        let mut rd1 : Expr → Expr := id
        let mut i1v := mkNatLit 0
        let mut e3 : Option Expr := none
        let mut p1 := 0; let mut q1 := 0
        let mut first : Nat → Nat := fun _ => 0
        let mut rE := mkNatLit 0
        if A' != 0 then
          let some ri := ix.r | throwError "block: first table"
          let .tab f1 _ _ _ _ := st.nodes[ri]!.k | throwError "block: first table"
          let some (U1, n1) := romTable? f1 | throwError "block: first table"
          let i1 := st.nodes[ri]!.args[0]!
          let some a1 := aff[i1]! | throwError "block: first index"
          p1 := a1.ch; q1 := a1.c
          let len1 := a1.ch * (H - 1) + a1.c + n1
          let (T1, hP1) ← packedTable U1 len1
          let bs1 := tableBytes T1.rawNatLit?.get! len1
          first := fun h => readBytes bs1 (a1.ch * h + a1.c) n1
          rd1 := rdTE U1 len1 T1 n1
          i1v ← mkAdd (← mkMul (mkNatLit a1.ch) xh) (mkNatLit a1.c)
          let some h1 ← omegaFacts (← withSums i1) (← mkEq st.nodes[i1]!.e i1v) | throwError "block: first index"
          rE := st.nodes[ri]!.e
          let e3a ← mkCongrArg f1 h1
          let e3b := mkExpectedPropHint (rdTEq U1 len1 T1 hP1 n1 i1v) (← mkEq (mkApp f1 i1v) (rd1 i1v))
          e3 := some (mkExpectedPropHint (← mkEqTrans (mkExpectedPropHint e3a (← mkEq rE (mkApp f1 i1v))) e3b) (← mkEq rE (rd1 i1v)))
        let some e2 ← omegaFacts (← withSums idxN) (← mkEq idxE (← full rE)) | throwError "block: index"
        let rd1' := rd1; let i1v' := i1v
        let e3' := e3
        let e2 ← match e3' with
          | some h3 => do
            let ctx ← withLocalDeclD `R natTy fun R => do mkLambdaFVars #[R] (← full R)
            mkEqTrans e2 (mkExpectedPropHint (← mkCongrArg ctx h3) (← mkEq (← full rE) (← full (rd1' i1v'))))
          | none => pure e2
        let p1' := p1; let q1' := q1
        let baseE ← withLocalDeclD `h natTy fun hv => do
          let R := rd1' (← mkAdd (← mkMul (mkNatLit p1') hv) (mkNatLit q1'))
          mkLambdaFVars #[hv] (← lin R hv)
        -- where the blocks start, and how many entries they reach
        let bases := ((List.range H).map fun h => A' * first h + B' * h + d').toArray
        ttLog fun _ => return s!"{← IO.monoMsNow} tt: block: first entries of {H} blocks"
        let n := bases.foldl max 0 + 2 ^ o
        let len2 := q0 + S * (n - 1) + bytes
        let (T2, hP2) ← packedTable U2 len2
        let rd2 (i : Expr) : Expr := rdTE U2 len2 T2 bytes i
        let bs2 := tableBytes T2.rawNatLit?.get! len2
        -- the values of the nodes, for the search
        let mut value : Std.HashMap Nat (Array Nat) := {}
        value := value.insert ti ((List.range n).map fun j => readBytes bs2 (q0 + S * j) bytes).toArray
        let nEntries := n
        -- the nodes above the table that are functions of its index alone
        let mut body : Std.HashMap Nat Expr := {}
        let mut ceq : Std.HashMap Nat Expr := {}
        let inst (b : Expr) : Expr := b.instantiate1 idxE
        body := body.insert ti (rd2 (.bvar 0))
        ceq := ceq.insert ti (mkExpectedPropHint (rdTEq U2 len2 T2 hP2 bytes idxE) (← mkEq st.nodes[ti]!.e (rd2 idxE)))
        for j in [ti + 1:st.nodes.size] do
          let n := st.nodes[j]!
          if n.prop || n.args.isEmpty then continue
          let inC (c : Nat) : Bool := body.contains c
          let isLit (c : Nat) : Bool := st.nodes[c]!.k matches .lit _
          unless n.args.any inC do continue
          unless n.args.all fun c => inC c || isLit c do continue
          let c0 := n.args[0]!
          let args := n.e.getAppArgs
          let num (c : Nat) (i : Nat) : Nat := match st.nodes[c]!.k with | .lit k => k | _ => (value[c]?.getD #[]).getD i 0
          let op2 (f : Nat → Nat → Nat) : Array Nat := ((List.range nEntries).map fun i => f (num c0 i) (num n.args[1]! i)).toArray
          match n.k with
          | .add => value := value.insert j (op2 (· + ·))
          | .mul => value := value.insert j (op2 (· * ·))
          | .sub => value := value.insert j (op2 (· - ·))
          | .and => value := value.insert j (op2 Nat.land)
          | .or => value := value.insert j (op2 Nat.lor)
          | .xor => value := value.insert j (op2 Nat.xor)
          | .mod k => value := value.insert j ((value[c0]?.getD #[]).map (· % 2 ^ k))
          | .div k => value := value.insert j ((value[c0]?.getD #[]).map (· / 2 ^ k))
          | .cast _ | .same => value := value.insert j (value[c0]?.getD #[])
          | _ => pure ()
          let binary : Bool := n.k matches .add | .mul | .and | .or | .xor | .sub
          let unary : Bool := n.k matches .mod _ | .div _
          if (binary || unary) && args.size == 6 then
            let fn := mkAppN n.e.getAppFn (args.extract 0 4)
            if binary then
              let c1 := n.args[1]!
              let b0 := if inC c0 then body[c0]! else args[4]!
              let b1 := if inC c1 then body[c1]! else args[5]!
              let bd := mkApp2 fn b0 b1
              let pr ← if inC c0 && inC c1 then mkCongr (← mkCongrArg fn ceq[c0]!) ceq[c1]!
                else if inC c0 then mkCongrArg (mkLambda `z .default natTy (mkApp2 fn (.bvar 0) args[5]!)) ceq[c0]!
                else mkCongrArg (mkApp fn args[4]!) ceq[c1]!
              body := body.insert j bd
              ceq := ceq.insert j (mkExpectedPropHint pr (← mkEq n.e (inst bd)))
            else
              let bd := mkApp2 fn body[c0]! args[5]!
              let pr ← mkCongrArg (mkLambda `z .default natTy (mkApp2 fn (.bvar 0) args[5]!)) ceq[c0]!
              body := body.insert j bd
              ceq := ceq.insert j (mkExpectedPropHint pr (← mkEq n.e (inst bd)))
          else match n.k with
            | .cast h =>
              body := body.insert j body[c0]!
              ceq := ceq.insert j (mkExpectedPropHint (← mkEqTrans h ceq[c0]!) (← mkEq n.e (inst body[c0]!)))
            | .same =>
              body := body.insert j body[c0]!
              ceq := ceq.insert j (mkExpectedPropHint ceq[c0]! (← mkEq n.e (inst body[c0]!)))
            | .tab f3 _ _ _ _ =>
              let some (U3, n3) := romTable? f3 | continue
              let some at3 := value[c0]? | continue
              let len3 := at3.foldl max 0 + n3
              let (T3, hP3) ← packedTable U3 len3
              let bs3 := tableBytes T3.rawNatLit?.get! len3
              value := value.insert j (at3.map fun i => readBytes bs3 i n3)
              let rd3 (i : Expr) : Expr := rdTE U3 len3 T3 n3 i
              let b0 := body[c0]!
              let s1 := mkExpectedPropHint (← mkCongrArg f3 ceq[c0]!) (← mkEq n.e (mkApp f3 (inst b0)))
              let s2 := mkExpectedPropHint (rdTEq U3 len3 T3 hP3 n3 (inst b0)) (← mkEq (mkApp f3 (inst b0)) (rd3 (inst b0)))
              body := body.insert j (rd3 b0)
              ceq := ceq.insert j (mkExpectedPropHint (← mkEqTrans s1 s2) (← mkEq n.e (inst (rd3 b0))))
            | _ => continue
        -- the nodes that the rest of the goal uses
        let mut done := false
        for fi in [ti:st.nodes.size] do
          unless body.contains fi do continue
          if out.contains fi then continue
          unless (List.range st.nodes.size).any fun p => need0.contains p && !body.contains p && st.nodes[p]!.args.contains fi do continue
          let bd := body[fi]!
          let F ← withLocalDeclD `j natTy fun jv => do
            mkLambdaFVars #[jv] (bd.instantiate1 (← mkAdd (mkNatLit q0) (← mkMul (mkNatLit S) jv)))
          let some vs := value[fi]? | continue
          ttLog fun _ => return s!"{← IO.monoMsNow} tt: block: values of {n} entries"
          let Pl := planesOf vs
          let PlE := listE Pl
          let ones := 2 ^ 2 ^ o - 1
          let Z := Pl.map fun p => Id.run do
            let mut z := 0
            for h in (List.range H).reverse do
              z := z * 2 ^ 2 ^ o + ((p >>> bases[h]!) &&& ones)
            return z
          let ZE := listE Z
          ttLog fun _ => return s!"{← IO.monoMsNow} tt: block: tables"
          let nE := mkRawNatLit n
          let oE := mkNatLit o
          -- the planes hold `F`
          let Qpl ← withLocalDeclD `j natTy fun jv => do
            mkLambdaFVars #[jv] (← mkEq (mkApp2 (mkConst ``val) jv PlE) (mkApp F jv))
          let hPl ← uptoParts Qpl n 512 fun j0 m => do
            let pred ← withLocalDeclD `i natTy fun iv => do
              let at_ ← mkAdd (mkRawNatLit j0) iv
              mkLambdaFVars #[iv] (mkApp3 (mkConst ``eqBits) (mkApp F at_) at_ PlE)
            let hc ← auxThm "planes" (← mkEq (mkApp2 (mkConst ``allB) (mkRawNatLit m) pred) (mkConst ``true)) tRfl'
            return mkAppN (mkConst ``planes_part) #[F, PlE, mkRawNatLit j0, mkRawNatLit m, hc]
          ttLog fun _ => return s!"{← IO.monoMsNow} tt: block: planes checked"
          -- the blocks of the tables are stretches of the planes
          let pB ← withLocalDeclD `h natTy fun hv => do
            mkLambdaFVars #[hv] (mkAppN (mkConst ``blkOk) #[oE, nE, baseE, ZE, PlE, hv])
          let Qb ← withLocalDeclD `h natTy fun hv => do
            mkLambdaFVars #[hv] (← mkEq (mkAppN (mkConst ``blkOk) #[oE, nE, baseE, ZE, PlE, hv]) (mkConst ``true))
          let hB ← uptoParts Qb H 128 fun h0 m => do
            let pred ← withLocalDeclD `i natTy fun iv => do
              mkLambdaFVars #[iv] (mkAppN (mkConst ``blkOk) #[oE, nE, baseE, ZE, PlE, ← mkAdd (mkRawNatLit h0) iv])
            let hc ← auxThm "blocks" (← mkEq (mkApp2 (mkConst ``allB) (mkRawNatLit m) pred) (mkConst ``true)) tRfl'
            return mkAppN (mkConst ``part_of) #[pB, mkRawNatLit h0, mkRawNatLit m, hc]
          ttLog fun _ => return s!"{← IO.monoMsNow} tt: block: blocks checked"
          let HE := mkNatLit H
          let blk := mkAppN (mkConst ``TV.blk) #[a, mkNatLit N, oE, HE, nE, t, ZE, PlE, F, baseE, hN, hat, hPl, hB, tRfl']
          -- the node is that value
          let thenE := mkApp F (← mkAdd (mkApp baseE xh) xl)
          let dec ← synthInstance (mkApp (mkConst ``Decidable) cond)
          let ifT := mkApp5 (mkConst ``ite [levelOne]) natTy cond dec thenE (mkNatLit 0)
          let hif := mkAppN (mkConst ``ite_pos') #[cond, dec, hH, thenE, mkNatLit 0]
          let fE := st.nodes[fi]!.e
          let byteF := mkLambda `i .default natTy bd
          let e12 ← mkEqTrans ceq[fi]! (mkExpectedPropHint (← mkCongrArg byteF e2) (← mkEq (inst bd) thenE))
          let castEq := mkExpectedPropHint (← mkEqTrans e12 (← mkEqSymm (mkExpectedPropHint hif (← mkEq ifT thenE)))) (← mkEq fE ifT)
          let h := mkAppN (mkConst ``TV.cast) #[a, ZE, ifT, fE, blk, castEq]
          let h ← auxThm "block value" (mkApp3 (mkConst ``TV) a ZE fE) h
          ttLog fun _ => return s!"{← IO.monoMsNow} tt: block: done"
          out := out.insert fi { l := Z, le := ZE, h }
          done := true
          ttLog fun _ => return s!"tt: block rule, node {fi}: blocks of 2^{o}, {H} of them, {n} entries, {Pl.length} planes"
        unless done do throwError "block: no use"
        planned := planned.insert ti
      catch ex =>
        saved.restore
        ttLog fun _ => return s!"tt: block rule not used: {← ex.toMessageData.toString}"
  return out

/-- The largest of the first `cnt` entries of the table `U`, each `n` bytes at a multiple of `s`, as the proof of `rdP U i n ≤ B` for an index `i`
that is a multiple of `s` and at most `u`. -/
def tableUpper (U i : Expr) (n u s : Nat) (hu hd : Expr) : MetaM (Option (Nat × Expr)) := do
  let cnt := u / s + 1
  if cnt > 2 ^ 17 then return none
  let len := s * (cnt - 1) + n
  let some full := U.rawNatLit? | return none
  let bs := tableBytes (full % 2 ^ (8 * len)) len
  let B := (List.range cnt).foldl (fun m e => max m (readBytes bs (s * e) n)) 0
  -- no news if the largest entry fills the width
  if B + 1 ≥ 2 ^ (8 * n) then return none
  let (T, hP) ← packedTable U len
  let natTy := mkConst ``Nat
  let rflB := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``true)
  let le (e : Expr) : Expr := mkApp2 (mkConst ``Nat.ble) (rdTE U len T n (mkNatMul (mkRawNatLit s) e)) (mkRawNatLit B)
  let pB ← withLocalDeclD `e natTy fun e => mkLambdaFVars #[e] (le e)
  let Q ← withLocalDeclD `e natTy fun e => do mkLambdaFVars #[e] (← mkEq (le e) (mkConst ``true))
  let hAll ← uptoParts Q cnt 1024 fun j0 m => do
    let pred ← withLocalDeclD `i natTy fun i => do mkLambdaFVars #[i] (le (← mkAdd (mkRawNatLit j0) i))
    let hc ← auxThm "largest entry" (← mkEq (mkApp2 (mkConst ``allB) (mkRawNatLit m) pred) (mkConst ``true)) rflB
    return mkAppN (mkConst ``part_of) #[pB, mkRawNatLit j0, mkRawNatLit m, hc]
  let hi := mkAppN (mkConst ``ub_lt) #[i, mkNatLit u, mkRawNatLit (s * cnt), hu, rflB]
  return some (B, mkAppN (mkConst ``table_le) #[U, mkRawNatLit len, T, mkRawNatLit s, mkRawNatLit cnt, mkNatLit n, mkRawNatLit B, i, hP, hi, hd, hAll])

/-- The negation of a condition of the node graph, when an upper bound of one side excludes it. -/
partial def ubRefute (st : TSt) (ub : Array (Option (Nat × Expr))) (i : Nat) : MetaM (Option Expr) := do
  let n := st.nodes[i]!
  let rflB := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``true)
  let lit (j : Nat) : Option Nat := match st.nodes[j]!.k with | .lit k => some k | _ => none
  match n.k with
  | .ple =>
    let some c := lit n.args[0]! | return none
    let some (u, h) := (ub[n.args[1]!]?).getD none | return none
    unless u < c do return none
    return some (mkExpectedPropHint (mkAppN (mkConst ``not_le_of_ub) #[mkNatLit c, mkNatLit u, st.nodes[n.args[1]!]!.e, rflB, h]) (mkNot n.e))
  | .plt =>
    let some c := lit n.args[0]! | return none
    let some (u, h) := (ub[n.args[1]!]?).getD none | return none
    unless u ≤ c do return none
    return some (mkExpectedPropHint (mkAppN (mkConst ``not_lt_of_ub) #[mkNatLit c, mkNatLit u, st.nodes[n.args[1]!]!.e, rflB, h]) (mkNot n.e))
  | .pand =>
    let p := st.nodes[n.args[0]!]!.e; let q := st.nodes[n.args[1]!]!.e
    if let some h ← ubRefute st ub n.args[0]! then return some (mkApp3 (mkConst ``no_and_l) p q h)
    if let some h ← ubRefute st ub n.args[1]! then return some (mkApp3 (mkConst ``no_and_r) p q h)
    return none
  | .pfalse => return some (mkConst ``not_false)
  | .same => return (← ubRefute st ub n.args[0]!).map fun h => mkExpectedPropHint h (mkNot n.e)
  | _ => return none

/-- An upper bound of the number `t` with the proof of `t ≤ U`, from the bounds of its parts: the facts of the context that bound
a part (`part ≤ n`, `part < n`), the width of an input, and one lemma for each operation. No search: the kernel checks each step at once. -/
def numberUpper (t : Expr) (more : Array Expr := #[]) : MetaM (Option (Nat × Expr)) := do
  let saved ← saveState
  try
    let (root, st) ← (rNat t).run { limit := 4096, packed := true }
    -- bounds that the context states
    let mut known : Std.HashMap Expr (Nat × Expr) := {}
    let mut hyps := more
    for d in ← getLCtx do unless d.isImplementationDetail do hyps := hyps.push d.toExpr
    for h in hyps do
      let ty ← instantiateMVars (← inferType h)
      match ty.getAppFnArgs with
      | (``LE.le, #[α, _, a, b]) =>
        if α.isConstOf ``Nat then if let some n := b.nat? <|> b.rawNatLit? then
          if ((known[a]?).map (·.1)).getD (n + 1) > n then known := known.insert a (n, mkExpectedPropHint h (← mkAppM ``LE.le #[a, mkNatLit n]))
      | (``LT.lt, #[α, _, a, b]) =>
        if α.isConstOf ``Nat then if let some n := b.nat? <|> b.rawNatLit? then
          if n > 0 && ((known[a]?).map (·.1)).getD n > n - 1 then
            known := known.insert a (n - 1, mkExpectedPropHint (← mkAppM ``ub_of_lt #[h]) (← mkAppM ``LE.le #[a, mkNatLit (n - 1)]))
      | _ => pure ()
    let rflB := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``true)
    let mut ub : Array (Option (Nat × Expr)) := #[]
    -- a number that divides the value, with the proof
    let mut dv : Array (Option (Nat × Expr)) := #[]
    for i in [0:st.nodes.size] do
      let n := st.nodes[i]!
      let arg (j : Nat) : Option (Nat × Expr) := (ub[n.args[j]!]?).getD none
      let le (u : Nat) (h : Expr) : MetaM (Option (Nat × Expr)) := do
        return some (u, mkExpectedPropHint h (← mkAppM ``LE.le #[n.e, mkNatLit u]))
      let dvd (j : Nat) : Option (Nat × Expr) := (dv[j]?).getD none
      let own : Option (Nat × Expr) := known[n.e]?
      let r : Option (Nat × Expr) ← (if n.prop then pure none else
        match n.k with
        | .lit k => do le k (← mkAppM ``Nat.le_of_eq #[mkExpectedPropHint (← mkEqRefl n.e) (← mkEq n.e (mkNatLit k))])
        | .atom j => do
          let at_ := st.atoms[j]!
          le (2 ^ at_.w - 1) (← mkAppM ``ub_of_lt #[at_.h])
        | .cast h => match arg 0 with
          | some (u, hc) => do le u (← mkAppM ``ub_eq #[h, hc])
          | none => pure none
        | .same => match arg 0 with
          | some (u, hc) => le u hc
          | none => pure none
        | .add => match arg 0, arg 1 with
          | some (u, ha), some (v, hb) => do le (u + v) (← mkAppM ``ub_add #[ha, hb])
          | _, _ => pure none
        | .mul => match arg 0, arg 1 with
          | some (u, ha), some (v, hb) => do le (u * v) (← mkAppM ``ub_mul #[ha, hb])
          | _, _ => pure none
        | .mod k => match arg 0 with
          | some (u, ha) =>
            if u < 2 ^ k then le u (mkAppN (mkConst ``ub_mod_fit) #[n.e.appFn!.appArg!, n.e.appArg!, mkNatLit u, ha])
            else le (2 ^ k - 1) (mkAppN (mkConst ``ub_mod) #[n.e.appFn!.appArg!, n.e.appArg!, rflB])
          | none => le (2 ^ k - 1) (mkAppN (mkConst ``ub_mod) #[n.e.appFn!.appArg!, n.e.appArg!, rflB])
        | .div k => match arg 0 with
          | some (u, ha) => le (u / 2 ^ k) (mkAppN (mkConst ``ub_div) #[n.e.appFn!.appArg!, n.e.appArg!, mkNatLit u, ha])
          | none => pure none
        | .and => match arg 0, arg 1 with
          | some (u, ha), some (v, hb) =>
            if u ≤ v then le u (mkAppN (mkConst ``ub_and_l) #[n.e.appFn!.appArg!, n.e.appArg!, mkNatLit u, ha])
            else le v (mkAppN (mkConst ``ub_and_r) #[n.e.appFn!.appArg!, n.e.appArg!, mkNatLit v, hb])
          | some (u, ha), none => le u (mkAppN (mkConst ``ub_and_l) #[n.e.appFn!.appArg!, n.e.appArg!, mkNatLit u, ha])
          | none, some (v, hb) => le v (mkAppN (mkConst ``ub_and_r) #[n.e.appFn!.appArg!, n.e.appArg!, mkNatLit v, hb])
          | none, none => pure none
        | .or => match arg 0, arg 1 with
          | some (u, ha), some (v, hb) => do le (u + v) (← mkAppM ``ub_or #[ha, hb])
          | _, _ => pure none
        | .sub => match arg 0 with
          | some (u, ha) => le u (mkAppN (mkConst ``ub_sub) #[n.e.appFn!.appArg!, n.e.appArg!, mkNatLit u, ha])
          | none => pure none
        | .ite =>
          -- a conditional value: the case that the bounds exclude does not count
          match arg 1, arg 2 with
          | some (u, ha), some (v, hb) => do
            let args := n.e.getAppArgs
            match ← ubRefute st ub n.args[0]! with
            | some hc => le v (mkAppN (mkConst ``ub_ite_no) #[args[1]!, args[2]!, args[3]!, args[4]!, mkNatLit v, mkExpectedPropHint hc (mkNot args[1]!), hb])
            | none => le (max u v) (mkAppN (mkConst ``ub_ite) #[args[1]!, args[2]!, args[3]!, args[4]!, mkNatLit u, mkNatLit v, ha, hb])
          | _, _ => pure none
        | .tab f _ _ _ _ =>
          match romTable? f with
          | some (U, sz) => do
            let ix := st.nodes[n.args[0]!]!.e
            let s := (dvd n.args[0]!).getD (1, mkApp (mkConst ``dv_one) ix)
            let r ← match arg 0 with
              | some (u, hu) => tableUpper U ix sz u s.1 hu s.2
              | none => pure none
            match r with
            | some (B, h) => le B h
            | none => le (2 ^ (8 * sz) - 1) (← mkAppM ``ub_of_lt #[mkApp3 (mkConst ``rdP_lt) U ix (mkNatLit sz)])
          | none => pure none
        | _ => pure none : MetaM (Option (Nat × Expr)))
      -- a fact of the context about this very number wins when it is tighter
      let r := match own, r with
        | some (u, h), some (v, _) => if u < v then some (u, h) else r
        | some o, none => some o
        | none, r => r
      ub := ub.push r
      let div (s : Nat) (h : Expr) : MetaM (Option (Nat × Expr)) := do
        if s ≤ 1 then return none
        return some (s, mkExpectedPropHint h (← mkAppM ``Dvd.dvd #[mkNatLit s, n.e]))
      let less (j t : Nat) : MetaM Expr := do
        let some (s, h) := dvd j | throwError "divisor"
        return mkAppN (mkConst ``dv_less) #[st.nodes[j]!.e, mkNatLit s, mkNatLit t, h, rflB]
      let d : Option (Nat × Expr) ← (if n.prop then pure none else
        match n.k with
        | .lit k => div k (mkApp (mkConst ``dv_self) (mkNatLit k))
        | .cast h => match dvd n.args[0]! with
          | some (s, hs) => do div s (← mkAppM ``dv_eq #[h, hs])
          | none => pure none
        | .same => match dvd n.args[0]! with
          | some (s, hs) => div s hs
          | none => pure none
        | .add => match dvd n.args[0]!, dvd n.args[1]! with
          | some (s, _), some (s', _) => do
            let g := Nat.gcd s s'
            div g (← mkAppM ``dv_add #[← less n.args[0]! g, ← less n.args[1]! g])
          | _, _ => pure none
        | .mul => do
          let one (j : Nat) : Nat × Expr := (dvd j).getD (1, mkApp (mkConst ``dv_one) st.nodes[j]!.e)
          let (s, hs) := one n.args[0]!; let (s', hs') := one n.args[1]!
          div (s * s') (← mkAppM ``dv_mul #[hs, hs'])
        | .mod k => match dvd n.args[0]! with
          | some (s, hs) => do
            let x := n.e.appFn!.appArg!; let m := n.e.appArg!
            match arg 0 with
            | some (u, hu) =>
              if u < 2 ^ k then div s (mkAppN (mkConst ``dv_fit) #[x, m, mkNatLit s, mkNatLit u, hs, hu, rflB])
              else let g := Nat.gcd s (2 ^ k); div g (mkAppN (mkConst ``dv_mod) #[x, m, mkNatLit g, ← less n.args[0]! g, rflB])
            | none => let g := Nat.gcd s (2 ^ k); div g (mkAppN (mkConst ``dv_mod) #[x, m, mkNatLit g, ← less n.args[0]! g, rflB])
          | none => pure none
        | _ => pure none : MetaM (Option (Nat × Expr)))
      dv := dv.push d
    return (ub[root]?).getD none
  catch ex =>
    saved.restore
    ttLog fun _ => return s!"upper bound: {← ex.toMessageData.toString}"
    return none

/-! ### Conditions that bounds decide

A condition built from comparisons of a number with literals, where the facts bound the number on one side of every
literal: for an input beyond all the ranges that a contract lists, no table of inputs is needed. -/

/-- Lower and upper bound of a number with proofs `L ≤ t` and `t ≤ U`, from the facts and what the term is made of. -/
def termBounds (t : Expr) (hyps : Array Expr) : MetaM (Option (Nat × Expr) × Option (Nat × Expr)) := do
  let saved ← saveState
  try
    let (root, st) ← (rNat t).run { limit := 4096 }
    let mut facts ← nodeFacts st root
    for at_ in st.atoms do facts := facts.push at_.h
    let mut los : Array Nat := #[]
    let mut his : Array Nat := #[]
    for at_ in st.atoms do his := his.push (2 ^ at_.w - 1)
    for h in hyps do
      if let some (_, up?, lo?, prf) ← wordFact h then
        facts := facts.push prf
        if let some u := up? then his := his.push u
        if let some l := lo? then los := los.push l
        continue
      let ty ← instantiateMVars (← inferType h)
      let body := (ty.not?).getD ty
      let some (lhs, rhs) := (match body.getAppFnArgs with
        | (``LE.le, #[_, _, l, r]) => some (l, r)
        | (``LT.lt, #[_, _, l, r]) => some (l, r)
        | (``Eq, #[_, l, r]) => some (l, r)
        | _ => none : Option (Expr × Expr)) | continue
      let lty ← whnfR (← inferType lhs)
      if lty.isConstOf ``Int then
        -- a signed value: what it is as a number
        let mut any := false
        for s in [lhs, rhs] do
          if s.isAppOfArity ``BitVec.toInt 2 then
            let d ← mkAppM ``BitVec.toInt_eq_toNat_cond #[s.appArg!]
            facts := (facts.push (← mkAppM ``eq_ite_pos #[d])).push (← mkAppM ``eq_ite_neg #[d])
            any := true
        if any then facts := facts.push h
        continue
      if lty.isConstOf ``Nat then facts := facts.push h
      -- a literal of a fact may bound the number itself
      let strict := body.isAppOf ``LT.lt
      if lty.isConstOf ``Nat && (ty.not?).isNone then
        if let some n := lhs.nat? <|> lhs.rawNatLit? then los := los.push (if strict then n + 1 else n)
        if let some n := rhs.nat? <|> rhs.rawNatLit? then if n > 0 || !strict then his := his.push (if strict then n - 1 else n)
    ttLog fun _ => return s!"bounds: {facts.size} facts, lower {los}, upper {his}, of {((toString (← ppExpr t)).replace "\n" " ").take 120}"
    if (← IO.getEnv "W2L_SYNC").isSome then
      for f in facts do ttLog fun _ => return s!"bounds fact: {((toString (← ppExpr (← inferType f))).replace "\n" " ").take 300}"
    let mut lo : Option (Nat × Expr) := none
    for L in los.qsort (· > ·) do
      if L == 0 then continue
      if let some h ← omegaFacts facts (← mkAppM ``LE.le #[mkNatLit L, t]) then lo := some (L, h); break
    let mut hi : Option (Nat × Expr) := none
    for U in his.qsort (· < ·) do
      if let some h ← omegaFacts facts (← mkAppM ``LE.le #[t, mkNatLit U]) then hi := some (U, h); break
    return (lo, hi)
  catch ex =>
    saved.restore
    ttLog fun _ => return s!"bounds: {← ex.toMessageData.toString}"
    return (none, none)

/-- What the evaluation by bounds knows: the facts, the bounds found so far, and how many steps are left. -/
structure BCx where
  hyps : Array Expr
  cache : IO.Ref (Std.HashMap Expr (Option (Nat × Expr) × Option (Nat × Expr)))
  fuel : IO.Ref Nat

/-- `if c then a else b` when the condition is decided, or when both cases have the same value. `eval` gives the value of a
branch with its proof, `toE` writes a value as a term. -/
def bIte {β : Type} [BEq β] (cx : BCx) (α c inst a b : Expr) (decide? : BCx → Expr → MetaM (Option (Bool × Expr)))
    (eval : BCx → Expr → MetaM (Option (β × Expr))) (toE : β → Expr) : MetaM (Option (β × Expr)) := do
  match ← decide? cx c with
  | some (true, hc) =>
    let some (v, ha) ← eval cx a | return none
    return some (v, mkAppN (mkConst ``ite_val_pos) #[α, c, inst, a, b, toE v, hc, ha])
  | some (false, hc) =>
    let some (v, hb) ← eval cx b | return none
    return some (v, mkAppN (mkConst ``ite_val_neg) #[α, c, inst, a, b, toE v, hc, hb])
  | none =>
    -- both cases, each with what the condition says
    let some (v, ha) ← withLocalDeclD `hc c fun x => do
        let some (v, h) ← eval { cx with hyps := cx.hyps.push x, cache := ← IO.mkRef {} } a | return none
        return some (v, ← mkLambdaFVars #[x] h) | return none
    let some (v', hb) ← withLocalDeclD `hc (mkNot c) fun x => do
        let some (v, h) ← eval { cx with hyps := cx.hyps.push x, cache := ← IO.mkRef {} } b | return none
        return some (v, ← mkLambdaFVars #[x] h) | return none
    unless v == v' do return none
    return some (v, mkAppN (mkConst ``ite_val_same) #[α, c, inst, a, b, toE v, ha, hb])

/-- The number of a fold over many runs where the facts bound the argument and no run starts between the bounds. -/
def betweenRuns (cx : BCx) (e c : Expr) (f : RunsFold) : MetaM (Option (Nat × Expr)) := do
  let (lo, hi) ← termBounds c cx.hyps
  let some (B, hB) := hi | return none
  let (A, hA) := lo.getD (0, mkApp (mkConst ``Nat.zero_le) c)
  let some k0 ← closedNat? f.k0 | return none
  let boolT := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``true)
  -- the value after each stretch
  let mut ks := #[k0]
  for (C, _, _) in f.parts do
    let step := mkAppN (mkConst ``runStep) #[f.α, f.lo, f.v, mkRawNatLit A]
    match ← quickWhnf (mkApp4 (mkConst ``apart) f.α f.lo (mkRawNatLit A) (mkRawNatLit B) |> (mkApp · C)) with
    | .ok r => unless r.isConstOf ``Bool.true do
      ttLog fun _ => return s!"bounds: runs start between {A} and {B}"
      return none
    | .error _ => return none
    ks := ks.push (← kernelNat (mkAppN (mkConst ``List.foldl [Level.zero, Level.zero]) #[mkConst ``Nat, f.α, step, mkRawNatLit ks.back!, C]))
  let n := ks.back!
  let ty (k : Nat) (L : Expr) : Expr := mkAppN (mkConst ``RunsBetw) #[f.α, f.lo, f.v, mkRawNatLit A, mkRawNatLit B, mkRawNatLit k, mkRawNatLit n, L]
  let nil := mkApp (mkConst ``List.nil [Level.zero]) f.α
  let mut h := mkExpectedPropHint (mkAppN (mkConst ``RunsBetw.nil) #[f.α, f.lo, f.v, mkRawNatLit A, mkRawNatLit B, mkRawNatLit n]) (ty n nil)
  for i in (List.range f.parts.size).reverse do
    let (C, R, W) := f.parts[i]!
    let R := if i + 1 < f.parts.size then R else nil
    let r := mkAppN (mkConst ``RunsBetw.more) #[f.α, f.lo, f.v, mkRawNatLit A, mkRawNatLit B, mkRawNatLit ks[i]!, mkRawNatLit ks[i + 1]!, mkRawNatLit n, C, R, boolT, h]
    let r ← auxThm "runs between bounds" (ty ks[i]! W) r
    h := r
  let hAll := mkExpectedPropHint h (ty k0 f.L)
  return some (n, mkExpectedPropHint (← mkEqTrans f.prf (mkApp3 hAll c hA hB)) (← mkEq e (mkNatLit n)))

mutual
/-- A proposition that bounds decide: `(true, proof)` or `(false, proof of the negation)`. -/
partial def bProp (cx : BCx) (p : Expr) : MetaM (Option (Bool × Expr)) := do
  let p := p.consumeMData
  let rflB := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``true)
  let bounds (t : Expr) : MetaM (Option (Nat × Expr) × Option (Nat × Expr)) := do
    if let some b := (← cx.cache.get)[t]? then return b
    let b ← termBounds t cx.hyps
    cx.cache.modify (·.insert t b)
    return b
  let lit (x : Expr) : MetaM (Option Nat) := do
    if let some n := x.nat? <|> x.rawNatLit? then return some n
    if x.hasFVar then return none else closedNat? x
  let cmp (isLe : Bool) (a b : Expr) : MetaM (Option (Bool × Expr)) := do
    match ← lit a, ← lit b with
    | some x, some y =>
      -- two numbers
      let holds := if isLe then x ≤ y else x < y
      let h ← mkDecideProof (if holds then p else mkNot p)
      return some (holds, h)
    | none, some c =>
      let (lo, hi) ← bounds a
      if let some (U, hU) := hi then
        if isLe && U ≤ c then return some (true, mkAppN (mkConst ``le_of_ub) #[b, mkNatLit U, a, rflB, hU])
        if !isLe && U < c then return some (true, mkAppN (mkConst ``lt_of_ub) #[b, mkNatLit U, a, rflB, hU])
      if let some (L, hL) := lo then
        if isLe && c < L then return some (false, mkAppN (mkConst ``not_le_of_lb) #[b, mkNatLit L, a, rflB, hL])
        if !isLe && c ≤ L then return some (false, mkAppN (mkConst ``not_lt_of_lb) #[b, mkNatLit L, a, rflB, hL])
      return none
    | some c, none =>
      if isLe && c == 0 then return some (true, mkExpectedPropHint (mkApp (mkConst ``Nat.zero_le) b) p)
      let (lo, hi) ← bounds b
      if let some (L, hL) := lo then
        if isLe && c ≤ L then return some (true, mkAppN (mkConst ``le_of_lb) #[a, mkNatLit L, b, rflB, hL])
        if !isLe && c < L then return some (true, mkAppN (mkConst ``lt_of_lb) #[a, mkNatLit L, b, rflB, hL])
      if let some (U, hU) := hi then
        if isLe && U < c then return some (false, mkAppN (mkConst ``not_le_of_ub) #[a, mkNatLit U, b, rflB, hU])
        if !isLe && U ≤ c then return some (false, mkAppN (mkConst ``not_lt_of_ub) #[a, mkNatLit U, b, rflB, hU])
      return none
    | none, none => return none
  match p.getAppFnArgs with
  | (``LE.le, #[ty, _, a, b]) => if (← whnfR ty).isConstOf ``Nat then cmp true a b else return none
  | (``LT.lt, #[ty, _, a, b]) => if (← whnfR ty).isConstOf ``Nat then cmp false a b else return none
  | (``Eq, #[ty, b, tt]) =>
    unless (← whnfR ty).isConstOf ``Bool && tt.isConstOf ``true do return none
    match ← bBool cx b with
    | some (true, h) => return some (true, h)
    | some (false, h) => return some (false, ← mkAppM ``Bool.ne_true_of_eq_false #[h])
    | none => return none
  | (``Not, #[q]) =>
    match ← bProp cx q with
    | some (true, h) => return some (false, ← mkAppM ``not_not_intro #[h])
    | some (false, h) => return some (true, h)
    | none => return none
  | (``And, #[_, _]) =>
    let p' ← seeInts p
    let some (v, h) ← arith cx p' | return none
    return some (v, if p' == p then h else mkExpectedPropHint h (if v then p else mkNot p))
  | _ => return none
where
  /-- A condition with several comparisons, also of signed values: linear arithmetic over the facts. -/
  arith (cx : BCx) (p : Expr) : MetaM (Option (Bool × Expr)) := do
    let saved ← saveState
    try
      -- the words whose signed or unsigned values the condition reads
      let mut words : Array Expr := #[]
      let mut todo := #[p]
      while !todo.isEmpty do
        let e := todo.back!; todo := todo.pop
        if (e.isAppOfArity ``BitVec.toInt 2 || e.isAppOfArity ``BitVec.toNat 2) && !e.hasLooseBVars then
          unless words.contains e.appArg! do words := words.push e.appArg!
        else match e with
          | .app f a => todo := (todo.push f).push a
          | .mdata _ b => todo := todo.push b
          | _ => pure ()
      let mut facts : Array Expr := #[]
      for w in words do
        let d ← mkAppM ``BitVec.toInt_eq_toNat_cond #[w]
        facts := (facts.push (← mkAppM ``eq_ite_pos #[d])).push (← mkAppM ``eq_ite_neg #[d])
        let (root, st) ← (rNat (← mkAppM ``BitVec.toNat #[w])).run { limit := 4096 }
        facts := facts ++ (← nodeFacts st root)
        for at_ in st.atoms do facts := facts.push at_.h
      for h in cx.hyps do
        if let some (_, _, _, prf) ← wordFact h then facts := facts.push prf
        else match (← instantiateMVars (← inferType h)).getAppFnArgs with
          | (``LE.le, #[ty, _, _, _]) | (``LT.lt, #[ty, _, _, _]) => if ty.isConstOf ``Nat then facts := facts.push h
          | _ => pure ()
      if let some h ← omegaFacts facts (mkNot p) then return some (false, h)
      if let some h ← omegaFacts facts p then return some (true, h)
      return none
    catch _ => saved.restore; return none

/-- The value of a Boolean term that bounds of its numbers decide, with the proof of `e = value`. What the term is made of is
unfolded a step at a time, so a contract is evaluated as it stands. -/
partial def bBool (cx : BCx) (e : Expr) : MetaM (Option (Bool × Expr)) := do
  let e := e.consumeMData
  if (← cx.fuel.get) == 0 then return none
  cx.fuel.modify (· - 1)
  let boolE (b : Bool) : Expr := mkConst (if b then ``true else ``false)
  match e.getAppFnArgs with
  | (``Bool.true, _) => return some (true, ← mkEqRefl e)
  | (``Bool.false, _) => return some (false, ← mkEqRefl e)
  | (``Bool.and, #[x, y]) =>
    let rx ← bBool cx x
    if let some (false, hx) := rx then return some (false, mkApp3 (mkConst ``band_ff_l) x y hx)
    let ry ← bBool cx y
    if let some (false, hy) := ry then return some (false, mkApp3 (mkConst ``band_ff_r) x y hy)
    match rx, ry with
    | some (true, hx), some (true, hy) => return some (true, mkApp4 (mkConst ``band_tt) x y hx hy)
    | _, _ => return none
  | (``Bool.or, #[x, y]) =>
    let rx ← bBool cx x
    if let some (true, hx) := rx then return some (true, mkApp3 (mkConst ``bor_tt_l) x y hx)
    let ry ← bBool cx y
    if let some (true, hy) := ry then return some (true, mkApp3 (mkConst ``bor_tt_r) x y hy)
    match rx, ry with
    | some (false, hx), some (false, hy) => return some (false, mkApp4 (mkConst ``bor_ff) x y hx hy)
    | _, _ => return none
  | (``Bool.not, #[x]) =>
    match ← bBool cx x with
    | some (true, hx) => return some (false, mkApp2 (mkConst ``bnot_ff) x hx)
    | some (false, hx) => return some (true, mkApp2 (mkConst ``bnot_tt) x hx)
    | none => return none
  | (``Decidable.decide, #[p, inst]) =>
    match ← bProp cx p with
    | some (true, h) => return some (true, mkApp3 (mkConst ``dec_tt') p inst h)
    | some (false, h) => return some (false, mkApp3 (mkConst ``dec_ff') p inst h)
    | none => return none
  | (``ite, #[α, c, inst, a, b]) => bIte cx α c inst a b bProp bBool boolE
  | (``cond, #[α, c, a, b]) =>
    match ← bBool cx c with
    | some (true, hc) =>
      let some (v, ha) ← bBool cx a | return none
      return some (v, mkAppN (mkConst ``cond_val_tt) #[α, c, a, b, boolE v, hc, ha])
    | some (false, hc) =>
      let some (v, hb) ← bBool cx b | return none
      return some (v, mkAppN (mkConst ``cond_val_ff) #[α, c, a, b, boolE v, hc, hb])
    | none => return none
  | (``BEq.beq, #[ty, _, a, b]) =>
    unless (← whnfR ty).isConstOf ``Nat do return none
    let some (x, ha) ← bNat cx a | return none
    let some (y, hb) ← bNat cx b | return none
    let rflV (v : Bool) := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (boolE v)
    return some (x == y, mkExpectedPropHint (mkAppN (mkConst (if x == y then ``beq_val_tt else ``beq_val_ff)) #[a, b, mkNatLit x, mkNatLit y, ha, hb, rflV (x == y)])
      (← mkEq e (boolE (x == y))))
  | (``List.any, #[α, l, f]) =>
    -- one element at a time
    let l' ← whnf l
    match l'.getAppFnArgs with
    | (``List.nil, _) => return some (false, mkExpectedPropHint (mkApp2 (mkConst ``any_nil_val) α f) (← mkEq e (boolE false)))
    | (``List.cons, #[_, x, xs]) =>
      let e' := mkApp2 (mkConst ``Bool.or) (mkApp f x).headBeta (mkApp3 e.getAppFn α xs f)
      let some (v, h) ← bBool cx e' | return none
      let step := mkExpectedPropHint (mkApp4 (mkConst ``any_cons_val) α f x xs) (← mkEq e e')
      return some (v, ← mkEqTrans step h)
    | _ => return none
  | _ =>
    let some e' ← tStep? e | return none
    let some (v, h) ← bBool cx e' | return none
    return some (v, mkExpectedPropHint h (← mkEq e (boolE v)))

/-- The number that a term is, by the same evaluation. -/
partial def bNat (cx : BCx) (e : Expr) : MetaM (Option (Nat × Expr)) := do
  let e := e.consumeMData
  if (← cx.fuel.get) == 0 then return none
  cx.fuel.modify (· - 1)
  if let some n := e.nat? <|> e.rawNatLit? then return some (n, ← mkEqRefl e)
  if !e.hasFVar then
    let some n ← closedNat? e | return none
    return some (n, mkExpectedPropHint (← mkEqRefl e) (← mkEq e (mkNatLit n)))
  match e.getAppFnArgs with
  | (``ite, #[α, c, inst, a, b]) => bIte cx α c inst a b bProp bNat mkNatLit
  | (``cond, #[α, c, a, b]) =>
    match ← bBool cx c with
    | some (true, hc) =>
      let some (v, ha) ← bNat cx a | return none
      return some (v, mkAppN (mkConst ``cond_val_tt) #[α, c, a, b, mkNatLit v, hc, ha])
    | some (false, hc) =>
      let some (v, hb) ← bNat cx b | return none
      return some (v, mkAppN (mkConst ``cond_val_ff) #[α, c, a, b, mkNatLit v, hc, hb])
    | none => return none
  | (``List.foldl, _) | (``Option.getD, _) =>
    let one (e : Expr) : MetaM (Option (Nat × Expr)) := do
      let some e' ← tStep? e | return none
      let some (v, h) ← bNat cx e' | return none
      return some (v, mkExpectedPropHint h (← mkEq e (mkNatLit v)))
    -- a fold over many runs: its value at the lower bound of the argument, if no run starts between the bounds
    let some (c, f) ← runsTerm? e 256 | one e
    if let some r ← betweenRuns cx e c f then return some r
    one e
  | _ =>
    let some e' ← tStep? e | return none
    let some (v, h) ← bNat cx e' | return none
    return some (v, mkExpectedPropHint h (← mkEq e (mkNatLit v)))
end

/-- For a condition: a proof of it or of its negation, if bounds of the numbers in it decide it. -/
def boundsDecide (c : Expr) (hyps : Array Expr) : MetaM (Option (Bool × Expr)) := do
  bProp { hyps, cache := ← IO.mkRef {}, fuel := ← IO.mkRef 200000 } c

/-- Proof of `P` from its truth table over at most `maxBits` input bits. `hyps` are proofs of facts that may be used.
With `free` the facts may bring inputs of their own. `narrow e` gives a bound `e < 2 ^ k` that is better than the width. -/
partial def truthProve (P : Expr) (hyps : Array Expr) (narrow : Expr → MetaM (Option (Nat × Expr)) := fun _ => return none) (maxBits : Nat := 20)
    (free : Bool := false) (blk : Bool := false) : MetaM (Option Expr) := do
  let saved ← saveState
  try core P hyps narrow maxBits free blk blk catch ex => do
    let msg ← ex.toMessageData.toString
    ttLog fun _ => return s!"tt: {msg}"
    -- sorted runs that are no step function of the input itself: each step of the fold on its own, as without that rule
    unless blk && msg.startsWith "runs:" do return none
    saved.restore
    try core P hyps narrow maxBits free blk false catch ex => do
      ttLog fun _ => return s!"tt: {← ex.toMessageData.toString}"
      return none
where
 core (P : Expr) (hyps : Array Expr) (narrow : Expr → MetaM (Option (Nat × Expr))) (maxBits : Nat) (free : Bool) (blk : Bool) (runs : Bool) : MetaM (Option Expr) := do
  let trace := (← IO.getEnv "W2L_TT").isSome
  let act : TM (Nat × Array (Nat × Expr)) := do
    let g ← rProp P
    modify fun s => { s with fixed := !free }
    let mut hs := #[]
    for h in hyps do
      let saved ← get
      let ty ← instantiateMVars (← inferType h)
      -- with the block rule a fact about a value read from a table is left out: its truth table would be needed whole
      if blk && (ty.find? fun s => s.isConstOf ``Nat.shiftRight || s.isConstOf ``rdP).isSome then continue
      try hs := hs.push (← rProp ty, h) catch _ => set saved
    return (g, hs)
  let r ← try some <$> act.run { narrow, limit := maxBits, packed := blk, runs, prove := fun p => do
    if maxBits ≤ 16 then return none
    if let some h ← truthProve p #[] narrow 16 then return some h
    let vs := (collectFVars {} (← instantiateMVars p)).fvarSet
    let near ← hyps.filterM fun h => do
      let ws := (collectFVars {} (← instantiateMVars (← inferType h))).fvarIds
      return ws.size > 0 && ws.all vs.contains
    if near.isEmpty then return none else truthProve p near narrow 16 } catch ex => do
    let msg ← ex.toMessageData.toString
    if msg.startsWith "runs:" then throw ex
    ttLog fun _ => return s!"tt: {msg}"
    pure none
  let some ((g, hs), st) := r | return none
  let N := st.bits
  ttLog fun _ => return s!"tt: bits {N}, nodes {st.nodes.size}, facts {hs.size}"
  let M := maskT N
  let mE := mkRawNatLit M
  let nE := mkRawNatLit N
  let natTy := mkConst ``Nat
  let mut off := 0
  let mut offs := #[]
  for a in st.atoms do offs := offs.push off; off := off + a.w
  let twoPow (k : Nat) : MetaM Expr := mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit k]
  let exv ← withLocalDeclD `a natTy fun a => do
    let hMty ← mkEq (mkApp2 (mkConst ``Nat.testBit) mE a) (mkConst ``true)
    withLocalDeclD `hM hMty fun hM => do
    withLocalDeclD `hN (← mkAppM ``LT.lt #[a, ← twoPow N]) fun hN => do
    let decls ← (st.atoms.zip offs).mapM fun (at_, o) => do
      let ty ← mkEq (← mkAppM ``HMod.hMod #[← mkAppM ``HDiv.hDiv #[a, ← twoPow o], ← twoPow at_.w]) at_.e
      return (`h, fun _ => pure ty)
    withLocalDeclsD decls fun has => do
      let mut vals : Array TVal := #[]
      let tab (n : Nat) : List Nat × Expr := ([n], mkRawNatLit n)
      -- with `blk`: values read from a table at an index of many bits, block by block; the nodes below them are not needed
      let blkVals : Std.HashMap Nat TVal ← if blk then blockVals st N a hN (has.getD 0 a) hyps (#[g] ++ hs.map (·.1)) else pure {}
      if blk && blkVals.isEmpty then throwError "no table at an index of many bits"
      -- only nodes that are needed
      let mut need : Std.HashSet Nat := {g}
      for (h, _) in hs do need := need.insert h
      for i in (List.range st.nodes.size).reverse do
        if need.contains i && !blkVals.contains i then for j in st.nodes[i]!.args do need := need.insert j
      for i in [0:st.nodes.size] do
        if !need.contains i then vals := vals.push { le := mE, h := mE }; continue
        if let some v := blkVals[i]? then vals := vals.push v; continue
        let n := st.nodes[i]!
        let v (j : Nat) : TVal := vals[n.args[j]!]!
        let x (j : Nat) : Expr := st.nodes[n.args[j]!]!.e
        let bin (nm : Name) (l : List Nat) (withM : Bool) : TVal :=
          let le := listE l
          let base := if withM then #[a, mE] else #[a]
          let h := mkAppN (mkConst nm) (base ++ #[(v 0).le, (v 1).le, le, x 0, x 1] ++ (if withM then #[hM] else #[]) ++ #[(v 0).h, (v 1).h, tRfl])
          { l, le, h }
        let r : TVal ← (fun (x : MetaM TVal) => x) <| do match n.k with
          | .lit k =>
            let w := if k == 0 then 0 else k.log2 + 1
            let l := litL M w k; let le := listE l
            pure { l, le, h := mkAppN (mkConst ``TV.lit) #[a, mE, le, n.e, hM, mkRawNatLit w, tRfl, tRfl] }
          | .atom j =>
            let l := varL N offs[j]! st.atoms[j]!.w; let le := listE l
            pure { l, le, h := mkAppN (mkConst ``TV.var) #[a, le, n.e, mkRawNatLit st.atoms[j]!.w, nE, mkRawNatLit offs[j]!, hN, has[j]!, tRfl, tRfl] }
          | .add => pure (bin ``TV.add (trimAdd (addL 0 (v 0).l (v 1).l)) false)
          | .mul => pure (bin ``TV.mul (mulL (v 0).l (v 1).l) false)
          | .and => pure (bin ``TV.and (andL (v 0).l (v 1).l) false)
          | .or => pure (bin ``TV.or (orL (v 0).l (v 1).l) false)
          | .xor => pure (bin ``TV.xor (xorL (v 0).l (v 1).l) false)
          | .shl => pure (bin ``TV.shl (shlL (v 0).l 1 M (v 1).l) true)
          | .shr => pure (bin ``TV.shr (shrL (v 0).l 1 M (v 1).l) true)
          | .sub =>
            let k := max (v 0).l.length (v 1).l.length
            let l := maskL (Nat.xor M (ltL M 0 (v 0).l (v 1).l)) ((addL M (v 0).l (notL M k (v 1).l)).take k)
            let le := listE l
            pure { l, le, h := mkAppN (mkConst ``TV.sub) #[a, mE, (v 0).le, (v 1).le, le, x 0, x 1, hM, mkRawNatLit k, (v 0).h, (v 1).h, tRfl, tRfl] }
          | .ite =>
            let l := muxL M (v 0).l.head! (v 1).l (v 2).l; let le := listE l
            let inst := n.e.getAppArgs[2]!
            pure { l, le, h := mkAppN (mkConst ``TV.ite) #[a, mE, (v 1).le, (v 2).le, le, x 1, x 2, (v 0).le, x 0, inst, hM, (v 0).h, (v 1).h, (v 2).h, tRfl] }
          | .mod k =>
            let l := (v 0).l.take k; let le := listE l
            pure { l, le, h := mkAppN (mkConst ``TV.mod) #[a, (v 0).le, le, x 0, n.e.appArg!, mkRawNatLit k, (v 0).h, tRfl, tRfl] }
          | .div k =>
            let l := (v 0).l.drop k; let le := listE l
            pure { l, le, h := mkAppN (mkConst ``TV.div) #[a, (v 0).le, le, x 0, n.e.appArg!, mkRawNatLit k, (v 0).h, tRfl, tRfl] }
          | .tab f _ _ _ _ =>
            let X := trimL (v 0).l; let k := X.length
            let low := (X.takeWhile (· == 0)).length
            if k - low > 12 then throwError "table index of {k} bits"
            let XE := listE X
            let hx := mkAppN (mkConst ``TV.trim) #[a, x 0, (v 0).le, XE, mkRawNatLit k, (v 0).h, tRfl, tRfl]
            if low > 0 && low < k then
              let m := mkRawNatLit (2 ^ low)
              let mul (y : Expr) := mkApp2 (mkConst ``Nat.mul) y m
              let X' := X.drop low; let XE' := listE X'
              let x' ← mkAppM ``HDiv.hDiv #[x 0, m]
              let hx' := mkAppN (mkConst ``TV.div) #[a, XE, XE', x 0, m, mkRawNatLit low, hx, tRfl, tRfl]
              let c ← tabOf a mE hM (mkLambda `y .default natTy (mkApp f (mul (.bvar 0))).headBeta) X' x' XE' hx'
              return ← pure { c with h := mkAppN (mkConst ``TV.tabLow) #[a, x 0, m, XE, c.le, f, mkRawNatLit low, hx, tRfl, tRfl, c.h] }
            tabOf a mE hM f X (x 0) XE hx
          | .runs f => runsVal N a hN f n.e (v 0) (x 0)
          | .cast h =>
            let c := v 0
            if n.prop then pure { c with h := mkAppN (mkConst ``TP.cast) #[a, c.le, x 0, n.e, c.h, h] }
            else pure { c with h := mkAppN (mkConst ``TV.cast) #[a, c.le, x 0, n.e, c.h, h] }
          | .same => pure { v 0 with h := mkExpectedPropHint (v 0).h (mkApp3 (mkConst (if n.prop then ``TP else ``TV)) a (v 0).le n.e) }
          | .ptrue => pure { l := [M], le := mE, h := mkAppN (mkConst ``TP.tt) #[a, mE, hM] }
          | .pfalse => pure { l := [0], le := mkRawNatLit 0, h := mkApp (mkConst ``TP.ff) a }
          | .peq => let (l, le) := tab (Nat.xor M (neL (v 0).l (v 1).l)); pure (cmp ``TP.eq a mE hM l le (v 0) (v 1) (x 0) (x 1))
          | .plt => let (l, le) := tab (ltL M 0 (v 0).l (v 1).l); pure (cmp ``TP.lt a mE hM l le (v 0) (v 1) (x 0) (x 1))
          | .ple => let (l, le) := tab (Nat.xor M (ltL M 0 (v 1).l (v 0).l)); pure (cmp ``TP.le a mE hM l le (v 0) (v 1) (x 0) (x 1))
          | .pnot =>
            let (l, le) := tab (Nat.xor M (v 0).l.head!)
            pure { l, le, h := mkAppN (mkConst ``TP.not) #[a, mE, le, (v 0).le, x 0, hM, (v 0).h, tRfl] }
          | .pand => let (l, le) := tab (Nat.land (v 0).l.head! (v 1).l.head!); pure { l, le, h := mkAppN (mkConst ``TP.and) #[a, le, (v 0).le, (v 1).le, x 0, x 1, (v 0).h, (v 1).h, tRfl] }
          | .por => let (l, le) := tab (Nat.lor (v 0).l.head! (v 1).l.head!); pure { l, le, h := mkAppN (mkConst ``TP.or) #[a, le, (v 0).le, (v 1).le, x 0, x 1, (v 0).h, (v 1).h, tRfl] }
          | .pimp => let (l, le) := tab (Nat.lor (Nat.xor M (v 0).l.head!) (v 1).l.head!); pure { l, le, h := mkAppN (mkConst ``TP.imp) #[a, mE, le, (v 0).le, (v 1).le, x 0, x 1, hM, (v 0).h, (v 1).h, tRfl] }
          | .piff => let (l, le) := tab (Nat.xor M (Nat.xor (v 0).l.head! (v 1).l.head!)); pure { l, le, h := mkAppN (mkConst ``TP.iff) #[a, mE, le, (v 0).le, (v 1).le, x 0, x 1, hM, (v 0).h, (v 1).h, tRfl] }
        -- with many input bits each node with much arithmetic is a theorem of its own: the kernel keeps the numbers of one check until its end
        let heavy : Bool := n.k matches .peq | .plt | .ple | .add | .sub | .mul | .ite | .shl | .shr | .tab ..
        let r ← if N > 20 && heavy then do
            let stmt := mkApp3 (mkConst (if n.prop then ``TP else ``TV)) a r.le n.e
            pure { r with h := ← auxThm "node" stmt r.h }
          else pure r
        vals := vals.push r
      -- facts
      let mut cur := vals[g]!; let mut p := P
      let mut used := #[]
      if cur.l.head! != M then
        for (hi, h) in hs do
          let t := vals[hi]!
          if t.l.head! == M then continue
          let l := Nat.lor (Nat.xor M t.l.head!) cur.l.head!
          let le := mkRawNatLit l
          let q ← instantiateMVars (← inferType h)
          cur := { l := [l], le, h := mkAppN (mkConst ``TP.imp) #[a, mE, le, t.le, cur.le, q, p, hM, t.h, cur.h, tRfl] }
          p := mkForall `h .default q p
          used := used.push h
      if cur.l.head! != M then
        if trace then
          let bad := Nat.xor M cur.l.head!
          let i := bad.log2
          let mut s := s!"tt: false for"
          for (at_, o) in st.atoms.zip offs do s := s ++ s!" {← ppExpr at_.e} = {i >>> o % 2 ^ at_.w}"
          let s2 := s; ttLog fun _ => return s2
        return none
      let r := mkAppN (mkConst ``TP.get) #[a, mE, cur.le, p, hM, cur.h, tRfl]
      let r := mkAppN r used.reverse
      return some (← mkLambdaFVars (#[a, hM, hN] ++ has) r)
  let some body := exv | return none
  -- the assignment
  let mut aE := mkRawNatLit 0
  let mut hlt ← mkAppM ``Nat.lt_of_lt_of_le #[← mkDecideProof (← mkAppM ``LT.lt #[mkRawNatLit 0, mkNatLit 1]), ← mkDecideProof (← mkAppM ``LE.le #[mkNatLit 1, ← twoPow 0])]
  let mut n := 0
  let mut hsA : Array Expr := #[]
  for at_ in st.atoms.reverse do
    let w := mkNatLit at_.w
    let r := aE
    hsA := #[mkAppN (mkConst ``pack_head) #[at_.e, r, w, at_.h]] ++ (← hsA.mapIdxM fun _ h => mkAppM ``pack_tail #[at_.h, h] >>= fun f => pure f)
    hlt := mkAppN (mkConst ``pack_lt) #[at_.e, r, w, mkNatLit n, at_.h, hlt]
    n := n + at_.w
    aE := ← mkAppM ``HAdd.hAdd #[at_.e, ← mkAppM ``HMul.hMul #[← twoPow at_.w, r]]
  let hltA := mkExpectedPropHint hlt (← mkAppM ``LT.lt #[aE, ← twoPow N])
  let hM ← mkAppM ``maskT_bit #[hltA]
  let hM := mkExpectedPropHint hM (← mkEq (mkApp2 (mkConst ``Nat.testBit) mE aE) (mkConst ``true))
  let hsB ← (hsA.zip (st.atoms.zip offs)).mapM fun (h, at_, o) => do
    return mkExpectedPropHint h (← mkEq (← mkAppM ``HMod.hMod #[← mkAppM ``HDiv.hDiv #[aE, ← twoPow o], ← twoPow at_.w]) at_.e)
  return some (mkAppN body (#[aE, hM, hltA] ++ hsB))
 trimAdd (l : List Nat) := l
 /-- A fold over sorted runs at the whole assignment. -/
 runsVal (N : Nat) (a hN : Expr) (f : RunsFold) (e : Expr) (vx : TVal) (x : Expr) : MetaM TVal := do
    -- the argument must be the input itself
    let X := varL N 0 N
    unless vx.l == X do throwError "runs: the argument is not the input"
    let some k0 ← closedNat? f.k0 | throwError "runs: first value"
    ttLog fun _ => return s!"{← IO.monoMsNow} tt: runs: start, {f.parts.size} stretches"
    -- the runs of each stretch as numbers
    let mut rs : Array (Array (Nat × Nat)) := #[]
    for (C, _, _) in f.parts do
      let n := (← listCells C).size
      let p ← kernelNat (mkApp4 (mkConst ``packRuns) f.α f.lo f.v C)
      rs := rs.push <| (Array.range n).map fun i => ((p >>> (128 * i)) % 2 ^ 64, (p >>> (128 * i + 64)) % 2 ^ 64)
    if rs.any (·.isEmpty) then throwError "runs: an empty stretch"
    let H := 2 ^ N
    let mut last := 0
    for r in rs do for (s, _) in r do
      if s < last then throwError "runs: not in order"
      last := s
    if last > H then throwError "runs: a start beyond the inputs"
    let a0 := (rs[0]?.bind (·[0]?)).elim H (·.1)
    let w := rs.foldl (fun w r => r.foldl (fun w (_, v) => max w (if v == 0 then 0 else v.log2 + 1)) w) (if k0 == 0 then 1 else k0.log2 + 1)
    -- the planes of each stretch from its first start on, then all
    let start (i : Nat) : Nat := if h : i < rs.size then rs[i][0]!.1 else H
    let mut slices : Array (List Nat) := #[]
    for i in [0:rs.size] do
      let r := rs[i]!
      let hi := start (i + 1)
      slices := slices.push <| (List.range w).map fun b => Id.run do
        let mut p := 0
        for j in (List.range r.size).reverse do
          let (s, v) := r[j]!
          let len := (if j + 1 < r.size then r[j + 1]!.1 else hi) - s
          p := (if v.testBit b then 2 ^ len - 1 else 0) + p <<< len
        return p
    let l := (List.range w).map fun b => Id.run do
      let mut p := 0
      for i in (List.range rs.size).reverse do p := slices[i]![b]! + p <<< (start (i + 1) - start i)
      return (if k0.testBit b then 2 ^ a0 - 1 else 0) + p <<< a0
    let le := listE l
    let two ← mkAppM ``HPow.hPow #[mkNatLit 2, mkRawNatLit N]
    let boolT := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``true)
    let nil := mkApp (mkConst ``List.nil [Level.zero]) f.α
    let at_ (s : Nat) (L : Expr) : Expr := mkAppN (mkConst ``RunsAt) #[f.α, f.lo, f.v, le, two, mkRawNatLit s, L]
    let mut h := mkExpectedPropHint (mkAppN (mkConst ``RunsAt.nil) #[f.α, f.lo, f.v, le, two]) (at_ H nil)
    for i in (List.range rs.size).reverse do
      let (C, R, W) := f.parts[i]!
      let S := listE slices[i]!
      let s := mkRawNatLit (start i); let hi := mkRawNatLit (start (i + 1))
      let hc ← auxThm "runs" (← mkEq (mkAppN (mkConst ``runsOk) #[f.α, f.lo, f.v, le, S, s, hi, C]) (mkConst ``true)) boolT
      let R' := if i + 1 < rs.size then R else nil
      let r := mkAppN (mkConst ``RunsAt.more) #[f.α, f.lo, f.v, le, two, s, hi, C, R', S, hc, mkExpectedPropHint h (at_ (start (i + 1)) R')]
      h := mkExpectedPropHint r (at_ (start i) W)
    let hAll := mkExpectedPropHint h (at_ a0 f.L)
    ttLog fun _ => return s!"{← IO.monoMsNow} tt: runs: checked"
    let prf := mkAppN (mkConst ``TV.runs) #[f.α, a, mkRawNatLit N, mkRawNatLit a0, x, f.k0, e, vx.le, le, f.lo, f.v, f.L, hN, vx.h, boolT, hAll, boolT, f.prf]
    let prf ← auxThm "runs value" (mkApp3 (mkConst ``TV) a le e) prf
    return { l, le, h := prf }
 /-- `f x` where the tables `X` stand for `x`. -/
 tabOf (a mE hM f : Expr) (X : List Nat) (x XE hx : Expr) : MetaM TVal := do
    let k := X.length
    let mut vs := #[]
    for j in [0:2 ^ k] do
      let some n ← closedNat? (mkApp f (mkRawNatLit j)).headBeta | throwError "table entry"
      vs := vs.push n
    let w := vs.foldl (fun w n => max w (if n == 0 then 0 else n.log2 + 1)) 1
    let natTy := mkConst ``Nat
    let M := mE.rawNatLit?.get!
    let P := vs.foldr (fun n p => n + p * 2 ^ w) 0
    -- entries from one packed number
    let vl := vs.toList
    let base := vs[0]!
    let rows := (List.range k).map fun j => Nat.xor base vs[2 ^ j]!
    if k > 2 && (List.range (2 ^ k)).all fun i => linTab base rows i == vs[i]! then
      let _ := vl
      let l := linL M w (litL M w base) rows X; let le := listE l
      return ← pure { l, le, h := mkAppN (mkConst ``TV.tabLin) #[a, mE, x, mkRawNatLit w, XE, le, hM, hx, f, mkRawNatLit k, mkRawNatLit base, listE rows, tRfl, tRfl, tRfl] }
    let getN (i : Nat) := (P >>> (w * i)) % 2 ^ w
    let get := mkLambda `i .default natTy (mkApp2 (mkConst ``Nat.mod) (mkApp2 (mkConst ``Nat.shiftRight) (mkRawNatLit P) (mkApp2 (mkConst ``Nat.mul) (mkRawNatLit w) (.bvar 0))) (mkRawNatLit (2 ^ w)))
    let l := tabL M w getN X.reverse 0; let le := listE l
    pure { l, le, h := mkAppN (mkConst ``TV.tab) #[a, mE, XE, le, x, mkRawNatLit w, get, hM, hx, f, mkRawNatLit k, tRfl, tRfl, tRfl] }
 cmp (nm : Name) (a mE hM : Expr) (l : List Nat) (le : Expr) (v0 v1 : TVal) (x0 x1 : Expr) : TVal :=
    { l, le, h := mkAppN (mkConst nm) #[a, mE, v0.le, v1.le, x0, x1, le, hM, v0.h, v1.h, tRfl] }

/-! ### A goal that hangs on one value of a table and one number of the contract

The result is made from a value `R` that was read from a table at an index of many bits, the contract makes it from a number `u`
that it computes from the same input. Neither the work on `R` nor that on `u` needs the input: once `R = u` is proved (by truth
tables, for all inputs at once), the goal is one about a single number below a small bound, and the kernel tries them all. From
ARM2Lean (Arm64/Prove/TruthTac.lean); here a value read is a number already, written byte by byte (`readOf`). -/

/-- Evaluates `e` far enough that inputs occur only inside parts that `stop` accepts. The parts of a
term come first, so what is a function of an accepted number stays folded. -/
partial def expose (stop : Expr → MetaM Bool) (e : Expr) (fuel : Nat := 64) : MetaM Expr := do
  let e := e.consumeMData
  if !e.hasFVar then return e
  if fuel == 0 || e.isFVar then throwError "cut: an input outside of numbers: fuel {fuel}, {e.isFVar}, {e.getAppFn.constName?}"
  if ← stop e then return e
  let saved ← saveState
  let r? ← (do
    unless e.isApp do throwError "cut: no application"
    let f := e.getAppFn
    if f.hasFVar then throwError "cut: an input in a function"
    let args ← e.getAppArgs.mapM fun a => if a.hasFVar then expose stop a (fuel - 1) else pure a
    return some (mkAppN f args) : MetaM (Option Expr)) <|> (do saved.restore; return none)
  if let some r := r? then return r
  let some e' ← tStep? e | throwError "cut: an input outside of numbers at {e.getAppFn.constName?}"
  expose stop e' (fuel - 1)

/-- The conditional values in a term whose condition depends on an input, the outer ones first. -/
partial def openItes (e : Expr) (acc : Array Expr := #[]) : Array Expr :=
  if !e.hasFVar || e.hasLooseBVars then acc else
  let acc := if e.isAppOfArity ``ite 5 && e.getAppArgs[1]!.hasFVar && !acc.contains e then acc.push e else acc
  match e with
  | .app f a => openItes a (openItes f acc)
  | .mdata _ b => openItes b acc
  | _ => acc

/-- The values read from constant tables in a term, evaluated as far as they show: a value, then the values that its index reads. -/
partial def tableReads (e : Expr) (acc : Array Expr := #[]) : MetaM (Array Expr) := do
  if !e.hasFVar || e.hasLooseBVars then return acc
  if (e.isAppOfArity ``HMod.hMod 6 || e.isAppOfArity ``HAdd.hAdd 6) then
    if !acc.contains e then
      if let some (_, i, _, _) ← readOf e then return ← tableReads i (acc.push e)
  match e with
  | .app f a => tableReads a (← tableReads f acc)
  | .mdata _ b => tableReads b acc
  | _ => return acc

/-- Does a value read from a constant table show in the term? -/
def showsTable (e : Expr) : Bool := (e.find? fun u => match u.getAppFnArgs with
  | (``Nat.shiftRight, #[a, b]) => (a.nat? <|> a.rawNatLit?).isSome && b.hasFVar
  | _ => false).isSome

/-- The Boolean term of a goal `b = true`. -/
def boolGoal? (P : Expr) : Option Expr :=
  match P.consumeMData.eq? with
  | some (_, b, t) => if t.isConstOf ``true then some b else none
  | none => none

/-- As described above. -/
def cutProve (P : Expr) (hyps : Array Expr) (narrow : Expr → MetaM (Option (Nat × Expr))) : MetaM (Option Expr) := do
  let some b := boolGoal? P | return none
  let rds ← tableReads b
  if rds.isEmpty then return none
  let saved ← saveState
  try
    let boolT := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``true)
    let natTy := mkConst ``Nat
    for R in rds do
      -- without `R` the input must not reach a table any more: not a value that leads to `R`, nor one of several bytes that `R` leads to
      if showsTable (b.replace fun e => if e == R then some (mkNatLit 0) else none) then continue
      -- inputs to try: one word, as far as the facts let it go
      let #[xv] := (collectFVars {} R).fvarIds | continue
      let x := mkFVar xv
      let some wx ← isBV? (← xv.getType) | continue
      let mut U := 2 ^ wx - 1
      for h in hyps do
        if let some (y, some n, _, _) ← wordFact h then if y == x then U := min U n
      let at_ (i : Nat) : Expr :=
        let v := if i < 8 then U * i / 8 else (U * i / 24 + 7919 * i * i + 37) % (U + 1)
        mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit wx) (mkRawNatLit v)
      let rv ← (Array.range 24).mapM fun i => kernelNat (R.replaceFVar x (at_ i))
      if rv.all (· == rv[0]!) then continue
      -- numbers of the contract that have the values of `R` at these inputs
      let found ← IO.mkRef (none : Option Expr)
      let seen ← IO.mkRef ({} : Std.HashMap Expr Bool)
      let steps ← IO.mkRef 0
      let stop (e : Expr) : MetaM Bool := do
        if e == R then return true
        steps.modify (· + 1)
        if (← steps.get) > 4000 then throwError "cut: the contract is too large to evaluate"
        if let some r := (← seen.get)[e]? then return r
        let ok ← (do
          unless (← whnfR (← inferType e)).isConstOf ``Nat do return false
          for i in [0:24] do
            unless (← kernelNat (e.replaceFVar x (at_ i))) == rv[i]! do return false
          return true : MetaM Bool) <|> pure false
        seen.modify (·.insert e ok)
        -- the steps of a long fold are no parts of a number
        if !ok && (e.isAppOf ``List.foldl || e.isAppOf ``Option.getD) then if (← runsTerm? e 256).isSome then throwError "cut: another number by runs"
        if ok && !showsTable e && (← found.get).isNone then found.set (some e)
        return ok
      let some b' ← (try some <$> expose stop b catch ex => ttLog (fun _ => return s!"cut: not exposed for a read of values {rv.toList.take 8}: {(← ex.toMessageData.toString).take 300}"); pure none) | continue
      ttLog fun _ => return s!"cut: exposed for a read of values {rv.toList.take 8}"
      let some u ← found.get | ttLog (fun _ => return "cut: no number of the contract has the values of this read"); continue
      -- `Q R u` with nothing else that depends on the input
      let some Q ← withLocalDeclD `r natTy fun r => withLocalDeclD `y natTy fun y => do
          let Q ← mkLambdaFVars #[r, y] (b'.replace fun e => if e == R then some r else if e == u then some y else none)
          return if Q.hasFVar then none else some Q | ttLog (fun _ => return "cut: the input is left beside the read and the number"); continue
      -- the largest entry that the index can reach, or the largest value seen, rounded up
      let mut n := 2 ^ ((rv.foldl max 1).log2 + 1)
      if let some (B, _) ← numberUpper R hyps then if B + 1 ≤ 2 * n then n := B + 1
      if n > 4096 then continue
      let hQ ← withLocalDeclD `y natTy fun y => do
        mkLambdaFVars #[y] (mkApp2 Q y y).headBeta
      -- the small goal first: it is cheap
      let small := mkApp2 (mkConst ``allB) (mkRawNatLit n) hQ
      match ← quickWhnf small with
      | .ok r => unless r.isConstOf ``Bool.true do
        ttLog fun _ => return s!"cut: the goal about one number below {n} is false"
        continue
      | .error _ => throwError "cut: evaluation failed"
      let hS ← auxThm "cut: small goal" (← mkEq small (mkConst ``true)) boolT
      let nE := mkRawNatLit n
      let eq ← mkEq R u
      let lt ← mkAppM ``LT.lt #[R, mkNatLit n]
      let some hE ← truthProve (mkApp2 (mkConst ``And) eq lt) hyps narrow (maxBits := 22) (blk := true) | throwError "cut: the values are not equal"
      let hE ← auxThm "cut: equal values" (mkApp2 (mkConst ``And) eq lt) hE
      let enc := mkLambda `n .default natTy (.bvar 0)
      let r := mkAppN (mkConst ``cut_value) #[natTy, Q, enc, R, R, u, nE, mkApp2 (mkConst ``Eq.refl [1]) natTy R, hE, hS]
      ttLog fun _ => return s!"cut: one number below {n}"
      return some (mkExpectedPropHint r P)
    throwError "cut: no value of a table equals a number of the contract"
  catch ex =>
    saved.restore
    ttLog fun _ => return s!"{← ex.toMessageData.toString}"
    return none

/-- A goal `b = true` where bounds decide the numbers of the contract that depend on an input: with those numbers it is closed. -/
def boundsProve (P : Expr) (hyps : Array Expr) : MetaM (Option Expr) := do
  let some b := boolGoal? P | return none
  if showsTable b then return none
  let saved ← saveState
  try
    let nums ← IO.mkRef (#[] : Array (Expr × Nat × Expr))
    let stop (e : Expr) : MetaM Bool := do
      unless e.isAppOf ``ite || e.isAppOf ``cond || e.isAppOf ``List.foldl || e.isAppOf ``Option.getD do return false
      unless (← whnfR (← inferType e)).isConstOf ``Nat do return false
      if (← nums.get).any (·.1 == e) then return true
      let some (n, h) ← bNat { hyps, cache := ← IO.mkRef {}, fuel := ← IO.mkRef 2000 } e | return false
      nums.modify (·.push (e, n, h))
      return true
    let b' ← expose stop b
    -- one number after the other
    let us ← nums.get
    let mut cur := b'
    let mut steps : Array (Expr × Expr × Nat × Expr) := #[]
    for (u, n, h) in us do
      let c := cur
      let Q ← withLocalDeclD `y (mkConst ``Nat) fun y => do mkLambdaFVars #[y] (c.replace fun e => if e == u then some y else none)
      steps := steps.push (Q, u, n, h)
      cur := Q.bindingBody!.instantiate1 (mkNatLit n)
    if cur.hasFVar then throwError "bounds: the input stays"
    match ← quickWhnf cur with
    | .ok r => unless r.isConstOf ``Bool.true do throwError "bounds: false"
    | .error _ => throwError "bounds: evaluation failed"
    ttLog fun _ => return s!"bounds: numbers of the contract {us.toList.map (·.2.1)}"
    let mut prf := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``true)
    for (Q, u, n, h) in steps.reverse do prf := mkAppN (mkConst ``cut_number) #[Q, u, mkNatLit n, h, prf]
    return some (mkExpectedPropHint prf P)
  catch ex =>
    saved.restore
    ttLog fun _ => return s!"{← ex.toMessageData.toString}"
    return none

/-- As `truthProve`, for a few more input bits: the high bits of the word `x` are fixed, one theorem per value, made by `thm`. -/
def truthSplit (P : Expr) (x : Expr) (s : Nat) (thm : Expr → Expr → MetaM Expr) : MetaM (Option Expr) := do
  let some w ← isBV? (← inferType x) | return none
  if s ≥ w then return none
  let v := w - s
  let vTy := mkApp (mkConst ``BitVec) (mkNatLit v)
  let hw ← mkExpectedTypeHint (← mkEqRefl (mkNatLit w)) (← mkEq (mkNatLit w) (← mkAppM ``HAdd.hAdd #[mkNatLit s, mkNatLit v]))
  let Pf ← mkLambdaFVars #[x] P
  let at_ (k y : Expr) : MetaM Expr := mkAppM ``HAppend.hAppend #[mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit s) k, y]
  let Q ← withLocalDeclD `k (mkConst ``Nat) fun k => do
    mkLambdaFVars #[k] (← withLocalDeclD `y vTy fun y => do mkForallFVars #[y] (mkApp Pf (← at_ k y)).headBeta)
  let mut h := mkApp (mkConst ``all_none) Q
  for k in [0:2 ^ s] do
    let some hk ← withLocalDeclD `y vTy fun y => do
        let p := (mkApp Pf (← at_ (mkNatLit k) y)).headBeta
        let some r ← truthProve p #[] | return none
        let ty ← mkForallFVars #[y] p
        return some (← thm ty (← mkLambdaFVars #[y] r)) | return none
    h := mkAppN (mkConst ``all_more) #[Q, mkNatLit k, h, hk]
  return some (mkAppN (mkConst ``split_high') #[mkNatLit w, mkNatLit v, mkNatLit s, hw, Pf, h, x])

open Lean Elab Tactic in
/-- Closes a goal about few input bits. For tests. -/
elab "truth" : tactic => do
  let g ← getMainGoal
  g.withContext do
    let hyps := (← getLCtx).foldl (init := #[]) fun a d => if d.isImplementationDetail then a else a.push d.toExpr
    let hyps ← hyps.filterM fun h => do isProp (← inferType h)
    let some h ← truthProve (← instantiateMVars (← g.getType)) hyps | throwError "truth"
    let h ← mkAuxTheorem (← g.getType) h (zetaDelta := true)
    g.assign h
    replaceMainGoal []
end Wasm2Lean.Contract.Truth
