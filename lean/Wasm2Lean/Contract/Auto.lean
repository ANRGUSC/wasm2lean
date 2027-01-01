/-
  Wasm2Lean.Contract.Auto — the automatic proof of a contract.

  `prove_contract` splits the inputs into cases until the symbolic executor runs without a
  symbolic address or loop count, has the kernel repeat each run, and proves the contract's
  postcondition at every leaf.  All choices are search; the kernel checks every step.
-/
import Wasm2Lean.Contract.Arith
import Wasm2Lean.Contract.Fast
import Wasm2Lean.Contract.Enum
import Wasm2Lean.Contract.TruthTac
import Wasm2Lean.Contract.BigData
import Wasm2Lean.Contract.Claim
import Wasm2Lean.Contract.LoopTac
import Lean
open Lean Meta Elab
namespace Wasm2Lean.Contract

deriving instance ToExpr for IBinOp
deriving instance ToExpr for IRelOp
deriving instance ToExpr for IUnOp
deriving instance ToExpr for T
deriving instance ToExpr for SV
deriving instance ToExpr for Dec
deriving instance ToExpr for Out

partial def treeE : Tree Out → Expr
  | .done a => mkApp2 (mkConst ``Tree.done) (mkConst ``Out) (toExpr a)
  | .br t l r => mkApp4 (mkConst ``Tree.br) (mkConst ``Out) (toExpr t) (treeE l) (treeE r)
  | .bad n t => mkApp3 (mkConst ``Tree.bad) (mkConst ``Out) (mkRawNatLit n) (toExpr t)
  | .dead => mkApp (mkConst ``Tree.dead) (mkConst ``Out)

def natL (n : Nat) : Expr := mkRawNatLit n
def nPairs (l : List (Nat × Nat)) : Expr := toExpr l
def eqReflB : Expr := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
def mkBTrue (e : Expr) : Expr := mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) e (mkConst ``Bool.true)

/-- what the driver knows about one contract -/
structure Job where
  name : Name
  mE : Expr
  romE : Expr
  romP : Expr     -- : rom = romA A m
  datP : Expr
  m : Module
  /-- `romOf m` and `romSpans m`, computed once for all goals -/
  rom : List (Nat × Nat × Nat)
  spans : List (Nat × Nat)
  f : Nat
  hb : Nat
  A : Assume
  need : IO.Ref (Option (Option Nat))      -- the search met a global (its index) or the data segments, and the theorem must assume them
  pk : List PK
  ret : Option Nat
  post : Expr
  sel : Bool := false
  fuel : Nat := 700
  maxBr : Nat := 40
  unf : Array Name      -- definitions of the contract, for simp
  cnt : IO.Ref Nat
  own : IO.Ref (List (Nat × Nat))
  tmax : Nat
  verbose : Bool := false
  notes : IO.Ref (Array String)
  cache : IO.Ref (Std.HashMap Expr (Array (Array Expr × Expr)))
  gen : IO.Ref (Std.HashMap Expr (Option Expr))
  tms : IO.Ref (Std.HashMap String (Nat × Nat))      -- where the time goes
  /-- the goal at a leaf is a closed statement about one outcome (`refute_contract`): the kernel computes it -/
  closed : Bool := false
  /-- tests of the separate check only: state such a leaf without computing it here -/
  unchecked : Bool := false
  /-- tables are read under conditions of the path (`Lay.grd`): their values and the bounds of the inputs go to the block rule first -/
  grd : Bool := false
  /-- only the cases: no tables under conditions of the path -/
  noGrd : Bool := false
  /-- a trial of one case (`oneNeeds`), with its own short time limit -/
  trial : Bool := false
  /-- how many cases the splits on the way to this goal make, about -/
  cases : Nat := 1
  /-- a proof for all lengths at once instead of the cases (`LoopTac`), with a number of seconds; `true`: found, and the rest is not needed.
      It works on the goal before all splits, and nothing of the cases done so far is lost if it fails. -/
  whole : Nat → MetaM Bool := fun _ => return false
  /-- whether that was tried -/
  tried : Option (IO.Ref Bool) := none
  /-- a proof by rounds (`Rounds`) instead of everything done so far, with a number of seconds; `true`: found -/
  rounds : Nat → MetaM Bool := fun _ => return false
  /-- start of this proof and of the split at hand, in ms, and the number of its cases -/
  start : Nat := 0
  split : Option (Nat × Nat) := none

def Job.log (J : Job) (m : MessageData) : MetaM Unit := do
  if J.verbose then
    let f? ← IO.getEnv "W2L_LOG"
    if (← J.notes.get).size < 400 || f?.isSome then
      let s ← (← addMessageContextFull m).toString
      J.notes.modify (·.push s)
      if let some f := f? then
        let t ← IO.monoMsNow
        IO.FS.withFile f .append fun h => h.putStrLn s!"{t} note {s}"

/-- With more cases than this, a proof for all lengths at once (`LoopTac`) is tried before them. -/
def manyCases : Nat := 2000
def wholeMsg : String := "proved for all lengths at once"
/-- try the proof for all lengths, once -/
def Job.tryWhole (J : Job) (why : String) (seconds : Nat) : MetaM Unit := do
  let some t := J.tried | return
  if ← t.get then return
  t.set true
  J.log m!"{why}: now all lengths at once"
  if ← J.whole seconds then throwError wholeMsg
/-- try the proof by rounds, once -/
def Job.tryRounds (J : Job) (why : String) (seconds : Nat) : MetaM Unit := do
  if J.trial then return
  J.log m!"{why}: now by rounds"
  if ← J.rounds seconds then throwError wholeMsg
/-- The values of a loop can hold those of the round before several times, so that the conditions of a path, as trees, grow by a factor with every
    round and the search does not end.  Where the next stage of the search would meet more than this many nodes, the proof by rounds is tried first. -/
def manyNodes : Nat := 2 ^ 22
/-- one more split into `n` cases -/
def Job.more (J : Job) (n : Nat) : MetaM Job := do
  let c := J.cases * max n 1
  if c > manyCases then J.tryWhole "many cases" 200
  return { J with cases := c }

/-! ### reading the hypotheses -/

/-- a number: a scalar argument, a byte of a region, a length -/
inductive Key
  | sc (f : FVarId)
  | byte (b : FVarId) (i : Nat)
  | len (l : FVarId)
  deriving BEq, Inhabited

def keyOf? (e : Expr) : Option Key :=
  match e.getAppFnArgs with
  | (``BitVec.toNat, #[_, x]) =>
    match x with
    | .fvar f => some (.sc f)
    | .app (.fvar b) i => match i.nat? <|> i.rawNatLit? with | some n => some (.byte b n) | none => none
    | _ => none
  | (``List.length, #[_, .fvar l]) => some (.len l)
  | _ => none
def lit? (e : Expr) : Option Nat := e.nat? <|> e.rawNatLit?

structure Bnd where
  lo : Nat := 0
  hi : Option Nat := none

abbrev Facts := Array (Key × Bnd)
def Facts.get (F : Facts) (k : Key) : Bnd := ((F.find? (·.1 == k)).map (·.2)).getD {}
def Facts.upd (F : Facts) (k : Key) (lo : Nat) (hi : Option Nat) : Facts :=
  let b := F.get k
  let b' : Bnd := ⟨max b.lo lo, match b.hi, hi with | some a, some b => some (min a b) | a, b => a <|> b⟩
  match F.findIdx? (·.1 == k) with
  | some i => F.set! i (k, b')
  | none => F.push (k, b')

partial def factOf (F : Facts) (t : Expr) : Facts :=
  match t.getAppFnArgs with
  | (``LE.le, #[_, _, a, b]) =>
    match keyOf? a, lit? b, lit? a, keyOf? b with
    | some k, some n, _, _ => F.upd k 0 (some n)
    | _, _, some n, some k => F.upd k n none
    | _, _, _, _ => F
  | (``LT.lt, #[_, _, a, b]) =>
    match keyOf? a, lit? b, lit? a, keyOf? b with
    | some k, some n, _, _ => F.upd k 0 (some (n-1))
    | _, _, some n, some k => F.upd k (n+1) none
    | _, _, _, _ => F
  | (``Eq, #[_, a, b]) =>
    match keyOf? a, lit? b with
    | some k, some n => F.upd k n (some n)
    | _, _ => match lit? a, keyOf? b with
      | some n, some k => F.upd k n (some n)
      | _, _ => F
  | (``And, #[a, b]) => factOf (factOf F a) b
  | (``Ne, #[ty, a, b]) => factOf F (mkNot (mkApp3 (mkConst ``Eq [1]) ty a b))
  | (``Not, #[p]) =>
    -- `x ≠ n` where `n` is the lower or the upper bound
    match p.getAppFnArgs with
    | (``Eq, #[ty, a, b]) =>
      let key (e : Expr) : Option Key := match keyOf? e with
        | some k => some k
        | none => if ty.isAppOf ``BitVec then keyOf? (mkApp2 (mkConst ``BitVec.toNat) (mkNatLit 0) e) else none
      match key a, (lit? b <|> bvNat? b) with
      | some k, some n =>
        let c := F.get k
        if c.lo == n then F.upd k (n+1) none else if c.hi == some n && n > 0 then F.upd k 0 (some (n-1)) else F
      | _, _ => F
    | (``LE.le, #[_, _, a, b]) =>
      match keyOf? a, lit? b, lit? a, keyOf? b with
      | some k, some n, _, _ => F.upd k (n+1) none
      | _, _, some n, some k => if n > 0 then F.upd k 0 (some (n-1)) else F
      | _, _, _, _ => F
    | (``LT.lt, #[_, _, a, b]) =>
      match keyOf? a, lit? b, lit? a, keyOf? b with
      | some k, some n, _, _ => F.upd k n none
      | _, _, some n, some k => F.upd k 0 (some n)
      | _, _, _, _ => F
    | _ => F
  | _ => F
where bvNat? (e : Expr) : Option Nat :=
  match e.getAppFnArgs with
  | (``BitVec.ofNat, #[_, n]) => lit? n
  | (``OfNat.ofNat, #[_, n, _]) => lit? n
  | _ => none

/-- `∀ i, i < n → P i` about the bytes of a region -/
def allOf? (t : Expr) : Option (Nat × (Expr → Expr)) :=
  match t with
  | .forallE _ (.const ``Nat _) (.forallE _ lt P _) _ =>
    match lt.getAppFnArgs with
    | (``LT.lt, #[_, _, .bvar 0, n]) => (lit? n).map fun n => (n, fun i => (P.lowerLooseBVars 1 1).instantiate1 i |>.headBeta)
    | _ => none
  | _ => none

/-- facts about the bytes in the target and in the conditions of the path, from those about all bytes -/
def instAll (g : MVarId) : MetaM MVarId := g.withContext do
  let mut alls := #[]
  let mut ts := #[← instantiateMVars (← g.getType)]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    if d.userName.eraseMacroScopes == `hpc then ts := ts.push t
    if let some (n, P) := allOf? t then alls := alls.push (d.toExpr, n, P)
  if alls.isEmpty then return g
  let mut g := g
  for (h, n, P) in alls do
    for i in List.range n do
      let p := P (mkNatLit i)
      let some a := p.find? (fun e => match e with | .app (.fvar _) i' => lit? i' == some i | _ => false) | continue
      let b := a.appFn!
      let used := ts.any fun t => (t.find? fun e => e == a || (e.isAppOfArity ``ofF 3 && e.getArg! 0 == b)).isSome
      if used then
        let pf := mkApp2 h (mkNatLit i) (← mkDecideProof (← mkAppM ``LT.lt #[mkNatLit i, mkNatLit n]))
        let (_, g') ← (← g.assert `h p pf).intro1P
        g := g'
  return g

def facts : MetaM Facts := do
  let mut F : Facts := #[]
  for _ in [0:2] do
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      if ← isProp d.type then
        let t ← instantiateMVars d.type
        match allOf? t with
        | some (n, P) => for i in List.range n do F := factOf F (P (mkNatLit i))
        | none => F := factOf F t
  return F

/-! ### simplification of the hypotheses -/

def simpCtx (_ : Job) (extra : Array Name) (unf : Array Name) : MetaM (Simp.Context × Simp.SimprocsArray) := do
  let mut s ← getSimpTheorems
  for n in extra do s ← s.addConst n
  for n in unf do s ← s.addDeclToUnfold n
  let c ← Simp.mkContext (config := { failIfUnchanged := false, maxSteps := 2000000 }) (simpTheorems := #[s]) (congrTheorems := ← getSimpCongrTheorems)
  return (c, #[← Simp.getSimprocs])

/-- note the time of a slow step -/
def Job.timed {α} (J : Job) (what : String) (x : MetaM α) : MetaM α := do
  let t0 ← IO.monoMsNow
  let r ← x
  let t1 ← IO.monoMsNow
  J.tms.modify fun m => m.insert what (((m.getD what (0, 0)).1 + 1), (m.getD what (0, 0)).2 + (t1 - t0))
  if t1 - t0 > (if J.verbose then 40 else 200) then J.log m!"time {what} {t1-t0} ms"
  return r

/-- `none` and the old state if `x` fails -/
def safe {α} (x : MetaM (Option α)) : MetaM (Option α) := do
  let st ← saveState
  let r ← (try x catch _ => pure none)
  if r.isNone then st.restore
  return r

/-- split conjunctions and drop trivial facts -/
partial def splitAnds (g : MVarId) : MetaM MVarId := g.withContext do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    if t.isAppOf ``And then
      let #[s] ← g.cases d.fvarId | return g
      return ← splitAnds s.mvarId
  return g

def simpHyps (J : Job) (g : MVarId) (which : LocalDecl → Expr → MetaM Bool) (extra unf : Array Name) : MetaM (Option MVarId) := J.timed "hyps" <| g.withContext do
  let mut ids := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    if (← isProp t) && (← which d t) then ids := ids.push d.fvarId
  if ids.isEmpty then return some g
  let (c, ps) ← simpCtx J extra unf
  let (r, _) ← simpGoal g c ps (simplifyTarget := false) (fvarIdsToSimp := ids)
  match r with
  | none => return none
  | some (_, g) => return some (← splitAnds g)

/-- substitute variables by equations `x = e` or `e = x` among the hypotheses where possible -/
partial def substAll (g : MVarId) : MetaM MVarId := g.withContext do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    match t.eq? with
    | some (_, a, b) =>
      if (a.isFVar && !(b.containsFVar a.fvarId!)) || (b.isFVar && !(a.containsFVar b.fvarId!)) then
        if let some g' ← observing? (subst g d.fvarId) then return ← substAll g'
    | none => pure ()
  return g

/-! ### goals of the form `Res …` -/

structure View where
  xs : Array Expr
  rs : Array Expr
  own : Expr
partial def listElems (e : Expr) : MetaM (Option (Array Expr)) := do
  match (← instantiateMVars e).getAppFnArgs with
  | (``List.nil, _) => return some #[]
  | (``List.cons, #[_, a, r]) => match ← listElems r with | some l => return some (#[a] ++ l) | none => return none
  | _ => return none
def view (g : MVarId) : MetaM View := do
  let t := (← instantiateMVars (← g.getType)).consumeMData
  let a := t.getAppArgs
  unless t.isAppOfArity ``Res 10 do throwError "unexpected goal {g}"
  let some xs ← listElems a[8]! | throwError "scalars are not explicit"
  let some rs ← listElems a[9]! | throwError "regions are not explicit"
  return ⟨xs, rs, a[4]!⟩

/-- a region: a list variable, or its known first bytes with the rest -/
inductive RV
  | list (l : FVarId)
  | expl (es : Array Expr)
  | fn (b : FVarId) (n : Nat) (tl : Option Expr)
def rview (e : Expr) : MetaM RV := do
  if let .fvar l := e then return .list l
  match e.getAppFnArgs with
  | (``ofF, #[.fvar b, n, _]) => return .fn b ((lit? n).getD 0) none
  | (``HAppend.hAppend, #[_, _, _, _, a, tl]) =>
    match a.getAppFnArgs with
    | (``ofF, #[.fvar b, n, _]) => return .fn b ((lit? n).getD 0) (some tl)
    | _ => throwError "unexpected region {e}"
  | _ => match ← listElems e with
    | some es => return .expl es
    | none => throwError "unexpected region {e}"

def bvLit? (e : Expr) : Option Nat :=
  match e.getAppFnArgs with
  | (``BitVec.ofNat, #[_, n]) => lit? n
  | (``OfNat.ofNat, #[_, n, _]) => lit? n
  | _ => none

/-- known values of region bytes: hypotheses `b i = v` -/
def byteVals : MetaM (Array (FVarId × Nat × Nat × Expr)) := do
  let mut r := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    if let some (_, .app (.fvar b) i, v) := (← instantiateMVars d.type).eq? then
      if let some i := lit? i then if let some n := bvLit? v then r := r.push (b, i, n, d.toExpr)
  return r

/-- merge written words to ranges -/
def ranges (l : List Nat) : List (Nat × Nat) :=
  let a := l.toArray.qsort (· < ·)
  let r := a.foldl (fun (r : List (Nat × Nat)) k => match r with
    | (lo, hi) :: t => if k * 4 ≤ hi then (lo, max hi (k * 4 + 4)) :: t else (k * 4, k * 4 + 4) :: r
    | [] => [(k * 4, k * 4 + 4)]) []
  r.reverse
def unionR (a b : List (Nat × Nat)) : List (Nat × Nat) :=
  ranges ((a ++ b).flatMap fun (lo, hi) => (List.range ((hi - lo) / 4)).map (· + lo / 4))
partial def treeWr : Tree Out → List Nat
  | .done o => o.wr
  | .br _ l r => treeWr l ++ treeWr r
  | _ => []

/-! ### terms as expressions -/

/-- `T.ev ρ t` with the inputs in place of the variables (equal to it by computation) -/
partial def evE (xs : Array Expr) (bs : Nat → Nat → Expr) (ps m0 : Expr) (t : T) : Expr :=
  let r := evE xs bs ps m0
  let bv (w : Nat) (e : Expr) := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit w) e
  let tn (w : Nat) (e : Expr) := mkApp2 (mkConst ``BitVec.toNat) (mkNatLit w) e
  let hb (f : Name) (c : Name) (a b : Expr) :=
    mkApp6 (mkConst f [0,0,0]) (mkConst ``Nat) (mkConst ``Nat) (mkConst ``Nat) (mkApp2 (mkConst (if c == ``Nat.pow then ``instHPow else (match f with | ``HMod.hMod => ``instHMod | ``HDiv.hDiv => ``instHDiv | ``HMul.hMul => ``instHMul | _ => ``instHAdd)) (if c == ``Nat.pow then [0,0] else [0])) (mkConst ``Nat) (mkConst (match f with | ``HMod.hMod => ``Nat.instMod | ``HDiv.hDiv => ``Nat.instDiv | ``HMul.hMul => ``instMulNat | _ => ``instAddNat))) a b
  let md a b := hb ``HMod.hMod ``Nat.mod a (mkNatLit b)
  let dv a b := hb ``HDiv.hDiv ``Nat.div a (mkNatLit b)
  match t with
  | .c n => mkNatLit n
  | .v w i =>
    let e := match i % 4 with
      | 0 => match i / 4 % 8 with
        | 0 => mkApp m0 (mkNatLit (i / 4 / 8))
        | k+1 => tn 8 (bs k (i / 4 / 8))
      | 1 => tn 64 (xs.getD (i / 4) (mkConst ``Nat.zero))
      | _ => tn 32 (mkAppN (mkConst ``List.getD [0]) #[mkApp (mkConst ``BitVec) (mkNatLit 32), ps, mkNatLit (i / 4), mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 32) (mkNatLit 0)])
    md e (2 ^ w)
  | .o32 op a b => tn 32 (mkApp3 (mkConst ``bin32) (toExpr op) (bv 32 (r a)) (bv 32 (r b)))
  | .o64 op a b => tn 64 (mkApp3 (mkConst ``bin64) (toExpr op) (bv 64 (r a)) (bv 64 (r b)))
  | .r32 op a b => mkApp (mkConst ``b2n) (mkApp3 (mkConst ``I32.rel) (toExpr op) (bv 32 (r a)) (bv 32 (r b)))
  | .r64 op a b => mkApp (mkConst ``b2n) (mkApp3 (mkConst ``I64.rel) (toExpr op) (bv 64 (r a)) (bv 64 (r b)))
  | .u32 op a => tn 32 (mkApp2 (mkConst ``I32.unop) (toExpr op) (bv 32 (r a)))
  | .u64 op a => tn 64 (mkApp2 (mkConst ``I64.unop) (toExpr op) (bv 64 (r a)))
  | T.sx f t a => tn t (mkApp3 (mkConst ``BitVec.signExtend) (mkNatLit f) (mkNatLit t) (bv f (r a)))
  | .by8 j a => md (dv (r a) (256 ^ j)) 256
  | .tr a => md (r a) (2 ^ 32)
  | .cat a q => hb ``HAdd.hAdd ``Nat.add (md (r a) 256) (hb ``HMul.hMul ``Nat.mul (mkNatLit 256) (r q))
  | T.ite q a b =>
    let p := mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) (r q) (mkNatLit 0)
    mkApp5 (mkConst ``_root_.ite [1]) (mkConst ``Nat) p (mkApp2 (mkConst ``instDecidableEqNat) (r q) (mkNatLit 0)) (r b) (r a)
  | .rd a tbl => md (mkApp2 (mkConst ``Nat.shiftRight) (mkNatLit tbl) (hb ``HMul.hMul ``Nat.mul (mkNatLit 8) (r a))) 256

def b8 (n : Nat) : Expr := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 8) (mkNatLit n)
def tbE (xs : Array Expr) (bs : Nat → Nat → Expr) (ps m0 : Expr) (t : T) : Expr :=
  let gen := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 8) (evE xs bs ps m0 t)
  match t with
  | .c n => b8 n
  | .v 8 i => match i % 4, i / 4 % 8 with
    | 0, k+1 => bs k (i / 4 / 8)
    | _, _ => gen
  | _ => gen

def b8T : Expr := mkApp (mkConst ``BitVec) (mkNatLit 8)
def listE (ty : Expr) (l : List Expr) : Expr := l.foldr (fun a r => mkApp3 (mkConst ``List.cons [0]) ty a r) (mkApp (mkConst ``List.nil [0]) ty)

/-! ### the driver -/

/-- add a closed theorem `stmt` with a proof that only the kernel checks -/
def addThm (n : Name) (stmt val : Expr) : MetaM Expr := do
  let stmt ← instantiateMVars stmt
  let val ← instantiateMVars val
  addDecl (.thmDecl { name := n, levelParams := [], type := stmt, value := val })
  if (← IO.getEnv "W2L_SYNC").isSome then      -- to measure the kernel
    if (← getEnv).checked.get.header.trustLevel > 1000 then return mkConst n
  return mkConst n
def addDefn (n : Name) (ty val : Expr) : MetaM Expr := do
  addDecl (.defnDecl { name := n, levelParams := [], type := ty, value := val, hints := .abbrev, safety := .safe })
  return mkConst n

/-! ### large data segments -/

/-- one active data segment at a constant address whose bytes are the range `[a, b)` of the module file: memory index, address, file, `a`, `b`,
    the theorem about its number (`slx_big`), and the number -/
structure Seg where
  i : Expr
  o : Expr
  bytes : Expr
  len : Nat
  thm : Expr
  V : Nat

/-- With this many bytes of data in the module the facts about them come from `BigData`; below, the kernel computes them byte by byte. -/
def bigData : Nat := 8192

/-- the segments of the module `M`, if all have that form; `vals` are their numbers, or the theorems are there already -/
def segsOf (M : Name) (vals : Option (List Nat)) : MetaM (Option (List Seg)) := do
  let env ← getEnv
  let whnfK (e : Expr) : MetaM Expr := do match Kernel.whnf env {} e with | .ok e => return e | .error _ => throwError "no value"
  let mut l ← whnfK (mkApp (mkConst ``Module.datas) (mkConst (M ++ `module)))
  let mut out := []
  let mut k := 0
  while true do
    match l.getAppFnArgs with
    | (``List.nil, _) => break
    | (``List.cons, #[_, d, r]) =>
      l ← whnfK r
      let (``Data.mk, #[md, bytes]) := (← whnfK d).getAppFnArgs | return none
      let (``SegMode.active, #[i, is]) := (← whnfK md).getAppFnArgs | return none
      let (``Instrs.cons, #[x, rest]) := (← whnfK is).getAppFnArgs | return none
      let (``Instr.i32Const, #[o]) := (← whnfK x).getAppFnArgs | return none
      unless (← whnfK rest).isConstOf ``Instrs.nil do return none
      let (``Decode.File.slx, #[F, aE, bE, nil]) := bytes.getAppFnArgs | return none
      unless nil.isAppOf ``List.nil do return none
      let (some a, some b) := (lit? aE, lit? bE) | return none
      if b < a then return none
      let nm := M ++ Name.mkSimple s!"segment_{k}"
      let numE := mkApp (mkConst ``bigLE) bytes
      let V ← (match vals with
        | some vs => return vs.getD k 0
        | none => do
          let some (.thmInfo t) := env.find? nm | throwError "segment"
          let (``And, #[e, _]) := t.type.getAppFnArgs | throwError "segment"
          let some (_, _, v) := e.eq? | throwError "segment"
          let some v := lit? v | throwError "segment"
          return v : MetaM Nat)
      let thm ← if (env.find? nm).isSome then pure (mkConst nm) else do
        let mut n := 0
        while 256 * 2 ^ n < a % 256 + (b - a) do n := n + 1
        let lenE := mkApp2 (mkConst ``List.length [0]) (mkConst ``Nat) bytes
        let ty := mkApp2 (mkConst ``And) (← mkEq numE (mkRawNatLit V)) (mkApp2 (mkConst ``And) (← mkEq lenE (mkNatLit (b - a))) (mkBTrue (mkApp (mkConst ``small) bytes)))
        addThm nm ty (mkAppN (mkConst ``slx_big) #[F, aE, bE, mkRawNatLit n, mkRawNatLit V, eqReflB, eqReflB])
      out := { i, o, bytes, len := b - a, thm, V } :: out
      k := k + 1
    | _ => return none
  return some out.reverse

/-- the three facts about the data of `M` from its segments: `romL datas = rom`, all bytes are bytes, and the start memory holds them -/
def segFacts (M : Name) (segs : List Seg) (romE : Expr) (hb : Option Nat) : MetaM (Expr × Expr × Option Expr) := do
  let dT := mkConst ``Data
  let datas := mkApp (mkConst ``Module.datas) (mkConst (M ++ `module))
  let romT := toTypeExpr (List (Nat × Nat × Nat))
  let mut dsE := mkApp (mkConst ``List.nil [0]) dT
  let mut rE := toExpr ([] : List (Nat × Nat × Nat))
  let mut h1 := mkConst ``romL_nil
  let mut h2 := mkConst ``small_nil
  let mut h3 := hb.map fun hb => mkApp2 (mkConst ``chkL_nil) romE (mkNatLit hb)
  for s in segs.reverse do
    let nE := mkNatLit s.len; let vE := mkRawNatLit s.V
    let a1 ← mkEq (mkApp (mkConst ``bigLE) s.bytes) vE
    let a2 ← mkEq (mkApp2 (mkConst ``List.length [0]) (mkConst ``Nat) s.bytes) nE
    let a3 := mkBTrue (mkApp (mkConst ``small) s.bytes)
    let p1 := mkApp3 (mkConst ``And.left) a1 (mkApp2 (mkConst ``And) a2 a3) s.thm
    let p := mkApp3 (mkConst ``And.right) a1 (mkApp2 (mkConst ``And) a2 a3) s.thm
    let p2 := mkApp3 (mkConst ``And.left) a2 a3 p
    let p3 := mkApp3 (mkConst ``And.right) a2 a3 p
    let md := mkApp2 (mkConst ``SegMode.active) s.i (mkApp2 (mkConst ``Instrs.cons) (mkApp (mkConst ``Instr.i32Const) s.o) (mkConst ``Instrs.nil))
    h1 := mkAppN (mkConst ``romL_cons) #[s.i, s.o, s.bytes, dsE, rE, nE, vE, p1, p2, h1]
    h2 := mkAppN (mkConst ``small_cons) #[md, s.bytes, dsE, p3, h2]
    if let some h := h3 then h3 := some (mkAppN (mkConst ``chkL_cons) #[romE, mkNatLit (hb.getD 0), s.i, s.o, s.bytes, dsE, nE, vE, p1, p2, p3, eqReflB, eqReflB, h])
    dsE := mkApp3 (mkConst ``List.cons [0]) dT (mkApp2 (mkConst ``Data.mk) md s.bytes) dsE
    let pair (α β : Expr) (a b : Expr) := mkApp4 (mkConst ``Prod.mk [0, 0]) α β a b
    let nT := mkConst ``Nat; let nn := mkApp2 (mkConst ``Prod [0, 0]) nT nT
    rE := mkApp3 (mkConst ``List.cons [0]) (mkApp2 (mkConst ``Prod [0, 0]) nT nn) (pair nT nn (mkApp2 (mkConst ``BitVec.toNat) (mkNatLit 32) s.o) (pair nT nT nE vE)) rE
  let e1 := mkApp3 (mkConst ``Eq [1]) romT (mkApp (mkConst ``romL) datas) romE
  return (mkExpectedPropHint h1 e1, h2, h3.map fun h => mkAppN (mkConst ``datChk_of) #[mkConst (M ++ `module), mkNatLit (hb.getD 0), romE, mkExpectedPropHint h1 e1,
    mkExpectedPropHint h (mkBTrue (mkApp3 (mkConst ``chkL) romE (mkNatLit (hb.getD 0)) datas))])

/-! ### leaves -/

def normLemmas : Array Name := #[``b2n_ne, ``b2n_ne', ``b2n_eq, ``b2n_ite, ``b2n_not_ite, ``r32_eq, ``r32_ne, ``r32_ltU, ``r32_gtU, ``r32_leU, ``r32_geU,
  ``r32_ltS, ``r32_gtS, ``r32_leS, ``r32_geS, ``r64_eq, ``r64_ne, ``r64_ltU, ``r64_gtU, ``r64_leU, ``r64_geU, ``r64_ltS, ``r64_gtS,
  ``r64_leS, ``r64_geS, ``b32_add, ``b64_add, ``b32_sub, ``b64_sub, ``b32_mul, ``b64_mul, ``b32_divU, ``b64_divU, ``b32_remU, ``b64_remU,
  ``b32_shl, ``b64_shl, ``b32_shrU, ``b64_shrU, ``b32_and, ``b64_and, ``b32_or, ``b64_or, ``b32_xor, ``b64_xor, ``b32_shrS, ``b64_shrS] ++ ((List.range 32).toArray.map fun k => `Wasm2Lean.Contract ++ Name.mkSimple s!"msk{k+1}")

def runT (g : MVarId) (s : TSyntax `tactic) : MetaM (List MVarId) :=
  (Term.withoutErrToSorry <| Tactic.run g (Tactic.withoutRecover (Tactic.evalTactic s))).run'

def tryTac (g : MVarId) (s : TSyntax `tactic) : MetaM Bool := do
  if let some f ← IO.getEnv "W2L_TRACE" then
    IO.FS.writeFile f s!"{s.raw.prettyPrint}\n{← g.withContext (return (← ppGoal g).pretty)}\n"
  let st ← saveState
  try
    let r ← runT g s
    if r.isEmpty then return true
    st.restore; return false
  catch _ => st.restore; return false

/-- the environment before the first case.  To compute in the current one would wait for the kernel
    to finish the proofs that it checks in the background. -/
initialize env0Ref : IO.Ref (Option Environment) ← IO.mkRef none
def compEnv : MetaM Environment := do return (← env0Ref.get).getD (← getEnv)

/-- are the two sides equal by computation, for the kernel? -/
def kdefeq (a b : Expr) : MetaM Bool := do
  let a ← instantiateMVars a
  let b ← instantiateMVars b
  try
    let r := Kernel.isDefEq (← compEnv) (← getLCtx) a b
    match r with
    | .ok b => return b
    | .error _ => return false
  catch _ => return false

/-- `simp only` with the arithmetic lemmas and literal arithmetic, on the target and the path conditions -/
def normalize (g : MVarId) (target : Bool) (hyps : LocalDecl → Bool) : MetaM (Option MVarId) := g.withContext do
  let mut s : SimpTheorems := {}
  for n in normLemmas do s ← s.addConst n
  let c ← Simp.mkContext (config := { failIfUnchanged := false, maxSteps := 2000000 }) (simpTheorems := #[s]) (congrTheorems := ← getSimpCongrTheorems)
  let ids := (← getLCtx).foldl (init := #[]) fun a d => if d.isImplementationDetail || !hyps d then a else a.push d.fvarId
  let (r, _) ← simpGoal g c #[← Simp.getSimprocs] (simplifyTarget := target) (fvarIdsToSimp := ids)
  return r.map (·.2)

/-- are the two sides the same byte, without looking into arithmetic? -/
def quickEq (x y : Expr) : MetaM Bool := do
  if x == y then return true
  let ar (e : Expr) := (e.find? fun | .const n _ => n == ``HMod.hMod || n == ``HDiv.hDiv || n == ``bin32 || n == ``bin64 || n == ``HMul.hMul || n == ``HPow.hPow || n == ``HSub.hSub | _ => false).isSome
  let x ← instantiateMVars x
  let y ← instantiateMVars y
  if ar x || ar y then return false
  kdefeq x y

def kwhnf (e : Expr) : MetaM Expr := do
  match Kernel.whnf (← compEnv) (← getLCtx) (← instantiateMVars e) with
  | .ok e => return e
  | .error _ => whnf e

/-- every `ofF b n j` with literals as an explicit list -/
def expandF (e : Expr) : MetaM Expr := do
  let e ← instantiateMVars e
  return e.replace fun t => match t.getAppFnArgs with
    | (``ofF, #[b, n, j]) => match lit? n, lit? j with
      | some n, some j => if n ≤ 300 then
          some ((List.range n).foldr (fun i r => mkApp3 (mkConst ``List.cons [0]) b8T (mkApp b (mkNatLit (i + j))) r) (mkApp (mkConst ``List.nil [0]) b8T))
        else none
      | _, _ => none
    | _ => none

/-- an upper bound of a number -/
partial def ub (F : Facts) (e : Expr) : Option Nat :=
  match lit? e with
  | some n => some n
  | none => match e.getAppFnArgs with
    | (``BitVec.toNat, #[w, _]) => match (keyOf? e).bind fun k => (F.get k).hi with
      | some h => some h
      | none => (lit? w).map fun w => 2 ^ w - 1
    | (``HMod.hMod, #[_, _, _, _, a, b]) => match lit? b, ub F a with
      | some n, some x => some (min x (n-1))
      | some n, none => some (n-1)
      | none, x => x
    | (``HDiv.hDiv, #[_, _, _, _, a, b]) => (ub F a).map (· / ((lit? b).getD 1))
    | (``HAdd.hAdd, #[_, _, _, _, a, b]) => do return (← ub F a) + (← ub F b)
    | (``HMul.hMul, #[_, _, _, _, a, b]) => do return (← ub F a) * (← ub F b)
    | (``ite, #[_, _, _, a, b]) => do return max (← ub F a) (← ub F b)
    | _ => none

/-- bounds of products of two inputs, as hypotheses -/
def mulFacts (g : MVarId) : MetaM MVarId := g.withContext do
  let F ← facts
  let mut ts := #[← instantiateMVars (← g.getType)]
  for d in ← getLCtx do
    if !d.isImplementationDetail && d.userName.eraseMacroScopes == `hpc then ts := ts.push (← instantiateMVars d.type)
  let mut ms : Array Expr := #[]
  for t in ts do
    ms := collect t ms
  let mut g := g
  for m in ms do
    let #[_, _, _, _, a, b] := m.getAppArgs | continue
    let some A := ub F a | continue
    let some B := ub F b | continue
    let some pa ← g.withContext <| byOmega (← mkAppM ``LE.le #[a, mkNatLit A]) | continue
    let some pb ← g.withContext <| byOmega (← mkAppM ``LE.le #[b, mkNatLit B]) | continue
    let pf ← mkAppM ``mul_bound #[pa, pb, mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) (mkNatLit (A * B))]
    let ty ← g.withContext <| mkAppM ``LE.le #[m, mkNatLit (A * B)]
    let ty' ← g.withContext <| mkAppM ``LE.le #[← mkAppM ``HMul.hMul #[b, a], mkNatLit (A * B)]
    let pf' ← mkAppM ``mul_bound #[pb, pa, mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) (mkNatLit (A * B))]
    let (_, g1) ← (← g.assert `hmul ty pf).intro1P
    let (_, g2) ← (← g1.assert `hmul ty' pf').intro1P
    g := g2
  return g
where
  collect (t : Expr) (r : Array Expr) : Array Expr := Id.run do
    let mut r := r
    let mut todo := [t]
    let mut n := 0
    while n < 20000 do
      n := n + 1
      match todo with
      | [] => break
      | e :: q =>
        todo := q
        match e with
        | .app f x =>
          todo := f :: x :: todo
          if e.isAppOfArity ``HMul.hMul 6 && !e.hasLooseBVars then
            let a := e.appFn!.appArg!
            let b := e.appArg!
            if (lit? a).isNone && (lit? b).isNone && a.hasFVar && b.hasFVar && !r.contains e && r.size < 12 then r := r.push e
        | .mdata _ e | .proj _ _ e => todo := e :: todo
        | .lam _ _ b _ | .forallE _ _ b _ => todo := b :: todo
        | _ => pure ()
    return r

/-- bounds of leading-zero counts -/
def clzFacts (g : MVarId) : MetaM MVarId := g.withContext do
  let mut ts := #[← instantiateMVars (← g.getType)]
  for d in ← getLCtx do
    if !d.isImplementationDetail && d.userName.eraseMacroScopes == `hpc then ts := ts.push (← instantiateMVars d.type)
  let mut ms : Array (Nat × Expr) := #[]
  for t in ts do
    for (n, w) in [(``I64.unop, 64), (``I32.unop, 32)] do
      if let some e := t.find? fun e => e.isAppOfArity n 2 && !e.hasLooseBVars && (e.getArg! 0).isConstOf ``IUnOp.clz then
        unless ms.contains (w, e) do ms := ms.push (w, e)
  let mut g := g
  for (w, e) in ms do
    let v := e.getArg! 1
    let (n1, n2) := if w == 64 then (``clz64_le, ``clz64_ge) else (``clz32_le, ``clz32_ge)
    let p1 := mkApp (mkConst n1) v
    let (_, g') ← (← g.assert `hclz (← g.withContext <| inferType p1) p1).intro1P
    g := g'
    for i in List.range (w / 8) do
      let k := mkNatLit (8 * (i + 1))
      let lt ← g.withContext <| mkAppM ``LT.lt #[mkApp2 (mkConst ``BitVec.toNat) (mkNatLit w) v, ← mkAppM ``HPow.hPow #[mkNatLit 2, k]]
      let h ← g.withContext <| mkFreshExprSyntheticOpaqueMVar lt
      let kS := Syntax.mkNumLit (toString (8 * (i + 1)))
      if ← tryTac h.mvarId! (← `(tactic| first | bv_omega | (simp only [BitVec.toNat_or, BitVec.toNat_ofNat]; exact or_lt $kS (by omega) (by omega)))) then
        let hk ← g.withContext <| mkDecideProof (← mkAppM ``And #[← mkAppM ``LE.le #[mkNatLit 1, k], ← mkAppM ``LE.le #[k, mkNatLit w]])
        let p := mkAppN (mkConst n2) #[v, k, hk, ← instantiateMVars h]
        let (_, g') ← (← g.assert `hclz (← g.withContext <| inferType p) p).intro1P
        g := g'
        break
  return g

/-- the arithmetic normal form (`Arith`) of the target and the path conditions -/
def arithNorm (J : Job) (g : MVarId) (hyps : Bool) (all : Bool := false) : MetaM (Option MVarId) := do
  let st ← saveState
  try arithNorm' J (← mulFacts g) hyps all
  catch e =>
    st.restore
    J.log m!"arithNorm: {e.toMessageData}"
    return some g
where
  arithNorm' (J : Job) (g : MVarId) (hyps all : Bool) : MetaM (Option MVarId) := g.withContext do
  let (c, ps) ← simpCtx J (normLemmas ++ #[``BitVec.toNat_eq, ``ite_mod, ``ite_div, ``bit_and, ``bit_or, ``bmod32, ``bmod64, ``Nat.mul_comm]) (J.unf ++ (← #[``sg32, ``sg64, `CC2Lean.le, `CC2Lean.bytes, `CC2Lean.slice, `CC2Lean.splice].filterM fun n => return (← getEnv).contains n))
  let c := c.setSimpTheorems (c.simpTheorems.map fun s => s.eraseCore (.decl ``BitVec.ofNat_toNat))
  let ps := ps.push (← arithProcs {})
  let ids := (← getLCtx).foldl (init := #[]) fun a d => if d.isImplementationDetail || !hyps || !(all || d.userName.eraseMacroScopes == `hpc || d.userName.eraseMacroScopes == `h) then a else a.push d.fvarId
  let ids ← ids.filterM fun i => do isProp (← i.getType)
  let (r, _) ← inSimp <| simpGoal g c ps (fvarIdsToSimp := ids)
  match r with
  | none => return none
  | some (_, g) => return some (← clzFacts g)

/-- decide the conditions in the target that follow from the path -/
def condNorm (J : Job) (g : MVarId) : MetaM (Option MVarId) := g.withContext do
  let mut s : SimpTheorems := {}
  for n in [``BitVec.toNat_eq, ``BitVec.toNat_ofNat, ``BitVec.toInt_setWidth, ``bmod32, ``bmod64, ``beq_iff_eq, ``bne_iff_ne, ``Bool.and_eq_true, ``Bool.or_eq_true] do s ← s.addConst n
  for n in J.unf do unless n.getString! == "contract" || n.getString! == "post" do s ← s.addDeclToUnfold n
  let c ← Simp.mkContext (config := { failIfUnchanged := false, maxSteps := 2000000 }) (simpTheorems := #[s]) (congrTheorems := ← getSimpCongrTheorems)
  let ps ← (← ({} : Simprocs).add ``iteBy true).add ``minBy true
  let st ← saveState
  try
    let (r, _) ← inSimp <| simpTarget g c #[ps, ← Simp.getSimprocs]
    return r
  catch _ => st.restore; return some g

/-- an input with few values that occurs in the target -/
def fewVals (g : MVarId) (lim : Nat) : MetaM (Option (Expr × Nat)) := g.withContext do
  let F ← facts
  let t0 ← instantiateMVars (← g.getType)
  let mut t := t0
  if t0.isConstOf ``False then
    for d in ← getLCtx do
      if !d.isImplementationDetail && (d.userName.eraseMacroScopes == `hpc || d.userName.eraseMacroScopes == `h) then t := mkApp t (← instantiateMVars d.type)
  let mut best : Option (Expr × Nat) := none
  for (k, b) in F do
    let some h := b.hi | continue
    if h == b.lo then continue
    if h > lim then continue
    let e? := match k with
      | .sc f => if (f.name != Name.anonymous) then some (Expr.fvar f) else none
      | .byte b i => some (mkApp (.fvar b) (mkNatLit i))
      | .len _ => none
    let some e := e? | continue
    let occ := (t.find? fun x => x == e || (match k, keyOf? x with | k, some k' => k == k' | _, _ => false)).isSome
    unless occ do continue
    if (match best with | some (_, h') => decide (h < h') | none => true) then best := some (e, h)
  return best

/-- the literal of a sum of literals -/
partial def natVal? (e : Expr) : Option Nat :=
  match lit? e with
  | some n => some n
  | none => match e.getAppFnArgs with
    | (``Nat.add, #[a, b]) => do return (← natVal? a) + (← natVal? b)
    | (``HAdd.hAdd, #[_, _, _, _, a, b]) => do return (← natVal? a) + (← natVal? b)
    | (``Nat.succ, #[a]) => do return (← natVal? a) + 1
    | _ => none
def foldLits (e : Expr) : Expr := e.replace fun t =>
  if t.isApp && !t.hasFVar && !t.hasLooseBVars && (lit? t).isNone then (natVal? t).map mkNatLit else none

def dropMD (e : Expr) : MetaM Expr := do
  if (e.find? (·.isMData)).isNone then return e
  Core.transform e (pre := fun e => match e with | .mdata _ e => return .visit e | _ => return .continue)

mutual
/-- a number with the definitions of the contract computed away, equal by computation -/
partial def evalN (fuel : Nat) (e : Expr) : MetaM Expr := do
  if fuel == 0 then return e
  if (lit? e).isSome then return e
  let go := evalN (fuel-1)
  match e.getAppFnArgs with
  | (``HAdd.hAdd, #[t, u, v, i, a, b]) => return mkApp6 e.getAppFn t u v i (← go a) (← go b)
  | (``HMul.hMul, #[t, u, v, i, a, b]) => return mkApp6 e.getAppFn t u v i (← go a) (← go b)
  | (``HSub.hSub, #[t, u, v, i, a, b]) => return mkApp6 e.getAppFn t u v i (← go a) (← go b)
  | (``HDiv.hDiv, #[t, u, v, i, a, b]) => return mkApp6 e.getAppFn t u v i (← go a) (← go b)
  | (``HMod.hMod, #[t, u, v, i, a, b]) => return mkApp6 e.getAppFn t u v i (← go a) (← go b)
  | (``HOr.hOr, #[t, u, v, i, a, b]) => return mkApp6 e.getAppFn t u v i (← go a) (← go b)
  | (``HAnd.hAnd, #[t, u, v, i, a, b]) => return mkApp6 e.getAppFn t u v i (← go a) (← go b)
  | (``HXor.hXor, #[t, u, v, i, a, b]) => return mkApp6 e.getAppFn t u v i (← go a) (← go b)
  | (``BitVec.toNat, #[_, v]) => bvN (fuel-1) v
  | (``HPow.hPow, #[_, _, _, _, a, b]) =>
    match lit? a, lit? b with
    | some a, some b => if a.log2 * b ≤ 512 then return mkNatLit (a ^ b) else return e
    | _, _ => return e
  | (``ite, #[t, p, i, a, b]) =>
    if p.hasFVar then return mkAppN e.getAppFn #[t, ← evalD (fuel-1) p, ← evalD (fuel-1) i, ← go a, ← go b] else return e
  | (``ite, _) => return e
  | (n, args) =>
    -- a component of a structure
    let pr : Option (Nat × Expr) ← match e with
      | .proj _ i s => pure (some (i, s))
      | _ => do
        match ← getProjectionFnInfo? n with
        | some i => if i.numParams < args.size && i.numParams + 1 == args.size && !i.fromClass then pure (some (i.i, args[i.numParams]!)) else pure none
        | none => pure none
    if let some (i, s) := pr then
      let s ← kwhnf s
      if let .const c _ := s.getAppFn then
        if let some (.ctorInfo ci) := (← getEnv).find? c then
          return ← go (s.getAppArgs[ci.numParams + i]!)
      return e
    if n == Name.anonymous || n.getRoot == `Wasm2Lean || n.getRoot == `Int || n.getRoot == `BitVec then return e
    let args ← args.mapM fun a => do
      if a.isApp && (a.getAppFn.isConst) && (lit? a).isNone then
        let t ← inferType a
        if t.isAppOf ``List || t.isConstOf ``Bs then return ← kwhnf a
        if t.isConstOf ``Nat && a.hasFVar then return ← go a
      return a
    let e' := mkAppN e.getAppFn args
    match ← unfoldDefinition? e' with
    | some e'' => go e''.headBeta
    | none => return e
/-- the number of a bit vector -/
partial def bvN (fuel : Nat) (v : Expr) : MetaM Expr := do
  let w ← inferType v
  let wE := w.getAppArgs.getD 0 (mkNatLit 8)
  let dflt := mkApp2 (mkConst ``BitVec.toNat) wE v
  if fuel == 0 then return dflt
  match v.getAppFnArgs with
  | (``BitVec.ofNat, #[w, a]) =>
    let some n := lit? w | return dflt
    match lit? a with
    | some a => return mkNatLit (a % 2 ^ n)
    | none => mkAppM ``HMod.hMod #[← evalN fuel a, mkNatLit (2 ^ n)]
  | (``OfNat.ofNat, #[_, a, _]) => return (lit? a).elim dflt mkNatLit
  | (``ite, _) => return mkApp2 (mkConst ``BitVec.toNat) wE (← bvE (fuel-1) v)
  | (n, _) =>
    if v.isHeadBetaTarget then return ← bvN (fuel-1) v.headBeta
    if n == Name.anonymous || n.getRoot == `Wasm2Lean || n.getRoot == `BitVec then return dflt
    match ← unfoldDefinition? v with
    | some v' => if v'.isAppOf ``BitVec.ofNat || v'.isHeadBetaTarget || v'.isAppOf ``ite then bvN (fuel-1) v'.headBeta else return dflt
    | none => return dflt
/-- a proposition (or its decision) with the numbers in it computed -/
partial def evalD (fuel : Nat) (e : Expr) : MetaM Expr :=
  Meta.transform e (pre := fun e => do
    if (e.isApp || e.isProj) && !e.hasLooseBVars && e.hasFVar && !e.isLambda then
      if (← whnfR (← inferType e)).isConstOf ``Nat then return .done (foldLits (← evalN fuel (foldLits e)))
    return .continue)
/-- a word with the numbers in it computed -/
partial def bvE (fuel : Nat) (v : Expr) : MetaM Expr := do
  if fuel == 0 then return v
  match v.getAppFnArgs with
  | (``BitVec.ofNat, #[w, a]) => if (lit? a).isSome then return v else return mkApp2 (mkConst ``BitVec.ofNat) w (← evalN fuel a)
  | (``ite, #[t, p, i, a, b]) => return mkAppN v.getAppFn #[t, p, i, ← bvE (fuel-1) a, ← bvE (fuel-1) b]
  | _ => if v.isHeadBetaTarget then bvE (fuel-1) v.headBeta else return v
end



theorem xor_lc (a b c : Nat) : a ^^^ (b ^^^ c) = b ^^^ (a ^^^ c) := by rw [← Nat.xor_assoc, Nat.xor_comm a b, Nat.xor_assoc]
theorem xor_mod8 (a b : Nat) : (a ^^^ b) % 256 = a % 256 ^^^ b % 256 := Nat.xor_mod_two_pow (n := 8)
theorem xor_mod16 (a b : Nat) : (a ^^^ b) % 65536 = a % 65536 ^^^ b % 65536 := Nat.xor_mod_two_pow (n := 16)
theorem xor_mod32 (a b : Nat) : (a ^^^ b) % 4294967296 = a % 4294967296 ^^^ b % 4294967296 := Nat.xor_mod_two_pow (n := 32)
theorem xor_mod64 (a b : Nat) : (a ^^^ b) % 18446744073709551616 = a % 18446744073709551616 ^^^ b % 18446744073709551616 := Nat.xor_mod_two_pow (n := 64)

/-- exclusive or: remainders of the operands, and one order of them -/
def xorNorm (g : MVarId) : MetaM (Option MVarId) := g.withContext do
  let mut s : SimpTheorems := {}
  for n in [``xor_mod8, ``xor_mod16, ``xor_mod32, ``xor_mod64, ``Nat.mod_mod, ``Nat.xor_assoc, ``Nat.xor_comm, ``xor_lc] do s ← s.addConst n
  let c ← Simp.mkContext (config := { failIfUnchanged := false }) (simpTheorems := #[s]) (congrTheorems := ← getSimpCongrTheorems)
  let ps ← ({} : Simprocs).add ``modLt true
  let ids := (← getLCtx).foldl (init := #[]) fun a d => if !d.isImplementationDetail && (d.type.find? fun e => e.isConstOf ``HXor.hXor).isSome then a.push d.fvarId else a
  let (r, _) ← inSimp <| simpGoal g c #[ps] (fvarIdsToSimp := ids)
  return r.map (·.2)

mutual
partial def arithG (J : Job) (g : MVarId) (depth : Nat) : MetaM Bool := g.withContext do
  let t0 ← IO.monoMsNow
  let ty ← instantiateMVars (← g.getType)
  for (hs, pf) in ((← J.cache.get)[ty]?).getD #[] do
    let lctx ← getLCtx
    if (collectFVars (hs.foldl collectFVars {}) pf).fvarIds.all lctx.contains then
      let args ← hs.mapM fun h => do
        for d in lctx do
          if !d.isImplementationDetail then if (← instantiateMVars d.type) == h then return some d.toExpr
        return none
      if args.all (·.isSome) then
        g.assign (mkAppN pf (args.filterMap id)).headBeta; return true
  match ← general J g ty depth with
  | some true => return true
  | some false => throwError "a false statement"
  | none => pure ()
  let r ← (do
    let st ← saveState
    let (g', cut) ← trim g ty
    if ← tryTac g' (← `(tactic| first | omega | bv_omega)) then return true
    if cut then
      if ← arithG' J g' 0 then return true
    st.restore
    arithG' J g depth)
  if r then
    let pf ← instantiateMVars (mkMVar g)
    unless pf.hasMVar do
      let env ← getEnv
      let rec inl (n : Nat) (e : Expr) : Expr := match n with
        | 0 => e
        | n+1 => e.replace fun
          | .const c ls => if c.isInternalDetail then match env.find? c with
              | some (.thmInfo i) => some (inl n (i.value.instantiateLevelParams i.levelParams ls))
              | _ => none
            else none
          | _ => none
      let pf := (inl 5 pf).headBeta
      let lctx ← getLCtx
      let ps ← (collectFVars {} pf).fvarIds.filterM fun f => do isProp (← f.getType)
      let ps := (ps.map lctx.get!).qsort (fun a b => a.index < b.index)
      let e := (← ps.mapM fun d => instantiateMVars d.type, ← mkLambdaFVars (ps.map (·.toExpr)) pf)
      if ps.size ≤ 12 then J.cache.modify fun c => c.insert ty (((c[ty]?).getD #[]).push e)
  let t1 ← IO.monoMsNow
  if t1 - t0 > 200 then J.log m!"slow {t1-t0} ms {r}: ⊢ {ty}"
  return r
where
  /-- a goal about a few bytes and nothing else: all values -/
  enumGoal (J : Job) (g1 : MVarId) (n m : Nat) : MetaM Bool := do
    let st ← saveState
    try
      let (fv, g) ← g1.withContext do
        let ds := (← getLCtx).foldl (init := #[]) fun a d => if d.isImplementationDetail then a else a.push d.fvarId
        g1.revert (ds.extract n (n + m))
      let ys := fv.extract 0 0 ++ (← g.withContext do return (← getLCtx).foldl (init := #[]) fun a d => if d.isImplementationDetail then a else a.push d.fvarId)
      let ok ← g.withContext do
        for y in ys do unless (← inferType (.fvar y)) == b8T do return false
        return ys.size > 0
      unless ok do st.restore; return false
      g.withContext do
      ysRef.set (ys.map .fvar)
      let mut s : SimpTheorems := {}
      for n in normLemmas ++ #[``ite_toNat, ``BitVec.toNat_ofNat] do s ← s.addConst n
      let c ← Simp.mkContext (config := { failIfUnchanged := false, maxSteps := 2000000 }) (simpTheorems := #[s]) (congrTheorems := ← getSimpCongrTheorems)
      let (r, _) ← inSimp <| simpTarget g c #[← enumSimprocs]
      let some g := r | J.log m!"enum: closed by simp"; return true
      let P ← instantiateMVars (← g.getType)
      if let some pf ← enumProp (ys.map .fvar) P (fun m => J.log m) then
        let _ ← g.withContext <| J.log m!"enum {P}"
        let aux ← mkAuxTheorem (← g.getType) pf (zetaDelta := true)
        g.assign aux; return true
      J.log m!"no enum {P}"
      st.restore; return false
    catch e => J.log m!"enum: {e.toMessageData}"; st.restore; return false
  /-- The goal with new names for the inputs in it, and with the hypotheses about these inputs alone.
      Such a goal comes back for other positions of the same bytes, so its proof is kept. -/
  general (J : Job) (g : MVarId) (ty : Expr) (depth : Nat) : MetaM (Option Bool) := g.withContext do
    unless ty.hasFVar do return none
    -- "for all bytes of the region", one by one
    if (ty.find? fun e => e.isConstOf ``Membership.mem).isSome then
      let st ← saveState
      let ty1 ← expandF ty
      let mut s : SimpTheorems := {}
      for n in [``List.forall_mem_cons, ``List.not_mem_nil, ``false_implies, ``implies_true, ``and_true] do s ← s.addConst n
      let c ← Simp.mkContext (config := { failIfUnchanged := false }) (simpTheorems := #[s]) (congrTheorems := ← getSimpCongrTheorems)
      let (r, _) ← simpTarget (← g.replaceTargetDefEq ty1) c #[]
      let some g' := r | return some true
      if (← instantiateMVars (← g'.getType)) != ty1 then
        if ← arithG J g' depth then return some true
      st.restore; return none
    -- words by their numbers
    if let some (t, a, b) := ty.eq? then
      if let (``BitVec, #[w]) := t.getAppFnArgs then
        let st ← saveState
        let a ← dropMD a
        let b ← dropMD b
        let p ← (do try some <$> mkEq (foldLits (← bvN 200 (foldLits a))) (foldLits (← bvN 200 (foldLits b))) catch e => J.log m!"numbers: {e.toMessageData}"; pure none)
        let some p := p | return none
        let m ← mkFreshExprSyntheticOpaqueMVar p
        let q := mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) (mkApp2 (mkConst ``BitVec.toNat) w a) (mkApp2 (mkConst ``BitVec.toNat) w b)
        if (← general J m.mvarId! p depth) == some true then
          -- `(ofNat w n).toNat = n % 2 ^ w` by its lemma: the kernel may take a wrong turn on large terms
          let side (x : Expr) (n : Expr) : MetaM Expr := do
            let xn := mkApp2 (mkConst ``BitVec.toNat) w x
            let pf ← match x.getAppFnArgs with
              | (``BitVec.ofNat, #[w, k]) => pure (mkApp2 (mkConst ``BitVec.toNat_ofNat) k w)
              | _ => mkEqRefl xn
            mkExpectedTypeHint pf (← mkEq xn n)
          let some (_, na, nb) := p.eq? | return none
          let h ← mkEqTrans (← side a na) (← mkEqTrans (← instantiateMVars m) (← mkEqSymm (← side b nb)))
          g.assign (mkApp4 (mkConst ``bv_eq) w a b (← mkExpectedTypeHint h q))
          return some true
        st.restore; return none
    let st ← saveState
    let ty' ← (do
      try match ty.eq? with
        | some (t, a, b) =>
          if t.isConstOf ``Nat then return mkApp3 (mkConst ``Eq [1]) t (foldLits (← evalN 200 (foldLits a))) (foldLits (← evalN 200 (foldLits b)))
          else return ty
        | none => return ty
      catch _ => return ty)
    let isAtom (e : Expr) : Bool := match e with
      | .app (.fvar _) i => (lit? i).isSome
      | .fvar _ => true
      | _ => false
    let rec atoms (e : Expr) (r : Array Expr) : Array Expr :=
      if !e.hasFVar then r else
      if isAtom e then (if r.contains e then r else r.push e) else
      match e with
      | .app f x => atoms x (atoms f r)
      | .lam _ t b _ | .forallE _ t b _ => atoms b (atoms t r)
      | .mdata _ e | .proj _ _ e => atoms e r
      | .letE _ t v b _ => atoms b (atoms v (atoms t r))
      | _ => r
    let as := atoms ty' #[]
    if as.size > 40 then return none
    if (← IO.getEnv "W2L_GOALS").isSome then J.log m!"general: {as} {ty'}"
    -- every input is a number or a byte
    for a in as do
      let t ← whnfR (← inferType a)
      unless t.isAppOf ``BitVec || t.isConstOf ``Nat do
        if (← IO.getEnv "W2L_GOALS").isSome then J.log m!"region left {toString ((ty'.find? fun e => e.isAppOf ``ite).getD a)}"
        return none
    let mut hs : Array LocalDecl := #[]
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      if ← isProp d.type then
        let t ← instantiateMVars d.type
        if t.isForall && !t.isArrow then continue
        let bs := atoms t #[]
        if !bs.isEmpty && bs.all as.contains then hs := hs.push d
    let ts ← hs.mapM fun d => instantiateMVars d.type
    let body := (hs.zip ts).foldr (fun (d, t) b => .forallE (if d.userName.eraseMacroScopes == `hpc then `hpc else `h) t b .default) ty'
    let mut S := body
    for a in as.reverse do
      let t ← inferType a
      S := .forallE `y t ((S.abstract #[]).replace fun e => if e == a then some (.fvar ⟨`_y⟩) else none) .default
      S := match S with | .forallE n t b i => .forallE n t (b.abstract #[.fvar ⟨`_y⟩]) i | e => e
    if S.hasFVar || S.hasLooseBVars then return none
    if let some pf := (← J.gen.get)[S]? then
      match pf with
      | some pf => g.assign (mkAppN (mkAppN pf as) (hs.map (·.toExpr))); return some true
      | none => return none
    let m ← mkFreshExprMVarAt {} {} S .syntheticOpaque
    let r ← (do try (do
      let (_, g1) ← m.mvarId!.introN (as.size + hs.size) ((as.map fun _ => `y).toList ++ (hs.map fun d => if d.userName.eraseMacroScopes == `hpc then `hpc else `h).toList)
      let raw := (S.find? fun | .const n _ => n == ``bin32 || n == ``bin64 || n == ``I32.unop || n == ``I64.unop || n == ``BitVec.signExtend | _ => false).isSome
      if !raw then if ← tryTac g1 (← `(tactic| first | omega | bv_omega)) then return true
      if ← enumGoal J g1 as.size hs.size then return true
      g1.withContext <| arithG' J g1 0)
      catch e => J.log m!"general: {e.toMessageData}"; return false)
    if r then
      let pf ← instantiateMVars m
      unless pf.hasMVar do
        -- a closed theorem of its own
        let i ← J.cnt.modifyGet fun n => (n, n+1)
        let pf ← addThm (J.name ++ Name.mkSimple s!"arith_{i}") S pf
        J.gen.modify fun c => c.insert S (some pf)
        g.assign (mkAppN (mkAppN pf as) (hs.map (·.toExpr)))
        return some true
    J.log m!"general open: {S}"
    st.restore
    J.gen.modify fun c => c.insert S none
    return none
  /-- only the hypotheses that speak about the variables of the target -/
  trim (g : MVarId) (ty : Expr) : MetaM (MVarId × Bool) := do
    let fs := (collectFVars {} ty).fvarSet
    if fs.isEmpty then return (g, false)
    let mut out := #[]
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      if ← isProp d.type then
        let t ← instantiateMVars d.type
        unless (t.find? fun | .fvar f => fs.contains f | _ => false).isSome && !t.isForall do out := out.push d.fvarId
    return (← g.tryClearMany out, !out.isEmpty)
partial def arithG' (J : Job) (g : MVarId) (depth : Nat) : MetaM Bool := g.withContext do
  if (← IO.monoMsNow) > J.tmax then throwError "time limit"
  let t0 ← instantiateMVars (← g.getType)
  unless t0.hasFVar do
    if ← withOptions (debug.skipKernelTC.set · false) (tryTac g (← `(tactic| decide +kernel))) then return true
  let st ← saveState
  let t1 ← expandF t0
  let mut g1 ← if t1 == t0 then pure g else g.replaceTargetDefEq t1
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    if (t.find? fun e => e.isConstOf ``ofF).isSome && (← isProp t) then
      let t' ← expandF t
      unless t' == t do
        let (_, g2) ← (← g1.assert d.userName t' d.toExpr).intro1P
        g1 ← g2.tryClear d.fvarId
  match ← arithNorm J g1 true (all := t0.isConstOf ``False) with
  | none => return true
  | some g2 =>
    if ← ites g2 6 then return true
    if ((← instantiateMVars (← g2.getType)).find? fun e => e.isConstOf ``HXor.hXor).isSome then
      let st ← saveState
      match ← xorNorm g2 with
      | none => return true
      | some g3 => if ← ites g3 6 then return true
      st.restore
    if ← congrMod g2 then return true
    -- one value at a time
    if depth > 0 then
      if let some (e, h) ← fewVals g2 260 then
        if ← enum g2 e h then return true
    g2.withContext <| J.log m!"open:{g2}"
    st.restore; return false
where
  /-- `U % n` on one side and `V % n` on the other for the same large `n`: often they are equal, and
      the rest of the two sides is the same function of them -/
  congrMod (g : MVarId) : MetaM Bool := g.withContext do
    let some (_, a, b) := (← instantiateMVars (← g.getType)).eq? | return false
    let mods (e : Expr) : Option Expr := e.find? fun t => match t.getAppFnArgs with
      | (``HMod.hMod, #[_, _, _, _, u, n]) => u.hasFVar && !t.hasLooseBVars && (match lit? n with | some n => n ≥ 4294967296 | _ => false)
      | _ => false
    let some u := mods a | return false
    let some v := mods b | return false
    if u == v then return false
    let st ← saveState
    -- an outer remainder is found first
    let some h ← byOmega (← mkEq u v) | J.log m!"congrMod: {u} = {v}"; return false
    let (_, g) ← (← g.assert `hm (← mkEq u v) h).intro1P
    let r ← g.withContext do
      let hm := (← getLCtx).lastDecl.get!.toExpr
      let r ← g.rewrite (← g.getType) hm
      if !r.mvarIds.isEmpty then return none
      return some (← g.replaceTargetEq r.eNew r.eqProof)
    let some g := r | st.restore; return false
    -- the common value is one unknown now
    let (_, g) ← g.withContext <| g.generalize #[{ expr := v, xName? := some `z }]
    if ← g.withContext <| tryTac g (← `(tactic| omega)) then return true
    if ← ites g 6 then return true
    st.restore; return false
  ites (g : MVarId) (n : Nat) : MetaM Bool := do
    let st ← saveState
    if ← ites' g n then return true
    st.restore; return false
  ites' (g : MVarId) (n : Nat) : MetaM Bool := g.withContext do
    if (← instantiateMVars (← g.getType)).isArrow then
      let (_, g) ← g.intro `h
      return ← ites' g n
    if ← tryTac g (← `(tactic| first | omega | bv_omega)) then return true
    if n == 0 then return false
    if let some gs ← (safe (splitTarget? g)) then
      for g' in gs do
        if ← tryTac g' (← `(tactic| first | omega | bv_omega)) then continue
        let some g' ← arithNorm J g' true | continue
        unless ← ites g' (n-1) do return false
      return true
    -- one side of a disjunction
    if let (``Or, #[a, b]) := (← instantiateMVars (← g.getType)).getAppFnArgs then
      let st ← saveState
      for (c, p) in [(``Or.inl, a), (``Or.inr, b)] do
        let g' ← mkFreshExprSyntheticOpaqueMVar p
        if ← ites g'.mvarId! (n-1) then
          g.assign (mkApp3 (mkConst c) a b g')
          return true
        st.restore
    -- a condition in a hypothesis
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      if ((← instantiateMVars d.type).find? fun e => e.isAppOf ``ite).isSome then
        if let some gs ← (safe (splitLocalDecl? g d.fvarId)) then
          for g' in gs do
            if ← tryTac g' (← `(tactic| first | omega | bv_omega)) then continue
            let some g' ← arithNorm J g' true | continue
            unless ← ites g' (n-1) do return false
          return true
    return false
  enum (g : MVarId) (e : Expr) (h : Nat) : MetaM Bool := do
    let hs ← g.withContext do
      return (← getLCtx).foldl (init := #[]) fun a d => if d.isImplementationDetail then a else
        if (d.userName.eraseMacroScopes == `hpc || d.userName.eraseMacroScopes == `h) && (d.type.find? (· == e)).isSome then a.push d.fvarId else a
    let (_, g) ← g.revert hs
    g.withContext do
    let w ← (do let ty ← whnf (← inferType e); return (ty.getAppArgs.getD 0 (mkNatLit 0)))
    let tn := mkApp2 (mkConst ``BitVec.toNat) w e
    -- the bound may have come from a hypothesis that is part of the target now
    let mut bd : Option (Nat × Expr) := none
    for h' in [h, h+1, h+2, h+3, h+4, h+8, h+16, 63, 127, 255] do
      if h' ≥ h && bd.isNone then
        if let some pf ← byOmega (← mkAppM ``LE.le #[tn, mkNatLit h']) then bd := some (h', pf)
    let some (h, pf) := bd | return false
    let t ← instantiateMVars (← g.getType)
    -- P e for each value
    let some n := lit? w | return false
    let mot ← withLocalDeclD `z (← inferType e) fun z => do
      -- hypotheses about `e` go into the statement
      mkLambdaFVars #[z] (t.replace fun x => if x == e then some z else none)
    let mut pfs := mkConst ``True.intro
    let nT := mkNatLit n
    for v in List.range (h+1) do
      let val := mkApp2 (mkConst ``BitVec.ofNat) nT (mkNatLit v)
      let hT := mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) tn (mkNatLit v)
      let gi ← withLocalDeclD `h hT fun hv => do
        let gi ← mkFreshExprSyntheticOpaqueMVar (mot.beta #[val])
        unless ← afterE gi.mvarId! do return none
        return some (← mkLambdaFVars #[hv] (← instantiateMVars gi))
      let some gi := gi | return false
      if v == 0 then pfs := gi else
        pfs := mkApp4 (mkConst ``And.intro) (← mkArrow hT (mot.beta #[val])) (mkApp4 (mkConst ``AllV) nT mot e (mkNatLit (v-1))) gi pfs
    g.assign (mkApp6 (mkConst ``enumBv) nT mot e (mkNatLit h) pf pfs)
    return true
  afterE (g : MVarId) : MetaM Bool := do
    let some g ← arithNorm J g false | return true
    let mut g := g
    while (← instantiateMVars (← g.getType)).isForall do
      let (_, g') ← g.intro `hpc
      g := g'
    arithG J g (depth-1)
end

/-- two bytes, by `omega` on their numbers with the hypotheses about the same inputs -/
def fastByte (J : Job) (x y : Expr) : MetaM (Option Expr) := do
  let st ← saveState
  try
    let a := foldLits (← bvN 40 (foldLits x))
    let b := foldLits (← bvN 40 (foldLits y))
    let p := mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) a b
    if p.hasMVar then return none
    -- operations without a normal form yet go to the full normalizer
    if (p.find? fun | .const n _ => n == ``bin32 || n == ``bin64 || n == ``I32.unop || n == ``I64.unop || n == ``BitVec.signExtend || n == ``HOr.hOr || n == ``HAnd.hAnd || n == ``HXor.hXor | _ => false).isSome then return none
    let g ← mkFreshExprSyntheticOpaqueMVar p
    let fs := (collectFVars {} p).fvarSet
    let mut out := #[]
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let t ← instantiateMVars d.type
      if ← isProp t then
        if t.isForall || !(t.find? fun | .fvar f => fs.contains f | _ => false).isSome then out := out.push d.fvarId
    let g' ← g.mvarId!.tryClearMany out
    if ← tryTac g' (← `(tactic| omega)) then
      let wE := (← inferType x).getAppArgs.getD 0 (mkNatLit 8)
      let q := mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) (mkApp2 (mkConst ``BitVec.toNat) wE x) (mkApp2 (mkConst ``BitVec.toNat) wE y)
      return some (mkApp4 (mkConst ``bv_eq) wE x y (← mkExpectedTypeHint (← instantiateMVars g) q))
    st.restore; J.log m!"fast: {p}"; return none
  catch e => st.restore; J.log m!"fast: {e.toMessageData}"; return none

partial def closeAtom (J : Job) (g : MVarId) : MetaM Bool := g.withContext do
  let t ← instantiateMVars (← g.getType)
  if t.isConstOf ``True then g.assign (mkConst ``True.intro); return true
  if let some (ty, a, b) := t.eq? then
    if ty.isAppOf ``List || ty.isConstOf ``Bs then
      -- element by element
      let e := match ty.getAppFnArgs with | (``List, #[e]) => e | _ => b8T
      let mut a := a
      let mut b := b
      let mut pfs : Array (Expr × Expr × Expr × Expr × Expr) := #[]
      let nilT := mkApp (mkConst ``List.nil [0]) e
      -- the whole spines at once, if nothing is in the way
      let spine (l : Expr) : MetaM (Option Expr) := do
        let r ← kwhnf (mkApp3 (mkConst ``rev2) e l nilT)
        match ← listElems r with
        | some es => return some (listE e es.toList.reverse)
        | none => return none
      let ts0 ← IO.monoMsNow
      if let some a' ← spine a then if let some b' ← spine b then
        a := foldLits a'
        b := foldLits b'
      let ts1 ← IO.monoMsNow
      if ts1 - ts0 > 100 then J.log m!"time spine {ts1 - ts0} ms"
      let mut tw : Nat := 0
      let mut tf : Nat := 0
      let mut nf : Nat := 0
      while true do
        let t0 ← IO.monoMsNow
        unless a.isAppOf ``List.cons || a.isAppOf ``List.nil do a ← kwhnf a
        unless b.isAppOf ``List.cons || b.isAppOf ``List.nil do b ← kwhnf b
        tw := tw + ((← IO.monoMsNow) - t0)
        match a.getAppFnArgs, b.getAppFnArgs with
        | (``List.cons, #[_, x, r]), (``List.cons, #[_, y, q]) =>
          if ← quickEq x y then
            pfs := pfs.push (x, y, r, q, mkApp2 (mkConst ``Eq.refl [1]) e x)
          else if let some h ← (if e == b8T || e.isAppOf ``BitVec then fastByte J x y else pure none) then
            nf := nf + 1
            tf := tf + ((← IO.monoMsNow) - t0)
            pfs := pfs.push (x, y, r, q, h)
          else
            let g1 ← mkFreshExprSyntheticOpaqueMVar (mkApp3 (mkConst ``Eq [1]) e x y)
            unless ← arith g1.mvarId! do throwError "element"
            pfs := pfs.push (x, y, r, q, ← instantiateMVars g1)
          a := r
          b := q
        | (``List.nil, _), (``List.nil, _) => break
        | _, _ =>
          if ← kdefeq a b then break
          J.log m!"lists differ: {a}\nand {b}"
          return false
      let mut pf := mkApp2 (mkConst ``Eq.refl [1]) (mkApp (mkConst ``List [0]) e) a
      for (x, y, r, q, h) in pfs.reverse do
        pf := mkAppN (mkConst ``cons_eq) #[e, x, y, r, q, h, pf]
      let _ := nilT
      if tw + tf > 100 then J.log m!"list: whnf {tw} ms, {nf} fast bytes {tf} ms of {pfs.size}"
      g.assign pf
      return true
    else arith g
  else arith g
where
  arith (g : MVarId) : MetaM Bool := arithG J g 3

partial def splitGoal (J : Job) (g : MVarId) (n : Nat) : MetaM Bool := g.withContext do
  let t ← instantiateMVars (← g.getType)
  match t.getAppFnArgs with
  | (``And, #[a, b]) =>
    let g1 ← mkFreshExprSyntheticOpaqueMVar a
    let g2 ← mkFreshExprSyntheticOpaqueMVar b
    g.assign (mkApp4 (mkConst ``And.intro) a b g1 g2)
    if ← splitGoal J g1.mvarId! n then splitGoal J g2.mvarId! n else return false
  | _ =>
    if let some (ty, _, _) := t.eq? then
      if ty.isAppOf ``List || ty.isConstOf ``Bs then
        let st ← saveState
        let r ← (do try some <$> closeAtom J g catch _ => pure none)
        if r == some true then return true
        st.restore
        if r == none then return false
    if n > 0 then
      if let some gs ← (safe (splitTarget? g)) then
        for g' in gs do
          let some g' ← (do let st ← saveState; try simpT g' catch _ => st.restore; pure (some g')) | continue
          if ← tryTac g' (← `(tactic| (exfalso; first | omega | bv_omega))) then continue
          g'.withContext <| J.log m!"branch: {g'}"
          unless ← splitGoal J g' (n-1) do return false
        return true
    closeAtom J g
where
  simpT (g : MVarId) : MetaM (Option MVarId) := do
    let (c, ps) ← simpCtx J #[``Bool.and_eq_true, ``beq_iff_eq] #[]
    let (r, _) ← simpTarget g c ps
    return r

/-- the goal is false because the hypotheses are -/
def absurdT (J : Job) (g : MVarId) : MetaM Bool := do
  let g ← instAll g
  g.withContext do
  let g0 := g
  let st ← saveState
  let some g ← normalize g false (fun d => d.userName.eraseMacroScopes == `hpc) | return true
  match ← simpHyps J g (fun _ _ => return true) normLemmas #[] with
  | none => return true
  | some g =>
    if ← tryTac g (← `(tactic| (exfalso; first | omega | bv_omega))) then return true
    st.restore
    let some g ← normalize g0 false (fun d => d.userName.eraseMacroScopes == `hpc) | return true
    match ← arithNorm J g true true with
    | none => return true
    | some g =>
      if ← tryTac g (← `(tactic| (exfalso; first | omega | bv_omega))) then return true
      g.withContext <| J.log m!"not excluded: {g}"
      st.restore; return false

/-! ### one unknown for each operation

Terms with multiplications of two unknowns, divisions by an unknown, or long carry chains are too
large for the normal form: each intermediate value occurs many times in them.  Here every
operation gets a name for its result, and `omega` sees the names with one equation each. -/

/-- a theorem of its own for a part of a proof, so that the kernel sees it alone -/
def ownThm (J : Job) (what : String) (pf : Expr) : MetaM Expr := do
  let pf ← instantiateMVars pf
  let ty ← instantiateMVars (← inferType pf)
  let l ← getLCtx
  let mut need : FVarIdSet := {}
  let mut todo := (collectFVars (collectFVars {} pf) ty).fvarIds.toList
  while true do
    let f :: r := todo | break
    todo := r
    unless need.contains f do
      need := need.insert f
      todo := (collectFVars {} (← instantiateMVars (l.get! f).type)).fvarIds.toList ++ todo
  let xs := l.foldl (init := #[]) fun a d => if need.contains d.fvarId then a.push d.toExpr else a
  let i ← J.cnt.modifyGet fun n => (n, n+1)
  if (← IO.getEnv "W2L_SYNC").isSome then J.log m!"{what}: {ty}"
  let c ← J.timed s!"kernel {what}" <| addThm (J.name ++ Name.mkSimple s!"part_{i}") (← mkForallFVars xs ty) (← mkLambdaFVars xs pf)
  return mkAppN c xs

/-- names for the expressions `es` in the target and in the facts, by their form alone -/
def nameAll (g : MVarId) (es : Array (Expr × Name)) (facts : Array (Name × Expr × Expr)) : MetaM MVarId := g.withContext do
  let t ← instantiateMVars (← g.getType)
  let facts ← facts.mapM fun (n, ty, pf) => return (n, ← instantiateMVars ty, pf)
  let T ← withLocalDeclsD (← es.mapM fun (e, n) => do let ty ← inferType e; return (n, fun _ => pure ty)) fun xs => do
    let sub (e : Expr) : Expr := e.replace fun x => (es.findIdx? (·.1 == x)).map fun i => xs[i]!
    let b := facts.foldr (fun (n, ty, _) b => mkForall n .default (sub ty) b) (sub t)
    mkForallFVars xs b
  let m ← mkFreshExprSyntheticOpaqueMVar T
  -- `id` keeps the names in the proof: `instantiateMVars` would put the expressions back
  g.assign (mkAppN (mkApp2 (mkConst ``id [0]) T m) (es.map (·.1) ++ facts.map (·.2.2)))
  return (← m.mvarId!.introN (es.size + facts.size) ((es.map (·.2)).toList ++ (facts.map (·.1)).toList)).2
/-- replace `l` by `r` in the target, by its form alone -/
def rwSyn (g : MVarId) (l r h : Expr) : MetaM MVarId := g.withContext do
  let t ← instantiateMVars (← g.getType)
  let f ← withLocalDeclD `x (← inferType l) fun x => mkLambdaFVars #[x] (t.replace fun e => if e == l then some x else none)
  let new := f.beta #[r]
  g.replaceTargetEq new (← mkExpectedTypeHint (← mkCongrArg f h) (← mkEq t new))

/-- the innermost operation in `e` -/
partial def innerOp? (e : Expr) : Option Expr :=
  let isOp (t : Expr) : Bool := match t.getAppFn with
    | .const n _ => n == ``bin32 || n == ``bin64 || n == ``I32.rel || n == ``I64.rel || n == ``I32.unop || n == ``I64.unop || n == ``BitVec.signExtend
    | _ => false
  let whole (t : Expr) : Bool := !t.hasLooseBVars && (match t.getAppFnArgs with
    | (``BitVec.toNat, #[_, x]) => isOp x
    | (``b2n, #[x]) => isOp x
    | _ => false)
  match e.find? fun t => whole t && (t.appArg!.getAppArgs.all fun a => (a.find? whole).isNone) with
  | some t => some t
  | none => none

theorem flat_div {a b : Nat} (hb : 0 < b) : b * (a / b) ≤ a ∧ a / b ≤ b * (a / b) ∧ a < b * (a / b) + b ∧ (a / b = 0 → b * (a / b) = 0) := by
  refine ⟨Nat.mul_div_le a b, Nat.le_mul_of_pos_left _ hb, ?_, fun h => by rw [h, Nat.mul_zero]⟩
  have := Nat.div_add_mod a b
  have := Nat.mod_lt a hb
  omega
theorem flat_mod {a b : Nat} : a % b = a - b * (a / b) := by have := Nat.div_add_mod a b; omega
theorem flat_iediv {a b N : Nat} (ha : a ≤ N) (hb : 0 < b) : ((a : Int) - (N : Int)) / (b : Int) =
    -(((N - a) / b : Nat) : Int) - (if b * ((N - a) / b) = N - a then 0 else 1) := by
  have h1 := Nat.div_add_mod (N - a) b
  have h2 := Nat.mod_lt (N - a) hb
  generalize hq : (N - a) / b = q at *
  generalize hr : (N - a) % b = r at *
  have h3 : (b : Int) * (q : Int) + (r : Int) = (N : Int) - (a : Int) := by
    have : ((b * q + r : Nat) : Int) = ((N - a : Nat) : Int) := by rw [h1]
    rw [Int.natCast_add, Int.natCast_mul, Int.natCast_sub ha] at this; exact this
  have hb' : (0 : Int) < b := by omega
  split
  · have : r = 0 := by omega
    subst this
    have : (a : Int) - N = b * (-(q : Int)) := by rw [Int.mul_neg]; omega
    rw [this, Int.mul_ediv_cancel_left _ (by omega)]; omega
  · have : (a : Int) - N = ((b : Int) - r) + b * (-(q : Int) - 1) := by rw [Int.mul_sub, Int.mul_neg]; omega
    rw [this, Int.add_mul_ediv_left _ _ (by omega), Int.ediv_eq_zero_of_lt (by omega) (by omega)]; omega
theorem flat_iemod {a b N : Nat} (ha : a ≤ N) (hb : 0 < b) : ((a : Int) - (N : Int)) % (b : Int) =
    if b * ((N - a) / b) = N - a then 0 else ((b + b * ((N - a) / b) : Nat) : Int) - ((N - a : Nat) : Int) := by
  have h := Int.mul_ediv_add_emod ((a : Int) - N) b
  rw [flat_iediv ha hb] at h
  split
  · rename_i e
    simp only [e, ite_true, Int.sub_zero, Int.mul_neg] at h
    have : ((b * ((N - a) / b) : Nat) : Int) = ((N - a : Nat) : Int) := by rw [e]
    rw [Int.natCast_mul, Int.natCast_sub ha] at this; omega
  · rename_i e
    simp only [e, ite_false, Int.mul_sub, Int.mul_neg, Int.mul_one] at h
    rw [Int.natCast_add, Int.natCast_mul, Int.natCast_sub ha]; omega
theorem flat_negmul {b q M z : Nat} (h : q ≤ M) (hz : z = (M - q) % M) : b * z = if q = 0 then 0 else M * b - b * q := by
  subst hz
  split
  · rename_i e; subst e; simp
  · by_cases hM : M = 0
    · subst hM; have : q = 0 := by omega
      contradiction
    · rw [Nat.mod_eq_of_lt (by omega), Nat.mul_sub, Nat.mul_comm b M]
theorem b2n_true : b2n true = 1 := rfl
theorem b2n_false : b2n false = 0 := rfl
theorem flat_posmul {b z v : Nat} (h : z = v) : b * z = b * v := by rw [h]

/-- the value of one operation in terms of its arguments, under the hypotheses at hand -/
def opValue (J : Job) (e : Expr) : MetaM Simp.Result := do
  let (c, ps) ← simpCtx J (normLemmas ++ #[``ite_mod, ``ite_div, ``bit_and, ``bit_or, ``b2n_true, ``b2n_false]) (#[``sg32, ``sg64])
  let c := c.setSimpTheorems (c.simpTheorems.map fun s => s.eraseCore (.decl ``BitVec.ofNat_toNat))
  let (r, _) ← inSimp <| Meta.simp e c (ps.push (← arithProcs {}))
  return r

/-- `x` and `y` as an equation about numbers -/
def asNats (x y : Expr) : MetaM (Expr × Expr) := do
  return (foldLits (← bvN 200 (foldLits (← dropMD x))), foldLits (← bvN 200 (foldLits (← dropMD y))))

mutual
/-- a name for every operation, with its value; divisions by unknowns split on the sign -/
partial def flatten (J : Job) (g : MVarId) (n : Nat) (k : MVarId → MetaM Bool) : MetaM Bool := do
  unless ← flatten' J g n k do return false
  if (← IO.getEnv "W2L_SYNC").isSome then
    g.withContext do let _ ← ownThm J s!"flatten {n}" (mkMVar g)
  return true
partial def flatten' (J : Job) (g : MVarId) (n : Nat) (k : MVarId → MetaM Bool) : MetaM Bool := g.withContext do
  let n0 := n
  if n == 0 then return false
  let t ← instantiateMVars (← g.getType)
  let some e := innerOp? t | return ← k g
  if (← IO.getEnv "W2L_GOALS").isSome then J.log m!"operation {n}: {e}"
  let isLit (x : Expr) : Bool := match x.getAppFnArgs with | (``BitVec.ofNat, #[_, a]) => (lit? a).isSome | _ => false
  let named (g : MVarId) (facts : Array (Expr × Expr)) (w : Option Nat) (more : Array Expr := #[]) : MetaM Bool := g.withContext do
    -- a result with one value only is that value
    if let some (ty, pf) := facts[0]? then
      if let some (_, l, v) := ty.eq? then
        if l == e then
          let cs := if v.isFVar || (lit? v).isSome then #[] else match w with | none => #[0, 1] | some w => if (e.find? (·.isConstOf ``IBinOp.shrS)).isSome then #[0, 2 ^ w - 1] else #[0]
          let atom := (lit? v).isSome || v.isFVar || (match v.getAppFnArgs with | (``BitVec.toNat, #[_, .fvar _]) => true | _ => false)
          let mut c := if atom then some (v, pf) else none
          for n in cs do
            if c.isNone then if let some h ← byOmega (← mkEq v (mkNatLit n)) then c := some (mkNatLit n, ← mkEqTrans pf h)
          if let some (n, h) := c then
            return ← flatten J (← rwSyn g e n h) (n0-1) k
    -- facts and the name
    let mut facts := facts
    if let some w := w then
      let pf := mkApp2 (mkConst ``BitVec.isLt) (mkNatLit w) e.appArg!
      let ty ← mkAppM ``LT.lt #[e, mkNatLit (2 ^ w)]
      facts := facts.push (ty, ← mkExpectedTypeHint pf ty)
    if (← IO.getEnv "W2L_SYNC").isSome then
      for (ty, pf) in facts do let _ ← ownThm J "fact" (← mkExpectedTypeHint pf ty)
    let g ← nameAll g (#[(e, `z)] ++ more.map fun q => (q, `q)) (facts.map fun (ty, pf) => (`h, ty, pf))
    flatten J g (n-1) k
  match e.getAppFnArgs with
  | (``b2n, _) =>
    let r ← opValue J e
    let r ← (do if r.expr == e then return none else return some (← mkEq e r.expr, ← r.getProof))
    let le ← mkAppM ``LE.le #[e, mkNatLit 1]
    let lpf ← mkAppM ``Nat.le_of_lt_succ #[mkApp (mkConst ``T.b2n_lt) e.appArg!]
    named g ((match r with | some x => #[x] | none => #[]).push (le, lpf)) none
  | (``BitVec.toNat, #[wE, x]) =>
    let w := (lit? wE).getD 64
    match x.getAppFnArgs with
    | (``bin32, #[op, a, b]) | (``bin64, #[op, a, b]) =>
      let opn := op.constName!
      if (opn == ``IBinOp.divS || opn == ``IBinOp.divU || opn == ``IBinOp.remU || opn == ``IBinOp.remS) && !isLit b then
        division g e w opn a b (fun g f w m => named g f w m)
      else if opn == ``IBinOp.shrS && (match b.getAppFnArgs with | (``BitVec.ofNat, #[_, m]) => lit? m == some (w - 1) | _ => false) then
        -- all bits are the sign: one case for each
        let r ← opValue J (mkApp2 (mkConst ``BitVec.toNat) (mkNatLit w) a)
        let c ← mkAppM ``LT.lt #[r.expr, mkNatLit (2 ^ (w - 1))]
        let go (g : MVarId) : MetaM Bool := g.withContext do
          let r ← opValue J e
          let eq ← mkEq e r.expr
          let pf ← r.getProof
          named g (if r.expr == e then #[] else #[(eq, pf)]) (some w)
        if (← byOmega c).isSome || (← byOmega (mkNot c)).isSome then go g
        else
          let P ← instantiateMVars (← g.getType)
          let g1 ← mkFreshExprSyntheticOpaqueMVar (mkForall `h .default c P)
          let g2 ← mkFreshExprSyntheticOpaqueMVar (mkForall `h .default (mkNot c) P)
          unless ← go (← g1.mvarId!.intro `h).2 do return false
          unless ← go (← g2.mvarId!.intro `h).2 do return false
          g.assign (mkApp5 (mkConst ``dite [0]) P c (← mkAppM ``Nat.decLt #[r.expr, mkNatLit (2 ^ (w - 1))]) (← instantiateMVars g1) (← instantiateMVars g2))
          return true
      else do
        let r ← opValue J e
        if r.expr == e then named g #[] (some w) else
          let mut fs := #[(← mkEq e r.expr, ← r.getProof)]
          -- the contract may have the two sides the other way round
          for (f, l) in [(``HXor.hXor, ``Nat.xor_comm), (``HAnd.hAnd, ``Nat.and_comm), (``HOr.hOr, ``Nat.or_comm)] do
            if let some t := r.expr.find? fun t => t.isAppOfArity f 6 && !t.hasLooseBVars && (lit? t.appArg!).isNone && (lit? t.appFn!.appArg!).isNone then
              let p ← mkAppM l #[t.appFn!.appArg!, t.appArg!]
              fs := fs.push (← inferType p, p)
          named g fs (some w)
    | _ =>
      let r ← opValue J e
      if r.expr == e then named g #[] (some w) else named g #[(← mkEq e r.expr, ← r.getProof)] (some w)
  | _ => return false
where
  division (g : MVarId) (e : Expr) (w : Nat) (opn : Name) (a b : Expr) (named : MVarId → Array (Expr × Expr) → Option Nat → Array Expr → MetaM Bool) : MetaM Bool := g.withContext do
    let M := 2 ^ w
    let arg (x : Expr) : MetaM Expr := do
      let r ← opValue J (mkApp2 (mkConst ``BitVec.toNat) (mkNatLit w) x)
      return r.expr
    let a' ← arg a
    let b' ← arg b
    let lt (x y : Expr) := mkAppM ``LT.lt #[x, y]
    let nat2 (f : Name) (x y : Expr) := mkAppM f #[x, y]
    let some hb ← byOmega (← lt (mkNatLit 0) b') | J.log m!"divisor may be 0"; return false
    let signed := opn == ``IBinOp.divS || opn == ``IBinOp.remS
    let H := mkNatLit (M / 2)
    let hs? ← (if signed then byOmega (mkApp4 (mkConst ``LT.lt [0]) (mkConst ``Nat) (mkConst ``instLTNat) b' H) else pure none)
    if signed && hs?.isNone then J.log m!"divisor may be negative"; return false
    let hd := #[(← lt (mkNatLit 0) b', hb)] ++ (match hs? with | some h => #[(mkApp4 (mkConst ``LT.lt [0]) (mkConst ``Nat) (mkConst ``instLTNat) b' H, h)] | none => #[])
    -- the facts about `x / b'`
    let base (x : Expr) : MetaM (Array (Expr × Expr)) := do
      let p ← mkAppOptM ``flat_div #[some x, some b', some hb]
      return #[(← inferType p, p)]
    let nneg (g : MVarId) : MetaM Bool := g.withContext do
      let v ← nat2 (if opn == ``IBinOp.divS || opn == ``IBinOp.divU then ``HDiv.hDiv else ``HMod.hMod) a' b'
      let r ← opValue J e
      let some h ← (do
        let m ← mkFreshExprSyntheticOpaqueMVar (← mkEq r.expr v)
        if ← tryTac m.mvarId! (← `(tactic| first | rfl | omega)) then return some (← instantiateMVars m)
        J.log m!"division: {r.expr} = {v}"; return none) | return false
      let hv ← mkEqTrans (← r.getProof) h
      let hv ← mkExpectedTypeHint hv (← mkEq e v)
      let mut fs := #[(← mkEq e v, hv)] ++ (← base a') ++ hd
      for p in [← mkAppOptM ``flat_posmul #[some b', none, none, some hv], ← mkAppM ``Nat.mul_comm #[e, b']] do fs := fs.push (← inferType p, p)
      let mp ← mkAppOptM ``flat_mod #[some a', some b']
      fs := fs.push (← inferType mp, mp)
      if signed then
        -- the same quotient and remainder of integers
        let ia ← mkAppOptM ``Nat.cast #[some (mkConst ``Int), none, some a']
        let ib ← mkAppOptM ``Nat.cast #[some (mkConst ``Int), none, some b']
        let p1 ← mkEq (← mkAppM ``HDiv.hDiv #[ia, ib]) (← mkAppOptM ``Nat.cast #[some (mkConst ``Int), none, some (← nat2 ``HDiv.hDiv a' b')])
        let p2 ← mkEq (← mkAppM ``HMod.hMod #[ia, ib]) (← mkAppOptM ``Nat.cast #[some (mkConst ``Int), none, some (← nat2 ``HMod.hMod a' b')])
        for p in [p1, p2] do
          let m ← mkFreshExprSyntheticOpaqueMVar p
          if ← tryTac m.mvarId! (← `(tactic| rfl)) then fs := fs.push (p, ← instantiateMVars m)
      named g fs (some w) #[← nat2 ``HDiv.hDiv a' b']
    unless signed do return ← nneg g
    let c ← lt a' H
    if (← byOmega c).isSome then return ← nneg g
    let P ← instantiateMVars (← g.getType)
    let g1 ← mkFreshExprSyntheticOpaqueMVar (mkForall `h .default c P)
    let g2 ← mkFreshExprSyntheticOpaqueMVar (mkForall `h .default (mkNot c) P)
    let (_, g1') ← g1.mvarId!.intro `h
    unless ← nneg g1' do return false
    let (_, g2') ← g2.mvarId!.intro `h
    let ok ← g2'.withContext do
      let N ← nat2 ``HSub.hSub (mkNatLit M) a'
      let q ← nat2 ``HDiv.hDiv N b'
      let r ← opValue J e
      let v ← (if opn == ``IBinOp.divS then do
          mkAppM ``HMod.hMod #[← nat2 ``HSub.hSub (mkNatLit M) q, mkNatLit M]
        else do mkAppM ``HMod.hMod #[← nat2 ``HSub.hSub (mkNatLit M) (← nat2 ``HMod.hMod N b'), mkNatLit M])
      let some h ← (do
        let m ← mkFreshExprSyntheticOpaqueMVar (← mkEq r.expr v)
        if ← tryTac m.mvarId! (← `(tactic| first | rfl | omega)) then return some (← instantiateMVars m)
        J.log m!"division: {r.expr} = {v}"; return none) | return false
      let hv ← mkEqTrans (← r.getProof) h
      let hv ← mkExpectedTypeHint hv (← mkEq e v)
      let mut fs := #[(← mkEq e v, hv)] ++ (← base N) ++ hd
      let mp ← mkAppOptM ``flat_mod #[some N, some b']
      fs := fs.push (← inferType mp, mp)
      if opn == ``IBinOp.divS then
        let hq ← mkAppM ``Nat.le_trans #[← mkAppM ``Nat.div_le_self #[N, b'], ← mkAppM ``Nat.sub_le #[mkNatLit M, a']]
        for p in [← mkAppOptM ``flat_negmul #[some b', none, none, none, some hq, some hv], ← mkAppM ``Nat.mul_comm #[e, b']] do fs := fs.push (← inferType p, p)
      if let some ha ← byOmega (← mkAppM ``LE.le #[a', mkNatLit M]) then
        for l in [``flat_iediv, ``flat_iemod] do
          let p ← mkAppM l #[ha, hb]
          let ty ← instantiateMVars (← inferType p)
          let ty := ty.replace fun e => match e.getAppFnArgs with
            | (``Nat.cast, #[_, _, n]) => (lit? n).map fun n => toExpr (n : Int)
            | _ => none
          fs := fs.push (ty, ← mkExpectedTypeHint p ty)
      named g2' fs (some w) #[q]
    unless ok do return false
    let dec ← mkAppM ``Nat.decLt #[a', H]
    g.assign (mkApp5 (mkConst ``dite [0]) P c dec (← instantiateMVars g1) (← instantiateMVars g2))
    return true

end

/-! ### words of input bytes -/

/-- `b i + 256 * (b (i+1) + …)`: the bytes -/
partial def byteSum? (e : Expr) : Option (List Expr) :=
  let byte (e : Expr) : Bool := match e.getAppFnArgs with
    | (``BitVec.toNat, #[_, .app (.fvar _) i]) => (lit? i).isSome
    | _ => false
  if byte e then some [e] else if lit? e == some 0 then some [] else
  match e.getAppFnArgs with
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) =>
    if !byte a then none else match b.getAppFnArgs with
      | (``HMul.hMul, #[_, _, _, _, c, r]) => if lit? c == some 256 then (byteSum? r).map (a :: ·) else none
      | _ => none
  | _ => none

def mkSum : List Expr → MetaM Expr
  | [] => return mkNatLit 0
  | [a] => return a
  | a :: r => do mkAppM ``HAdd.hAdd #[a, ← mkAppM ``HMul.hMul #[mkNatLit 256, ← mkSum r]]

theorem split4 (a b c d T : Nat) : a + 256 * (b + 256 * (c + 256 * (d + 256 * T))) =
    (a + 256 * (b + 256 * (c + 256 * d))) + 4294967296 * T := by omega
theorem sum4_lt (a b c d : BitVec 8) : a.toNat + 256 * (b.toNat + 256 * (c.toNat + 256 * d.toNat)) < 4294967296 := by omega

theorem byte_mod (b : BitVec 8) : b.toNat % 256 = b.toNat := by omega

/-- the word of four bytes as the symbolic executor writes it -/
abbrev raw4 (a b c d : BitVec 8) : Nat := a.toNat % 256 % 256 + 256 * (b.toNat % 256 % 256 + 256 * (c.toNat % 256 % 256 + 256 * (d.toNat % 256)))
theorem raw4_eq (a b c d : BitVec 8) : a.toNat + 256 * (b.toNat + 256 * (c.toNat + 256 * d.toNat)) =
    a.toNat % 256 % 256 + 256 * (b.toNat % 256 % 256 + 256 * (c.toNat % 256 % 256 + 256 * (d.toNat % 256))) := by omega
theorem raw4_lt (a b c d : BitVec 8) :
    a.toNat % 256 % 256 + 256 * (b.toNat % 256 % 256 + 256 * (c.toNat % 256 % 256 + 256 * (d.toNat % 256))) < 4294967296 := by omega
theorem raw8_eq (a b c d : BitVec 8) (T : Nat) :
    a.toNat % 256 % 256 + 256 * (b.toNat % 256 % 256 + 256 * (c.toNat % 256 % 256 + 256 * (d.toNat % 256 % 256 + 256 * T))) =
    (a.toNat % 256 % 256 + 256 * (b.toNat % 256 % 256 + 256 * (c.toNat % 256 % 256 + 256 * (d.toNat % 256)))) + 4294967296 * T := by omega
/-- the bytes of such a word -/
partial def rawSum? (e : Expr) : Option (List Expr) :=
  let md (e : Expr) : Option Expr := match e.getAppFnArgs with | (``HMod.hMod, #[_, _, _, _, a, m]) => if lit? m == some 256 then some a else none | _ => none
  let byte (e : Expr) : Option Expr := match e.getAppFnArgs with
    | (``BitVec.toNat, #[_, .app (.fvar b) i]) => if (lit? i).isSome then some (.app (.fvar b) i) else none
    | _ => none
  match (md e).bind byte with
  | some b => some [b]
  | none => match e.getAppFnArgs with
    | (``HAdd.hAdd, #[_, _, _, _, a, r]) => do
      let b ← ((md a).bind md).bind byte
      let (``HMul.hMul, #[_, _, _, _, c, r]) := r.getAppFnArgs | none
      unless lit? c == some 256 do none
      return b :: (← rawSum? r)
    | _ => none

/-- names for the words of input bytes, before any operation gets one -/
def nameRaw (g : MVarId) : MetaM MVarId := g.withContext do
  let t ← instantiateMVars (← g.getType)
  let sums ← IO.mkRef (#[] : Array (List Expr × Expr))
  t.forEach' fun e => do
    if e.hasLooseBVars then return true
    match rawSum? e with
    | some l => if l.length == 4 || l.length == 8 then sums.modify fun a => if a.any (·.1 == l) then a else a.push (l, e)
                return !(l.length == 4 || l.length == 8)
    | none => return true
  let mut g := g
  let mut parts : Array (List Expr) := #[]
  for (l, e) in ← sums.get do
    unless parts.contains (l.take 4) do parts := parts.push (l.take 4)
    if l.length == 8 then
      unless parts.contains (l.drop 4) do parts := parts.push (l.drop 4)
      g ← g.withContext do
        -- the last four bytes are a part of the sum
        let mut T := e
        for _ in [0:4] do T := T.appArg!.appArg!
        let h := mkAppN (mkConst ``raw8_eq) ((l.take 4).toArray.push T)
        let some (_, L, R) := (← instantiateMVars (← inferType h)).eq? | return g
        unless L == e do return g
        rwSyn g L R h
  for l in parts do
    g ← g.withContext do
      let h1 := mkAppN (mkConst ``raw4_eq) l.toArray
      let some (_, S, R) := (← instantiateMVars (← inferType h1)).eq? | return g
      let hb := mkAppN (mkConst ``raw4_lt) l.toArray
      nameAll g #[(R, `w)] #[(`hW, ← mkEq S R, h1), (`h, ← mkAppM ``LT.lt #[R, mkNatLit 4294967296], hb)]
  return g

/-- Words of four and eight input bytes get names: carries do not depend on the bytes in them.
    The first time the equations `sum = name` are kept, for the words of the contract. -/
def nameWords (g : MVarId) (first : Bool := false) : MetaM MVarId := g.withContext do
  -- `r + 256 * 0` at the end of a sum
  let mut s0 : SimpTheorems := {}
  for n in [``Nat.mul_zero, ``Nat.add_zero, ``byte_mod] do s0 ← s0.addConst n
  let c0 ← Simp.mkContext (config := { failIfUnchanged := false }) (simpTheorems := #[s0]) (congrTheorems := ← getSimpCongrTheorems)
  let (some g0, _) ← simpTarget g c0 #[] | return g
  g0.withContext do
  let mut g := g0
  let t ← instantiateMVars (← g.getType)
  let sums ← IO.mkRef (#[] : Array (List Expr))
  t.forEach' fun e => do
    if e.hasLooseBVars then return true
    match byteSum? e with
    | some l => if l.length == 4 || l.length == 8 then sums.modify fun a => if a.contains l then a else a.push l
                return !(l.length == 4 || l.length == 8)
    | none => return true
  let ss ← sums.get
  let known := (← getLCtx).foldl (init := #[]) fun a d => if d.userName.eraseMacroScopes == `hW then a.push d else a
  if ss.isEmpty then return g
  let mut parts : Array (List Expr) := #[]
  let mut eqs := #[]
  for l in ss do
    let a := l.take 4
    let b := l.drop 4
    unless parts.contains a do parts := parts.push a
    unless b.isEmpty do
      unless parts.contains b do parts := parts.push b
      let S ← mkSum l
      let A ← mkSum a
      let B ← mkSum b
      let eq ← mkEq S (← mkAppM ``HAdd.hAdd #[A, ← mkAppM ``HMul.hMul #[mkNatLit 4294967296, B]])
      eqs := eqs.push (← mkExpectedTypeHint (mkAppN (mkConst ``split4) (a.toArray.push B)) eq)
  -- split the long sums
  unless eqs.isEmpty do
    let mut s : SimpTheorems := {}
    for h in eqs do s ← s.add (.stx (← mkFreshId) .missing) #[] h
    let c ← Simp.mkContext (config := { failIfUnchanged := false }) (simpTheorems := #[s]) (congrTheorems := ← getSimpCongrTheorems)
    let (r, _) ← simpTarget g c #[]
    let some g' := r | return g
    g := g'
  for l in parts do
    g ← g.withContext do
      let S ← mkSum l
      if let some d := known.find? fun d => (d.type.eq?.map (·.2.1)) == some S then
        -- the name from the first time
        let r ← g.rewrite (← g.getType) d.toExpr
        return ← g.replaceTargetEq r.eNew r.eqProof
      let hb := mkAppN (mkConst ``sum4_lt) (l.toArray.map (·.appArg!))
      let (h, g) ← (← g.assert `hw (← mkAppM ``LT.lt #[S, mkNatLit 4294967296]) hb).intro1P
      g.withContext do
        let (_, g) ← g.revert #[h]
        let (fs, g) ← g.withContext <| g.generalize #[{ expr := S, xName? := some `w, hName? := if first then some `hW else none }]
        let _ := fs
        return (← g.intro `h).2
  return g

/-- `S` as a sum of words with powers of 2^32: (exponent, word) -/
partial def wordSum? (e : Expr) (k : Nat := 0) : Option (List (Nat × Expr)) :=
  match e with
  | .fvar _ => some [(k, e)]
  | _ => match e.getAppFnArgs with
    | (``HAdd.hAdd, #[_, _, _, _, a, b]) => do return (← wordSum? a k) ++ (← wordSum? b k)
    | (``HMul.hMul, #[_, _, _, _, a, b]) => do
      let (c, r) ← (match lit? a, lit? b with | some c, _ => some (c, b) | _, some c => some (c, a) | _, _ => none)
      if c == 4294967296 then wordSum? r (k+1) else if c == 18446744073709551616 then wordSum? r (k+2) else none
    | _ => none

/-- A product by a wide constant in the target is the sum of the products of its 32-bit digits, which
    the code has computed.  After that the factors do not matter, only the products. -/
def wideProducts (g : MVarId) : MetaM MVarId := g.withContext do
  let mut prods : Array (Expr × Nat × Expr × FVarId) := #[]
  for d in ← getLCtx do
    if let some (_, z, v) := d.type.eq? then
      if let (``HMul.hMul, #[_, _, _, _, a, b]) := v.getAppFnArgs then
        if z.isFVar then
          if let (some c, .fvar _) := (lit? b, a) then prods := prods.push (a, c, z, d.fvarId)
          if let (some c, .fvar _) := (lit? a, b) then prods := prods.push (b, c, z, d.fvarId)
  if prods.isEmpty then return g
  let t ← instantiateMVars (← g.getType)
  let found ← IO.mkRef (#[] : Array (Expr × Expr))
  t.forEach' fun e => do
    if e.hasLooseBVars then return true
    let (``HMul.hMul, #[_, _, _, _, a, b]) := e.getAppFnArgs | return true
    let some (K, S) := (match lit? a, lit? b with | some c, _ => some (c, b) | _, some c => some (c, a) | _, _ => none) | return true
    if K < 65536 then return true
    let some ws := wordSum? S | return true
    let digits := (List.range 4).map fun j => (j, K / 4294967296 ^ j % 4294967296)
    let mut terms : List Expr := []
    for (i, w) in ws do
      for (j, d) in digits do
        if d != 0 then
          let some (_, _, z, _) := prods.find? fun (w', c, _, _) => w' == w && c == d | return true
          let zc ← mkAppM ``HMul.hMul #[mkNatLit (4294967296 ^ (i + j)), z]
          terms := (if i + j == 0 then z else zc) :: terms
    let t0 :: ts := terms | return true
    let R ← ts.foldlM (fun a b => mkAppM ``HAdd.hAdd #[a, b]) t0
    found.modify (·.push (e, R)); return false
  let ids := prods.map (·.2.2.2)
  let mut g := g
  let fs ← found.get
  if fs.isEmpty then return g
  for (l, r) in fs do
    let m ← mkFreshExprSyntheticOpaqueMVar (← mkEq l r)
    let out := (← getLCtx).foldl (init := #[]) fun a d => if d.isImplementationDetail || ids.contains d.fvarId then a else a.push d.fvarId
    let out ← out.filterM fun f => do isProp (← f.getType)
    unless ← tryTac (← m.mvarId!.tryClearMany out) (← `(tactic| omega)) do return g
    g ← rwSyn g l r (← instantiateMVars m)
  g.tryClearMany ids

theorem carry_eq {x y a c M : Nat} (hx : x < M) (hy : y < M) (ha : a = (x + y) % M) (hc : c = if a < x then 1 else 0) : x + y = a + M * c := by
  have hM : 0 < M := by omega
  subst ha
  by_cases h : x + y < M
  · rw [Nat.mod_eq_of_lt h] at hc ⊢; rw [ite_eq_right_of (by omega)] at hc; subst hc; omega
  · have e : (x + y) % M = x + y - M := by rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [e] at hc ⊢; rw [ite_eq_left_of (by omega)] at hc; subst hc; omega

/-- `c = if a < x then 1 else 0` after `a = (x + y) % M` is the carry of the addition -/
def carries (g : MVarId) : MetaM MVarId := g.withContext do
  let mut g := g
  let l ← getLCtx
  let eqs := l.foldl (init := #[]) fun a d => if d.isImplementationDetail then a else match d.type.eq? with
    | some (_, z, v) => if z.isFVar then a.push (z, v, d.fvarId) else a
    | none => a
  for (_, v, hc) in eqs do
    let (``ite, #[_, p, _, one, zero]) := v.getAppFnArgs | continue
    unless lit? one == some 1 && lit? zero == some 0 do continue
    let (``LT.lt, #[_, _, a, x]) := p.getAppFnArgs | continue
    let some (_, w, ha) := eqs.find? fun (z, _, _) => z == a | continue
    let (``HMod.hMod, #[_, _, _, _, s, M]) := w.getAppFnArgs | continue
    let (``HAdd.hAdd, #[_, _, _, _, x1, y1]) := s.getAppFnArgs | continue
    let r ← g.withContext <| safe do
      let (y, hs) ← (if x1 == x then return (y1, .fvar ha) else do
        unless y1 == x do throwError "no carry"
        let e ← mkEq a (← mkAppM ``HMod.hMod #[← mkAppM ``HAdd.hAdd #[y1, x1], M])
        let f := mkLambda `s .default (mkConst ``Nat) (← mkAppM ``HMod.hMod #[.bvar 0, M])
        return (x1, ← mkExpectedTypeHint (← mkEqTrans (.fvar ha) (← mkCongrArg f (← mkAppM ``Nat.add_comm #[x1, y1]))) e))
      let some hx ← byOmega (← mkAppM ``LT.lt #[x, M]) | return none
      let some hy ← byOmega (← mkAppM ``LT.lt #[y, M]) | return none
      let pf ← mkAppM ``carry_eq #[hx, hy, hs, .fvar hc]
      let (_, g') ← (← g.assert `h (← inferType pf) pf).intro1P
      return some (← g'.tryClearMany #[hc, ha])
    if let some g' := r then g := g'
  return g

/-- `x = y` from an equation `na = nb` of their numbers (`asNats`).  `(ofNat w n).toNat = n % 2 ^ w` goes
    by its lemma: the kernel may take a wrong turn on large terms. -/
def bvOfNats (w x y na nb h : Expr) : MetaM Expr := do
  let side (x n : Expr) : MetaM Expr := do
    let xn := mkApp2 (mkConst ``BitVec.toNat) w x
    let pf ← match x.getAppFnArgs with
      | (``BitVec.ofNat, #[w, k]) => pure (mkApp2 (mkConst ``BitVec.toNat_ofNat) k w)
      | _ => mkEqRefl xn
    mkExpectedTypeHint pf (← mkEq xn n)
  return mkApp4 (mkConst ``bv_eq) w x y (← mkEqTrans (← side x na) (← mkEqTrans h (← mkEqSymm (← side y nb))))

/-- The postcondition after `flatten`: element by element, by `omega` with all equations. -/
partial def flatGoal (J : Job) (g : MVarId) (n : Nat) : MetaM Bool := g.withContext do
  let t ← instantiateMVars (← g.getType)
  if t.isConstOf ``True then g.assign (mkConst ``True.intro); return true
  if let (``And, #[a, b]) := t.getAppFnArgs then
    let g1 ← mkFreshExprSyntheticOpaqueMVar a
    let g2 ← mkFreshExprSyntheticOpaqueMVar b
    g.assign (mkApp4 (mkConst ``And.intro) a b g1 g2)
    return (← flatGoal J g1.mvarId! n) && (← flatGoal J g2.mvarId! n)
  if let some (ty, a, b) := t.eq? then
    if ty.isAppOf ``List || ty.isConstOf ``Bs then
      let e := match ty.getAppFnArgs with | (``List, #[e]) => e | _ => b8T
      let mut a := a
      let mut b := b
      let mut pfs : Array (Expr × Expr × Expr × Expr × Expr) := #[]
      let words ← IO.mkRef (#[] : Array (Expr × Expr × Option Expr))
      while true do
        unless a.isAppOf ``List.cons || a.isAppOf ``List.nil do a ← kwhnf a
        unless b.isAppOf ``List.cons || b.isAppOf ``List.nil do b ← kwhnf b
        match a.getAppFnArgs, b.getAppFnArgs with
        | (``List.cons, #[_, x, r]), (``List.cons, #[_, y, q]) =>
          if ← quickEq x y then pfs := pfs.push (x, y, r, q, mkApp2 (mkConst ``Eq.refl [1]) e x)
          else if let some h ← byWords x y words then pfs := pfs.push (x, y, r, q, h)
          else
            let g1 ← mkFreshExprSyntheticOpaqueMVar (mkApp3 (mkConst ``Eq [1]) e x y)
            unless ← flatGoal J g1.mvarId! n do return false
            pfs := pfs.push (x, y, r, q, ← instantiateMVars g1)
          a := r; b := q
        | (``List.nil, _), (``List.nil, _) => break
        | _, _ => if ← kdefeq a b then break else return false
      let mut pf := mkApp2 (mkConst ``Eq.refl [1]) (mkApp (mkConst ``List [0]) e) a
      for (x, y, r, q, h) in pfs.reverse do pf := mkAppN (mkConst ``cons_eq) #[e, x, y, r, q, h, pf]
      g.assign pf
      return true
    if let (``BitVec, #[w]) := ty.getAppFnArgs then
      let (na, nb) ← asNats a b
      if (← IO.getEnv "W2L_GOALS").isSome then J.log m!"flat element {na}\n = {nb}"
      let m ← mkFreshExprSyntheticOpaqueMVar (← mkEq na nb)
      unless ← J.timed "flat element" <| atom m.mvarId! do return false
      g.assign (← ownThm J "element" (← bvOfNats w a b na nb (← ownThm J "element eq" m)))
      return true
  J.timed "flat atom" <| atom g
where
  atom (g : MVarId) : MetaM Bool := do
    let st ← saveState
    -- numbers of the contract computed
    let t ← g.withContext <| instantiateMVars (← g.getType)
    let r ← g.withContext <| safe do
      let some (ty, a, b) := t.eq? | return none
      unless ty.isConstOf ``Nat do return none
      return some (← g.replaceTargetDefEq (← mkEq (foldLits (← evalN 200 (foldLits (← dropMD a)))) (foldLits (← evalN 200 (foldLits (← dropMD b))))))
    let g := r.getD g
    let g ← nameWords g
    let st1 ← saveState
    let t ← g.withContext <| instantiateMVars (← g.getType)
    let hard := (t.find? fun e => e.isConstOf ``BitVec.toInt || e.isConstOf ``Int || e.isConstOf ``bin32 || e.isConstOf ``bin64 || e.isConstOf ``Int.bmod).isSome
    unless hard do if ← tryTac g (← `(tactic| omega)) then return true
    st1.restore
    let some g' ← (do
      let (c, ps) ← simpCtx J (normLemmas ++ #[``ite_mod, ``ite_div, ``toInt32, ``toInt64, ``bmod32, ``bmod64, ``Int.shiftRight_eq_div_pow, ``Nat.shiftRight_eq_div_pow]) (J.unf ++ (← #[``sg32, ``sg64, `CC2Lean.le, `CC2Lean.bytes, `CC2Lean.slice, `CC2Lean.splice].filterM fun n => return (← getEnv).contains n))
      let mut c := c
      -- integer quotients by their equations
      for d in ← g.withContext getLCtx do
        if let some (ty, l, _) := d.type.eq? then
          if ty.isConstOf ``Int && (l.isAppOf ``HDiv.hDiv || l.isAppOf ``HMod.hMod) && (l.find? fun e => e.isConstOf ``HSub.hSub).isSome then
            c := c.setSimpTheorems (← g.withContext <| c.simpTheorems.addTheorem (.fvar d.fvarId) (.fvar d.fvarId))
      let ps := ps.push (← arithProcs {})
      let (r, _) ← g.withContext <| inSimp <| simpTarget g c ps
      return r) | return true
    if (← IO.getEnv "W2L_GOALS").isSome then g'.withContext <| J.log m!"flat atom {← g'.getType}"
    if ← tryTac g' (← `(tactic| omega)) then return true
    -- the equations of integer quotients have done their work
    let out ← g'.withContext do return (← getLCtx).foldl (init := #[]) fun a d => match d.type.eq? with
      | some (ty, l, _) => if ty.isConstOf ``Int && (l.isAppOf ``HDiv.hDiv || l.isAppOf ``HMod.hMod) then a.push d.fvarId else a
      | none => a
    let mut g' ← g'.tryClearMany out
    -- conditions that follow from the rest
    let c ← Simp.mkContext (config := { failIfUnchanged := false }) (simpTheorems := #[]) (congrTheorems := ← getSimpCongrTheorems)
    let ps ← ({} : Simprocs).add ``iteBy true
    for d in ← g'.withContext getLCtx do
      if !d.isImplementationDetail && (d.type.find? fun e => e.isAppOf ``ite).isSome then
        let (r, _) ← g'.withContext <| simpGoal g' c #[ps] (simplifyTarget := false) (fvarIdsToSimp := #[d.fvarId])
        let some (_, g2) := r | return true
        g' := g2
    if ← cases g' 8 then return true
    let gl := g'
    gl.withContext <| J.log m!"flat open: {gl}"
    st.restore; return false

  /-- digit `k` to the base 256 of a word -/
  digit (e : Expr) : Option (Expr × Nat) :=
    let rec peel (e : Expr) (k : Nat) (fuel : Nat) : Expr × Nat := match fuel, e.getAppFnArgs with
      | fuel+1, (``HDiv.hDiv, #[_, _, _, _, u, c]) => match lit? c with
        | some c => if c == 1 then peel u k fuel else if c == 256 ^ (Nat.log2 c / 8) && c ≤ 72057594037927936 then peel u (k + Nat.log2 c / 8) fuel else (e, k)
        | none => (e, k)
      | _, _ => (e, k)
    let rec top (e : Expr) (fuel : Nat) : Option Expr := match fuel, e.getAppFnArgs with
      | fuel+1, (``HMod.hMod, #[_, _, _, _, u, m]) => if lit? m == some 256 then some ((top u fuel).getD u) else none
      | _, _ => none
    (top e 4).map fun u => peel u 0 20
  /-- two bytes that are the same digit of two words: the words are proved equal, once for all digits -/
  byWords (x y : Expr) (words : IO.Ref (Array (Expr × Expr × Option Expr))) : MetaM (Option Expr) := safe do
    unless (← inferType x) == b8T do return none
    let (na, nb) ← asNats x y
    let some (E, j) := digit na | return none
    let some (F, k) := digit nb | return none
    unless j == k && E.isFVar do return none
    let h? ← match (← words.get).find? fun (E', F', _) => E' == E && F' == F with
      | some (_, _, h?) => pure h?
      | none => do
        let h? ← J.timed "word" <| safe do
          let m ← mkFreshExprSyntheticOpaqueMVar (← mkEq E F)
          let g ← carries (← wideProducts (← nameWords m.mvarId!))
          if ← tryTac g (← `(tactic| omega)) then return some (← ownThm J "word" m)
          if ← cases g 6 then return some (← ownThm J "word" m)
          return none
        words.modify (·.push (E, F, h?))
        pure h?
    let some h := h? | return none
    -- both digits as functions of the word
    let abs (e w : Expr) : Expr := mkLambda `u .default (mkConst ``Nat) (e.replace fun t => if t == w then some (.bvar 0) else none)
    let fa := abs na E
    let fb := abs nb F
    let st ← withLocalDeclD `u (mkConst ``Nat) fun u => do mkForallFVars #[u] (← mkEq (fa.beta #[u]) (fb.beta #[u]))
    let m ← mkFreshExprMVarAt {} {} st .syntheticOpaque
    let (_, g) ← m.mvarId!.intro1
    unless ← tryTac g (← `(tactic| omega)) do return none
    let p1 ← mkExpectedTypeHint (← mkCongrArg fa h) (← mkEq na (fa.beta #[F]))
    let p2 ← mkExpectedTypeHint (mkApp (← instantiateMVars m) F) (← mkEq (fa.beta #[F]) nb)
    let w8 := mkNatLit 8
    return some (← ownThm J "digit" (← bvOfNats w8 x y na nb (← ownThm J "digit eq" (← mkEqTrans p1 p2))))
  /-- `omega` after a split of the conditions, first in the target, then in the hypotheses -/
  cases (g : MVarId) (n : Nat) : MetaM Bool := do
    if n == 0 then g.withContext <| J.log m!"flat case 0: {g}"; return false
    if let some gs ← (safe (splitTarget? g)) then
      for g' in gs do
        if ← tryTac g' (← `(tactic| omega)) then continue
        unless ← cases g' (n-1) do return false
      return true
    for d in ← g.withContext getLCtx do
      if d.isImplementationDetail then continue
      if (d.type.find? fun e => e.isAppOf ``ite).isSome then
        if let some gs ← (safe (splitLocalDecl? g d.fvarId)) then
          for g' in gs do
            if ← tryTac g' (← `(tactic| omega)) then continue
            unless ← cases g' (n-1) do return false
          return true
    g.withContext <| J.log m!"flat case: {g}"
    return false

/-- a leaf with a name for every operation -/
def flatLeaf (J : Job) (g : MVarId) : MetaM Bool := g.withContext do
  let hs := (← getLCtx).foldl (init := #[]) fun a d => if d.userName.eraseMacroScopes == `hpc || d.userName.eraseMacroScopes == `hpf then a.push d.fvarId else a
  let (hs', g) ← g.revert hs
  let mut s : SimpTheorems := {}
  for n in [``bmod32, ``bmod64] do s ← s.addConst n
  let c ← Simp.mkContext (config := { failIfUnchanged := false }) (simpTheorems := #[s]) (congrTheorems := ← getSimpCongrTheorems)
  let ids ← g.withContext do return (← getLCtx).foldl (init := #[]) fun a d => if !d.isImplementationDetail && (d.type.find? fun e => e.isConstOf ``Int.bmod).isSome then a.push d.fvarId else a
  let (some (_, g), _) ← simpGoal g c #[← Simp.getSimprocs] (simplifyTarget := false) (fvarIdsToSimp := ids) | return true
  let g0 := g
  let g ← nameRaw g
  let g1 := g
  let ok ← flatten J g 80 (fun g => do
    let (_, g) ← g.introN hs'.size (hs'.toList.map fun _ => `hpc)
    let some g ← normalize g false (fun d => d.userName.eraseMacroScopes == `hpc) | return true
    let (c, ps) ← simpCtx J (#[``Bool.and_eq_true, ``beq_iff_eq]) (J.unf.filter fun n => n.getString! == "contract" || n.getString! == "post")
    let (r, _) ← simpTarget g c ps
    let some g := r | return true
    if ← tryTac g (← `(tactic| (exfalso; omega))) then return true
    if (← IO.getEnv "W2L_GOALS").isSome then g.withContext <| J.log m!"flat: {g}"
    flatGoal J g 4)
  unless ok do return false
  if (← IO.getEnv "W2L_SYNC").isSome then
    g1.withContext do let _ ← ownThm J "flatten" (mkMVar g1)
    g0.withContext do let _ ← ownThm J "raw" (mkMVar g0)
  return true

/-- does the leaf need `flatLeaf`: a division by an unknown, a product of two, or a long multiplication -/
def wantsFlat (t : Expr) : Bool :=
  let isLit (x : Expr) : Bool := match x.getAppFnArgs with | (``BitVec.ofNat, #[_, a]) => (lit? a).isSome | _ => false
  (t.find? fun e => match e.getAppFnArgs with
    | (``bin32, #[op, a, b]) | (``bin64, #[op, a, b]) => match op.constName? with
      | some ``IBinOp.divS | some ``IBinOp.divU | some ``IBinOp.remS | some ``IBinOp.remU => !isLit b
      | some ``IBinOp.mul => !isLit a && !isLit b
      | _ => false
    | _ => false).isSome ||
  (t.find? fun e => match e.getAppFnArgs with
    | (``bin64, #[op, a, b]) => op.isConstOf ``IBinOp.mul && [a, b].any fun x => match x.getAppFnArgs with
      | (``BitVec.ofNat, #[_, a]) => match lit? a with | some n => n ≥ 2 ^ 24 | none => false
      | _ => false
    | _ => false).isSome

/-- the inputs in a proposition: scalars and bytes `b i` -/
def atomsOf (t : Expr) : MetaM (Array Expr) := do
  let r ← IO.mkRef #[]
  t.forEach' fun e => do
    match e with
    | .app (.fvar _) i => if (lit? i).isSome then r.modify (fun a => if a.contains e then a else a.push e); return false else return true
    | .fvar _ => r.modify (fun a => if a.contains e then a else a.push e); return false
    | _ => return true
  r.get

/-- the last condition of the path contradicts what is known of the same inputs.  The proof is a
    theorem about any inputs, so that it serves all positions. -/
def lastAbsurd (J : Job) (g : MVarId) : MetaM Bool := g.withContext do
  let some last := (← getLCtx).findDeclRev? fun d => if d.userName.eraseMacroScopes == `hpc then some d else none | return false
  let lastT ← instantiateMVars last.type
  let A ← atomsOf lastT
  if A.isEmpty || A.size > 16 then return false
  for a in A do unless (← whnfR (← inferType a)).isAppOf ``BitVec do return false
  let mut hs := #[(lastT, last.toExpr)]
  for d in ← getLCtx do
    if d.isImplementationDetail || d.fvarId == last.fvarId then continue
    let t := d.type
    if let some (n, P) := allOf? t then
      for a in A do
        if let .app _ i := a then if let some i := lit? i then if i < n then
          let p := P (mkNatLit i)
          if (p.find? (· == a)).isSome then
            hs := hs.push (p, mkApp2 d.toExpr (mkNatLit i) (← mkDecideProof (← mkAppM ``LT.lt #[mkNatLit i, mkNatLit n])))
    else unless t.isForall do
      if t.hasFVar && !t.isAppOf ``Not || (t.find? A.contains).isSome then
        let t ← instantiateMVars t
        if (t.find? A.contains).isSome then if ← isProp t then
          let B ← atomsOf t
          if !B.isEmpty && B.all A.contains then hs := hs.push (t, d.toExpr)
  if hs.size > 40 then return false
  -- the statement about any inputs
  let stmt ← withLocalDeclsD (← A.mapIdxM fun k a => return (Name.mkSimple s!"y{k}", fun _ => inferType a)) fun ys => do
    let sub (e : Expr) : Expr := e.replace fun t => (A.idxOf? t).map fun i => ys[i]!
    let mut T := mkConst ``False
    for (t, _) in hs.reverse do T := mkForall `hpc .default (sub t) T
    mkForallFVars ys T
  if stmt.hasFVar || stmt.hasMVar then return false
  let c? ← match (← J.gen.get)[stmt]? with
    | some r => pure r
    | none => do
      let r ← safe do
        let m ← mkFreshExprMVarAt {} {} stmt .syntheticOpaque
        let (_, g) ← m.mvarId!.intros
        let done (m : Expr) : MetaM (Option Expr) := do
          let i ← J.cnt.modifyGet fun n => (n, n+1)
          return some (← addThm (J.name ++ Name.mkSimple s!"no_{i}") stmt (← instantiateMVars m))
        let some g ← normalize g false (fun _ => true) | done m
        let some g ← simpHyps J g (fun _ _ => return true) normLemmas #[] | done m
        if ← tryTac g (← `(tactic| (exfalso; first | omega | bv_omega))) then done m else return none
      J.gen.modify (·.insert stmt r)
      pure r
  let some c := c? | return false
  g.assign (mkAppN c (A ++ hs.map (·.2)))
  return true

/-- the path needs a region below the module's own memory -/
def placeAbsurd (J : Job) (g : MVarId) : MetaM Bool := g.withContext do
  let some hp := (← getLCtx).findDeclRev? fun d => if d.userName.eraseMacroScopes == `hp then some d else none | return false
  let mut g := g
  for k in List.range (J.pk.countP (· matches .reg)) do
    let r ← g.withContext <| safe do
      let t ← whnf (← instantiateMVars hp.type)
      let .forallE _ _ b _ := t | return none
      let lt := (b.instantiate1 (mkNatLit k)).bindingDomain!
      let pf := mkApp2 hp.toExpr (mkNatLit k) (← mkDecideProof lt)
      return some (pf, (b.instantiate1 (mkNatLit k)).bindingBody!)
    if let some (pf, ty) := r then
      let (_, g') ← (← g.assert `hpl ty pf).intro1P
      g := g'
  let some g' ← simpHyps J g (fun d _ => return d.userName.eraseMacroScopes == `hpl) #[] #[] | return true
  tryTac g' (← `(tactic| (exfalso; omega)))

/-- a byte of a constant table at an index that is not a literal -/
def wantsTruth (t : Expr) : Bool := (t.find? fun e => match e.getAppFnArgs with
  | (``Nat.shiftRight, #[a, b]) => (lit? a).isSome && b.hasFVar
  | _ => false).isSome

/-- A goal about few input bits, by its truth table.  Scalars whose bound is a power of two become words of that width; with more
    than 20 bits the high bits of the widest input are fixed first, one theorem for each value. -/
def truthLeaf (J : Job) (g : MVarId) : MetaM Bool := g.withContext do
  let t ← instantiateMVars (← g.getType)
  let F ← facts
  let mut goal := g
  -- the path, and with it all that depends on the inputs, moves into the goal only where a scalar is replaced
  for a in ← atomsOf t do
    let .fvar f := a | continue
    let (``BitVec, #[wE]) := (← inferType a).getAppFnArgs | continue
    let some w := lit? wE | continue
    let some hi := (F.get (.sc f)).hi | continue
    let v := if hi == 0 then 1 else hi.log2 + 1
    unless v < w do continue
    let r ← goal.withContext do
      let T ← instantiateMVars (← goal.getType)
      let bound ← mkAppM ``LT.lt #[mkApp2 (mkConst ``BitVec.toNat) (mkNatLit w) a, ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit v]]
      let some h ← byOmega bound | return none
      let P ← mkLambdaFVars #[a] T
      let H ← mkFreshExprSyntheticOpaqueMVar (← withLocalDeclD `y (mkApp (mkConst ``BitVec) (mkNatLit v)) fun y => do
        mkForallFVars #[y] (P.beta #[← mkAppM ``BitVec.setWidth #[mkNatLit w, y]]))
      goal.assign (mkAppN (mkConst ``Truth.narrowW) #[mkNatLit w, mkNatLit v, a, h, P, H])
      return some (← H.mvarId!.intro `y).2
    if let some g' := r then goal := g'
  goal.withContext do
  let t ← instantiateMVars (← goal.getType)
  let mut xs : Array (Expr × Nat) := #[]
  for a in ← atomsOf t do
    if let (``BitVec, #[wE]) := (← inferType a).getAppFnArgs then xs := xs.push (a, (lit? wE).getD 1000) else return false
  let n : Nat := xs.foldl (init := 0) fun n x => n + x.2
  J.log m!"truth table: {n} bits"
  if n > 24 then return false
  let h? ← if n ≤ 20 then Truth.truthProve t #[] else
    let some (x, _) := (xs.qsort fun a b => a.2 > b.2)[0]? | return false
    unless x.isFVar do return false
    Truth.truthSplit t x (n - 17) fun ty pf => do ownThm J "truth" (← mkExpectedTypeHint pf ty)
  let some h := h? | return false
  goal.assign h
  return true

/-- the conditions of the path that compare a word with a literal, as bounds of numbers -/
def pathFacts : MetaM (Array Expr) := do
  let mut out := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    let (neg, t) := match t.getAppFnArgs with | (``Not, #[p]) => (true, p) | _ => (false, t)
    let some (_, l, z) := t.eq? | continue
    unless lit? z == some 0 do continue
    let (``b2n, #[r]) := l.getAppFnArgs | continue
    let (``I32.rel, #[op, x, y]) := r.getAppFnArgs | continue
    let (``BitVec.ofNat, #[_, a]) := x.getAppFnArgs | continue
    let (``BitVec.ofNat, #[_, b]) := y.getAppFnArgs | continue
    unless (lit? a).isSome || (lit? b).isSome do continue
    let some lem := (match op.constName?, neg with
      | some ``IRelOp.ltU, true => some ``Truth.pc_ltU_t | some ``IRelOp.ltU, false => some ``Truth.pc_ltU_f
      | some ``IRelOp.gtU, true => some ``Truth.pc_gtU_t | some ``IRelOp.gtU, false => some ``Truth.pc_gtU_f
      | some ``IRelOp.leU, true => some ``Truth.pc_leU_t | some ``IRelOp.leU, false => some ``Truth.pc_leU_f
      | some ``IRelOp.geU, true => some ``Truth.pc_geU_t | some ``IRelOp.geU, false => some ``Truth.pc_geU_f
      | _, _ => none) | continue
    let h := mkApp3 (mkConst lem) a b d.toExpr
    let ty ← inferType h
    let args := ty.getAppArgs
    if args.size != 4 then continue
    let isLe := ty.isAppOf ``LE.le
    -- the literal as a number, and the other side without a second remainder
    let side (e : Expr) : Option Nat := match e.getAppFnArgs with | (``HMod.hMod, #[_, _, _, _, v, _]) => (lit? v).map (· % 4294967296) | _ => none
    let inner (e : Expr) : Option (Expr × Expr) := match e.getAppFnArgs with
      | (``HMod.hMod, #[_, _, _, _, v, m]) => match v.getAppFnArgs with
        | (``HMod.hMod, #[_, _, _, _, u, m']) => if lit? m == lit? m' then some (u, m) else none
        | _ => none
      | _ => none
    let mk (l r : Expr) : Expr := mkAppN ty.getAppFn #[args[0]!, args[1]!, l, r]
    if let some n := side args[3]! then
      let h := mkExpectedPropHint h (mk args[2]! (mkNatLit n))
      out := out.push h
      if let some (u, m) := inner args[2]! then
        out := out.push (mkExpectedPropHint (mkApp4 (mkConst (if isLe then ``Truth.mm_le else ``Truth.mm_lt)) u m (mkNatLit n) h) (mk args[2]!.appFn!.appArg! (mkNatLit n)))
    else if let some n := side args[2]! then
      let h := mkExpectedPropHint h (mk (mkNatLit n) args[3]!)
      out := out.push h
      if let some (u, m) := inner args[3]! then
        out := out.push (mkExpectedPropHint (mkApp4 (mkConst (if isLe then ``Truth.le_mm else ``Truth.lt_mm)) u m (mkNatLit n) h) (mk (mkNatLit n) args[3]!.appFn!.appArg!))
  return out

/-- these, and the bounds that stand among the hypotheses -/
def boundFacts : MetaM (Array Expr) := do
  let mut hyps ← pathFacts
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    if t.isAppOf ``LT.lt || t.isAppOf ``LE.le then hyps := hyps.push d.toExpr
  return hyps

/-- the condition of a table read cannot fail: a bound of the index from the bounds of its parts, among them the largest entries of tables -/
def guardAbsurd (J : Job) (g : MVarId) : MetaM Bool := J.timed "table bound" <| g.withContext do
  let mut last : Option (Expr × Expr × Expr) := none
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let some (_, l, z) := (← instantiateMVars d.type).eq? | continue
    unless lit? z == some 0 do continue
    let (``b2n, #[r]) := l.getAppFnArgs | continue
    let (``I32.rel, #[op, x, y]) := r.getAppFnArgs | continue
    unless op.isConstOf ``IRelOp.leU do continue
    let (``BitVec.ofNat, #[_, a]) := x.getAppFnArgs | continue
    let (``BitVec.ofNat, #[_, b]) := y.getAppFnArgs | continue
    last := some (a, b, d.toExpr)
  let some (x, bE, h) := last | return false
  let some B := lit? bE | return false
  let some (U, hU) ← Truth.numberUpper x (← pathFacts) | J.log m!"no bound of a table index"; return false
  J.log m!"table index: at most {U}, table to {B}"
  unless U ≤ B % 4294967296 do return false
  g.assign (mkAppN (mkConst ``Truth.guard_ok) #[x, bE, mkNatLit U, h, hU, eqReflB])
  return true

/-- A goal about one word that holds a table read at an index of many bits: the word gets the width that the path leaves it, and the block
    rule of `TruthTac` makes the truth table. With `cut` the goal is one about a value of a table and a number of the contract instead
    (`cutProve`). -/
def tableLeaf (J : Job) (g : MVarId) (cut : Bool := false) : MetaM Bool := g.withContext do
  let fs ← pathFacts
  let mut facts := fs
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    if (t.isAppOf ``LT.lt || t.isAppOf ``LE.le) && t.getAppArgs[0]!.isConstOf ``Nat then facts := facts.push d.toExpr
  -- upper bounds that the path names
  let mut ns : Array Nat := #[]
  for h in facts do
    let t ← instantiateMVars (← inferType h)
    if let some n := lit? t.appArg! then
      let n := if t.isAppOf ``LE.le then n else n - 1
      unless ns.contains n do ns := ns.push n
  ns := ns.qsort (· < ·)
  let mut goal := g
  let mut widths : Array (Nat × Nat) := #[]
  for a in ← atomsOf (← instantiateMVars (← g.getType)) do
    let .fvar _ := a | return false
    let (``BitVec, #[wE]) := (← inferType a).getAppFnArgs | return false
    let some w := lit? wE | return false
    let aN := mkApp2 (mkConst ``BitVec.toNat) wE a
    let mut found : Option (Nat × Expr) := none
    for n in ns do
      if found.isSome || n ≥ 2 ^ 24 then break
      if let some h ← Truth.omegaFacts facts (← mkAppM ``LE.le #[aN, mkNatLit n]) then found := some (n, h)
    let some (n, h) := found | return false
    let v := if n == 0 then 1 else n.log2 + 1
    unless v < w do return false
    goal ← goal.withContext do
      let le ← mkAppM ``LE.le #[aN, mkNatLit n]
      let T ← mkArrow le (← instantiateMVars (← goal.getType))
      let hv ← mkExpectedTypeHint (← mkAppM ``Nat.lt_of_le_of_lt #[h, ← mkDecideProof (← mkAppM ``LT.lt #[mkNatLit n, ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit v]])])
        (← mkAppM ``LT.lt #[aN, ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit v]])
      let P ← mkLambdaFVars #[a] T
      let H ← mkFreshExprSyntheticOpaqueMVar (← withLocalDeclD `y (mkApp (mkConst ``BitVec) (mkNatLit v)) fun y => do
        mkForallFVars #[y] (P.beta #[← mkAppM ``BitVec.setWidth #[mkNatLit w, y]]))
      goal.assign (mkApp (mkAppN (mkConst ``Truth.narrowW) #[mkNatLit w, mkNatLit v, a, hv, P, H]) h)
      return (← H.mvarId!.introN 2).2
    widths := widths.push (v, w)
  goal.withContext do
  let bits := widths.foldl (fun n x => n + x.1) 0
  J.log m!"block rule: {bits} bits"
  if bits > 22 || widths.isEmpty then return false
  -- the bounds, for the narrow words
  let mut hyps := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    if let (``LE.le, #[_, _, l, nE]) := (← instantiateMVars d.type).getAppFnArgs then
      if let (``BitVec.toNat, #[wE, x]) := l.getAppFnArgs then
        if let (``BitVec.setWidth, #[vE, _, y]) := x.getAppFnArgs then
          if y.isFVar && (lit? nE).isSome then hyps := hyps.push (mkAppN (mkConst ``Truth.setw_le) #[vE, wE, nE, y, eqReflB, d.toExpr])
  let t ← instantiateMVars (← goal.getType)
  let some h ← (if cut then Truth.cutProve t hyps (fun _ => return none) else Truth.truthProve t hyps (maxBits := 22) (blk := true)) | return false
  goal.assign h
  return true

/-- The same for a goal that is not one of truth tables: the postcondition is evaluated until inputs occur in numbers only, so the regions
    that it does not read are gone, and the value of a table that the outcome is made of is compared with a number of the contract. -/
def cutLeaf (J : Job) (g : MVarId) : MetaM Bool := g.withContext do
  let t ← instantiateMVars (← g.getType)
  let some b := Truth.boolGoal? t | return false
  let b' ← Truth.expose (fun e => return (← whnfR (← inferType e)).isConstOf ``Nat) b
  -- conditions that the bounds of the path decide
  let hyps ← boundFacts
  let mut b' := b'
  let mut steps : Array (Expr × Expr) := #[]
  for _ in [0:16] do
    let tried ← IO.mkRef (none : Option (Expr × Expr × Expr))
    for e in Truth.openItes b' do
      let #[α, c, inst, x, y] := e.getAppArgs | continue
      match ← Truth.boundsDecide c hyps with
      | some (v, h) =>
        let r := if v then x else y
        tried.set (some (e, r, mkAppN (mkConst (if v then ``Truth.ite_val_pos else ``Truth.ite_val_neg)) #[α, c, inst, x, y, r, h, ← mkEqRefl r]))
        break
      | none => continue
    let some (e, r, h) ← tried.get | break
    let now := b'
    let P ← withLocalDeclD `z (← inferType e) fun z => do mkLambdaFVars #[z] (mkBTrue (now.replace fun u => if u == e then some z else none))
    steps := steps.push (P, h)
    b' := now.replace fun u => if u == e then some r else none
  let g' ← mkFreshExprSyntheticOpaqueMVar (mkBTrue b')
  unless ← tableLeaf J g'.mvarId! (cut := true) do return false
  let mut prf ← instantiateMVars g'
  for (P, h) in steps.reverse do prf ← mkEqMPR (← mkCongrArg P h) prf
  g.assign (mkExpectedPropHint prf t)
  return true

/-- the postcondition evaluated as it stands, where every comparison with a literal is decided by the bounds of the path -/
def boundsLeaf (_ : Job) (g : MVarId) : MetaM Bool := g.withContext do
  let hyps ← boundFacts
  match ← Truth.boundsDecide (← instantiateMVars (← g.getType)) hyps with
  | some (true, h) => g.assign h; return true
  | some (false, _) => return false
  | none =>
    let some h ← Truth.boundsProve (← instantiateMVars (← g.getType)) hyps | return false
    g.assign h
    return true

/-- a leaf that failed: for a table at an index of many bits -/
def lastLeaf (J : Job) (g : MVarId) : MetaM Bool := g.withContext do
  if wantsTruth (← instantiateMVars (← g.getType)) then
    let st ← saveState
    try if ← J.timed "block rule" <| tableLeaf J g then return true
    catch e => J.log m!"block rule: {e.toMessageData}"
    st.restore
    try if ← J.timed "one value" <| cutLeaf J g then return true
    catch e => J.log m!"one value: {e.toMessageData}"
    st.restore
  return false

def leaf (J : Job) (g : MVarId) : MetaM Bool := J.timed "leaf" <| g.withContext do
  let t ← instantiateMVars (← g.getType)
  if J.grd then
    if ← lastLeaf J g then return true
    if wantsTruth t then return false      -- nothing else looks into such tables
    let st ← saveState
    if ← J.timed "bounds of the input" <| boundsLeaf J g then return true
    st.restore
  let g0 := g
  if wantsTruth t && !J.grd then
    let st ← saveState
    try if ← J.timed "truth" <| truthLeaf J g then return true
    catch e => J.log m!"truth: {e.toMessageData}"
    st.restore
  if wantsFlat t then
    let st ← saveState
    try if ← J.timed "flat" <| flatLeaf J g then return true
    catch e => J.log m!"flat: {e.toMessageData}"
    st.restore
  -- conditions of the path as arithmetic
  let some g ← J.timed "normalize" <| normalize g true (fun d => d.userName.eraseMacroScopes == `hpc) | return true
  let some g ← J.timed "simpHyps" <| simpHyps J g (fun d _ => return d.userName.eraseMacroScopes == `hpc) normLemmas #[] | return true
  let (c, ps) ← simpCtx J (#[``Bool.and_eq_true, ``beq_iff_eq]) (J.unf.filter fun n => n.getString! == "contract" || n.getString! == "post")
  let (r, _) ← J.timed "simpTarget" <| simpTarget g c ps
  let some g := r | return true
  -- a path that cannot be taken
  if ← J.timed "exfalso" <| tryTac g (← `(tactic| (exfalso; bv_omega))) then return true
  -- a condition on the address of a region may contradict its place
  let addr ← g.withContext do
    let l ← getLCtx
    let isPs (e : Expr) : Bool := match e with | .fvar f => (l.find? f).any fun d => d.userName.eraseMacroScopes == `ps | _ => false
    return l.foldl (init := false) fun a d => a || (d.userName.eraseMacroScopes == `hpc && (d.type.find? isPs).isSome)
  if addr then
    let st ← saveState
    if ← J.timed "address" <| placeAbsurd J g then return true
    st.restore
  let some g ← J.timed "condNorm" <| condNorm J g | return true
  let g ← instAll g
  g.withContext do
  let st ← saveState
  if (← IO.getEnv "W2L_GOALS").isSome then g.withContext <| J.log m!"leaf: {g}"
  if ← J.timed "splitGoal" <| splitGoal J g 12 then return true
  st.restore
  if ← absurdT J g then return true
  st.restore
  unless J.grd do return ← lastLeaf J g0
  return false

/-! ### one case: run, kernel check, leaves -/

structure Case where
  L : Lay
  tree : Tree Out
  gs : Expr
  xs : Array Expr
  bs : Array (Nat → Expr)

theorem ne_of_rel32 (x y : Nat) (h : b2n (I32.rel .eq (.ofNat 32 x) (.ofNat 32 y)) = 0) : x % 4294967296 ≠ y % 4294967296 := by
  rw [b2n_eq, r32_eq, decide_eq_false_iff_not] at h; exact h
theorem ne_of_rel32' (x y : Nat) (h : b2n (I32.rel .eq (.ofNat 32 x) (.ofNat 32 y)) = 0) : y % 4294967296 ≠ x % 4294967296 := (ne_of_rel32 x y h).symm
theorem ne_of_rel32n (x y : Nat) (h : ¬ b2n (I32.rel .ne (.ofNat 32 x) (.ofNat 32 y)) = 0) : x % 4294967296 ≠ y % 4294967296 := by
  rw [b2n_ne', r32_ne, Bool.not_eq_true', decide_eq_false_iff_not] at h; exact h
theorem ne_of_rel32n' (x y : Nat) (h : ¬ b2n (I32.rel .ne (.ofNat 32 x) (.ofNat 32 y)) = 0) : y % 4294967296 ≠ x % 4294967296 := (ne_of_rel32n x y h).symm
/-- a condition of the path that compares two words: whether it says that they are equal, and the words -/
def relOf? (t : Expr) : Option (Bool × Expr × Expr) := do
  let (neg, t) := match t.getAppFnArgs with | (``Not, #[p]) => (true, p) | _ => (false, t)
  let some (_, l, z) := t.eq? | none
  unless lit? z == some 0 do none
  let (``b2n, #[r]) := l.getAppFnArgs | none
  let (``I32.rel, #[op, x, y]) := r.getAppFnArgs | none
  let (``BitVec.ofNat, #[_, x]) := x.getAppFnArgs | none
  let (``BitVec.ofNat, #[_, y]) := y.getAppFnArgs | none
  if op.isConstOf ``IRelOp.eq then return (neg, x, y)
  if op.isConstOf ``IRelOp.ne then return (!neg, x, y)
  none
theorem lo_step {e v : Nat} (h : v ≤ e) (hn : v ≠ e) : v + 1 ≤ e := Nat.lt_of_le_of_ne h hn
theorem lo_hi {e n : Nat} (h : n + 1 ≤ e) (h' : e ≤ n) : False := by omega

/-- every value of a number is excluded by a condition of the path -/
def allExcluded (g : MVarId) : MetaM Bool := g.withContext do
  let mut vals : Array (Expr × Array (Nat × Expr)) := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let some (false, x, y) := relOf? d.type | continue
    let ng := d.type.isAppOf ``Not
    let some (v, e, n) := (match lit? x, lit? y with | some v, _ => some (v, y, if ng then ``ne_of_rel32n else ``ne_of_rel32) | _, some v => some (v, x, if ng then ``ne_of_rel32n' else ``ne_of_rel32') | _, _ => none) | continue
    if v ≥ 4294967296 then continue
    let pf := mkApp3 (mkConst n) x y d.toExpr
    match vals.findIdx? (·.1 == e) with
    | some i => vals := vals.modify i fun (e, a) => (e, a.push (v, pf))
    | none => vals := vals.push (e, #[(v, pf)])
  for (e, ps) in vals do
    if ps.size < 20 then continue
    let E ← mkAppM ``HMod.hMod #[e, mkNatLit 4294967296]
    let top := ps.foldl (fun m (v, _) => max m v) 0
    -- facts about the input alone
    let quick (p : Expr) : MetaM (Option Expr) := do
      let fs := (collectFVars {} e).fvarSet
      let m ← mkFreshExprSyntheticOpaqueMVar p
      let mut out := #[]
      for d in ← getLCtx do
        if d.isImplementationDetail then continue
        if ← isProp d.type then
          if d.userName.eraseMacroScopes == `hpc || d.userName.eraseMacroScopes == `hpf || !(d.type.find? fun | .fvar f => fs.contains f | _ => false).isSome then out := out.push d.fvarId
      if ← tryTac (← m.mvarId!.tryClearMany out) (← `(tactic| first | omega | bv_omega)) then return some (← instantiateMVars m) else return none
    let mut h? : Option (Nat × Expr) := none
    for n in [top, top + 1, 255] do
      if h?.isNone then if let some h ← quick (← mkAppM ``LE.le #[E, mkNatLit n]) then h? := some (n, h)
    let some (n, hh) := h? | continue
    let mut lo := mkApp (mkConst ``Nat.zero_le) E
    let mut ok := true
    let mut miss := 0
    for v in List.range (n+1) do
      let hn? ← (match ps.find? (·.1 == v) with
        | some (_, h) => return some h
        | none => if miss < 4 then quick (mkApp3 (mkConst ``Ne [1]) (mkConst ``Nat) (mkNatLit v) E) else return none)
      if (ps.find? (·.1 == v)).isNone then miss := miss + 1
      let some hn := hn? | ok := false; break
      lo := mkApp4 (mkConst ``lo_step) E (mkNatLit v) lo hn
    if ok then
      g.assign (mkApp4 (mkConst ``lo_hi) E (mkNatLit n) lo hh)
      return true
  return false

/-- a path that cannot be taken: by its last condition alone, or by all that is known -/
def absurdP (J : Job) (g : MVarId) : MetaM Bool := do
  let st ← saveState
  if ← J.timed "allExcluded" <| allExcluded g then return true
  st.restore
  try
    if ← J.timed "lastAbsurd" <| lastAbsurd J g then return true
    if ← J.timed "address" <| placeAbsurd J g then return true
  catch e => J.log m!"last condition: {e.toMessageData}"
  st.restore
  J.timed "absurdT" <| absurdT J g

partial def proveLeaves (J : Job) (rhoE Q : Expr) (ev : T → Expr) (tb : T → Expr) (xsE rsE : Expr) (tails : Array (Option Expr))
    (known : Array (Expr × Bool × Expr)) : Tree Out → MetaM (Expr × Expr)
  | .br t l r => do
    let E := ev t
    let eq0 := mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) E (mkNatLit 0)
    let ne0 := mkApp (mkConst ``Not) eq0
    let ob (e : Expr) := mkApp4 (mkConst ``Obl) (mkConst ``Out) rhoE Q e
    -- a condition whose other side is impossible follows from the hypotheses: it is of no news
    let side (ty : Expr) (v : Bool) (t : Tree Out) : MetaM (Expr × Expr) := do
      let nm := if (if v then r else l) matches .dead | .bad 12 _ then `hpf else `hpc
      match known.find? (·.1 == E) with
      | some (_, v', h') =>
        if v == v' then
          -- the condition is known already
          let (e, p) ← proveLeaves J rhoE Q ev tb xsE rsE tails known t
          return (e, .lam `hdup ty p .default)
        else
          -- the opposite is known
          let e := treeE t
          let f := if v then mkApp (.bvar 0) h' else mkApp h' (.bvar 0)
          return (e, .lam `h ty (mkApp2 (mkConst ``False.elim [0]) (ob e) f) .default)
      | none => withLocalDeclD (if t matches .dead then `hpc else nm) ty fun h => do
        let (e, p) ← proveLeaves J rhoE Q ev tb xsE rsE tails (known.push (E, v, h)) t
        return (e, ← mkLambdaFVars #[h] (← instantiateMVars p))
    -- the condition of a table read first: without it the values that are read mean nothing
    let first? ← if r matches .bad 12 _ then some <$> side eq0 false r else pure none
    let (l', p1) ← side ne0 true l
    let (r', p2) ← match first? with | some x => pure x | none => side eq0 false r
    let a := mkForall `h .default ne0 (ob l')
    let b := mkForall `h .default eq0 (ob r')
    return (mkApp4 (mkConst ``Tree.br) (mkConst ``Out) (toExpr t) l' r', mkApp4 (mkConst ``And.intro) a b p1 p2)
  | .done o => do
    let bv64 := mkApp (mkConst ``BitVec) (mkNatLit 64)
    let rE ← match J.ret, o.res with
      | none, [] => pure (mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit 0))
      | some 64, [.i64 t] => pure (mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (ev t))
      | some w, [.i32 t] => do
        let e := ev t
        let m ← mkAppM ``HMod.hMod #[e, mkNatLit (2 ^ w)]
        pure (mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) m)
      | _, _ => throwError "result shape"
    let outs := (o.regs.toArray.zipIdx).map fun (ts, k) =>
      let l := listE b8T (ts.map tb)
      match tails.getD k none with
      | none => l
      | some t => mkApp6 (mkConst ``HAppend.hAppend [0,0,0]) (mkConst ``Bs) (mkConst ``Bs) (mkConst ``Bs)
          (mkApp2 (mkConst ``instHAppendOfAppend [0]) (mkConst ``Bs) (mkApp (mkConst ``List.instAppend [0]) b8T)) l t
    let outE := listE (mkConst ``Bs) outs.toList
    let G := mkBTrue ((mkApp4 J.post xsE rsE rE outE).headBeta)
    let g ← mkFreshExprSyntheticOpaqueMVar G
    let mut drop := (← getLCtx).foldl (init := #[]) fun a d => if d.userName.eraseMacroScopes == `hpf then a.push d.fvarId else a
    -- after `x = k` the other values that `x` does not have are of no news
    let pcs := (← getLCtx).foldl (init := #[]) fun a d => if d.userName.eraseMacroScopes == `hpc then a.push d else a
    if pcs.size > 24 then
      for d in pcs do
        let some (true, _, _) := relOf? d.type | continue
        let A ← atomsOf d.type
        unless A.size == 1 do continue
        for d' in pcs do
          if d'.fvarId != d.fvarId && (relOf? d'.type matches some (false, _, _)) && !drop.contains d'.fvarId then
            if (← atomsOf d'.type) == A then drop := drop.push d'.fvarId
    let forced := drop
    let ok ← (do
      if J.closed then
        let some (_, lhs, _) := G.eq? | return false
        unless J.unchecked || (← kdefeq lhs (mkConst ``Bool.true)) do
          throwError "the outcome of the run does not break the postcondition, or the kernel cannot compute the postcondition on it"
        g.mvarId!.assign eqReflB
        return true
      if forced.isEmpty then return ← leaf J g.mvarId!
      let st ← saveState
      if ← (try leaf J (← g.mvarId!.tryClearMany forced) catch _ => return false) then return true
      st.restore
      let mut g' := g.mvarId!
      for f in forced do g' ← g'.rename f `hpc
      leaf J g')
    unless ok do throwError "leaf open: {(← instantiateMVars (← g.mvarId!.getType))}"
    let pf ← instantiateMVars g
    let oE := mkApp2 (mkConst ``Tree.done) (mkConst ``Out) (toExpr o)
    let pred := Q.beta #[toExpr o]
    let .app (.app (.const ``Exists _) _) p := pred | throwError "Q"
    let body := p.beta #[rE]
    let #[a, b] := body.getAppArgs | throwError "Q2"
    let h1 := mkApp2 (mkConst ``Eq.refl [1]) (mkApp (mkConst ``Option [0]) bv64) (mkApp2 (mkConst ``Option.some [0]) bv64 rE)
    return (oE, mkApp4 (mkConst ``Exists.intro [1]) bv64 p rE (mkApp4 (mkConst ``And.intro) a b h1 pf))
  | .bad n t => do
    let g ← mkFreshExprSyntheticOpaqueMVar (mkConst ``False)
    unless ← (do if n == 12 then if ← guardAbsurd J g.mvarId! then return true
                 absurdP J g.mvarId!) do throwError "path not excluded (code {n}, {repr t}): {g.mvarId!}"
    return (treeE (.bad n t), ← instantiateMVars g)
  | .dead => do
    let g ← mkFreshExprSyntheticOpaqueMVar (mkConst ``False)
    unless ← absurdP J g.mvarId! do throwError "path not excluded: {g.mvarId!}"
    return (mkApp (mkConst ``Tree.dead) (mkConst ``Out), ← instantiateMVars g)

/-- prove `Res` for a goal whose scalars are variables or literals and whose regions are known -/
def finishPf (J : Job) (g : MVarId) (L : Lay) (tree : Tree Out) : MetaM Expr := J.timed "finish" <| g.withContext do
  if (← IO.getEnv "W2L_LOG").isSome then J.log m!"finish"

  let V ← view g
  let own := ranges (treeWr tree)
  J.own.modify (unionR · own)
  let i ← J.cnt.modifyGet fun n => (n, n+1)
  let nm (s : String) := J.name ++ Name.mkSimple s!"{s}_{i}"
  let bvals ← byteVals
  let mut gsL := #[]
  let mut bs : Array (Nat → Expr) := #[]
  let mut tails := #[]
  for r in V.rs do
    match ← rview r with
    | .fn b n tl =>
      let rest := match tl with
        | none => mkApp (mkConst ``Option.none [0]) (mkConst ``Bs)
        | some t => mkApp2 (mkConst ``Option.some [0]) (mkConst ``Bs) t
      gsL := gsL.push (mkApp3 (mkConst ``Rg.mk) (.fvar b) (mkNatLit n) rest)
      bs := bs.push fun i => mkApp (.fvar b) (mkNatLit i)
      tails := tails.push tl
    | .expl es =>
      let l := listE b8T es.toList
      gsL := gsL.push (mkApp3 (mkConst ``Rg.mk) (mkApp (mkConst ``nth8) l) (mkNatLit es.size) (mkApp (mkConst ``Option.none [0]) (mkConst ``Bs)))
      bs := bs.push fun i => es.getD i (b8 0)
      tails := tails.push none
    | .list l =>
      -- nothing is known or needed of this region: no first bytes, all rest
      let z := mkLambda `i .default (mkConst ``Nat) (b8 0)
      gsL := gsL.push (mkApp3 (mkConst ``Rg.mk) z (mkNatLit 0) (mkApp2 (mkConst ``Option.some [0]) (mkConst ``Bs) (.fvar l)))
      bs := bs.push fun _ => b8 0
      tails := tails.push (some (.fvar l))
  let bv64 := mkApp (mkConst ``BitVec) (mkNatLit 64)
  let xsE := listE bv64 V.xs.toList
  let gsE := listE (mkConst ``Rg) gsL.toList
  let rsE := listE (mkConst ``Bs) V.rs.toList
  let LE := mkAppN (mkConst ``Lay.mk) #[toExpr L.hb, toExpr L.lens, J.romE, toExpr L.fix, toExpr L.glo, toExpr L.tab, toExpr L.grd]
  let cfg := mkApp4 (mkConst ``Cfg.mk) J.mE LE (toExpr J.sel) (mkConst ``noFeas)
  let d := tree.dec
  let treeC ← addDefn (nm "tree") (mkApp (mkConst ``Tree) (mkConst ``Out)) (treeE tree)
  let runArgs := #[cfg, toExpr J.pk, toExpr J.fuel, toExpr J.f, toExpr d]
  let runE := mkAppN (mkConst ``runF) runArgs
  let runT ← J.timed "kernel run" <| addThm (nm "run") (mkBTrue (mkApp2 (mkConst ``Tree.same) runE treeC)) eqReflB
  let hrun := mkApp6 (mkConst ``Eq.trans [1]) (mkApp (mkConst ``Tree) (mkConst ``Out)) (mkAppN (mkConst ``runC) runArgs) runE treeC
    (mkAppN (mkConst ``runC_eq) runArgs) (mkApp3 (mkConst ``Tree.same_eq) runE treeC runT)
  -- typing of the scalars
  let mut hty := mkConst ``True.intro
  let ws := J.pk.filterMap fun | .sc w _ => some w | _ => none
  let mut j := V.xs.size
  let mut rest := mkConst ``True
  for w in ws.reverse do
    j := j - 1
    let x := V.xs[j]!
    let p ← mkAppM ``LT.lt #[mkApp2 (mkConst ``BitVec.toNat) (mkNatLit 64) x, mkNatLit (2 ^ w)]
    let gw ← mkFreshExprSyntheticOpaqueMVar p
    unless ← tryTac gw.mvarId! (← `(tactic| first | assumption | decide | omega)) do throwError "typing"
    hty := mkApp4 (mkConst ``And.intro) p rest (← instantiateMVars gw) hty
    rest := mkApp2 (mkConst ``And) p rest
  -- fixed values
  let mut hfix := mkApp2 (mkConst ``fix_nil) xsE gsE
  let mut fixE := toExpr ([] : List (Nat × Nat))
  let pT := mkApp2 (mkConst ``Prod [0,0]) (mkConst ``Nat) (mkConst ``Nat)
  for (i, x) in L.fix.reverse do
    let ob8 := mkApp (mkConst ``Option [0]) (mkConst ``Nat)
    let sx := mkApp2 (mkConst ``Option.some [0]) (mkConst ``Nat) (mkNatLit x)
    let mut h := mkApp2 (mkConst ``Eq.refl [1]) ob8 sx
    if i % 4 == 0 then
      let k := i / 4 % 8 - 1
      let off := i / 4 / 8
      if let .app (.fvar b) _ := bs[k]! off then
        if let some (_, _, _, e) := bvals.find? fun (b', o, _, _) => b' == b && o == off then
          let f := mkLambda `z .default b8T (mkApp2 (mkConst ``Option.some [0]) (mkConst ``Nat) (mkApp2 (mkConst ``BitVec.toNat) (mkNatLit 8) (.bvar 0)))
          h := mkApp6 (mkConst ``congrArg [1,1]) b8T ob8 (bs[k]! off) (b8 x) f e
    hfix := mkAppN (mkConst ``fix_cons) #[xsE, gsE, mkNatLit i, mkNatLit x, fixE, h, hfix]
    fixE := mkApp3 (mkConst ``List.cons [0]) pT (toExpr (i, x)) fixE
  -- obligations
  let psT := mkApp (mkConst ``List [0]) (mkApp (mkConst ``BitVec) (mkNatLit 32))
  let m0T := mkForall `a .default (mkConst ``Nat) (mkConst ``Nat)
  let hob ← withLocalDeclD `ps psT fun ps => withLocalDeclD `m0 m0T fun m0 => do
    let hpT ← withLocalDeclD `k (mkConst ``Nat) fun k => do
      let lt ← mkAppM ``LT.lt #[k, mkApp2 (mkConst ``List.length [0]) (mkConst ``Rg) gsE]
      let pk := mkApp2 (mkConst ``BitVec.toNat) (mkNatLit 32) (mkAppN (mkConst ``List.getD [0]) #[mkApp (mkConst ``BitVec) (mkNatLit 32), ps, k, mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 32) (mkNatLit 0)])
      let le ← mkAppM ``LE.le #[toExpr L.hb, pk]
      mkForallFVars #[k] (← mkArrow lt le)
    withLocalDeclD `hp hpT fun hp => do
      let rhoE := mkAppN (mkConst ``rho) #[xsE, gsE, ps, m0]
      let bv := mkApp (mkConst ``BitVec) (mkNatLit 64)
      let Q ← withLocalDeclD `o (mkConst ``Out) fun o => do
        let body ← withLocalDeclD `r bv fun r => do
          let a ← mkEq (mkApp3 (mkConst ``outRet) rhoE (toExpr J.ret) (mkApp (mkConst ``Out.res) o)) (← mkAppM ``Option.some #[r])
          let b := mkBTrue (mkApp4 J.post xsE (mkApp4 (mkConst ``List.map [0,0]) (mkConst ``Rg) (mkConst ``Bs) (mkConst ``Rg.l) gsE) r
            (mkApp4 (mkConst ``outRs) rhoE gsE gsE (mkApp (mkConst ``Out.regs) o)))
          mkLambdaFVars #[r] (mkApp2 (mkConst ``And) a b)
        mkLambdaFVars #[o] (mkApp2 (mkConst ``Exists [1]) bv body)
      let ev := evE V.xs (fun k i => (bs.getD k fun _ => b8 0) i) ps m0
      let (_, pf) ← proveLeaves J rhoE Q ev (tbE V.xs (fun k i => (bs.getD k fun _ => b8 0) i) ps m0) xsE rsE tails #[] tree
      mkLambdaFVars #[ps, m0, hp] (← instantiateMVars pf)
  let natT := mkConst ``Nat
  let pf := mkAppN (mkConst ``res_of_run) #[J.mE, toExpr J.f, toExpr J.hb, toExpr J.A, toExpr own, toExpr J.pk, toExpr J.ret, J.post, xsE, gsE, LE,
    toExpr J.sel, mkConst ``noFeas, toExpr J.fuel, toExpr d, treeC, hrun, eqReflB, eqReflB,
    mkApp2 (mkConst ``Eq.refl [1]) natT (toExpr J.hb), mkApp2 (mkConst ``Eq.refl [1]) (mkApp (mkConst ``List [0]) natT) (toExpr L.glo), J.romP, J.datP,
    mkApp2 (mkConst ``Eq.refl [1]) (mkApp (mkConst ``List [0]) natT) (toExpr L.lens), hty, hfix, hob]
  let stmt := mkAppN (mkConst ``Res) #[J.mE, toExpr J.f, toExpr J.hb, toExpr J.A, toExpr own, toExpr J.pk, toExpr J.ret, J.post, xsE, rsE]
  -- a theorem of its own for the kernel
  let pf ← instantiateMVars pf
  let fvs := (collectFVars (collectFVars {} pf) stmt).fvarIds
  let lctx ← getLCtx
  let mut need : FVarIdSet := {}
  let mut todo := fvs.toList
  while true do
    match todo with
    | [] => break
    | f :: r =>
      todo := r
      unless need.contains f do
        need := need.insert f
        let some d := lctx.find? f | throwError "a variable left its scope: in the statement {(collectFVars {} stmt).fvarSet.contains f}, xs {(collectFVars {} xsE).fvarSet.contains f}, {(collectFVars {} hty).fvarSet.contains f} {(collectFVars {} hfix).fvarSet.contains f} {(collectFVars {} hob).fvarSet.contains f} {f.name} {toString ((hob.find? fun e => e.isApp && (e.appArg! == .fvar f || e.appFn! == .fvar f)).getD (mkNatLit 0))}"
        todo := (collectFVars {} d.type).fvarIds.toList ++ todo
  let ord := (lctx.foldl (init := #[]) fun a d => if need.contains d.fvarId then a.push d.toExpr else a)
  let T' ← mkForallFVars ord stmt
  let P' ← mkLambdaFVars ord pf
  let c ← J.timed "kernel case" <| addThm (nm "case") T' P'
  return mkAppN (mkConst ``Res.mono) #[J.mE, toExpr J.f, toExpr J.hb, toExpr J.A, toExpr own, V.own, toExpr J.pk, toExpr J.ret, J.post, xsE, rsE, eqReflB, mkAppN c ord]
/-- as `finishPf`, and forget what was needed on the way: hundreds of cases would fill the memory -/
def finish (J : Job) (g : MVarId) (L : Lay) (tree : Tree Out) : MetaM Unit := do
  let mctx ← getMCtx
  let pf ← finishPf J g L tree
  setMCtx mctx
  modify fun s => { s with cache := {} }
  g.assign pf

/-! ### splitting into cases -/

/-- nodes of a term as a tree, up to a limit -/
partial def T.nodes (lim : Nat) (t : T) (n : Nat := 0) : Nat :=
  if n ≥ lim then n else
  match t with
  | .c _ | .v _ _ => n + 1
  | .o32 _ a b | .o64 _ a b | .r32 _ a b | .r64 _ a b | .cat a b => b.nodes lim (a.nodes lim (n+1))
  | .u32 _ a | .u64 _ a | .sx _ _ a | .by8 _ a | .tr a | .rd a _ => a.nodes lim (n+1)
  | .ite q a b => b.nodes lim (a.nodes lim (q.nodes lim (n+1)))
/-- the largest condition of a run, in nodes, up to a limit -/
partial def Tree.nodes {α : Type} (lim : Nat) : Tree α → Nat
  | .br t l r => max (t.nodes lim) (max (l.nodes lim) (r.nodes lim))
  | .bad _ t => t.nodes lim
  | _ => 0

inductive Want
  | scalar (j : Nat)
  | byte (k off : Nat)
  | region (k : Nat)
  deriving Repr, BEq

/-- which input made the executor stop -/
def wants (fixed : Nat → Bool) (n : Nat) (t : T) : List Want :=
  let vs := (vars t).map (·.2)
  let r := vs.filterMap fun i => if fixed i then none else match i % 4 with
    | 1 => some (.scalar (i / 4))
    | 0 => if i / 4 % 8 == 0 then none else some (.byte (i / 4 % 8 - 1) (i / 4 / 8))
    | _ => none
  if r.isEmpty && n == 2 then vs.filterMap fun i => if i % 4 == 2 then some (.region (i / 4)) else none else r

/-- the scalars on which the code branches -/
def condScalars (t : Tree Out) : List Nat := (go t []).eraseDups
where go : Tree Out → List Nat → List Nat
  | .br q l r, a => go l (go r ((vars q).filterMap (fun (_, i) => if i % 4 == 1 then some (i / 4) else none) ++ a))
  | _, a => a

/-- the scalars that the code tests against zero -/
def zeroScalars (t : Tree Out) : List Nat := (go t []).eraseDups
where
  one : T → Option Nat
    | .v _ i => if i % 4 == 1 then some (i / 4) else none
    | .r32 .eq a (.c 0) | .r32 .ne a (.c 0) | .r64 .eq a (.c 0) | .r64 .ne a (.c 0) => one a
    | _ => none
  go : Tree Out → List Nat → List Nat
  | .br q l r, a => (one q).toList ++ go l (go r a)
  | _, a => a

/-- a bound that `omega` can prove -/
def boundOf (e : Expr) (hint : Option Nat) : MetaM (Option (Nat × Expr)) := do
  let try1 (n : Nat) : MetaM (Option (Nat × Expr)) := do
    let p ← mkAppM ``LE.le #[e, mkNatLit n]
    let g ← mkFreshExprSyntheticOpaqueMVar p
    if ← tryTac g.mvarId! (← `(tactic| omega)) then return some (n, ← instantiateMVars g) else return none
  if let some n := hint then if n ≤ 400 then if let some r ← try1 n then return some r
  for n in [0, 1, 3, 7, 8, 15, 16, 31, 35, 36, 48, 63, 64, 100, 112, 128, 200, 255, 256, 300] do
    if let some r ← try1 n then return some r
  return none

/-- the numbers up to 512 in the hypotheses, from above -/
def litsOf : MetaM (List Nat) := do
  let mut r : Array Nat := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    if ← isProp t then
      let mut todo := [t]
      for _ in [0:400] do
        match todo with
        | [] => break
        | e :: q =>
          todo := q
          if let some n := lit? e then
            if n ≤ 512 && n > 0 && !r.contains n then r := r.push n
          else if let .app f x := e then todo := f :: x :: todo
  return (r.qsort (· > ·)).toList

/-- `omega`, and `bv_omega` if a disjunction may hide an equation between words -/
def byOmegaB (p : Expr) : MetaM (Option Expr) := do
  if let some r ← byOmega p then return some r
  for d in ← getLCtx do
    if !d.isImplementationDetail then
      if (← isProp d.type) && !d.type.isForall && ((← instantiateMVars d.type).find? fun e => e.isConstOf ``Or).isSome then
        let m ← mkFreshExprSyntheticOpaqueMVar p
        if ← tryTac m.mvarId! (← `(tactic| bv_omega)) then return some (← instantiateMVars m) else return none
  return none
/-- do the hypotheses contradict each other? -/
def absurdQ (J : Job) (g : MVarId) : MetaM Bool := J.timed "absurdQ" <| g.withContext do
  if ← tryTac g (← `(tactic| (exfalso; omega))) then return true
  for d in ← getLCtx do
    if !d.isImplementationDetail then
      if (← isProp d.type) && !d.type.isForall && ((← instantiateMVars d.type).find? fun e => e.isConstOf ``Or).isSome then
        return ← tryTac g (← `(tactic| (exfalso; bv_omega)))
  return false

/-- the first input of `t` for which `p` says something -/
partial def T.findVar {β : Type} (p : Nat → Option β) : T → Option β
  | .c _ => none
  | .v _ i => p i
  | .o32 _ a b | .o64 _ a b | .r32 _ a b | .r64 _ a b | .cat a b => findVar p a <|> findVar p b
  | .u32 _ a | .u64 _ a | .sx _ _ a | .by8 _ a | .tr a | .rd a _ => findVar p a
  | .ite q a b => findVar p q <|> findVar p a <|> findVar p b
/-- does the run depend on a start value that the theorem does not assume?  `some (some i)`: on global
    `i`; `some none`: on the data segments -/
partial def needOf (spans : List (Nat × Nat)) (A : Assume) (glo : List SV) : Tree Out → Option (Option Nat)
  | .br q l r => T.findVar p q <|> needOf spans A glo l <|> needOf spans A glo r
  | .bad _ t => T.findVar p t
  | .dead => none
  | .done o => o.res.findSome? sv <|> o.regs.findSome? (·.findSome? (T.findVar p)) <|>
      ((o.glo.zip glo).zipIdx.findSome? fun ((a, b), i) => if svSame [a] [b] || A.glo.contains i then none else some (some i))
where
  sv : SV → Option (Option Nat)
    | .i32 t | .i64 t => T.findVar p t
    | _ => none
  p (i : Nat) : Option (Option Nat) :=
    if i % 4 != 0 || i / 4 % 8 != 0 then none else
    let a := i / 4 / 8
    if a ≥ 8589934592 then some (some (a - 8589934592))
    else if !A.dat && spans.any (fun (s, n) => s ≤ a && a < s + n) then some none else none
/-- does a term depend on an initial byte of a data segment? -/
def onData (spans : List (Nat × Nat)) (t : T) : Bool := ((vars t).any fun (_, i) =>
  i % 4 == 0 && i / 4 % 8 == 0 && spans.any fun (s, n) => s ≤ i / 4 / 8 && i / 4 / 8 < s + n)
partial def ends : Tree Out → Option (List String)
  | .br _ l r => do return ((← ends l) ++ (← ends r)).eraseDups
  | .dead => some []
  | .bad _ _ => none
  | .done o => some [toString (repr o)]
/-- The bytes of the data segments may choose the way, but every way that they choose ends in the same outcomes: whatever they are, the
    postcondition is the same question. -/
partial def steersOnlyP (on : T → Bool) : Tree Out → Bool
  | .br q l r => (!on q || l matches .dead || r matches .dead || (match ends l, ends r with
      | some a, some b => a.all b.contains && b.all a.contains
      | _, _ => false)) && steersOnlyP on l && steersOnlyP on r
  | .dead => true
  | .bad _ t => !on t
  | .done o => !(o.res.any fun | .i32 t | .i64 t | .f32 t | .f64 t => on t) && !o.regs.any (·.any on)
def steersOnly (spans : List (Nat × Nat)) (t : Tree Out) : Bool := steersOnlyP (onData spans) t
/-- does a term hold a value read from a constant table? -/
partial def onTable : T → Bool
  | .rd _ _ => true
  | .c _ | .v _ _ => false
  | .o32 _ a b | .o64 _ a b | .r32 _ a b | .r64 _ a b | .cat a b => onTable a || onTable b
  | .u32 _ a | .u64 _ a | .sx _ _ a | .by8 _ a | .tr a => onTable a
  | .ite q a b => onTable q || onTable a || onTable b

/-- does an end of the run hold a value read from a constant table?  Asked before `steersOnlyP`, which prints the ends to compare them: a large
    table is a number that takes minutes to print. -/
partial def endsHoldTable : Tree Out → Bool
  | .br _ l r => endsHoldTable l || endsHoldTable r
  | .dead => false
  | .bad _ t => onTable t
  | .done o => (o.res ++ o.glo).any (fun | .i32 t | .i64 t | .f32 t | .f64 t => onTable t) || o.regs.any (·.any onTable)

/-- At most how many values of the input `i` lead to this value of `t`, as far as the bounds of `t` and its parts under the conditions `pc` say.
    `none`: the input does not occur.  Only a choice between two ways of proof depends on it. -/
partial def valuesAt (H : Hints) (pc : List (T × Bool)) (i : Nat) (t : T) : Option Nat :=
  let r := bnd H pc t
  let here := r.2 + 1 - r.1
  let least (l : List T) : Option Nat := (l.filterMap (valuesAt H pc i)).foldl (fun a n => some (match a with | some a => min a n | none => n)) none
  match t with
  | .c _ => none
  | .v _ j => if i == j then some here else none
  -- different inputs give different results
  | .tr a | .o32 .add a (.c _) | .o32 .sub a (.c _) | .o32 .xor a (.c _) => (valuesAt H pc i a).map (min here)
  | .o32 _ a b | .o64 _ a b | .r32 _ a b | .r64 _ a b | .cat a b => least [a, b]
  | .u32 _ a | .u64 _ a | .sx _ _ a | .by8 _ a | .rd a _ => valuesAt H pc i a
  | .ite q a b => least [q, a, b]
/-- the largest number of values of the input `i` with which the run comes to one of the table reads that have a condition (`Lay.tabG`) -/
partial def valuesOfReads (H : Hints) (i : Nat) (t : Tree Out) (pc : List (T × Bool) := []) : Nat :=
  match t with
  | .br q l r =>
    let pc' := (q, true) :: pc
    let here := match q, r with
      | .r32 .leU x _, .bad 12 _ => (valuesAt H pc' i x).getD 0
      | _, _ => 0
    max here (max (valuesOfReads H i l pc') (valuesOfReads H i r ((q, false) :: pc)))
  | _ => 0
/-- the numbers with which the code compares -/
partial def condConsts (t : Tree Out) : List Nat := (go t).eraseDups
where
  one : T → List Nat
    | .r32 _ a b | .r64 _ a b => (match a, b with | .c n, _ | _, .c n => [n] | _, _ => []) ++ one a ++ one b
    | .o32 _ a b | .o64 _ a b => one a ++ one b
    | .tr a | .u32 _ a | .u64 _ a => one a
    | _ => []
  go : Tree Out → List Nat
    | .br q l r => one q ++ go l ++ go r
    | _ => []
/-- the first condition on data segments that changes how the run ends, for the log -/
partial def blame (spans : List (Nat × Nat)) : Tree Out → Option String
  | .br q l r =>
    let e (t : Tree Out) := (ends t).getD ["(stops: " ++ toString (repr t.bads) ++ ")"]
    if onData spans q && !steersOnly spans (.br q l r) && steersOnly spans l && steersOnly spans r then
      some s!"{repr q}\n only left: {((e l).filter (!(e r).contains ·)).take 2}\n only right: {((e r).filter (!(e l).contains ·)).take 2}"
    else blame spans l <|> blame spans r
  | .bad n t => if onData spans t then some s!"stops {n} at {repr t}" else none
  | .done o => if steersOnly spans (.done o) then none else some "the outcome has data in it"
  | .dead => none
/-- as `checkNeed`, for the globals alone -/
def checkNeedG (J : Job) (t : Tree Out) : MetaM Unit := do
  if let some (some i) := needOf J.spans { J.A with dat := true } (gloOf J.A.glo J.m) t then
    J.need.set (some (some i))
    throwError "needs a start value: {i}"
def checkNeed (J : Job) (t : Tree Out) : MetaM Unit := do
  if let some n := needOf J.spans J.A (gloOf J.A.glo J.m) t then
    J.need.set (some n)
    throwError "needs a start value: {n}"

mutual
/-- cases `e = n`, …, `e = 0`; `k` proves the goal in each -/
partial def casesDown (J : Job) (g : MVarId) (e : Expr) (n : Nat) (h : Expr) (k : MVarId → FVarId → Nat → MetaM Unit) : MetaM Unit := g.withContext do
  -- slow cases: at this pace a third of the time there is would be gone at the end of this split, and the check of the proof comes after that
  let now ← IO.monoMsNow
  let (t0, n0) := J.split.getD (now, n)
  let J := { J with split := some (t0, n0) }
  let done := n0 - n
  if done ≥ 8 && now - t0 > 15000 && t0 - J.start + (now - t0) / done * (n0 + 1) > (J.tmax - J.start) / 3 then J.tryWhole "slow cases" 120
  let P ← instantiateMVars (← g.getType)
  let eqn (v : Nat) := mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) e (mkNatLit v)
  let one (v : Nat) : MetaM Expr := do
    let m ← mkFreshExprSyntheticOpaqueMVar (mkForall `hv .default (eqn v) P)
    let (f, g') ← m.mvarId!.intro `hv
    k g' f v
    instantiateMVars m
  match n with
  | 0 => g.assign (mkApp4 (mkConst ``le_zero) P e h (← one 0))
  | n+1 =>
    let h1 ← one (n+1)
    let leT ← mkAppM ``LE.le #[e, mkNatLit n]
    let m ← mkFreshExprSyntheticOpaqueMVar (mkForall `hle .default leT P)
    let (f, g') ← m.mvarId!.intro `hle
    casesDown J g' e n (.fvar f) k
    g.assign (mkApp6 (mkConst ``le_step) P e (mkNatLit n) h h1 (← instantiateMVars m))

partial def solve (J : Job) (g : MVarId) (depth : Nat) (rem : List Want) : MetaM Unit := g.withContext do
  if (← IO.monoMsNow) > J.tmax then throwError "time limit"
  Core.checkSystem "contract"
  -- a region known to be empty
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    if let some (_, a, b) := (← instantiateMVars d.type).eq? then
      if a.isFVar && b.isAppOf ``List.nil then
        if let some g' ← safe (some <$> subst g d.fvarId) then return ← solve J g' depth rem
  let V ← view g
  let mut F ← J.timed "facts" facts
  let ta ← IO.monoMsNow
  -- a scalar whose value follows from several hypotheses
  for (x, j) in V.xs.zipIdx do
    if let .fvar f := x then
      let b := F.get (.sc f)
      let mut one := b.hi == some b.lo
      if !one then
        let mut dis := false
        for d in ← getLCtx do
          if !d.isImplementationDetail && d.type.containsFVar f then
            if (d.type.find? fun e => e.isConstOf ``Or).isSome || d.type.isArrow then dis := true
        if dis then
          let e := mkApp2 (mkConst ``BitVec.toNat) (mkNatLit 64) x
          let g0 ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``LE.le #[e, mkNatLit b.lo])
          let st ← saveState
          if ← tryTac g0.mvarId! (← `(tactic| first | omega | bv_omega)) then
            let g' ← g.assert `hz (← mkAppM ``LE.le #[e, mkNatLit b.lo]) (← instantiateMVars g0)
            let (_, g') ← g'.intro1
            return ← solve J g' depth rem
          st.restore
      if one then
        return ← splitVar J g x 64 F depth rem (.scalar j)
  -- lower bounds of lengths that follow from several hypotheses
  let lits ← litsOf
  for r in V.rs do
    if let .fvar l := r then
      let lo := (F.get (.len l)).lo
      let len := mkApp2 (mkConst ``List.length [0]) b8T (.fvar l)
      for n in lits do
        if n ≤ lo then break
        if (← byOmegaB (← mkAppM ``LE.le #[mkNatLit n, len])).isSome then
          F := F.upd (.len l) n none
          break
      -- and what lies above the literals
      let hi := ((F.get (.len l)).hi).getD 512
      let mut step := 8
      while step > 0 do
        let n := (F.get (.len l)).lo + step
        if n ≤ hi && (← byOmegaB (← mkAppM ``LE.le #[mkNatLit n, len])).isSome then F := F.upd (.len l) n none
        else step := step / 2
  -- commit regions of known length
  for r in V.rs do
    if let .fvar l := r then
      let b := F.get (.len l)
      if b.hi == some b.lo then
        return ← commit J g l b.lo true depth rem
  let bvals ← byteVals
  let tb ← IO.monoMsNow
  J.tms.modify fun m => m.insert "bounds" (((m.getD "bounds" (0, 0)).1 + 1), (m.getD "bounds" (0, 0)).2 + (tb - ta))
  let mut lens := #[]
  let mut fix := []
  let mut rng := []
  for (x, j) in V.xs.zipIdx do
    if let some n := bvLit? x then fix := (svar j, n) :: fix
    if let .fvar f := x then
      let b := F.get (.sc f)
      rng := (svar j, b.lo, b.hi.getD (2^64)) :: rng
  for (r, k) in V.rs.zipIdx do
    match ← rview r with
    | .list l => lens := lens.push (F.get (.len l)).lo
    | .expl es =>
      lens := lens.push es.size
      for (y, i) in es.zipIdx do
        if let some n := bvLit? y then fix := (bvar (k+1) i, n) :: fix
        if let .fvar f := y then
          let b := F.get (.sc f)
          rng := (bvar (k+1) i, b.lo, b.hi.getD 255) :: rng
    | .fn b n _ =>
      lens := lens.push n
      for (b', i, x, _) in bvals do if b' == b then fix := (bvar (k+1) i, x) :: fix
      for (key, bd) in F do
        if let .byte b' i := key then if b' == b then rng := (bvar (k+1) i, bd.lo, bd.hi.getD 255) :: rng
  let L : Lay := ⟨J.hb, lens.toList, if J.A.dat then J.rom else [], fix, J.A.glo, false, false⟩
  -- the splits are chosen with the data segments as in the file, also when the theorem does not assume them
  let L0 := L
  let L := if J.A.dat then L else { L with rom := J.rom }
  let runL (L : Lay) (n : Nat) := runC ⟨J.m, L, J.sel, feas { rng := rng, maxBr := n }⟩ J.pk J.fuel J.f (.auto 0 [])
  let gaveUp (t : Tree Out) : Bool := t.bads.any (·.1 == 9)
  -- more and more two-sided branches on a path, as long as the tree stays small
  let width ← IO.mkRef J.maxBr      -- the two-sided branches on a path that the last search allowed
  let isFix i := (look fix i).isSome
  let vals (w : Want) : Nat := match w with
    | .scalar j => match V.xs[j]? with | some (.fvar f) => ((F.get (.sc f)).hi).getD (2^64) | _ => 0
    | .byte _ _ => 255
    | .region _ => 0
  let search (L : Lay) : MetaM (Tree Out) := J.timed "search" do
    let run (n : Nat) : Tree Out := runL L n
    let mut t := run 4
    let mut last := 4
    checkNeed J t
    -- the size of the conditions with fewer branches, to see how they grow
    let mut small := if gaveUp t then (2, Nat.log2 ((run 2).nodes manyNodes)) else (0, 0)
    for n in [7, 10, 13, 16, 20, 25, 32, J.maxBr] do
      if !gaveUp t then break
      let size := Nat.log2 (t.nodes manyNodes)
      if size + (size - small.2) * (n - last) / (last - small.1) ≥ Nat.log2 manyNodes then J.tryRounds "terms that grow with every round" 60
      small := (last, size)
      let t' := run n
      if t'.leaves > 200 then break
      t := t'; last := n
    -- a loop that waits for a number: one more branch and one more leaf for each round, if the number has so few values that the loop can end
    let few := t.bads.any fun (n, q) => n == 9 && (wants isFix n q).any fun w => vals w ≤ 320
    if gaveUp t && few && last == J.maxBr && t.leaves ≤ 80 then
      let mut a := J.maxBr
      let mut q := (run (a - 4)).leaves
      for n in [48, 80, 160, 320] do
        -- so far one leaf for each round?
        if t.leaves > q + 8 && t.leaves > q + (n - a) then break
        let t' := run n
        q := t.leaves; a := n
        t := t'; last := n
        if !gaveUp t then break
    checkNeed J t
    width.set last
    if t.leaves == 0 then J.log "no path"
    return t
  let tree ← search L
  -- an address that depends on an input with many values: is it an index into a constant table?
  let addrs (t : Tree Out) : List T := (t.bads.filter (·.1 == 2)).map (·.2)
  let (L, tree) ← (do
    let wide := (addrs tree).filter fun t => (wants isFix 2 t).any fun w => vals w > 32
    if wide.isEmpty then return (L, tree)
    let L' := { L with tab := true, rom := J.rom }
    let t' ← search L'
    if (addrs t').length ≥ (addrs tree).length then return (L, tree)
    unless J.A.dat do
      J.need.set (some none)
      throwError "needs a start value: the data segments, for a table"
    J.log m!"constant table at an unknown index"
    return (L', t'))
  if (← IO.getEnv "W2L_LOG").isSome then J.log m!"tree leaves {tree.leaves} bad {(tree.bads.map (·.1)).eraseDups} fixed {fix.length}"
  let bads := tree.bads.filter fun (n, _) => !(n == 1 || n == 4 || n == 11)      -- 1: no value left on this path
  let ws := (bads.flatMap fun (n, t) => wants isFix n t).filter fun w => !rem.contains w
  -- where the search gave up: the input with the fewest values first
  let ws := if gaveUp tree then (ws.toArray.qsort fun a b => vals a < vals b).toList else ws
  -- before many cases on one input: a scalar with a handful of values on which the code branches
  if let w :: _ := ws then
    let many := match w with | .region k => (match V.rs[k]! with | .fvar l => ((F.get (.len l)).hi).getD 512 | _ => 0) | w => vals w
    if many > 32 then
      let mut c : List (Nat × Nat) := []
      for j in condScalars tree do
        if let some (.fvar f) := V.xs[j]? then
          if let some h := (F.get (.sc f)).hi then
            if h ≤ 8 && !rem.contains (.scalar j) then c := (h, j) :: c
      if let some (_, j) := (c.toArray.qsort fun a b => a.1 < b.1)[0]? then
        return ← splitVar J g V.xs[j]! 64 F depth rem (.scalar j)
      -- or one that the code tests against zero
      for j in zeroScalars tree do
        if let some (.fvar f) := V.xs[j]? then
          if (F.get (.sc f)).lo == 0 && (F.get (.sc f)).hi != some 0 && !rem.contains (.scalar j) && w != .scalar j then
            return ← zeroSplit J g (.fvar f) depth rem
  -- an input with too many values for cases, in the address of a constant table: is the index bounded by the path or by the entries of another table?
  if let w :: _ := ws then
    if !J.noGrd && vals w > manyCases && bads.any (·.1 == 2) then
      let L' := { L with tab := true, grd := true, rom := J.rom }
      let t' ← search L'
      if t'.bads.all fun (n, _) => n == 1 || n == 4 || n == 11 || n == 12 then
        -- few values come to the tables, or the theorem may hold whatever is in them: the cases first
        let few ← (do
          for (x, j) in V.xs.zipIdx do
            if let .fvar f := x then
              if valuesOfReads { rng := rng } (svar j) t' > manyCases then
                -- a bound that several hypotheses give together
                let e := mkApp2 (mkConst ``BitVec.toNat) (mkNatLit 64) x
                if (← byOmegaB (← mkAppM ``LE.le #[e, mkNatLit ((F.get (.sc f)).lo + manyCases)])).isNone then return false
          return true)
        let first ← if few || J.A.dat then pure few else if !endsHoldTable t' && steersOnlyP onTable t' then pure true else do
          let .scalar j := w | pure true
          let b := match V.xs[j]! with | .fvar f => F.get (.sc f) | _ => {}
          let cs := [b.lo, b.lo + 1] ++ (condConsts t').flatMap fun c => [c - 1, c, c + 1, c / 2]
          let cs := (cs.filter fun c => b.lo ≤ c && (match b.hi with | some h => decide (c ≤ h) | none => true)).eraseDups
          pure !(← oneNeeds J g V.xs[j]! (cs.take 16) depth rem)
        if first then
          J.log m!"tables: the cases first (few values: {few})"
          let st ← saveState
          let own ← J.own.get
          try return ← solve { J with noGrd := true } g depth rem
          catch e =>
            if (← J.need.get).isSome || (← e.toMessageData.toString) == wholeMsg || (← IO.monoMsNow) > J.tmax then throw e
            J.log m!"tables: no proof by cases: {e.toMessageData}"
            st.restore
            J.own.set own
        unless J.A.dat do
          J.need.set (some none)
          throwError "needs a start value: the data segments, for a table"
        J.log m!"constant tables under conditions of the path: {t'.leaves} leaves"
        let st ← saveState
        try return ← finish { J with grd := true } g L' t'
        catch e =>
          J.log m!"tables: {e.toMessageData}"
          if first then throw e
          st.restore
  match ws with
  | [] =>
    -- no input to split on: whatever is bad must be impossible
    for r in V.rs do
      if let .fvar l := r then
        let lo := (F.get (.len l)).lo
        if lo > 0 then return ← commit J g l lo false depth rem
    -- every end of this tree is a case, too
    discard <| J.more tree.leaves
    if J.A.dat || L0.rom == L.rom then return ← finish J g L tree
    -- now for any contents of the data segments: a run that ends in the same way whatever they are does not need them
    let mut any := runL L0 (← width.get)
    for more in [5, 10, 20, 40] do
      if !gaveUp any || any.leaves > 400 then break
      any := runL L0 ((← width.get) + more)
    J.log m!"any contents of the data segments: leaves {any.leaves}, only steer: {steersOnly J.spans any}"
    if (← IO.getEnv "W2L_LOG").isSome then if let some b := blame J.spans any then J.log m!"data changes the end: {b}"
    if gaveUp any || any.leaves > 400 || !steersOnly J.spans any then
      J.need.set (some none)
      throwError "needs a start value: the data segments"
    checkNeedG J any
    try finish J g L0 any
    catch e =>
      -- with the premise it may still go; but a trial that ran out of its time has shown nothing
      if (← J.need.get).isNone && !(J.trial && (← IO.monoMsNow) > J.tmax) then J.need.set (some none)
      throw e
  | w :: _ =>
    if depth == 0 then throwError "too many splits"
    J.log m!"split {repr ws.eraseDups} (bad {bads.length}, leaves {tree.leaves})"
    match w with
    | .scalar j => splitVar J g V.xs[j]! 64 F depth rem w
    | .byte k off =>
      match ← rview V.rs[k]! with
      | .expl es => splitVar J g (es.getD off (b8 0)) 8 F depth rem w
      | .fn b _ _ => splitVar J g (.app (.fvar b) (mkNatLit off)) 8 F depth rem w
      | .list l => needLen J g V F l (condScalars tree) depth rem w
    | .region k => match V.rs[k]! with
      | .fvar l => needLen J g V F l (condScalars tree) depth rem w
      | _ =>
        -- the region has a known length: a scalar on which the code branches is left
        let cs := (condScalars tree).filter fun j => (match V.xs[j]? with | some x => x.isFVar | none => false) && !rem.contains (.scalar j)
        -- two ranges of one scalar, one after the other
        for d in ← getLCtx do
          if d.isImplementationDetail then continue
          let t ← instantiateMVars d.type
          if t.isAppOf ``Or then
            let fs := (collectFVars {} t).fvarIds
            if fs.size == 1 && cs.any fun j => V.xs[j]! == .fvar fs[0]! then
              for s in ← g.cases d.fvarId do
                unless ← absurdQ J s.mvarId do solve J s.mvarId (depth-1) rem
              return
        -- the one with the fewest values first
        let hi (j : Nat) : Nat := match V.xs[j]! with | .fvar f => ((F.get (.sc f)).hi).getD (2^64) | _ => 0
        if let some j := (cs.toArray.qsort fun a b => hi a < hi b)[0]? then
          return ← splitVar J g V.xs[j]! 64 F depth rem (.scalar j)
        throwError "region {k} is too short: {repr bads}, {lens}, ranges {rng}, fixed {fix}"

/-- Is there a case `x = v` among these that cannot be proved without the start values of the data segments?  Then the proof by cases for any
    data fails as well, and there is no need to try all of it.  Each case is tried as `casesDown` would; the proofs are not kept.  A case that
    runs out of the time for the trials is no answer, as if it had not been tried. -/
partial def oneNeeds (J : Job) (g : MVarId) (x : Expr) (vs : List Nat) (depth : Nat) (rem : List Want) : MetaM Bool := g.withContext do
  let J := { J with noGrd := true, trial := true, whole := fun _ => return false, tried := none, tmax := min J.tmax ((← IO.monoMsNow) + 10000) }
  for v in vs do
    if (← IO.monoMsNow) > J.tmax then
      J.log "trial cases: out of time, no answer"
      return false
    let st ← saveState
    let own ← J.own.get
    let e := mkApp2 (mkConst ``BitVec.toNat) (mkNatLit 64) x
    let m ← mkFreshExprSyntheticOpaqueMVar (mkForall `hv .default (mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) e (mkNatLit v)) (← instantiateMVars (← g.getType)))
    let (f, g') ← m.mvarId!.intro `hv
    try fixScalar J g' x f depth rem catch _ => pure ()
    st.restore
    J.own.set own
    if (← J.need.get).isSome then
      J.log m!"the case {v} needs the data segments"
      return true
  return false

/-- the scalar `x` has the value that `f` says -/
partial def fixScalar (J : Job) (g : MVarId) (x : Expr) (f : FVarId) (depth : Nat) (rem : List Want) : MetaM Unit := g.withContext do
  let h ← mkAppM ``bv_of_nat #[.fvar f]
  let g ← g.assert `hx (← inferType h) h
  let (f', g) ← g.intro1
  let g ← g.clear f
  let deps ← g.withContext do
    return (← getLCtx).foldl (init := #[]) fun a d => if d.isImplementationDetail || d.fvarId == f' then a else if d.type.containsFVar x.fvarId! then a.push d.userName else a
  let g ← subst g f'
  let some g ← simpHyps J g (fun d _ => return deps.contains d.userName) #[] J.unf | return
  if ← absurdQ J g then return
  solve J g (depth-1) rem

/-- the two cases `x = 0` and `x ≠ 0` -/
partial def zeroSplit (J : Job) (g : MVarId) (x : Expr) (depth : Nat) (rem : List Want) : MetaM Unit := g.withContext do
  let e := mkApp2 (mkConst ``BitVec.toNat) (mkNatLit 64) x
  let P ← instantiateMVars (← g.getType)
  let eq0 := mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) e (mkNatLit 0)
  let g1 ← mkFreshExprSyntheticOpaqueMVar (mkForall `hv .default eq0 P)
  let g2 ← mkFreshExprSyntheticOpaqueMVar (mkForall `hnz .default (mkApp (mkConst ``Not) eq0) P)
  let (f, g1') ← g1.mvarId!.intro `hv
  fixScalar J g1' x f depth rem
  let (_, g2') ← g2.mvarId!.intro `hnz
  solve J g2' (depth-1) rem
  g.assign (mkApp5 (mkConst ``dite [0]) P eq0 (mkApp2 (mkConst ``instDecidableEqNat) e (mkNatLit 0)) (← instantiateMVars g1) (← instantiateMVars g2))

/-- the length of region `l` matters: split on what determines it -/
partial def needLen (J : Job) (g : MVarId) (V : View) (F : Facts) (l : FVarId) (cs : List Nat) (depth : Nat) (rem : List Want) (w : Want) : MetaM Unit := g.withContext do
  let len := mkApp2 (mkConst ``List.length [0]) b8T (.fvar l)
  -- before many lengths: flags that the code tests against zero, since the length may not matter then
  if ((F.get (.len l)).hi).getD 512 > 32 then
    for (x, j) in V.xs.zipIdx do
      if let .fvar fx := x then
        if cs.contains j && !rem.contains (.scalar j) && (F.get (.sc fx)).lo == 0 && (F.get (.sc fx)).hi != some 0 then
          return ← zeroSplit J g x depth rem
  -- a scalar with few values that bounds the length, directly or through another scalar
  let mut hs := #[]
  for d in ← getLCtx do
    if !d.isImplementationDetail then
      let t ← instantiateMVars d.type
      if (← isProp t) && !t.isForall then hs := hs.push t
  let mut link : Array Expr := #[len]
  for _ in [0:2] do
    let old := link
    for t in hs do
      if old.any fun x => (t.find? (· == x)).isSome then
        for x in V.xs do if x.isFVar && (t.containsFVar x.fvarId!) && !link.contains x then link := link.push x
    -- one on which the code branches
    for (x, j) in V.xs.zipIdx do
      if x.isFVar && link.contains x && cs.contains j && !rem.contains (.scalar j) then
        return ← splitVar J g x 64 F depth rem (.scalar j)
  let mut best : Option (Nat × Expr × Nat) := none
  for (x, j) in V.xs.zipIdx do
    if x.isFVar && link.contains x && !rem.contains (.scalar j) then
      if let some h := (F.get (.sc x.fvarId!)).hi then
        if h ≤ 64 && (match best with | some (h', _) => decide (h < h') | none => true) then best := some (h, x, j)
  if let some (_, x, j) := best then
    return ← splitVar J g x 64 F depth rem (.scalar j)
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    if let some (_, a, b) := (← instantiateMVars d.type).eq? then
      if a == len || b == len then
        let e := if a == len then b else a
        for (x, j) in V.xs.zipIdx do
          if x.isFVar && e.containsFVar x.fvarId! && !rem.contains (.scalar j) then
            return ← splitVar J g x 64 F depth rem (.scalar j)
  let some (n, h) ← boundOf len (F.get (.len l)).hi | throwError "no bound for the length of a region: {g}"
  let J ← J.more (n + 1 - (F.get (.len l)).lo)
  casesDown J g len n h fun g f v => do
    let some g ← simpHyps J g (fun d t => return d.fvarId != f && t.containsFVar l) #[] J.unf | return
    if ← absurdQ J g then return
    solve J g (depth-1) rem

partial def splitVar (J : Job) (g : MVarId) (x : Expr) (w : Nat) (F : Facts) (depth : Nat) (rem : List Want) (wt : Want) : MetaM Unit := g.withContext do
  let e := mkApp2 (mkConst ``BitVec.toNat) (mkNatLit w) x
  let hint := match x with
    | .fvar f => (F.get (.sc f)).hi
    | .app (.fvar b) i => ((lit? i).bind fun i => (F.get (.byte b i)).hi)
    | _ => none
  let hint := if w == 8 then some ((hint.getD 255)) else hint
  -- the facts leave one value, however large: put it in
  if let .fvar fx := x then
    let b := F.get (.sc fx)
    if b.hi == some b.lo then
      let p := mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) e (mkNatLit b.lo)
      if let some h ← byOmegaB p then
        let (f, g) ← (← g.assert `hv p h).intro1
        return ← fixScalar J g x f depth rem
  -- a scalar in one of two ranges, by a fact about it alone: one range after the other, before any value
  if let .fvar fx := x then
    if hint.getD (2^64) > 32 then
      for d in ← getLCtx do
        if d.isImplementationDetail then continue
        let t ← instantiateMVars d.type
        if t.isAppOf ``Or && (collectFVars {} t).fvarIds == #[fx] then
          J.log m!"two ranges of {x}"
          for s in ← g.cases d.fvarId do
            unless ← absurdQ J s.mvarId do solve J s.mvarId (depth-1) rem
          return
  let step (J : Job) (g : MVarId) (f : FVarId) (_ : Nat) : MetaM Unit := g.withContext do
    if x.isFVar then fixScalar J g x f depth rem
    else
      let h ← mkAppM ``bv_of_nat #[.fvar f]
      let g ← g.assert `hb (← inferType h) h
      let (f', g) ← g.intro1
      let g ← g.clear f
      -- use the value in the other hypotheses
      let ids ← g.withContext do
        return (← getLCtx).foldl (init := #[]) fun a d => if d.isImplementationDetail || d.fvarId == f' then a else if (d.type.find? (· == x)).isSome then a.push d.fvarId else a
      let g' ← g.withContext do
        let (c, ps) ← simpCtx J #[] #[]
        let thms ← c.simpTheorems.addTheorem (.fvar f') (.fvar f')
        let (r, _) ← simpGoal g (c.setSimpTheorems thms) ps (simplifyTarget := false) (fvarIdsToSimp := ids)
        return r.map (·.2)
      let some g := g' | return
      let g ← splitAnds g
      if ← absurdQ J g then return
      solve J g (depth-1) rem
  let tight ← if w == 8 && hint.getD 0 > 64 then boundOf e none else pure none
  match ← (if tight.isSome then pure tight else boundOf e hint) with
  | some (n, h) =>
    let lo := match x with
      | .fvar f => (F.get (.sc f)).lo
      | .app (.fvar b) i => ((lit? i).map fun i => (F.get (.byte b i)).lo).getD 0
      | _ => 0
    let J ← J.more (n + 1 - lo)
    casesDown J g e n h (step J)
  | none =>
    -- small values one by one, the rest stays symbolic
    let mut B := 16
    for r in (← view g).rs do
      if let .fvar l := r then
        let b := F.get (.len l)
        let h ← (do
          if b.hi.isSome then return b.hi
          return (← boundOf (mkApp2 (mkConst ``List.length [0]) b8T (.fvar l)) none).map (·.1))
        if let some h := h then if h ≤ 300 then B := max B h
    -- `min x n` does not change above `n`
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      for q in [e, x] do
        if let some m := d.type.find? fun t => match t.getAppFnArgs with
            | (``Min.min, #[_, _, a, b]) => a == q && (lit? b).isSome
            | _ => false then
          if let some n := lit? m.appArg! then if n ≤ 300 then B := n
    let P ← instantiateMVars (← g.getType)
    let le ← mkAppM ``LE.le #[e, mkNatLit B]
    let g1 ← mkFreshExprSyntheticOpaqueMVar (mkForall `hle .default le P)
    let g2 ← mkFreshExprSyntheticOpaqueMVar (mkForall `hgt .default (mkApp (mkConst ``Not) le) P)
    let (f, g1') ← g1.mvarId!.intro `hle
    casesDown J g1' e B (.fvar f) (step J)
    let (_, g2') ← g2.mvarId!.intro `hgt
    let st ← saveState
    unless ← absurdQ J g2' do
      try solve J g2' (depth-1) (wt :: rem)
      catch err =>
        if (← J.need.get).isSome || (← err.toMessageData.toString) == wholeMsg then throw err
        -- the values at the upper end (small negative numbers)
        let top := match wt with | .scalar j => (J.pk.filterMap fun | .sc w _ => some w | _ => none).getD j 0 | _ => 0
        if top < 32 then throw err
        st.restore
        J.log m!"values at the upper end of {e}"
        tops g2' e ((List.range 16).map fun i => 2 ^ top - 1 - i) (step J)
    let dec ← mkAppM ``Nat.decLe #[e, mkNatLit B]
    g.assign (mkApp5 (mkConst ``dite [0]) P le dec (← instantiateMVars g1) (← instantiateMVars g2))
where
  tops (g : MVarId) (e : Expr) (vs : List Nat) (step : MVarId → FVarId → Nat → MetaM Unit) : MetaM Unit := g.withContext do
    match vs with
    | [] => solve J g (depth-1) (wt :: rem)
    | v :: vs =>
      let P ← instantiateMVars (← g.getType)
      let q := mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) e (mkNatLit v)
      let g1 ← mkFreshExprSyntheticOpaqueMVar (mkForall `hv .default q P)
      let g2 ← mkFreshExprSyntheticOpaqueMVar (mkForall `hne .default (mkApp (mkConst ``Not) q) P)
      let (f, g1') ← g1.mvarId!.intro `hv
      step g1' f v
      let (_, g2') ← g2.mvarId!.intro `hne
      tops g2' e vs step
      g.assign (mkApp5 (mkConst ``dite [0]) P q (mkApp2 (mkConst ``instDecidableEqNat) e (mkNatLit v)) (← instantiateMVars g1) (← instantiateMVars g2))

/-- replace a list variable by its first `n` bytes (and the rest) -/
partial def commit (J : Job) (g : MVarId) (l : FVarId) (n : Nat) (exact : Bool) (depth : Nat) (rem : List Want) : MetaM Unit := g.withContext do
  let tc ← IO.monoMsNow
  let len := mkApp2 (mkConst ``List.length [0]) b8T (.fvar l)
  let p ← if exact then mkEq len (mkNatLit n) else mkAppM ``LE.le #[mkNatLit n, len]
  let h ← mkFreshExprSyntheticOpaqueMVar p
  unless ← tryTac h.mvarId! (← `(tactic| first | assumption | omega | bv_omega)) do throwError "length"
  let pf := mkApp3 (mkConst (if exact then ``rg_exact else ``rg_prefix)) (.fvar l) (mkNatLit n) (← instantiateMVars h)
  let g ← g.assert `hc (← inferType pf) pf
  let (f, g) ← g.intro1
  let #[s] ← g.cases f | throwError "cases"
  let mut g := s.mvarId
  let mut f := s.fields[1]!.fvarId!
  unless exact do
    let #[s'] ← g.cases f | throwError "cases"
    g := s'.mvarId
    f := s'.fields[1]!.fvarId!
  let deps ← g.withContext do
    return (← getLCtx).foldl (init := #[]) fun a d => if d.isImplementationDetail || d.fvarId == f then a else if d.type.containsFVar l then a.push d.userName else a
  g ← subst g f
  -- facts about all bytes, about the first zero
  let some g1 ← simpHyps J g (fun d t => return deps.contains d.userName && (t.find? fun e => e.isConstOf ``List.length).isSome) #[``length_ofF] #[] | return
  g := g1
  let mut done : Array Name := #[]
  let decls ← g.withContext do return (← getLCtx).foldl (init := #[]) fun a d => if d.isImplementationDetail then a else a.push d
  for d in decls do
    if deps.contains d.userName then
      let r ← g.withContext <| safe (do
        let h := d.toExpr
        for n in [``all_ofF, ``all_ofF'] do
          if let some r ← safe (some <$> mkAppM n #[h]) then return some #[r]
        if let some (_, a, _) := (← instantiateMVars d.type).eq? then
          if a.isAppOf ``List.idxOf then
            let h1 ← mkAppM ``idx_ofF0 #[h]
            let t := (← instantiateMVars d.type).eq?.get!.2.2
            let hk ← mkDecideProof (← mkAppM ``LT.lt #[t, mkNatLit n])
            return some #[h1, ← mkAppM ``idx_ofF1 #[h, hk]]
        return none)
      if let some rs := r then
        for r in rs do
          let t ← g.withContext do instantiateMVars (← inferType r)
          let t ← g.withContext <| Core.betaReduce t
          let (_, g') ← (← g.assert `hall t r).intro1P
          g := g'
        g ← g.tryClear d.fvarId
        done := done.push d.userName
  let some g' ← simpHyps J g (fun d t => return deps.contains d.userName && !done.contains d.userName && (t.find? fun e => e.isConstOf ``ofF).isSome) #[``length_ofF] (J.unf.push ``ofF) | return
  let td ← IO.monoMsNow
  J.tms.modify fun m => m.insert "commit" (((m.getD "commit" (0, 0)).1 + 1), (m.getD "commit" (0, 0)).2 + (td - tc))
  if ← absurdQ J g' then return
  solve J g' depth rem
end

/-! ### the command -/

/-- split `match`es on input lists that are left in the hypotheses -/
partial def splitMatches (J : Job) (g : MVarId) (k : MVarId → MetaM Unit) : MetaM Unit := g.withContext do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    unless ← isProp t do continue
    let env ← getEnv
    let hasM := (t.find? fun e => match e with | .const n _ => isMatcherCore env n | _ => false).isSome
    if hasM then
      if let some gs ← (safe (splitLocalDecl? g d.fvarId)) then
        for g' in gs do
          let g' ← substAll g'
          let some g' ← simpHyps J g' (fun _ _ => return true) #[] J.unf | continue
          let g' ← substAll g'
          splitMatches J g' k
        return
  k g

/-- the definitions of the contract -/
def defsOf (ns : Name) : MetaM (Array Name) := do
  let env ← getEnv
  let step (r : Array Name) (n : Name) (i : ConstantInfo) : Array Name :=
    if ns.isPrefixOf n && !n.isInternal && !(isMatcherCore env n) then
      match i with
      | .defnInfo _ => r.push n
      | _ => r
    else r
  let r := env.constants.map₁.fold step #[]
  return env.constants.map₂.foldl step r

/-- `none`, or what ended `x`: also an interruption, which `try` lets through -/
def ended (x : MetaM Unit) : MetaM (Option Exception) := fun c s cc ss => do
  match ← (x c s cc ss).toBaseIO with
  | .ok _ => return none
  | .error e => return some e
/-- the memory of this process in MB (Linux; elsewhere 0) -/
def residentMB : BaseIO Nat := do
  match ← (IO.FS.readFile "/proc/self/statm").toBaseIO with
  | .ok t => return ((t.splitOn " ")[1]?.bind String.toNat?).getD 0 * 4 / 1024
  | .error _ => return 0
/-- `x` with a limit of seconds and of memory: `(what ended it, whether that was the limit)` -/
def within (seconds mb : Nat) (x : MetaM Unit) : MetaM (Option Exception × Bool) := do
  let tk ← IO.CancelToken.new
  let over ← IO.mkRef false
  let stop := (← IO.monoMsNow) + seconds * 1000
  let _ ← BaseIO.asTask (prio := .dedicated) do
    repeat
      if ← over.get then break
      if (← IO.monoMsNow) > stop || (← residentMB) > mb then
        tk.set
        break
      IO.sleep 200
  let r ← ended (withTheReader Core.Context ({ · with cancelTk? := some tk }) x)
  over.set true
  return (r, ← tk.isSet)

/-- does the precondition of the contract use a recursive definition of its own?  Only such a one can bound the rounds of a loop that ends on its data. -/
def recursivePre (unf : Array Name) : MetaM Bool := do
  let some c := unf.find? fun n => n.getString! == "contract" | return false
  let some v := (← getConstInfo c).value? | return false
  let #[pre, _] := v.getAppArgs | return false
  let mut todo := pre.getUsedConstants
  let mut seen : NameSet := {}
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n || !unf.contains n then continue
    seen := seen.insert n
    if ← isRecursiveDefinition n then return true
    -- the equations, not the compiled value, name the definitions that it uses
    if let some v := (← getConstInfo n).value? then todo := todo ++ v.getUsedConstants
  return false

/-- `prove_contract T M f hb [params] ret C`: the function with index `f` of the lifted module `M`
    fulfils the contract `C.contract`; `hb` is the end of the module's own memory. -/
syntax (name := proveContract) "prove_contract " ident ident str num num term:max term:max ident (" +verbose")? (" +select")? : command

def parseTac (s : String) : MetaM (TSyntax `tactic) := do
  match Parser.runParserCategory (← getEnv) `tactic s with
  | .ok t => return ⟨t⟩
  | .error e => throwError "{e}\n{s}"

unsafe def runJob (t0 : Nat) (A : Assume) (need : IO.Ref (Option (Option Nat))) (T M C : Name) (file : String) (f hb : Nat) (pkS retS : Syntax) (verbose sel : Bool) : TermElabM Unit := do
  let pk ← Term.evalTerm (List PK) (toTypeExpr (List PK)) pkS
  let ret ← Term.evalTerm (Option Nat) (toTypeExpr (Option Nat)) retS
  let some m := decode ((← IO.FS.readBinFile file).toList.map (·.toNat)) | throwError "the file does not decode"
  let mE := mkConst (M ++ `module)
  let lbs := mkApp (mkConst ``List [0]) (mkConst ``Bs)
  let bv64 := mkApp (mkConst ``BitVec) (mkNatLit 64)
  let lx := mkApp (mkConst ``List [0]) bv64
  let sa := (fulfilledE M C [] f hb A [] pk ret).getAppArgs
  let pre := sa[9]!
  let post := sa[10]!
  let rom := romA A m
  let romT := toTypeExpr (List (Nat × Nat × Nat))
  let romE ← addDefn (T ++ `rom) romT (toExpr rom)
  let segs? ← if (m.datas.foldl (fun n d => n + d.bytes.length) 0) < bigData then pure none else
    (try segsOf M (some ((romOf m).map (·.2.2))) catch _ => pure none)
  let big? ← segs?.mapM fun segs => segFacts M segs romE none
  let romP ← addThm (T ++ `rom_eq) (mkApp3 (mkConst ``Eq [1]) romT romE (mkApp2 (mkConst ``romA) (toExpr A) mE)) <| match big?, A.dat with
    | some (h, _, _), true => mkApp4 (mkConst ``romA_true) (toExpr A.glo) mE romE h
    | _, _ => mkApp2 (mkConst ``Eq.refl [1]) romT romE
  let datStmt ← Term.elabTerm (← `(($(mkIdent (M ++ `module)).datas.all fun d => d.bytes.all fun x => Nat.blt x 256) = true)) none
  let datP ← addThm (T ++ `data_bytes) (← instantiateMVars datStmt) (match big? with | some (_, h, _) => h | none => eqReflB)
  let unf ← defsOf C
  env0Ref.set (← getEnv)
  Truth.envRef.set (← getEnv)
  let cnt ← IO.mkRef 0
  let notes ← IO.mkRef #[]
  let own ← IO.mkRef []
  let cache ← IO.mkRef {}
  let gen ← IO.mkRef {}
  let tms ← IO.mkRef {}
  let J : Job := { name := T, mE := mE, romE := romE, romP := romP, datP := datP, m := m, rom := romOf m, spans := romSpans m, f := f, hb := hb, A := A, need := need, pk := pk, ret := ret, post := post, sel := sel, unf := unf, cnt := cnt, own := own, tmax := t0 + (match (← IO.getEnv "W2L_TMAX") with | some s => s.toNat! | none => 280) * 1000, verbose := verbose, notes := notes, cache := cache, gen := gen, tms := tms }
  let pT := mkApp2 (mkConst ``Prod [0,0]) (mkConst ``Nat) (mkConst ``Nat)
  let ownM ← mkFreshExprMVar (mkApp (mkConst ``List [0]) pT)
  let resOf (xs rs : Expr) := mkAppN (mkConst ``Res) #[mE, toExpr f, toExpr hb, toExpr A, ownM, toExpr pk, toExpr ret, post, xs, rs]
  let mainT ← withLocalDeclD `xs lx fun xs => withLocalDeclD `rs lbs fun rs => do
    let ty := mkApp2 (mkConst ``Typed) (toExpr pk) xs
    let hp := mkBTrue ((mkApp2 pre xs rs).headBeta)
    withLocalDeclD `Ht ty fun Ht => withLocalDeclD `H hp fun H => do mkForallFVars #[xs, rs, Ht, H] (resOf xs rs)
  let main ← mkFreshExprSyntheticOpaqueMVar mainT
  -- explicit scalars and regions
  let us := ", ".intercalate (unf.toList.map toString)
  let bad := s!"first | exact Bool.noConfusion H | (exfalso; simp [{us}] at H; done) | (exfalso; simp only [{us}] at H; repeat' split at H; all_goals simp at H)"
  let mut scr := "(intro xs rs Ht H\n"
  let mut i := 0
  let mut k := 0
  for p in pk do
    match p with
    | .sc _ _ =>
      scr := scr ++ s!" obtain ⟨x{i}, xs, rfl, ht{i}, Ht⟩ := Wasm2Lean.Contract.typed_cons Ht\n"
      i := i + 1
    | .reg => scr := scr ++ " replace Ht := Wasm2Lean.Contract.typed_reg Ht\n"
  scr := scr ++ " obtain rfl := Wasm2Lean.Contract.typed_nil Ht\n clear Ht\n"
  for p in pk do
    if p matches .reg then
      scr := scr ++ s!" rcases rs with _ | ⟨l{k}, rs⟩\n · {bad}\n"
      k := k + 1
  scr := scr ++ " rcases rs with _ | ⟨l', rs⟩\n rotate_left\n · " ++ bad ++ ")"
  let gs ← runT main.mvarId! (← parseTac scr)
  let [g] := gs | throwError "start"
  let g ← g.withContext do
    let ids := (← getLCtx).foldl (init := #[]) fun a d => if d.type.isAppOf ``Typed then a.push d.fvarId else a
    ids.foldlM (init := g) fun g f => g.clear f
  let g0 := g
  let atStart ← (saveState : MetaM Meta.SavedState)
  let some g ← simpHyps J g (fun _ _ => return true) #[``Bool.and_eq_true, ``beq_iff_eq, ``decide_eq_true_eq] J.unf | throwError "the precondition is impossible"
  -- all lengths at once, loops by induction: only where the cases are too many or their proof has failed
  let loops (g : MVarId) (seconds : Nat := 300) : MetaM Bool := do
    let st ← saveState
    let own ← J.own.get
    let need ← IO.mkRef none
    let unf' := unf ++ (← #[`CC2Lean.le, `CC2Lean.bytes, `CC2Lean.slice, `CC2Lean.splice].filterM fun n => return (← getEnv).contains n)
    try
      let r ← J.timed "loops" <| Lp.run { M := mE, m := m, f := f, hb := hb, A := A, pk := pk, ret := ret, tmax := min J.tmax ((← IO.monoMsNow) + seconds * 1000), unf := unf' } g ownM need (fun s => J.log s)
      IO.println "proved for all lengths at once"
      J.own.set (if own.isEmpty then r else unionR own r)
      return true
    catch e =>
      J.log m!"no proof with loops: {e.toMessageData}"
      st.restore
      J.own.set own
      if let some i := (← need.get) then
        J.need.set (some i)
        throw e
      return false
  -- by rounds, on the goal as it was at the start: only where the search meets terms that grow with every round, or nothing else has worked
  let byRounds ← IO.mkRef none
  let triedR ← IO.mkRef false
  let rounds (seconds : Nat) : MetaM Bool := withTheReader Core.Context ({ · with cancelTk? := none }) do
    if ← triedR.get then return false
    triedR.set true
    let cur ← saveState
    let own ← J.own.get
    let need ← IO.mkRef none
    let unf' := unf ++ (← #[`CC2Lean.le, `CC2Lean.bytes, `CC2Lean.slice, `CC2Lean.splice].filterM fun n => return (← getEnv).contains n)
    try
      atStart.restore
      J.own.set []
      let g ← g0.withContext do
        let mut g := g0
        -- the precondition as it is, for the evaluation along the path
        for d in ← getLCtx do
          if d.userName == `H then g := (← (← g.assert `hk (mkApp (mkConst ``Lp.Kept) d.type) d.toExpr).intro1P).2
        return g
      let some g ← simpHyps J g (fun d _ => return !d.type.isAppOf ``Lp.Kept) #[``Bool.and_eq_true, ``beq_iff_eq, ``decide_eq_true_eq] J.unf | throwError "the precondition is impossible"
      let r ← J.timed "rounds" <| Lp.run { M := mE, m := m, f := f, hb := hb, A := A, pk := pk, ret := ret, tmax := min J.tmax ((← IO.monoMsNow) + seconds * 1000), unf := unf', rounds := true } g ownM need (fun s => J.log s)
      J.own.set r
      byRounds.set (some (← saveState))
      IO.println "proved by rounds"
      return true
    catch e =>
      J.log m!"no proof by rounds: {e.toMessageData}"
      cur.restore
      J.own.set own
      if let some i := (← need.get) then
        J.need.set (some i)
        throw e
      return false
  let walks ← recursivePre unf
  let mode ← IO.getEnv "W2L_LOOPS"       -- for debugging: `only` or `never`, or `rounds`
  -- the cases first
  let both (g : MVarId) : MetaM Unit := do
    let st ← saveState
    let own ← J.own.get
    let found ← IO.mkRef none
    let whole (seconds : Nat) : MetaM Bool := do
      let cur ← saveState
      let own' ← J.own.get
      st.restore
      J.own.set own
      if ← loops g seconds then
        found.set (some (← saveState))
        return true
      cur.restore
      J.own.set own'
      return false
    let tried ← IO.mkRef false
    let J := if mode == some "never" then J else { J with whole := whole, tried := some tried, rounds := if walks then rounds else fun _ => return false, start := t0 }
    try solve J g 12 []
    catch e =>
      if let some s := (← found.get) then s.restore; return
      if (← byRounds.get).isSome || (← J.need.get).isSome || (← IO.monoMsNow) > J.tmax then throw e
      try J.tryWhole "failed" 300
      catch _ =>
        if let some s := (← found.get) then s.restore; return
        if (← J.need.get).isSome then throw e
      if (← IO.monoMsNow) < J.tmax then J.tryRounds "failed" 200
      throw e
  try
    if mode == some "rounds" then throwError (if ← rounds 300 then wholeMsg else "no proof by rounds")
    splitMatches J g fun g => do
      if ← tryTac g (← `(tactic| (exfalso; omega))) then return
      if mode == some "only" then
        unless ← loops g do throwError "no proof with loops"
        return
      if !walks || mode.isSome then return ← both g
      -- rounds can help: the cases get a budget, then the rounds, and if these fail the cases all that is left
      let st ← saveState
      let own ← J.own.get
      let (r, cut) ← within 40 3000 (both g)
      let some e := r | return
      -- an interruption goes no further than this
      if (← byRounds.get).isSome then throwError wholeMsg
      if (← J.need.get).isSome then throwError "needs a start value"
      if !cut then throw e
      (st.restore : MetaM Unit)
      J.own.set own
      J.log "the cases have used their budget"
      if ← rounds 60 then throwError wholeMsg
      both g
  catch e =>
    if let some s := (← byRounds.get) then s.restore      -- it proves the statement itself, whatever the cases have done
    else
      IO.println s!"steps {(← tms.get).toList}"
      if verbose then for n in ← notes.get do IO.println s!"note {n}"
      throw e
  IO.println s!"steps {(← tms.get).toList}"
  if verbose then for n in ← notes.get do IO.println s!"note {n}"
  let own ← J.own.get
  -- all cases of the theorem share the list; a proof with loops has fixed it
  if ← ownM.mvarId!.isAssigned then
    unless (← instantiateMVars ownM) == toExpr own do throwError "the cases write to different places"
  else ownM.mvarId!.assign (toExpr own)
  let stmt := mkAppN (mkConst ``Holds) #[mE, toExpr f, toExpr hb, toExpr A, toExpr own, toExpr pk, toExpr ret, pre, post]
  let pf := mkAppN (mkConst ``holds_of_res) #[mE, toExpr f, toExpr hb, toExpr A, toExpr own, toExpr pk, toExpr ret, pre, post, eqReflB, main]
  let pf ← instantiateMVars pf
  if pf.hasMVar then throwError "open parts are left"
  discard <| addThm T stmt pf
  logInfo m!"proved {T}: {← J.cnt.get} cases, {(← IO.monoMsNow) - t0} ms before the kernel is done"

/-- `meet_contract T P M f hb [params] ret C "export"`: the premises of the contract theorem `P` can be met,
    by the input that the contract's own `witness` names; and `C.fulfilled`, the whole statement. -/
syntax (name := meetContract) "meet_contract " ident ident ident num num term:max term:max ident str : command
unsafe def runMeet (T P M C : Name) (f hb : Nat) (pkS retS : Syntax) (exp : String) : TermElabM Unit := do
  let ret ← Term.evalTerm (Option Nat) (toTypeExpr (Option Nat)) retS
  let some p := (← getEnv).find? P | throwError "{P} is not proved"
  let pa := p.type.getAppArgs      -- `Holds m f hb A own …`
  unless p.type.isAppOfArity ``Holds 9 do throwError "{P} is not proved"
  let pk ← Term.evalTerm (List PK) (toTypeExpr (List PK)) pkS
  let some (.thmInfo w) := (← getEnv).find? (C ++ `witness) | throwError "no witness"
  let bs := mkConst ``Bs
  let lx := mkApp (mkConst ``List [0]) (mkApp (mkConst ``BitVec) (mkNatLit 64))
  let lbs := mkApp (mkConst ``List [0]) bs
  -- the input in the proof of `∃ i, pre i = true`
  let rec val (n : Nat) (e : Expr) : MetaM Expr := do
    if n == 0 then throwError "the witness does not show its input"
    match e.consumeMData.getAppFnArgs with
    | (``Exists.intro, #[_, _, i, _]) => return i
    | _ => match e.consumeMData with
      | .letE _ _ v b _ => val (n-1) (b.instantiate1 v)
      | e => match e.getAppFn with
        | .const c ls => match (← getEnv).find? c with
          | some (.thmInfo t) => val (n-1) ((t.value.instantiateLevelParams t.levelParams ls).beta e.getAppArgs)
          | _ => throwError "the witness does not show its input"
        | .lam .. => val (n-1) e.headBeta
        | _ => throwError "the witness does not show its input"
  let i ← val 20 w.value
  let xs ← whnf (mkApp (mkConst `CC2Lean.In.scalars) i)
  let rs ← whnf (mkApp (mkConst `CC2Lean.In.regions) i)
  let pre := mkLambda `xs .default lx <| mkLambda `rs .default lbs <| mkApp2 (mkConst `CC2Lean.Contract.pre) (mkConst (C ++ `contract)) (mkApp2 (mkConst `CC2Lean.In.mk) (.bvar 1) (.bvar 0))
  let mE := mkConst (M ++ `module)
  -- the segments of large data have their theorems from `prove_contract`
  let hc? ← if ((← getEnv).find? (M ++ `segment_0)).isNone then pure none else (try
      let some segs ← segsOf M none | throwError "segments"
      let romE ← addDefn (T ++ `rom) (toTypeExpr (List (Nat × Nat × Nat))) (toExpr (← segs.mapM fun s => do
        let some o := (match Kernel.whnf (← getEnv) {} (mkApp2 (mkConst ``BitVec.toNat) (mkNatLit 32) s.o) with | .ok e => lit? e | .error _ => none) | throwError "address"
        return (o, s.len, s.V)))
      return (← segFacts M segs romE (some hb)).2.2
    catch _ => pure none)
  let hc ← addThm (T ++ `data_ok) (mkBTrue (mkApp2 (mkConst ``datChk) mE (mkNatLit hb))) (hc?.getD eqReflB)
  let stmt := mkApp5 (mkConst ``Meetable) mE (mkNatLit hb) pa[3]! (toExpr pk) pre
  let mt ← addThm T stmt (mkAppN (mkConst ``meetable) #[mE, mkNatLit hb, pa[3]!, toExpr pk, pre, hc, xs, rs, eqReflB])
  let name := exp.toUTF8.toList.map (·.toNat)
  let A ← evalExpr Assume (mkConst ``Assume) pa[3]!
  let own ← evalExpr (List (Nat × Nat)) (toTypeExpr (List (Nat × Nat))) pa[4]!
  let ty := fulfilledE M C name f hb A own pk ret
  let a := ty.getAppArgs
  discard <| addThm (C ++ `fulfilled) ty (mkAppN (mkConst ``fulfilled) (a ++ #[mkConst (M ++ `decode_eq),
    mkApp2 (mkConst ``Eq.refl [1]) (mkApp (mkConst ``Option [0]) (mkConst ``Nat)) (mkApp (mkConst ``Option.none [0]) (mkConst ``Nat)), eqReflB, mt, mkConst P]))
@[command_elab meetContract] unsafe def elabMeetContract : Command.CommandElab := fun stx => do
  match stx with
  | `(meet_contract $T $P $M $f $hb $pk $ret $C $e) => Command.liftTermElabM <| runMeet T.getId P.getId M.getId C.getId f.getNat hb.getNat pk ret e.getString
  | _ => throwUnsupportedSyntax

@[command_elab proveContract] unsafe def elabProveContract : Command.CommandElab := fun stx => do
  match stx with
  | `(prove_contract $T $M $file $f $hb $pk $ret $C $[+verbose%$v]? $[+select%$s]?) =>
    -- first for any start values; each value that the run turns out to need becomes an assumption
    let t0 ← IO.monoMsNow
    let mut A : Assume := ⟨[], false⟩
    let st ← get
    for _ in [0:20] do
      let need ← IO.mkRef none
      try
        -- `wasm2lean prove contract` has the kernel check every constant of the file in a second process, so this one need not
        let later := (← IO.getEnv "W2L_LATER").isSome
        Command.liftTermElabM <| withOptions (fun o => if later then debug.skipKernelTC.set o true else o) <| runJob t0 A need T.getId M.getId C.getId file.getString f.getNat hb.getNat pk ret v.isSome s.isSome
        logInfo m!"assumes the start values of globals {A.glo}, data segments: {A.dat}"
        return
      catch e =>
        match ← need.get with
        | none => throw e
        | some n =>
          set st
          A := match n with | some i => { A with glo := i :: A.glo } | none => { A with dat := true }
    throwError "too many globals"
  | _ => throwUnsupportedSyntax

end Wasm2Lean.Contract
