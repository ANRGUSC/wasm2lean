/-
  Wasm2Lean.Contract.LoopTac — proves `Res …` by one symbolic run in which loops are proved by induction.

  This is the second route of the contract prover (`Auto` calls it, see `Auto.loopFirst`).  The first route splits the inputs until every
  length is known and unrolls every loop.  Here lengths stay terms, and a loop is closed with `WI.loop` (`Loop.lean`):
  1. a trial run of the body from a state in which every assigned local is an unknown gives the growth of the locals, the places that are
     stored to and the conditions of the back edge; from these come the state at the head of iteration `i` and a bound for `i`;
  2. a second trial run from that state gives the bytes that iteration `i` stores;
  3. the body is then run for the proof.  Nothing of the trial runs is used but the guess; if it is wrong, the back edge does not close.
  Side conditions (no wrap, accesses inside the memory, places apart) go to `omega`.
-/
import Wasm2Lean.Contract.Loop
import Wasm2Lean.Contract.Arith
import Lean
open Lean Meta Elab
namespace Wasm2Lean.Contract.Lp

/-! ### small lemmas for the steps -/

theorem eq_mod {x a r M : Nat} (h : x = a) (h' : a = r % M) : x = r % M := h.trans h'
theorem self_mod {n : Nat} (x : BitVec n) : x.toNat = x.toNat % 2 ^ n := (Nat.mod_eq_of_lt x.isLt).symm
theorem self32 (x : BitVec 32) : x.toNat = x.toNat % 4294967296 := self_mod x
theorem self64 (x : BitVec 64) : x.toNat = x.toNat % 18446744073709551616 := self_mod x
theorem shl32_at {a b k p : Nat} (hb : b % 4294967296 % 32 = k) (hp : 2 ^ k = p) :
    (bin32 .shl (.ofNat 32 a) (.ofNat 32 b)).toNat = a * p % 4294967296 := by rw [b32_shl, hb, hp]
theorem shr32_at {a b k p : Nat} (hb : b % 4294967296 % 32 = k) (hp : 2 ^ k = p) :
    (bin32 .shrU (.ofNat 32 a) (.ofNat 32 b)).toNat = a % 4294967296 / p := by rw [b32_shrU, hb, hp]
theorem and32_at {a b k p : Nat} (hb : b % 4294967296 = 2 ^ k - 1) (hp : 2 ^ k = p) :
    (bin32 .and (.ofNat 32 a) (.ofNat 32 b)).toNat = a % 4294967296 % p := by rw [b32_and, hb, Nat.and_two_pow_sub_one_eq_mod, hp]
theorem pow_lt32 {k : Nat} (h : k < 32) : 2 ^ k < 4294967296 := Nat.pow_lt_pow_right (by decide) h
theorem rdB_cons {f : Nat → Nat} {a a' n x y v : Nat} (ha : a + 1 = a') (h1 : f a = x) (h2 : rdB f a' n = y) (hv : x + 256 * y = v) :
    rdB f a (n+1) = v := by subst ha; show f a + 256 * rdB f (a+1) n = v; rw [h1, h2, hv]
theorem at_reg {f g : Nat → Nat} {p n b d v : Nat} (h : ∀ i, i < n → f (p + i) = g i) (hb : b = p + d) (hd : d < n) (hv : g d = v) : f b = v := by
  rw [hb, h d hd, hv]
theorem goal_eq {Q : Rs → Prop} {r r' : Rs} (h : r = r') (hQ : Q r') : Q r := h ▸ hQ
theorem st_ok {s l g s' l' g' : List AV} {m m' : Nat → Nat} (h1 : s = s') (h2 : l = l') (h3 : g = g') (h4 : m = m') :
    (⟨s, l, g, m⟩ : St) = ⟨s', l', g', m'⟩ := by rw [h1, h2, h3, h4]
theorem cons_eq {x y : AV} {l r : List AV} (h1 : x = y) (h2 : l = r) : x :: l = y :: r := by rw [h1, h2]
theorem i32_eq {a b : Nat} (h : a = b) : AV.i32 a = .i32 b := by rw [h]
theorem i64_eq {a b : Nat} (h : a = b) : AV.i64 a = .i64 b := by rw [h]
theorem ups_congr {f f' : Nat → Nat} {a : Nat} {vs : List Nat} (h : f = f') : ups f a vs = ups f' a vs := by rw [h]
theorem fil_congr1 {f f' g : Nat → Nat} {b n : Nat} (h : f = f') : fil f b n g = fil f' b n g := by rw [h]
theorem fil_one {f g : Nat → Nat} {b n n' a v : Nat} (ha : a = b + n) (hn : n' = n + 1) (hv : v = g n) :
    ups (fil f b n g) a [v] = fil f b n' g :=
  fil_snoc ha (by rw [hn]; rfl) fun j hj => by
    have : j = 0 := by simp only [List.length_cons, List.length_nil] at hj; omega
    subst this; exact hv
theorem ups_over {f : Nat → Nat} {a : Nat} {vs ws : List Nat} (h : vs.length = ws.length) : ups (ups f a vs) a ws = ups f a ws := by
  funext x; unfold ups; rw [h]; by_cases c : a ≤ x ∧ x < a + ws.length
  · rw [if_pos c, if_pos c]
  · rw [if_neg c, if_neg c, if_neg c]
theorem byte_self {b : BitVec 8} {v : Nat} (h : v = b.toNat) : BitVec.ofNat 8 v = b := by rw [h, ofNat_self]
theorem lists_eq {a b : Bs} (hl : a.length = b.length) (h : ∀ i, i < a.length → a.getD i 0 = b.getD i 0) : a = b := by
  refine List.ext_getElem? fun i => ?_
  by_cases hi : i < a.length
  · have := h i hi
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (hl ▸ hi)] at this
    rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (hl ▸ hi)]; exact congrArg some this
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
theorem getD_app (a b : Bs) (i : Nat) : (a ++ b).getD i 0 = if i < a.length then a.getD i 0 else b.getD (i - a.length) 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append]; split <;> rfl
theorem getD_rep (n i : Nat) (x : BitVec 8) : (List.replicate n x).getD i 0 = if i < n then x else 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl
theorem getD_take (l : Bs) (n i : Nat) : (l.take n).getD i 0 = if i < n then l.getD i 0 else 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take]; split <;> rfl
theorem getD_drop (l : Bs) (n i : Nat) : (l.drop n).getD i 0 = l.getD (n + i) 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
theorem getD_cons (x : BitVec 8) (l : Bs) (i : Nat) : (x :: l).getD i 0 = if i = 0 then x else l.getD (i - 1) 0 := by
  cases i with
  | zero => rfl
  | succ i => simp
theorem getD_out {l : Bs} {i : Nat} (h : l.length ≤ i) : l.getD i 0 = 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]; rfl
/-- a region of known length afterwards, byte by byte -/
theorem outL_cons {f : Nat → Nat} {p n : Nat} {b : BitVec 8} {l : Bs} (h1 : BitVec.ofNat 8 (f p) = b) (h2 : outL f (p+1) n = l) :
    outL f p (n+1) = b :: l := by
  subst h1 h2
  refine List.ext_getElem? fun i => ?_
  unfold outL
  cases i with
  | zero => simp [List.getElem?_range]
  | succ i =>
    rw [List.getElem?_cons_succ, List.getElem?_map, List.getElem?_map]
    by_cases h : i < n
    · rw [List.getElem?_range h, List.getElem?_range (by omega)]
      simp only [Option.map_some]; congr 3; omega
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]; rfl
/-- a region of any length afterwards: a list of which length and bytes are known -/
theorem outL_any (f : Nat → Nat) (p n : Nat) : (outL f p n).length = n ∧ ∀ i, i < n → (outL f p n).getD i 0 = BitVec.ofNat 8 (f (p + i)) :=
  ⟨length_outL f p n, fun _ h => getD_outL h⟩

/-! ### numbers as linear forms -/

abbrev NatT : Expr := mkConst ``Nat
def M32 : Nat := 4294967296
def natE (n : Nat) : Expr := mkNatLit n
def addE (a b : Expr) : Expr := mkNatAdd a b
def modE (a : Expr) (m : Nat) : Expr := mkApp6 (mkConst ``HMod.hMod [0,0,0]) NatT NatT NatT (mkApp2 (mkConst ``instHMod [0]) NatT (mkConst ``Nat.instMod)) a (natE m)
def divE (a : Expr) (m : Nat) : Expr := mkApp6 (mkConst ``HDiv.hDiv [0,0,0]) NatT NatT NatT (mkApp2 (mkConst ``instHDiv [0]) NatT (mkConst ``Nat.instDiv)) a (natE m)
def eqE (a b : Expr) : Expr := mkApp3 (mkConst ``Eq [1]) NatT a b
def leE (a b : Expr) : Expr := mkNatLE a b
def ltE (a b : Expr) : Expr := mkNatLT a b
def orE (a b : Expr) : Expr := mkApp2 (mkConst ``Or) a b
def notE (a : Expr) : Expr := match a.getAppFnArgs with | (``Not, #[p]) => p | _ => mkApp (mkConst ``Not) a

def lit? (e : Expr) : Option Nat := e.nat? <|> e.rawNatLit?

/-- `c + Σ k · t` -/
structure Lin where
  c : Int := 0
  ts : Array (Expr × Int) := #[]
  deriving Inhabited
def Lin.scale (l : Lin) (k : Int) : Lin := if k == 0 then {} else ⟨l.c * k, l.ts.map fun (t, a) => (t, a * k)⟩
def Lin.add (l r : Lin) : Lin := Id.run do
  let mut ts := l.ts
  for (t, k) in r.ts do
    match ts.findIdx? (·.1 == t) with
    | some i => ts := ts.modify i fun (t, a) => (t, a + k)
    | none => ts := ts.push (t, k)
  return ⟨l.c + r.c, ts.filter (·.2 != 0)⟩
def Lin.sub (l r : Lin) : Lin := l.add (r.scale (-1))
def Lin.toE (l : Lin) : Expr :=
  let ts := l.ts.qsort fun a b => Expr.lt a.1 b.1
  let mul (t : Expr) (k : Nat) : Expr := if k == 1 then t else mkNatMul (natE k) t
  let side (xs : Array (Expr × Int)) (c : Nat) : Option Expr :=
    let s := xs.foldl (init := none) fun (a : Option Expr) (t, k) => some (match a with | none => mul t k.natAbs | some a => addE a (mul t k.natAbs))
    if c == 0 then s else some (match s with | none => natE c | some s => addE s (natE c))
  let p := (side (ts.filter (·.2 > 0)) l.c.toNat).getD (natE 0)
  match side (ts.filter (·.2 < 0)) (-l.c).toNat with
  | none => p
  | some n => mkNatSub p n
def Lin.const? (l : Lin) : Option Int := if l.ts.isEmpty then some l.c else none

mutual
/-- subtraction is read as if it never went below zero; whoever uses the result has it proved -/
partial def lin (e : Expr) : Lin :=
  if let some n := lit? e then ⟨n, #[]⟩ else
  match e with
  | .mdata _ e => lin e
  | _ => match e.getAppFnArgs with
    | (``HAdd.hAdd, #[_, _, _, _, a, b]) => (lin a).add (lin b)
    | (``HSub.hSub, #[_, _, _, _, a, b]) => (lin a).sub (lin b)
    | (``HMul.hMul, #[_, _, _, _, a, b]) => match (lin a).const?, (lin b).const? with
      | some k, _ => (lin b).scale k
      | _, some k => (lin a).scale k
      | _, _ => ⟨0, #[(atom e, 1)]⟩
    | (``Nat.succ, #[a]) => (lin a).add ⟨1, #[]⟩
    | _ => ⟨0, #[(atom e, 1)]⟩
/-- indices inside an atom in one form too -/
partial def atom (e : Expr) : Expr :=
  match e with
  | .app f a =>
    match e.getAppFnArgs with
    | (``HMod.hMod, #[t1, t2, t3, i, a, b]) | (``HDiv.hDiv, #[t1, t2, t3, i, a, b]) => mkApp6 e.getAppFn t1 t2 t3 i (cn a) (cn b)
    | (``HPow.hPow, #[t1, t2, t3, i, a, b]) => mkApp6 e.getAppFn t1 t2 t3 i a (cn b)
    | (``List.getD, #[t, l, i, d]) => mkApp4 e.getAppFn t l (cn i) d
    | _ => match f with
      | .fvar _ => .app f (match lit? a with | some n => natE n | none => match a.getAppFn with | .const n _ => (if n == ``HAdd.hAdd || n == ``HSub.hSub || n == ``HMul.hMul then cn a else a) | _ => a)
      | _ => .app (atom f) (atom a)
  | _ => e
/-- the normal form of a number -/
partial def cn (e : Expr) : Expr := (lin e).toE
end

/-! ### the run -/

/-- a region: address, length, bytes and the fact about its bytes at the start -/
structure Reg where
  addr : Expr
  len : Expr
  list : Expr
  bytes : Expr      -- proof of `∀ i, i < len → f0 (addr + i) = (list.getD i 0).toNat`
  deriving Inhabited

/-- an arrival at the head of the loop in a trial run -/
structure Back where
  loc : Array Expr
  glo : Array Expr
  mem : Expr
  hyps : Array Expr

structure Cx where
  M : Expr
  hb : Nat
  regs : Array Reg
  f0 : Expr
  sz : Expr
  tmax : Nat
  /-- side conditions are taken as true: first trial run only -/
  loose : Bool := false
  back : Option (IO.Ref (Array Back)) := none
  /-- hypotheses up to here are not conditions of the path of a trial run -/
  base : Nat := 0
  own : IO.Ref (Array (Nat × Nat))
  /-- frame conditions, proved when `own` is complete -/
  later : IO.Ref (Array (MVarId × Expr))
  /-- the obligation at a return, given `post` applied -/
  fin : MVarId → MetaM Unit
  used : IO.Ref Nat
  trials : IO.Ref Nat
  steps : IO.Ref Nat
  rounds : IO.Ref Nat
  need : IO.Ref (Option Nat)
  /-- the unknown start values of globals, by index -/
  gvars : Array (Expr × Nat)
  say : MessageData → MetaM Unit
abbrev L := ReaderT Cx MetaM

def sorryP (p : Expr) : MetaM Expr := mkSorry p true
/-- proof of a statement about numbers, if there is one -/
def try? (p : Expr) : L (Option Expr) := do
  if (← read).loose then return none
  byOmega p
/-- a side condition -/
def must (p : Expr) (what : String) : L Expr := do
  if (← read).loose then return ← sorryP p
  if let some h ← byOmega p then return h
  let lc := (← getLCtx).foldl (init := #[]) fun a d => if d.isImplementationDetail then a else a.push d.type
  let lc ← lc.filterM fun t => do isProp (← inferType t) <&> fun _ => !(t.isAppOf ``Start) && !t.isForall
  throwError "{what}: {p}\nfrom {lc.toList.take 40}"
/-- a candidate that may be wrong: in the first trial run the first candidate is taken -/
def may (p : Expr) : L (Option Expr) := do
  if (← read).loose then return some (← sorryP p)
  byOmega p

def tick : L Unit := do
  Core.checkSystem "loops"
  (← read).steps.modify (· + 1)
  if (← IO.monoMsNow) > (← read).tmax then throwError "time limit"

/-- Applies a theorem: arguments are given by name, the others are unified or come back by name. -/
def rule (g : MVarId) (thm : Name) (given : List (Name × Expr)) : MetaM (Name → MetaM MVarId) := g.withContext do
  let info ← getConstInfo thm
  let ls ← mkFreshLevelMVars info.levelParams.length
  let c := mkConst thm ls
  let (ms, bis, concl) ← forallMetaTelescope (info.type.instantiateLevelParams info.levelParams ls)
  let mut names := #[]
  for m in ms do names := names.push (← m.mvarId!.getDecl).userName
  let find (n : Name) : Option Nat := names.findIdx? (· == n)
  let pre := given.filter fun (n, _) => match find n with | some i => !(bis[i]! == .default && i > 0 && (n.toString.startsWith "h")) | none => false
  for (n, v) in pre do
    let some i := find n | throwError "{thm} has no {n}"
    unless ← isDefEq ms[i]! v do throwError "{thm}: {n}"
  unless ← isDefEq concl (← g.getType) do throwError "{thm} does not apply"
  for (n, v) in given do
    let some i := find n | throwError "{thm} has no {n}"
    unless ← ms[i]!.mvarId!.isAssigned do ms[i]!.mvarId!.assign v
  for (m, bi) in ms.zip bis do
    if bi.isInstImplicit then unless ← m.mvarId!.isAssigned do m.mvarId!.assign (← synthInstance (← instantiateMVars (← m.mvarId!.getType)))
  g.assign (mkAppN c ms)
  return fun n => match find n with
    | some i => pure ms[i]!.mvarId!
    | none => throwError "{thm} has no {n}"

partial def listElems (e : Expr) : MetaM (Array Expr) := do
  let mut e := e
  let mut out := #[]
  while true do
    match e.getAppFnArgs with
    | (``List.nil, _) => return out
    | (``List.cons, #[_, a, r]) => out := out.push a; e := r
    | _ =>
      let e' ← whnf e
      unless e'.isAppOf ``List.nil || e'.isAppOf ``List.cons do throwError "not a list: {e}"
      e := e'
  return out
def avT : Expr := mkConst ``AV
def mkL (ty : Expr) (l : Array Expr) : Expr := l.foldr (fun a r => mkApp3 (mkConst ``List.cons [0]) ty a r) (mkApp (mkConst ``List.nil [0]) ty)
/-- `(64-bit?, number)` -/
def valOf (e : Expr) : MetaM (Bool × Expr) := do
  match e.getAppFnArgs with
  | (``AV.i32, #[n]) => return (false, n)
  | (``AV.i64, #[n]) => return (true, n)
  | _ => match (← whnf e).getAppFnArgs with
    | (``AV.i32, #[n]) => return (false, n)
    | (``AV.i64, #[n]) => return (true, n)
    | _ => throwError "not a value: {e}"
def avE (w : Bool) (n : Expr) : Expr := mkApp (mkConst (if w then ``AV.i64 else ``AV.i32)) n
def cleanV (e : Expr) : MetaM Expr := do let (w, n) ← valOf e; return avE w n

structure MS where
  stk : Array Expr
  loc : Array Expr
  glo : Array Expr
  mem : Expr
  deriving Inhabited
def MS.toE (s : MS) : Expr := mkApp4 (mkConst ``St.mk) (mkL avT s.stk) (mkL avT s.loc) (mkL avT s.glo) s.mem
def msOf (e : Expr) : MetaM MS := do
  let e ← whnfR e
  let #[a, b, c, d] := e.getAppArgs | throwError "not a state: {e}"
  let vals (x : Expr) : MetaM (Array Expr) := do (← listElems x).mapM cleanV
  return ⟨← vals a, ← vals b, ← vals c, ← memOf d⟩
where
  memOf (d : Expr) : MetaM Expr := do
    let d := d.headBeta
    match d with
    | .proj .. => return (← whnfCore d).headBeta
    | _ => if d.isAppOf ``St.mem then
        let s ← whnf d.appArg!
        if s.isAppOfArity ``St.mk 4 then memOf s.appArg! else throwError "memory"
      else return d

def changeTo (g : MVarId) (t : Expr) : MetaM MVarId := g.replaceTargetDefEq t
def addFact (g : MVarId) (p pf : Expr) : MetaM MVarId := do return (← (← g.assert `hf p pf).intro1P).2

/-! ### values -/

/-- the number below the width that an operand stands for: itself, if it cannot be larger -/
def small (a : Expr) (M : Nat := M32) : L Expr := do
  if let some n := lit? a then if n < M then return a
  if (← may (ltE a (natE M))).isSome then return cn a
  return modE a M

/-- the sum of the parts in one form; constants near the top of the range count as negative -/
def signed (l : Lin) (M : Int) : Lin :=
  let c := l.c % M
  let f (k : Int) : Int := let k := k % M; if k ≥ M / 2 then k - M else k
  ⟨if c ≥ M / 2 then c - M else c, (l.ts.map fun (t, k) => (t, f k)).filter (·.2 != 0)⟩

/-- `(r, proof of x.toNat = r % M)` where `pf : x.toNat = v` -/
def settle (x pf v : Expr) (cands : List Expr) (M : Nat) : L (Expr × Expr) := do
  let xn := x
  for r in cands do
    if let some h ← may (eqE v (modE r M)) then
      return (r, mkApp6 (mkConst ``eq_mod) xn v r (natE M) pf h)
  return (xn, mkApp (mkConst (if M == M32 then ``self32 else ``self64)) xn.appArg!)

def powOf? (n : Nat) : Option Nat := if n > 0 && 2 ^ (Nat.log2 n) == n then some (Nat.log2 n) else none

/-- value of a binary operation on 32 bits, with facts about new terms -/
def binV (op : Expr) (a b : Expr) : L (Expr × Expr × Array (Expr × Expr)) := do
  let on := op.constName!
  let mk32 (n : Expr) := mkApp2 (mkConst ``BitVec.ofNat) (natE 32) n
  let x := mkApp2 (mkConst ``BitVec.toNat) (natE 32) (mkApp3 (mkConst ``bin32) op (mk32 a) (mk32 b))
  let M : Int := M32
  let norm (n : Name) := mkApp2 (mkConst n) a b
  let ends (pf : Expr) (cs : List Expr) (fs : Array (Expr × Expr) := #[]) := do
    let some (_, _, v) := (← inferType pf).eq? | throwError "value"
    let (r, h) ← settle x pf v (cs ++ [v]) M32
    return (r, h, fs)
  match on with
  | ``IBinOp.add => ends (norm ``b32_add) [(signed ((lin a).add (lin b)) M).toE]
  | ``IBinOp.sub => ends (norm ``b32_sub) [(signed ((lin a).sub (lin b)) M).toE]
  | ``IBinOp.mul => ends (norm ``b32_mul) (match (lin a).const?, (lin b).const? with
      | some k, _ => [(signed ((lin b).scale k) M).toE]
      | _, some k => [(signed ((lin a).scale k) M).toE]
      | _, _ => [])
  | ``IBinOp.shl | ``IBinOp.shrU =>
    let k := match lit? b with | some n => natE (n % 32) | none => cn b
    let some hb ← may (eqE (modE (modE b M32) 32) k) | ends (norm (if on == ``IBinOp.shl then ``b32_shl else ``b32_shrU)) []
    match lit? k with
    | some n =>
      let p := natE (2 ^ n)
      let hp ← mkExpectedTypeHint (← mkEqRefl p) (eqE (← mkAppM ``HPow.hPow #[natE 2, k]) p)
      if on == ``IBinOp.shl then ends (mkAppN (mkConst ``shl32_at) #[a, b, k, p, hb, hp]) [((lin a).scale (2 ^ n)).toE]
      else ends (mkAppN (mkConst ``shr32_at) #[a, b, k, p, hb, hp]) (if n == 0 then [cn a] else [divE (cn a) (2 ^ n)])
    | none =>
      if on == ``IBinOp.shrU then return ← ends (norm ``b32_shrU) []
      let p ← mkAppM ``HPow.hPow #[natE 2, k]
      let some hk ← may (ltE k (natE 32)) | ends (norm ``b32_shl) []
      let fact := (ltE p (natE M32), mkApp2 (mkConst ``pow_lt32) k hk)
      let v := match (lin a).const? with | some c => ((lin p).scale c).toE | none => mkNatMul a p
      -- the fact is needed for the value
      let r ← withLocalDeclD `hf fact.1 fun hf => do
        let (r, h, _) ← ends (mkAppN (mkConst ``shl32_at) #[a, b, k, p, hb, ← mkEqRefl p]) [v]
        return (r, (← mkLambdaFVars #[hf] h).beta #[fact.2])
      return (r.1, r.2, #[fact])
  | ``IBinOp.and =>
    let (a, b, sw) := if (lit? a).isSome then (b, a, true) else (a, b, false)
    match lit? b with
    | some n =>
      if let some k := powOf? (n + 1) then if !sw then
        let p := natE (2 ^ k)
        let pw ← mkAppM ``HPow.hPow #[natE 2, natE k]
        let hb ← mkExpectedTypeHint (← mkEqRefl b) (eqE (modE b M32) (mkNatSub pw (natE 1)))
        let hp ← mkExpectedTypeHint (← mkEqRefl p) (eqE pw p)
        let pf := mkAppN (mkConst ``and32_at) #[a, b, natE k, p, hb, hp]
        if (← read).loose then return ← ends pf [cn a]
        return ← ends pf [cn a, modE (cn a) (2 ^ k)]
      ends (norm ``b32_and) []
    | none => ends (norm ``b32_and) []
  | ``IBinOp.or => ends (norm ``b32_or) []
  | ``IBinOp.xor => ends (norm ``b32_xor) []
  | _ => return (x, mkApp (mkConst ``self32) x.appArg!, #[])

/-- `P` with `relP32 op a b ↔ P`, and the proof -/
def relV (op a b : Expr) : L (Expr × Expr) := do
  let q := mkApp3 (mkConst ``relP32) op a b
  let sa ← small a
  let sb ← small b
  let (neg, mk) : Bool × (Expr → Expr → Expr) := match op.constName! with
    | ``IRelOp.eq => (false, eqE)
    | ``IRelOp.ne => (true, eqE)
    | ``IRelOp.ltU | ``IRelOp.ltS => (false, ltE)
    | ``IRelOp.gtU | ``IRelOp.gtS => (false, fun a b => ltE b a)
    | ``IRelOp.leU | ``IRelOp.leS => (false, leE)
    | _ => (false, fun a b => leE b a)
  let P := if neg then mkApp (mkConst ``Not) (mk sa sb) else mk sa sb
  let q' ← unfoldRel q
  let iff (p : Expr) := mkApp2 (mkConst ``Iff) q' p
  if let some h ← may (iff P) then return (P, ← mkExpectedTypeHint h (mkApp2 (mkConst ``Iff) q P))
  return (q', ← mkExpectedTypeHint (mkApp (mkConst ``Iff.refl) q') (mkApp2 (mkConst ``Iff) q q'))
where
  unfoldRel (q : Expr) : MetaM Expr := do
    let some q ← delta? q | throwError "relation"
    whnfCore q.headBeta
  delta? (q : Expr) : MetaM (Option Expr) := Meta.unfoldDefinition? q

/-- What happens at an address that is neither surely inside nor surely outside a place that was written. -/
inductive Rd
  | val (v pf : Expr)
  | split (p : Expr)
  deriving Inhabited

/-- the value of a list of numbers at a literal place is the element -/
def getDLit (l : Expr) (i : Nat) : MetaM Expr := do
  let es ← listElems l
  match es[i]? with | some e => return e | none => throwError "index"

/-- `(v, proof of f b = v)` -/
partial def readAt (f b : Expr) : L Rd := do
  let c ← read
  let b' := cn b
  match f.getAppFnArgs with
  | (``ups, #[f', a, vs]) =>
    let es ← listElems vs
    let n := es.size
    let d := (lin b).sub (lin a)
    let out (h : Expr) : L Rd := do
      match ← readAt f' b with
      | .split p => return .split p
      | .val v pf => return .val v (mkAppN (mkConst ``ups_out) #[f', a, b, natE n, v, vs, ← mkExpectedTypeHint (← mkEqRefl (natE n)) (eqE (← mkAppM ``List.length #[vs]) (natE n)), h, pf])
    let inn (j : Nat) (h : Expr) : L Rd := do
      let v := es[j]!
      let o ← mkAppM ``Option.some #[v]
      let hv ← mkExpectedTypeHint (← mkEqRefl o) (← mkEq (← mkAppM ``GetElem?.getElem? #[vs, natE j]) o)
      return .val v (mkAppN (mkConst ``ups_in) #[f', a, b, natE j, v, vs, h, hv])
    let outP := orE (ltE b a) (leE (addE a (natE n)) b)
    if let some k := d.const? then
      if 0 ≤ k && k < n then
        return ← inn k.toNat (← must (eqE b (addE a (natE k.toNat))) "place of a load")
      else return ← out (← must outP "place of a load")
    if c.loose then return ← out (← sorryP outP)
    if let some h ← try? outP then return ← out h
    for j in [0:n] do
      if let some h ← try? (eqE b (addE a (natE j))) then return ← inn j h
    -- not decided: one place after the other
    return .split (if n == 1 then eqE b (cn a) else ltE b (cn a))
  | (``fil, #[f', a, n, gf]) =>
    let d := ((lin b).sub (lin a)).toE
    let outP := orE (ltE b a) (leE (addE a n) b)
    if c.loose then
      match ← readAt f' b with
      | .val v _ => return .val v (← sorryP (eqE (.app f b) v))
      | r => return r
    if let some h ← try? outP then
      match ← readAt f' b with
      | .split p => return .split p
      | .val v pf => return .val v (mkAppN (mkConst ``fil_out) #[f', gf, a, n, b, v, h, pf])
    if let some h1 ← try? (eqE b (addE a d)) then
      if let some h2 ← try? (ltE d n) then
        let v := (Expr.app gf d).headBeta
        let v := if v.isApp then cn v else v
        let hv ← mkExpectedTypeHint (← mkEqRefl v) (eqE (.app gf d) v)
        -- the normal form of the value must be the same by computation; otherwise the value as it is
        if ← isDefEq v (Expr.app gf d).headBeta then return .val v (mkAppN (mkConst ``fil_in) #[f', gf, a, n, b, d, v, h1, h2, hv])
        let v := (Expr.app gf d).headBeta
        return .val v (mkAppN (mkConst ``fil_in) #[f', gf, a, n, b, d, v, h1, h2, ← mkEqRefl v])
      return .split (ltE d n)
    return .split (ltE b (cn a))
  | _ =>
    if f == c.f0 then
      for r in c.regs do
        let d := (lin b).sub (lin r.addr)
        unless (lin b).ts.any fun (t, k) => k == 1 && t == r.addr do continue
        let d := d.toE
        let h1? ← may (eqE b (addE r.addr d))
        let h2? ← may (ltE d r.len)
        if let (some h1, some h2) := (h1?, h2?) then
          let g := mkLambda `i .default NatT (mkApp2 (mkConst ``BitVec.toNat) (natE 8) (mkApp4 (mkConst ``List.getD [0]) (mkApp (mkConst ``BitVec) (natE 8)) r.list (.bvar 0) (b8 0)))
          let v := (Expr.app g d).headBeta
          -- a list that is written out has the element
          let v ← (do
            let some k := lit? d | return v
            unless r.list.isAppOf ``List.cons do return v
            let some e := (← listElems r.list)[k]? | return v
            return mkApp2 (mkConst ``BitVec.toNat) (natE 8) e)
          return .val v (mkAppN (mkConst ``at_reg) #[f, g, r.addr, r.len, b, d, v, r.bytes, h1, h2, ← mkEqRefl v])
    unless f.isFVar do throwError "memory: {f}"
    -- a byte nothing is known of
    if b' == b then return .val (.app f b) (← mkEqRefl (.app f b))
    let some h ← may (eqE b b') | return .val (.app f b) (← mkEqRefl (.app f b))
    return .val (.app f b') (← mkCongrArg f h)
where b8 (n : Nat) : Expr := mkApp2 (mkConst ``BitVec.ofNat) (natE 8) (natE n)

/-- `n` bytes from `a` on as one number -/
partial def readW (f a : Expr) (n : Nat) : L Rd := do
  match n with
  | 0 => return .val (natE 0) (← mkExpectedTypeHint (← mkEqRefl (natE 0)) (eqE (mkApp3 (mkConst ``rdB) f a (natE 0)) (natE 0)))
  | n+1 =>
    let .val x h1 ← readAt f a | match ← readAt f a with | r => return r
    let a' := cn (addE a (natE 1))
    let .val y h2 ← readW f a' n | match ← readW f a' n with | r => return r
    let s := addE x (mkNatMul (natE 256) y)
    let mut v := cn s
    -- the bytes of one number, put together
    if let some t := whole? x then
      if (← try? (eqE s t)).isSome then v := t
    let hv ← must (eqE s v) "bytes"
    let ha ← must (eqE (addE a (natE 1)) a') "address"
    return .val v (mkAppN (mkConst ``rdB_cons) #[f, a, a', natE n, x, y, v, ha, h1, h2, hv])
where
  whole? (x : Expr) : Option Expr := match x.getAppFnArgs with
    | (``HMod.hMod, #[_, _, _, _, t, m]) => if lit? m == some 256 then some t else none
    | _ => none

/-- the `n` low bytes of `x`: `(bytes, proof of BytesOf x bytes)` -/
partial def bytesV (x : Expr) (n : Nat) : L (Array Expr × Expr) := do
  let rec go (y : Expr) (l : Lin) (n : Nat) : L (Array Expr × Expr) := do
    match n with
    | 0 => return (#[], mkConst ``True.intro)
    | n+1 =>
      let lo : Lin := ⟨l.c % 256, l.ts.filterMap fun (t, k) => if k % 256 == 0 then none else some (t, k)⟩
      let hi : Lin := ⟨l.c / 256, l.ts.filterMap fun (t, k) => if k % 256 == 0 then some (t, k / 256) else none⟩
      let q := modE y 256
      let v ← (do
        if let some k := lit? x then return natE (k / 256 ^ (0) % 256)
        for c in [lo.toE] do
          if (← read).loose then return c
          if (← try? (eqE q c)).isSome then return c
        return modE (cn y) 256)
      let v ← (do if let some k := numOf y then return natE (k % 256) else return v)
      let h ← must (eqE q v) "byte"
      let (r, h') ← go (divE y 256) hi n
      return (#[v] ++ r, mkApp4 (mkConst ``And.intro) (eqE q v) (mkApp2 (mkConst ``BytesOf) (divE y 256) (mkL NatT r)) h h')
  go x (lin x) n
where
  numOf (e : Expr) : Option Nat := match lit? e with
    | some n => some n
    | none => match e.getAppFnArgs with
      | (``HDiv.hDiv, #[_, _, _, _, a, b]) => do return (← numOf a) / (← lit? b)
      | _ => none

/-! ### the state after an iteration, and at the exit -/

/-- `(l', proof of l = l')` for lists of values, elements by omega -/
def listEq (l l' : Array Expr) : L Expr := do
  unless l.size == l'.size do throwError "lists of values"
  let mut p := mkApp2 (mkConst ``Eq.refl [1]) (mkApp (mkConst ``List [0]) avT) (mkL avT #[])
  let mut a := mkL avT #[]; let mut b := a
  for (x, y) in (l.zip l').reverse do
    let h ← (do
      if x == y then return ← mkEqRefl x
      let (w, m) ← valOf x
      let (w', n) ← valOf y
      unless w == w' do throwError "values {x}, {y}"
      let h ← must (eqE m n) "value of a local"
      return mkApp3 (mkConst (if w then ``i64_eq else ``i32_eq)) m n h)
    p := mkAppN (mkConst ``cons_eq) #[x, y, a, b, h, p]
    a := mkApp3 (mkConst ``List.cons [0]) avT x a
    b := mkApp3 (mkConst ``List.cons [0]) avT y b
  return p

def memT : Expr := .forallE `a NatT NatT .default
def refl (m : Expr) : Expr := mkApp2 (mkConst ``Eq.refl [1]) memT m
def trans (a b c h1 h2 : Expr) : Expr := mkApp6 (mkConst ``Eq.trans [1]) memT a b c h1 h2
def lenE (vs : Expr) : Expr := mkApp2 (mkConst ``List.length [0]) NatT vs

/-- Puts a store on top of `m` where it belongs: into the filled part that it makes longer, below stores and filled parts elsewhere.
    `(m', proof of ups m a vs = m')`; `none` if it belongs nowhere. -/
partial def sink (m a vs : Expr) : L (Option (Expr × Expr)) := do
  let es ← listElems vs
  let whole := mkApp3 (mkConst ``ups) m a vs
  match m.getAppFnArgs with
  | (``fil, #[f, b, n, g]) =>
    if es.size == 1 then
      if let some ha ← try? (eqE a (addE b n)) then
        let v := es[0]!
        let gn := (Expr.app g n).headBeta
        let hv? ← if v == gn || cn v == cn gn then (do if ← isDefEq v gn then return some (← mkEqRefl v) else try? (eqE v gn)) else try? (eqE v gn)
        if let some hv := hv? then
          let n' := cn (addE n (natE 1))
          let hn ← must (eqE n' (addE n (natE 1))) "length"
          return some (mkApp4 (mkConst ``fil) f b n' g, mkAppN (mkConst ``fil_one) #[f, g, b, n, n', a, v, ha, hn, hv])
    let some h ← try? (orE (leE (addE a (natE es.size)) b) (leE (addE b n) a)) | return none
    let some (f', p) ← sink f a vs | return none
    let h ← mkExpectedTypeHint h (orE (leE (addE a (lenE vs)) b) (leE (addE b n) a))
    let mid := mkApp4 (mkConst ``fil) (mkApp3 (mkConst ``ups) f a vs) b n g
    let out := mkApp4 (mkConst ``fil) f' b n g
    return some (out, trans whole mid out (mkAppN (mkConst ``fil_ups_comm) #[f, g, b, n, a, vs, h])
      (mkAppN (mkConst ``fil_congr1) #[mkApp3 (mkConst ``ups) f a vs, f', g, b, n, p]))
  | (``ups, #[f, b, ws]) =>
    let ews ← listElems ws
    let some h ← try? (orE (leE (addE b (natE ews.size)) a) (leE (addE a (natE es.size)) b)) | return none
    let some (f', p) ← sink f a vs | return none
    let h ← mkExpectedTypeHint h (orE (leE (addE b (lenE ws)) a) (leE (addE a (lenE vs)) b))
    let mid := mkApp3 (mkConst ``ups) (mkApp3 (mkConst ``ups) f a vs) b ws
    let out := mkApp3 (mkConst ``ups) f' b ws
    return some (out, trans whole mid out (mkAppN (mkConst ``ups_ups_comm) #[f, b, a, ws, vs, h])
      (mkAppN (mkConst ``ups_congr) #[mkApp3 (mkConst ``ups) f a vs, f', b, ws, p]))
  | _ => return none

/-- all stores on top of filled parts put into them -/
partial def fold (m : Expr) : L (Expr × Expr) := do
  match m.getAppFnArgs with
  | (``ups, #[f, a, vs]) =>
    let (f', p) ← fold f
    let mid := mkApp3 (mkConst ``ups) f' a vs
    let p := mkAppN (mkConst ``ups_congr) #[f, f', a, vs, p]
    match ← sink f' a vs with
    | some (out, q) => return (out, trans m mid out p q)
    | none => return (mid, p)
  | _ => return (m, refl m)

/-- `m = m'` for filled parts over the same memory with lengths equal as numbers -/
partial def memEq (m m' : Expr) : L Expr := do
  if m == m' then return refl m
  match m.getAppFnArgs, m'.getAppFnArgs with
  | (``fil, #[f, b, n, g]), (``fil, #[f', b', n', g']) =>
    -- a part without bytes on one side only
    let hb ← must (eqE b b') "place"
    let hn ← must (eqE n n') "length"
    let hf ← memEq f f'
    let j := mkApp2 (mkConst ``LT.lt [0]) NatT (mkConst ``instLTNat)
    let hg ← withLocalDeclD `j NatT fun x => withLocalDeclD `hj (mkApp2 j x n) fun h => do
      let u := (Expr.app g x).headBeta
      let v := (Expr.app g' x).headBeta
      let p ← if ← isDefEq u v then mkEqRefl u else must (eqE u v) "stored value"
      mkLambdaFVars #[x, h] p
    return mkAppN (mkConst ``fil_congr) #[f, f', g, g', b, b', n, n', hf, hb, hn, hg]
  | (``ups, #[f, a, vs]), (``ups, #[f', a', vs']) =>
    unless a == a' && vs == vs' do throwError "the memory at the head of the loop is not the one of the plan"
    return mkAppN (mkConst ``ups_congr) #[f, f', a, vs, ← memEq f f']
  | _, _ =>
    throwError "the memory at the head of the loop is not the one of the plan:\n{m}\n{m'}"

/-! ### plans -/

/-- the state at the head of iteration `i`, as functions of `i` and of the values `t` that can be anything -/
structure Plan where
  /-- for each local: growth per iteration, `none`: anything -/
  step : Array (Option Int)
  /-- places of the filled parts, as linear forms at iteration 0 -/
  segs : Array Expr
  /-- how often the head is reached at most, first choice first -/
  bounds : Array Expr
  gens : Array Expr := #[]
  deriving Inhabited

def tauT : Expr := .forallE `k NatT NatT .default

/-- locals of iteration `i` -/
def Plan.locs (p : Plan) (init : Array Expr) (i t : Expr) : MetaM (Array Expr) := do
  let mut out := #[]
  let mut k := 0
  for (v, s) in init.zip p.step do
    let (w, n) ← valOf v
    match s with
    | some 0 => out := out.push v
    | some d => out := out.push (avE w (((lin n).add ((lin i).scale d)).toE))
    | none => out := out.push (avE w (.app t (natE k))); k := k + 1
  return out
def Plan.memAt (p : Plan) (m0 i : Expr) (gs : Array Expr) : Expr := Id.run do
  let mut m := m0
  for (b, g) in p.segs.zip gs do m := mkApp4 (mkConst ``fil) m b i g
  return m
/-- `t` with the given values -/
def tauOf (vals : Array Expr) : Expr :=
  mkLambda `k .default NatT (mkApp4 (mkConst ``List.getD [0]) NatT (mkL NatT vals) (.bvar 0) (natE 0))
def Plan.junk (p : Plan) (loc : Array Expr) : MetaM Expr := do
  let mut out := #[]
  for (v, s) in loc.zip p.step do if s.isNone then out := out.push (← valOf v).2
  return tauOf out

def iget (i : Expr) : Expr := i.getAppArgs.back!

mutual
/-- locals that the code may assign; `none`: code without a summary (another loop, a call) -/
partial def assigned (is : Expr) : MetaM (Option (Array Nat)) := do
  let is ← whnf is
  match is.getAppFnArgs with
  | (``Instrs.nil, _) => return some #[]
  | (``Instrs.cons, #[i, r]) => do
    let some a ← assignedI (← whnf i) | return none
    let some b ← assigned r | return none
    return some (a ++ b)
  | _ => return none
partial def assignedI (i : Expr) : MetaM (Option (Array Nat)) := do
  match i.getAppFnArgs with
  | (``Instr.localSet, #[k]) | (``Instr.localTee, #[k]) => match lit? (← whnf k) with | some k => return some #[k] | none => return none
  | (``Instr.block, #[_, b]) => assigned b
  | (``Instr.ite, #[_, a, b]) => do
    let some x ← assigned a | return none
    let some y ← assigned b | return none
    return some (x ++ y)
  | (``Instr.loop, _) | (``Instr.call, _) | (``Instr.callIndirect, _) | (``Instr.globalSet, _) => return none
  | _ => return some #[]
end

/-- the stores on top of `m0` -/
partial def newStores (m0 m : Expr) (acc : Array (Expr × Expr) := #[]) : MetaM (Array (Expr × Expr)) := do
  if m == m0 then return acc.reverse
  match m.getAppFnArgs with
  | (``ups, #[f, a, vs]) => newStores m0 f (acc.push (a, vs))
  | _ => throwError "stores: {m}"

/-- how many iterations the condition `p` allows, if it is linear in `i` with slope 1 or -1.  `i` is the only variable that changes. -/
def boundOf (p i : Expr) : Option Expr := do
  let (neg, q) := match p.getAppFnArgs with | (``Not, #[q]) => (true, q) | _ => (false, p)
  let one (l : Lin) : Option (Int × Lin) := do
    let k ← l.ts.findIdx? (·.1 == i)
    let (_, a) := l.ts[k]!
    let r : Lin := ⟨l.c, l.ts.eraseIdx! k⟩
    guard !(r.ts.any fun (t, _) => t.containsFVar i.fvarId!)
    return (a, r)
  -- the first `i` at which the condition fails
  let first : Option Lin := (match q.getAppFnArgs with
    | (``Eq, #[_, a, b]) => do
      guard neg
      let (k, r) ← one ((lin a).sub (lin b))
      if k == 1 then return r.scale (-1) else if k == -1 then return r else none
    | (n, #[_, _, a, b]) => do
      guard (n == ``LT.lt || n == ``LE.le)
      -- `x < y` or `x ≤ y` with `x - y` growing
      let strict := (n == ``LT.lt) != neg
      let (x, y) := if neg then (b, a) else (a, b)
      let (k, r) ← one ((lin x).sub (lin y))
      guard (k == 1)
      let r := r.scale (-1)
      return if strict then r else r.add ⟨1, #[]⟩
    | _ => none)
  return ((← first).add ⟨1, #[]⟩).toE

def propsFrom (base : Nat) : MetaM (Array Expr) := do
  let mut out := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail || d.index < base then continue
    let t ← instantiateMVars d.type
    if ← isProp t then out := out.push t
  return out

def rsOk (s : Expr) : Expr := mkApp (mkConst ``Rs.ok) s

mutual
/-- proves a goal `W …`, `WI …` or `Q r` -/
partial def go (g : MVarId) : L Unit := g.withContext do
  tick
  let t ← instantiateMVars (← g.getType)
  match t.getAppFnArgs with
  | (``W, #[σ, C, is, s, Q]) =>
    let is' ← whnf is
    match is'.getAppFnArgs with
    | (``Instrs.nil, _) =>
      let g ← changeTo g (mkApp5 (mkConst ``W) σ C is' s Q)
      let r ← rule g ``W.nil []
      goQ (← r `h)
    | (``Instrs.cons, _) =>
      let g ← changeTo g (mkApp5 (mkConst ``W) σ C is' s Q)
      let r ← rule g ``W.cons []
      goI (← r `h)
    | _ => throwError "code: {is'}"
  | (``WI, _) => goI g
  | (``WL, _) =>
    let c ← read
    let n ← c.rounds.modifyGet fun n => (n, n+1)
    if n ≥ 80 then throwError "too many rounds of loops without a summary"
    let r ← rule g ``WL.round []
    go (← r `h)
  | _ => goQ g

/-- prove `Q r` -/
partial def goQ (g : MVarId) : L Unit := g.withContext do
  let c ← read
  let t := (← instantiateMVars (← g.getType)).consumeMData
  let r := t.appArg!
  let Q := t.appFn!
  if Q.isLambda then
    let t := t.headBeta
    if t.isConstOf ``True then g.assign (mkConst ``True.intro); return
    let g ← changeTo g t
    return ← go g
  let (kind, l, s) ← match r.getAppFnArgs with
    | (``Rs.ok, #[s]) => pure (0, 0, s)
    | (``Rs.br, #[l, s]) => pure (1, ← (do let some l := lit? (← whnf l) | throwError "label"; return l), s)
    | (``Rs.ret, #[s]) => pure (2, 0, s)
    | _ => throwError "outcome: {r}"
  let S ← msOf s
  let sE := S.toE
  let rE (k l : Nat) (s : Expr) : Expr := match k with | 0 => rsOk s | 1 => mkApp2 (mkConst ``Rs.br) (natE l) s | _ => mkApp (mkConst ``Rs.ret) s
  let outOf (Q' : Expr) (nr below : Expr) : L Unit := do
    let some n := lit? (← whnf nr) | throwError "arity"
    let below ← listElems below
    goQ (← changeTo g (.app Q' (rsOk { S with stk := S.stk.extract 0 n ++ below }.toE)))
  match Q.getAppFnArgs with
  | (``seqQ, #[σ, C, is, Q']) =>
    if kind == 0 then go (← changeTo g (mkApp5 (mkConst ``W) σ C is sE Q'))
    else goQ (← changeTo g (.app Q' (rE kind l sE)))
  | (``blkQ, #[nr, below, Q']) =>
    if kind == 0 || (kind == 1 && l == 0) then outOf Q' nr below
    else goQ (← changeTo g (.app Q' (rE kind (l-1) sE)))
  | (``loopQ, #[B, nr, below, Q']) =>
    if kind == 1 && l == 0 then
      let b := (Expr.app B sE).headBeta
      match b.getAppFnArgs with
      | (``True, _) =>
        if let some ref := c.back then
          ref.modify (·.push { loc := S.loc, glo := S.glo, mem := S.mem, hyps := ← propsFrom c.base })
        g.assign (← mkExpectedTypeHint (mkConst ``True.intro) t)
      | (``WL, _) => go (← changeTo g b)
      | _ => closeLoop (← changeTo g b) S
    else
      -- out of the loop: the index has a value if it is determined
      let go' (g : MVarId) (S : MS) : L Unit := g.withContext do
        if kind == 0 then
          let some n := lit? (← whnf nr) | throwError "arity"
          goQ (← changeTo g (.app Q' (rsOk { S with stk := S.stk.extract 0 n ++ (← listElems below) }.toE)))
        else goQ (← changeTo g (.app Q' (rE kind (l-1) S.toE)))
      if B.isLambda && B.bindingBody!.isAppOf ``And then leaveLoop g S B kind l go' else go' g S
  | (``callQ, #[σ, C, rts, below, loc, Q']) =>
    if kind == 1 && l > 0 then throwError "label"
    let n := (← listElems rts).size
    let Q'' := Expr.app Q' (rsOk ⟨S.stk.extract 0 n ++ (← listElems below), ← listElems loc, S.glo, S.mem⟩.toE)
    let top := mkApp2 (mkConst ``List.reverse [0]) avT (mkL avT (S.stk.extract 0 n))
    let b1 := mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) (mkApp2 (mkConst ``tyA) rts top) (mkConst ``Bool.true)
    let gt ← mkAppM ``Module.globalTypes #[c.M]
    let b2 := mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) (mkApp2 (mkConst ``tyA) gt (mkL avT S.glo)) (mkConst ``Bool.true)
    let tr := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
    let m ← mkFreshExprSyntheticOpaqueMVar Q''
    let and2 := mkApp2 (mkConst ``And) b2 Q''
    unless ← isDefEq (mkApp2 (mkConst ``tyA) rts top) (mkConst ``Bool.true) do throwError "types of results"
    let g ← changeTo g (mkApp2 (mkConst ``And) b1 and2)
    g.assign (mkApp4 (mkConst ``And.intro) b1 and2 tr (mkApp4 (mkConst ``And.intro) b2 Q'' tr m))
    goQ m.mvarId!
  | (``finQ, args) =>
    if kind == 1 && l > 0 then throwError "label"
    if c.back.isSome then g.assign (← sorryP t); return
    c.fin (← changeTo g (mkAppN (mkConst ``FinP) (args.push sE)))
  | _ => throwError "continuation {Q}"

/-- the back edge: the state is the one of the next iteration -/
partial def closeLoop (g : MVarId) (S : MS) : L Unit := g.withContext do
  -- `i + 1 < N ∧ ∃ t', loc = … ∧ glo = … ∧ mem = …`
  let t ← g.getType
  let (``And, #[lt, ex]) := t.getAppFnArgs | throwError "back edge"
  let h1 ← must lt "the loop may go on for longer than the bound"
  let (``Exists, #[τ, body]) := ex.getAppFnArgs | throwError "back edge"
  -- the values that can be anything are read off the plan by position
  let probe ← withLocalDeclD `t τ fun t => do
    let b := (Expr.app body t).headBeta
    let (``And, #[e, _]) := b.getAppFnArgs | throwError "back edge"
    let some (_, _, r) := e.eq? | throwError "back edge"
    let r := r.headBeta
    let ls ← listElems (← locOf r)
    let mut junk := #[]
    for (v, x) in ls.zip S.loc do
      let (_, n) ← valOf v
      if n.isApp && n.appFn! == t then junk := junk.push (← valOf x).2
    return junk
  let w := tauOf probe
  let b := (Expr.app body w).headBeta
  let (``And, #[e1, r1]) := b.getAppFnArgs | throwError "back edge"
  let (``And, #[e2, e3]) := r1.getAppFnArgs | throwError "back edge"
  let some (_, _, l1) := e1.eq? | throwError "back edge"
  let some (_, _, l2) := e2.eq? | throwError "back edge"
  let some (_, _, m1) := e3.eq? | throwError "back edge"
  let red (x : Expr) : MetaM (Array Expr) := do
    (← listElems (← locOf x)).mapM fun v => do
      let (w, n) ← valOf v
      let n := n.headBeta
      -- a value picked by `tauOf`
      let n ← if n.isAppOf ``List.getD then whnfPick n else pure n
      return avE w n
  let p1 ← listEq S.loc (← red l1)
  let p2 ← listEq S.glo (← red l2)
  let (m, q) ← fold S.mem
  let target ← memField m1
  let p3 := trans S.mem m target q (← memEq m target)
  let p3 ← mkExpectedTypeHint p3 e3
  let p1 ← mkExpectedTypeHint p1 e1
  let p2 ← mkExpectedTypeHint p2 e2
  let inner := mkApp4 (mkConst ``And.intro) e1 r1 p1 (mkApp4 (mkConst ``And.intro) e2 e3 p2 p3)
  g.assign (mkApp4 (mkConst ``And.intro) lt ex h1 (mkApp4 (mkConst ``Exists.intro [1]) τ body w inner))
where
  locOf (e : Expr) : MetaM Expr := do
    let e ← whnfCore e
    match e.getAppFnArgs with
    | (``St.loc, #[s]) => return (← whnfR s).getAppArgs[1]!
    | (``St.glo, #[s]) => return (← whnfR s).getAppArgs[2]!
    | _ => return e
  memField (e : Expr) : MetaM Expr := do
    match e.getAppFnArgs with
    | (``St.mem, #[s]) => return ((← whnfR s).getAppArgs[3]!).headBeta
    | _ => return (← whnfCore e).headBeta
  whnfPick (n : Expr) : MetaM Expr := do
    let #[_, l, k, _] := n.getAppArgs | return n
    let some k := lit? k | return n
    return (← listElems l)[k]!

/-- out of a loop with a summary: filled parts are closed, and the index is replaced by the number that it has -/
partial def leaveLoop (g : MVarId) (S : MS) (B : Expr) (kind l : Nat) (k : MVarId → MS → L Unit) : L Unit := g.withContext do
  let lt := B.bindingBody!.getAppArgs[0]!       -- `i + 1 < N`
  let (``LT.lt, #[_, _, i1, N]) := lt.getAppFnArgs | throwError "bound"
  let some (i, _) := (lin i1).ts.find? (·.1.isFVar) | throwError "index"
  let .fvar iv := i | throwError "index"
  let _ := kind; let _ := l
  -- candidates for the value of the index
  let c1 := ((lin N).sub ⟨1, #[]⟩).toE
  let mut val : Option (Expr × Expr) := none
  unless N.containsFVar iv do
    if let some h ← try? (eqE i c1) then val := some (c1, h)
  let (m, q) ← fold S.mem
  let S' := { S with mem := m }
  let retype (g : MVarId) (S S' : MS) (h : Expr) : MetaM MVarId := g.withContext do
    -- the goal is `loopQ … r`, for `r` with state `S`
    let t ← instantiateMVars (← g.getType)
    let r := t.appArg!
    let r1 := mkAppN r.getAppFn (r.getAppArgs.pop.push S.toE)
    let r2 := mkAppN r.getAppFn (r.getAppArgs.pop.push S'.toE)
    let g ← changeTo g (.app t.appFn! r1)
    let hr ← mkCongrArg (mkAppN r.getAppFn r.getAppArgs.pop) h
    let m ← mkFreshExprSyntheticOpaqueMVar (.app t.appFn! r2)
    g.assign (mkApp5 (mkConst ``goal_eq) t.appFn! r1 r2 hr m)
    return m.mvarId!
  let same (l : Array Expr) : Expr := mkApp2 (mkConst ``Eq.refl [1]) (mkApp (mkConst ``List [0]) avT) (mkL avT l)
  let sts (S S' : MS) (h1 h2 h3 h4 : Expr) : Expr := mkAppN (mkConst ``st_ok) #[mkL avT S.stk, mkL avT S.loc, mkL avT S.glo, mkL avT S'.stk, mkL avT S'.loc, mkL avT S'.glo,
    S.mem, S'.mem, h1, h2, h3, h4]
  let g ← retype g S S' (sts S S' (same S.stk) (same S.loc) (same S.glo) q)
  match val with
  | none => k g S'
  | some (_, h) =>
    let (f, g) ← (← g.assert `hi (← inferType h) h).intro1
    let g ← subst g f
    g.withContext do
      let t ← instantiateMVars (← g.getType)
      let S ← msOf t.appArg!.appArg!
      -- one form for the numbers
      let nf (v : Expr) : MetaM Expr := do let (w, n) ← valOf v; return avE w (cn n)
      let S' : MS := ⟨← S.stk.mapM nf, ← S.loc.mapM nf, ← S.glo.mapM nf, ← nfMem S.mem⟩
      let h := sts S S' (← listEq S.stk S'.stk) (← listEq S.loc S'.loc) (← listEq S.glo S'.glo) (← memEq S.mem S'.mem)
      k (← retype g S S' h) S'
where
  nfMem (m : Expr) : MetaM Expr := do
    match m.getAppFnArgs with
    | (``fil, #[f, b, n, g]) => return mkApp4 (mkConst ``fil) (← nfMem f) (cn b) (cn n) g
    | (``ups, #[f, a, vs]) => return mkApp3 (mkConst ``ups) (← nfMem f) a vs
    | _ => return m

/-- a case distinction -/
partial def cases (g : MVarId) (p : Expr) (k : MVarId → L Unit) : L Unit := g.withContext do
  let t ← g.getType
  let d ← synthInstance (mkApp (mkConst ``Decidable) p)
  let g1 ← mkFreshExprSyntheticOpaqueMVar (.forallE `hc p t .default)
  let g2 ← mkFreshExprSyntheticOpaqueMVar (.forallE `hc (mkApp (mkConst ``Not) p) t .default)
  g.assign (mkApp5 (mkConst ``dite [0]) t p d g1 g2)
  let (_, g1) ← g1.mvarId!.intro1P
  k g1
  let (_, g2) ← g2.mvarId!.intro1P
  k g2

/-- the two ways on a condition: `h1 : q % 2^32 ≠ 0 → …`, `h2 : q % 2^32 = 0 → …`.  One of them may be impossible. -/
partial def ways (g1 g2 : MVarId) (q : Expr) (k : MVarId → L Unit) : L Unit := do
  let q := q.consumeMData
  let P? : Option (Expr × Expr) := match q.getAppFnArgs with
    | (``ite, #[_, P, d, a, b]) => if lit? a == some 1 && lit? b == some 0 then some (P, d) else none
    | _ => none
  let one (g : MVarId) (yes : Bool) : L Unit := do
    let (f, g) ← g.intro1P
    g.withContext do
      let h := Expr.fvar f
      let (p, pf) := match P? with
        | some (P, d) =>
          let iff := mkApp2 (mkConst (if yes then ``ite_ne else ``ite_eq)) P d
          let l := if yes then mkApp (mkConst ``Ne [1]) NatT else mkApp (mkConst ``Eq [1]) NatT
          let r := if yes then P else mkApp (mkConst ``Not) P
          (r, mkApp4 (mkConst ``Iff.mp) (mkApp2 l (modE q M32) (natE 0)) r iff h)
        | none => (if yes then mkApp (mkConst ``Not) (eqE (modE q M32) (natE 0)) else eqE (modE q M32) (natE 0), h)
      let g ← addFact g p pf
      let g ← if P?.isSome then g.tryClear f else pure g
      g.withContext do
        unless (← read).loose do
          if let some h ← byOmega (mkConst ``False) then
            g.assign (← mkFalseElim (← g.getType) h)
            return
        k g
  one g1 true
  one g2 false

/-- one instruction -/
partial def goI (g : MVarId) : L Unit := g.withContext do
  let c ← read
  let t ← instantiateMVars (← g.getType)
  let (``WI, #[σ, C, i, s, Q]) := t.getAppFnArgs | throwError "instruction"
  let i ← whnf i
  let S ← msOf s
  let g ← changeTo g (mkApp5 (mkConst ``WI) σ C i S.toE Q)
  let top (k : Nat) : MetaM (Bool × Expr) := match S.stk[k]? with | some v => valOf v | none => throwError "stack"
  let ia := i.getAppArgs
  let q (r : Name → MetaM MVarId) (n : Name := `h) : L Unit := do goQ (← r n)
  let litOf (e : Expr) : MetaM Nat := do match lit? (← whnf e) with | some n => return n | none => throwError "literal {e}"
  let reflH (a b : Expr) : MetaM Expr := do mkExpectedTypeHint (← mkEqRefl b) (← mkEq a b)
  let bvNat (v : Expr) (w : Nat) : MetaM (Expr × Expr) := do
    let some n := (match v.getAppFnArgs with | (``BitVec.ofNat, #[_, n]) => lit? n | _ => none) <|> lit? (← whnf (mkApp2 (mkConst ``BitVec.toNat) (natE w) v)) | throwError "constant"
    return (natE n, ← reflH (mkApp2 (mkConst ``BitVec.toNat) (natE w) v) (natE n))
  match i.getAppFn.constName! with
  | ``Instr.nop => q (← rule g ``WI.nop [])
  | ``Instr.br => q (← rule g ``WI.br [])
  | ``Instr.ret => q (← rule g ``WI.ret [])
  | ``Instr.drop => q (← rule g ``WI.drop [])
  | ``Instr.i32Const => let (n, hn) ← bvNat ia[0]! 32; q (← rule g ``WI.const32 [(`n, n), (`hn, hn)])
  | ``Instr.i64Const => let (n, hn) ← bvNat ia[0]! 64; q (← rule g ``WI.const64 [(`n, n), (`hn, hn)])
  | ``Instr.localGet =>
    let k ← litOf ia[0]!
    let some x := S.loc[k]? | throwError "local"
    q (← rule g ``WI.localGet [(`x, x), (`hx, ← mkEqRefl (← mkAppM ``Option.some #[x]))])
  | ``Instr.globalGet =>
    let k ← litOf ia[0]!
    let some x := S.glo[k]? | throwError "global"
    -- a start value that is not assumed
    if let some (_, j) := c.gvars.find? fun (e, _) => x.containsFVar e.fvarId! then
      c.need.set (some j)
      throwError "needs the start value of a global"
    q (← rule g ``WI.globalGet [(`x, x), (`hx, ← mkEqRefl (← mkAppM ``Option.some #[x]))])
  | ``Instr.localSet | ``Instr.localTee =>
    let k ← litOf ia[0]!
    let some x := S.stk[0]? | throwError "stack"
    let l := mkL avT (S.loc.set! k x)
    q (← rule g (if i.getAppFn.constName! == ``Instr.localSet then ``WI.localSet else ``WI.localTee) [(Name.mkSimple "loc'", l), (`hx, ← mkEqRefl l)])
  | ``Instr.globalSet =>
    let k ← litOf ia[0]!
    let some x := S.stk[0]? | throwError "stack"
    let l := mkL avT (S.glo.set! k x)
    q (← rule g ``WI.globalSet [(Name.mkSimple "glo'", l), (`hx, ← mkEqRefl l)])
  | ``Instr.ibinop =>
    unless (← whnf ia[0]!).isConstOf ``Width.w32 do throwError "64-bit arithmetic"
    let op ← whnf ia[1]!
    let (_, b) ← top 0
    let (_, a) ← top 1
    let (r, h, fs) ← binV op a b
    let mut g := g
    for (p, pf) in fs do g ← addFact g p pf
    g.withContext do
      if op.isConstOf ``IBinOp.divU || op.isConstOf ``IBinOp.remU then
        let hb ← must (mkApp (mkConst ``Not) (eqE (modE b M32) (natE 0))) "division by zero"
        let ho ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``Or #[← mkEq op (mkConst ``IBinOp.divU), ← mkEq op (mkConst ``IBinOp.remU)])
        ho.mvarId!.assign (← mkDecideProof (← ho.mvarId!.getType))
        q (← rule g ``WI.div32 [(`r, r), (`ho, ho), (`hb, hb), (`h, h)]) `hQ
      else q (← rule g ``WI.bin32 [(`r, r), (`ht, ← mkEqRefl (mkConst ``Bool.true)), (`h, h)]) `hQ
  | ``Instr.irelop =>
    unless (← whnf ia[0]!).isConstOf ``Width.w32 do throwError "64-bit comparison"
    let op ← whnf ia[1]!
    let (_, b) ← top 0
    let (_, a) ← top 1
    let (P, h) ← relV op a b
    q (← rule g ``WI.rel32 [(`P, P), (`h, h)]) `hQ
  | ``Instr.ieqz =>
    unless (← whnf ia[0]!).isConstOf ``Width.w32 do throwError "64-bit comparison"
    let (_, a) ← top 0
    let iff (P : Expr) := mkApp2 (mkConst ``Iff) (eqE (modE a M32) (natE 0)) P
    let (P, h) ← match a.consumeMData.getAppFnArgs with
      | (``ite, #[_, P, d, x, y]) =>
        if lit? x == some 1 && lit? y == some 0 then pure (mkApp (mkConst ``Not) P, mkApp2 (mkConst ``ite_eq) P d) else throwError "test"
      | _ => (do
        let P := eqE (cn a) (natE 0)
        if let some h ← may (iff P) then return (P, h)
        let P := eqE (modE a M32) (natE 0)
        return (P, mkApp (mkConst ``Iff.refl) P))
    q (← rule g ``WI.eqz32 [(`P, P), (`h, h)]) `hQ
  | ``Instr.cvt =>
    let (_, a) ← top 0
    match (← whnf ia[0]!).constName! with
    | ``CvtOp.wrapI64 =>
      let r := cn a
      let r := if (← may (eqE (modE a M32) (modE r M32))).isSome then r else a
      q (← rule g ``WI.wrap [(`r, r), (`h, ← must (eqE (modE a M32) (modE r M32)) "wrap")]) `hQ
    | ``CvtOp.extendI32U =>
      let r ← small a
      q (← rule g ``WI.extU [(`r, r), (`h, ← must (eqE (modE a M32) r) "extension")]) `hQ
    | n => throwError "conversion {n}"
  | ``Instr.brIf =>
    let (_, v) ← top 0
    let r ← rule g ``WI.brIf []
    ways (← r `h1) (← r `h2) v goQ
  | ``Instr.select =>
    let (_, v) ← top 0
    let (w, b) ← top 1
    let (w', a) ← top 2
    unless w == w' do throwError "select"
    let y := avE w b; let x := avE w a
    let ty (n : Name) : MetaM Expr := do
      let t := mkConst n
      withLocalDeclD `a NatT fun p => withLocalDeclD `b NatT fun q => do
        mkAppM ``Exists #[← mkLambdaFVars #[p] (← mkAppM ``Exists #[← mkLambdaFVars #[q] (← mkAppM ``And #[← mkEq x (.app t p), ← mkEq y (.app t q)])])]
    let l ← ty ``AV.i32
    let r ← ty ``AV.i64
    let ex (T : Expr) : MetaM Expr := do
      let m ← mkFreshExprSyntheticOpaqueMVar T
      let rs ← (Term.withoutErrToSorry <| Tactic.run m.mvarId! (Tactic.evalTactic (← `(tactic| exact ⟨_, _, rfl, rfl⟩)))).run'
      unless rs.isEmpty do throwError "select"
      instantiateMVars m
    let hk ← if w then mkAppOptM ``Or.inr #[l, r, ← ex r] else mkAppOptM ``Or.inl #[l, r, ← ex l]
    let r ← rule g ``WI.select [(`x, x), (`y, y), (`hk, hk)]
    ways (← r `h1) (← r `h2) v goQ
  | ``Instr.load =>
    let op ← whnf ia[0]!
    let off ← litOf ia[2]!
    let some (n, w) := (match op.constName! with
      | ``LoadOp.i32 => some (4, false) | ``LoadOp.i32_8u => some (1, false) | ``LoadOp.i32_16u => some (2, false)
      | ``LoadOp.i64 => some (8, true) | ``LoadOp.i64_8u => some (1, true) | ``LoadOp.i64_16u => some (2, true) | ``LoadOp.i64_32u => some (4, true)
      | _ => none) | throwError "load {op}"
    let (_, a) ← top 0
    let A := cn (addE (← small a) (natE off))
    let hA ← must (eqE (addE (modE a M32) (natE off)) A) "address"
    let hs ← must (leE (addE A (natE n)) c.sz) "load outside the memory"
    match ← readW S.mem A n with
    | .split p => c.say m!"split on {p}"; cases g p goI
    | .val v hv =>
      let wE := mkConst (if w then ``Bool.true else ``Bool.false)
      let o ← mkAppM ``Option.some #[← mkAppM ``Prod.mk #[natE n, wE]]
      let mut g := g
      -- bytes that nothing is known of are below 256
      for u in unknown v do g ← addFact g (ltE u (natE 256)) (← ltFact u)
      g.withContext do
        q (← rule g ``WI.load [(`n, natE n), (`w, wE), (`A, A), (`v, v), (`hk, ← mkEqRefl o), (`hA, hA), (`hs, hs), (`hv, hv)]) `hQ
  | ``Instr.store =>
    let op ← whnf ia[0]!
    let off ← litOf ia[2]!
    let some (n, w) := (match op.constName! with
      | ``StoreOp.i32 => some (4, false) | ``StoreOp.i32_8 => some (1, false) | ``StoreOp.i32_16 => some (2, false)
      | ``StoreOp.i64 => some (8, true) | ``StoreOp.i64_8 => some (1, true) | ``StoreOp.i64_16 => some (2, true) | ``StoreOp.i64_32 => some (4, true)
      | _ => none) | throwError "store {op}"
    let (w', x) ← top 0
    unless w == w' do throwError "store"
    let (_, a) ← top 1
    let A := cn (addE (← small a) (natE off))
    let hA ← must (eqE (addE (modE a M32) (natE off)) A) "address"
    let hs ← must (leE (addE A (natE n)) c.sz) "store outside the memory"
    let (vs, hv) ← bytesV x n
    let wE := mkConst (if w then ``Bool.true else ``Bool.false)
    let o ← mkAppM ``Option.some #[← mkAppM ``Prod.mk #[natE n, wE]]
    q (← rule g ``WI.store [(`n, natE n), (`w, wE), (`A, A), (`x, x), (`vs, mkL NatT vs), (`hk, ← mkEqRefl o), (`hA, hA), (`hs, hs),
      (`hl, ← mkEqRefl (natE n)), (`hv, hv)]) `hQ
  | ``Instr.block =>
    let (np, nr) ← arity ia[0]!
    q' (← rule g ``WI.block ((← frames S np nr 0) ++ [])) `h
  | ``Instr.ite =>
    let (np, nr) ← arity ia[0]!
    let (_, v) ← top 0
    let r ← rule g ``WI.ite (← frames S np nr 1)
    ways (← r `ht) (← r `he) v go
  | ``Instr.call =>
    let k ← litOf ia[0]!
    let ft ← whnf (← mkAppM ``Module.funcType #[c.M, natE k])
    let (``Option.some, #[_, ft]) := ft.getAppFnArgs | throwError "call"
    let ft ← whnf ft
    let imp ← litOf (← mkAppM ``Module.nImportedFuncs #[c.M])
    if k < imp then throwError "call of an import"
    let (``Option.some, #[_, fn]) := (← whnf (← mkAppM ``GetElem?.getElem? #[← mkAppM ``Module.funcs #[c.M], natE (k - imp)])).getAppFnArgs | throwError "call"
    let fn ← whnf fn
    let zs ← zerosOf (← mkAppM ``Func.locals #[fn])
    let ps := (← listElems (← mkAppM ``FuncType.params #[ft])).size
    let nres := (← listElems (← mkAppM ``FuncType.results #[ft])).size
    let args := mkL avT (S.stk.extract 0 ps).reverse
    let below := mkL avT (S.stk.extract ps S.stk.size)
    let r ← rule g ``WI.call [(`ft, ft), (`fn, fn), (`args, args), (`zs, zs), (`below, below), (`hi, ← mkDecideProof (leE (natE imp) (natE k))),
      (`hf, ← mkEqRefl (← mkAppM ``Option.some #[ft])), (`hn, ← mkEqRefl (← mkAppM ``Option.some #[fn])), (`hr, ← mkEqRefl (natE nres)),
      (`ha, ← mkEqRefl args), (`hb, ← mkEqRefl below), (`hz, ← mkEqRefl (← mkAppM ``List.map #[mkConst ``AV.con, zs]))]
    let g ← r `h
    -- code and state in plain form
    let (``W, #[σ, C, b, s, Q]) := (← instantiateMVars (← g.getType)).getAppFnArgs | throwError "call"
    let S ← msOf s
    go (← changeTo g (mkApp5 (mkConst ``W) σ C (← whnf b) S.toE Q))
  | ``Instr.loop =>
    let (np, nr) ← arity ia[0]!
    unless np == 0 do throwError "a loop with parameters"
    loop g S ia[1]! nr
  | n => throwError "instruction {n}"
where
  q' (r : Name → MetaM MVarId) (n : Name) : L Unit := do go (← r n)
  arity (bt : Expr) : L (Nat × Nat) := do
    let c ← read
    let f (n : Name) : MetaM Nat := do match lit? (← whnf (← mkAppM n #[c.M, bt])) with | some n => return n | none => throwError "arity"
    return (← f ``Module.blockParams, ← f ``Module.blockResults)
  frames (S : MS) (np nr skip : Nat) : MetaM (List (Name × Expr)) := do
    let stk := S.stk.extract skip S.stk.size
    let a := mkL avT (stk.extract 0 np)
    let b := mkL avT (stk.extract np stk.size)
    return [(`nr, natE nr), (`st1, a), (`st2, b), (`h1, ← mkEqRefl a), (`h2, ← mkEqRefl b), (`h3, ← mkEqRefl (natE nr))]
  zerosOf (ls : Expr) : MetaM Expr := do
    let mut out := #[]
    for t in ← listElems ls do
      match (← whnf t).constName! with
      | ``ValType.i32 => out := out.push (avE false (natE 0))
      | ``ValType.i64 => out := out.push (avE true (natE 0))
      | n => throwError "local of type {n}"
    return mkL avT out
  /-- unknown bytes of the start in a value -/
  unknown (v : Expr) : Array Expr := Id.run do
    let mut out := #[]
    for (t, _) in (lin v).ts do
      match t with | .app (.fvar _) _ => out := out.push t | _ => pure ()
    return out
  ltFact (u : Expr) : L Expr := do
    let c ← read
    let .app f b := u | throwError "byte"
    if f == c.f0 then
      for d in ← getLCtx do
        if d.type.isAppOf ``Start then return ← mkAppM ``Start.lt #[d.toExpr, b]
    if c.back.isSome then return ← sorryP (ltE u (natE 256))
    throwError "byte {u}"

/-- a loop: by a summary, or one round after the other -/
partial def loop (g : MVarId) (S : MS) (body : Expr) (nr : Nat) : L Unit := g.withContext do
  let c ← read
  let plan ← (do
    let st ← saveState
    try
      let r ← planLoop g S body nr
      st.restore
      return r
    catch e =>
      let m ← e.toMessageData.toString
      st.restore
      if (← c.need.get).isSome then throw e
      if (← IO.monoMsNow) > c.tmax then throw e
      c.say m!"no summary: {m}"
      return none)
  let (``WI, #[σ, C, _, _, Q]) := (← instantiateMVars (← g.getType)).getAppFnArgs | throwError "loop"
  match plan with
  | none =>
    let r ← rule g ``WI.unroll [(`nr, natE nr), (`hp, ← mkEqRefl (natE 0)), (`h3, ← mkEqRefl (natE nr))]
    let _ := σ; let _ := C; let _ := Q
    let g ← r `h
    go g
  | some p =>
    let N := p.bounds[0]!
    c.say m!"loop: steps {p.step}, at most {N} times, filled from {p.segs}"
    c.used.modify (· + 1)
    let SE ← withLocalDeclD `i NatT fun i => withLocalDeclD `t tauT fun t => do
      mkLambdaFVars #[i, t] (MS.toE ⟨#[], ← p.locs S.loc i t, S.glo, p.memAt S.mem i p.gens⟩)
    let t0 ← p.junk S.loc
    -- iteration 0 is the state before the loop
    let at0 := (SE.beta #[natE 0, t0])
    let l0 := at0.getAppArgs[1]!
    let ls0 ← (← listElems l0).mapM fun v => do
      let (w, n) ← valOf v
      let n := n.headBeta
      if n.isAppOf ``List.getD then
        let some k := lit? n.getAppArgs[2]! | throwError "values"
        return avE w (← listElems n.getAppArgs[1]!)[k]!
      return avE w n
    let hl ← mkExpectedTypeHint (← listEq ls0 S.loc) (← mkEq (mkApp (mkConst ``St.loc) (mkApp2 SE (natE 0) t0)) (mkL avT S.loc))
    let hg ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [1]) (mkApp (mkConst ``List [0]) avT) (mkL avT S.glo)) (← mkEq (mkApp (mkConst ``St.glo) (mkApp2 SE (natE 0) t0)) (mkL avT S.glo))
    let mut hm := refl S.mem
    let mut m := S.mem
    for (b, gf) in p.segs.zip p.gens do
      let m' := mkApp4 (mkConst ``fil) m b (natE 0) gf
      hm := trans m' m S.mem (mkAppN (mkConst ``fil_nil) #[m, gf, b, natE 0, ← mkEqRefl (natE 0)]) hm
      m := m'
    let hm ← mkExpectedTypeHint hm (← mkEq (mkApp (mkConst ``St.mem) (mkApp2 SE (natE 0) t0)) S.mem)
    let hS ← withLocalDeclD `i NatT fun i => withLocalDeclD `t tauT fun t => do
      let nil := mkL avT #[]
      let e ← mkEq (mkApp (mkConst ``St.stk) (mkApp2 SE i t)) nil
      mkLambdaFVars #[i, t] (← mkExpectedTypeHint (← mkEqRefl nil) e)
    let hN ← must (ltE (natE 0) N) "a loop that may not run"
    let r ← rule g ``WI.loop [(`S, SE), (`N, N), (`t0, t0), (`nr, natE nr), (`hp, ← mkEqRefl (natE 0)), (`h3, ← mkEqRefl (natE nr)),
      (`hS, hS), (`hl, hl), (`hg, hg), (`hm, hm), (`hN, hN)]
    let (_, g) ← (← r `hb).introN 3 [`i, `t, `hi]
    g.withContext do
      let (``W, #[σ, C, b, s, Q]) := (← instantiateMVars (← g.getType)).getAppFnArgs | throwError "loop"
      go (← changeTo g (mkApp5 (mkConst ``W) σ C b (← msOf s.headBeta).toE Q))

/-- the guess, from trial runs whose proofs are thrown away -/
partial def planLoop (g : MVarId) (S : MS) (body : Expr) (nr : Nat) : L (Option Plan) := g.withContext do
  let c ← read
  let (``WI, #[σ, C, _, _, Q]) := (← instantiateMVars (← g.getType)).getAppFnArgs | throwError "loop"
  let some set ← assigned body | throwError "the body has a loop or a call"
  let ty ← inferType Q
  let anyQ := mkLambda `r .default ty.bindingDomain! (mkConst ``True)
  let anyB := mkLambda `s .default (mkConst ``St) (mkConst ``True)
  let goal (s : MS) : MetaM MVarId := do
    let lq := mkApp4 (mkConst ``loopQ) anyB (natE nr) (mkL avT S.stk) anyQ
    return (← mkFreshExprSyntheticOpaqueMVar (mkApp5 (mkConst ``W) σ C body s.toE lq)).mvarId!
  c.trials.modify (· + 1)
  -- 1. from unknown locals and an unknown memory
  let decls := (Array.range S.loc.size).map fun k => (Name.mkSimple s!"x{k}", fun (_ : Array Expr) => (pure NatT : MetaM Expr))
  let p : Plan ← withLocalDeclsD decls fun xs => withLocalDeclD `mem memT fun fh => do
    let mut loc := #[]
    for k in [0:S.loc.size] do
      let (w, _) ← valOf S.loc[k]!
      loc := loc.push (if set.contains k then avE w xs[k]! else S.loc[k]!)
    let ref ← IO.mkRef #[]
    let base := (← getLCtx).numIndices
    withReader (fun c => { c with loose := true, back := some ref, base := base }) do go (← goal ⟨#[], loc, S.glo, fh⟩)
    let bs ← ref.get
    if bs.isEmpty then throwError "no way back to the head"
    -- growth
    let mut step : Array (Option Int) := #[]
    for k in [0:S.loc.size] do
      if !set.contains k then step := step.push (some 0); continue
      let mut d : Option (Option Int) := none
      for b in bs do
        let n := (← valOf b.loc[k]!).2
        let e := ((lin n).sub (lin xs[k]!)).const?
        d := match d with | none => some e | some e' => if e' == e then some e else some none
      step := step.push (d.getD none)
    -- places
    let first := bs[0]!
    let stores ← newStores fh first.mem
    for b in bs do
      unless (← newStores fh b.mem).map (·.1) == stores.map (·.1) do throwError "stores differ from path to path"
    let init ← S.loc.mapM fun v => return (← valOf v).2
    let slope (l : Lin) : Except String Int := do
      let mut s : Int := 0
      for (t, k) in l.ts do
        for (x, j) in xs.zipIdx do
          if t == x then
            match step[j]! with
            | some d => s := s + k * d
            | none => throw "the place of a store depends on a value that is read"
          else if t.containsFVar x.fvarId! then throw "the place of a store is not linear"
      return s
    let atStart (e : Expr) : Expr := cn (e.replaceFVars xs init)
    let mut segs := #[]
    for (a, vs) in stores do
      let n := (← listElems vs).size
      match slope (lin a) with
      | .error e => throwError e
      | .ok s =>
        unless s == n do throwError "{n} bytes are stored every {s} bytes"
        unless n == 1 do throwError "a store of {n} bytes"
      segs := segs.push (atStart a)
    -- the bound
    let bounds ← withLocalDeclD `i NatT fun i => do
      let mut out := #[]
      let mut now := #[]
      for v in init, s in step, x in xs do
        now := now.push (match s with | some d => ((lin v).add ((lin i).scale d)).toE | none => x)
      for b in bs do
        for h in b.hyps do
          let h := h.replaceFVars xs now
          if h.hasAnyFVar fun f => xs.any (·.fvarId! == f) || f == fh.fvarId! then continue
          if let some N := boundOf h i then unless out.contains N do out := out.push N
      return out
    if bounds.isEmpty then throwError "no condition bounds the number of iterations: {(bs.map (·.hyps)).toList}"
    return { step, segs, bounds }
  c.say m!"plan: steps {p.step}, bounds {p.bounds}, filled from {p.segs}"
  -- 2. from the state of iteration `i`, for the bytes; the first bound that is proved to hold
  let mut last : Option Exception := none
  for N in p.bounds do
    let st ← saveState
    try
      let r ← withLocalDeclD `i NatT fun i => withLocalDeclD `t tauT fun t => withLocalDeclD `hi (ltE i N) fun _ => do
        discard <| must (ltE (natE 0) N) "a loop that may not run"
        let gs := p.segs.mapIdx fun k _ => (Name.mkSimple s!"g{k}", fun (_ : Array Expr) => (pure memT : MetaM Expr))
        withLocalDeclsD gs fun gs => do
          let ref ← IO.mkRef #[]
          let base := (← getLCtx).numIndices
          let loc ← p.locs S.loc i t
          let m1 := p.memAt S.mem i gs
          withReader (fun c => { c with back := some ref, base := base }) do go (← goal ⟨#[], loc, S.glo, m1⟩)
          let mut gens : Array Expr := #[]
          for b in ← ref.get do
            let vals ← (← newStores m1 b.mem).mapM fun (_, vs) => do
              let v := (← listElems vs)[0]!
              if v.hasAnyFVar fun f => f == t.fvarId! || gs.any (·.fvarId! == f) then throwError "a stored value depends on earlier iterations: {v}"
              mkLambdaFVars #[i] v
            if gens.isEmpty then gens := vals
            else unless gens == vals do throwError "the stored values differ from path to path"
          return { p with bounds := #[N], gens := gens }
      return some r
    catch e => st.restore; if (← c.need.get).isSome then throw e; last := some e
  match last with | some e => throw e | none => return none
end

end Wasm2Lean.Contract.Lp
