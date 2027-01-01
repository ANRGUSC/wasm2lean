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
import Wasm2Lean.Contract.Rounds
import Wasm2Lean.Contract.Arith
import Wasm2Lean.Contract.Claim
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
theorem and_high {a k : Nat} (ha : a < 4294967296) (hk : k ≤ 32) : a &&& (4294967296 - 2 ^ k) = 2 ^ k * (a / 2 ^ k) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_two_pow_mul, Nat.testBit_div_two_pow, show 4294967296 - 2 ^ k = 2 ^ 32 - (2 ^ k - 1 + 1) by
    have := Nat.two_pow_pos k; omega, Nat.testBit_two_pow_sub_succ (by have := Nat.pow_lt_pow_right (a := 2) (by decide) (Nat.lt_of_le_of_lt hk (by decide : 32 < 33)); have := Nat.pow_le_pow_right (n := 2) (by decide) hk; have := Nat.two_pow_pos k; omega), Nat.testBit_two_pow_sub_one]
  by_cases h : k ≤ i
  · by_cases h2 : i < 32
    · simp [h, h2, Nat.not_lt.mpr h, show k + (i - k) = i by omega, show i - k + k = i by omega]
    · have : a.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (n := 2) (i := 32) (by decide) (by omega)))
      simp [this, show k + (i - k) = i by omega, show i - k + k = i by omega]
  · simp [h, Nat.lt_of_not_le h]
/-- a mask that clears the low bits -/
theorem and32_high {a b k p : Nat} (ha : a < 4294967296) (hk : k ≤ 32) (hb : b % 4294967296 = 4294967296 - 2 ^ k) (hp : 2 ^ k = p) :
    (bin32 .and (.ofNat 32 a) (.ofNat 32 b)).toNat = p * (a / p) := by rw [b32_and, hb, Nat.mod_eq_of_lt ha, and_high ha hk, hp]

/-! ### the first place of a byte in a list -/

section
variable [inst : BEq (BitVec 8)] [LawfulBEq (BitVec 8)] {l : Bs} {c d : BitVec 8} {j : Nat}
theorem first_ne (h : ¬ (l.getD j d).toNat = c.toNat) : l.length ≤ l.idxOf c ∨ j ≠ l.idxOf c := by
  by_cases hl : l.idxOf c < l.length
  · refine .inr fun e => h ?_
    subst e
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]
    exact congrArg _ (List.getElem_idxOf hl)
  · exact .inl (by omega)
theorem first_le (h : (l.getD j d).toNat = c.toNat) : l.length ≤ j ∨ l.idxOf c ≤ j := by
  have h := BitVec.eq_of_toNat_eq h
  by_cases hj : j < l.length
  · refine .inr (Nat.le_of_not_lt fun hlt => ?_)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj] at h
    have := List.not_of_lt_findIdx (p := (· == c)) (xs := l) (i := j) (by simpa [List.idxOf] using hlt)
    simp only [Option.getD_some] at h
    simp [h] at this
  · exact .inl (by omega)
end

theorem pow_lt32 {k : Nat} (h : k < 32) : 2 ^ k < 4294967296 := Nat.pow_lt_pow_right (by decide) h
theorem rdB_cons {f : Nat → Nat} {a a' n x y v : Nat} (ha : a + 1 = a') (h1 : f a = x) (h2 : rdB f a' n = y) (hv : x + 256 * y = v) :
    rdB f a (n+1) = v := by subst ha; show f a + 256 * rdB f (a+1) n = v; rw [h1, h2, hv]
theorem at_reg {f g : Nat → Nat} {p n b d v : Nat} (h : ∀ i, i < n → f (p + i) = g i) (hb : b = p + d) (hd : d < n) (hv : g d = v) : f b = v := by
  rw [hb, h d hd, hv]
theorem ne_of_iff {p q : Prop} (h : p ↔ q) (hp : ¬ p) : ¬ q := fun hq => hp (h.mpr hq)
theorem val_ite {p : Prop} [Decidable p] {x v w : Nat} (h1 : p → x = v) (h2 : ¬ p → x = w) : x = if p then v else w := by
  by_cases h : p
  · rw [if_pos h]; exact h1 h
  · rw [if_neg h]; exact h2 h
theorem ite_low {p : Prop} [Decidable p] {a b v w : Nat} (h1 : a % 256 = v) (h2 : b % 256 = w) : (if p then a else b) % 256 = if p then v else w := by
  by_cases h : p
  · rw [if_pos h, if_pos h]; exact h1
  · rw [if_neg h, if_neg h]; exact h2
theorem of_nn {p : Prop} (h : ¬¬p) : p := Classical.not_not.mp h
theorem ite_eq2 {p : Prop} [Decidable p] {a b a' b' : Nat} (h1 : a = a') (h2 : b = b') : (if p then a else b) = if p then a' else b' := by rw [h1, h2]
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
theorem getD_app (a b : Bs) (i : Nat) (d : BitVec 8) : (a ++ b).getD i d = if i < a.length then a.getD i d else b.getD (i - a.length) d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append]; split <;> rfl
theorem getD_rep (n i : Nat) (x : BitVec 8) (d : BitVec 8) : (List.replicate n x).getD i d = if i < n then x else d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl
theorem getD_take (l : Bs) (n i : Nat) (d : BitVec 8) : (l.take n).getD i d = if i < n then l.getD i d else d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take]; split <;> rfl
theorem getD_drop (l : Bs) (n i : Nat) (d : BitVec 8) : (l.drop n).getD i d = l.getD (n + i) d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
theorem getD_cons (x : BitVec 8) (l : Bs) (i : Nat) (d : BitVec 8) : (x :: l).getD i d = if i = 0 then x else l.getD (i - 1) d := by
  cases i with
  | zero => rfl
  | succ i => simp
theorem getD_map (l : Bs) (h : BitVec 8 → BitVec 8) (i : Nat) (d : BitVec 8) : (l.map h).getD i d = if i < l.length then h (l.getD i d) else d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases c : i < l.length
  · rw [if_pos c, List.getElem?_eq_getElem c]; rfl
  · rw [if_neg c, List.getElem?_eq_none (by omega)]; rfl
theorem getD_dropLast (l : Bs) (i : Nat) (d : BitVec 8) : l.dropLast.getD i d = if i < l.length - 1 then l.getD i d else d := by
  rw [List.dropLast_eq_take, getD_take]
theorem getD_nil (i : Nat) (d : BitVec 8) : ([] : Bs).getD i d = d := by simp
/-! the same one step at a time: `j` is the place in the part -/
section
variable {a b l : Bs} {i j n : Nat} {x v d : BitVec 8}
theorem at_app1 (hn : a.length = n) (h : i < n) (hv : a.getD i d = v) : (a ++ b).getD i d = v := by rw [getD_app, if_pos (by omega)]; exact hv
theorem at_app2 (hn : a.length = n) (h : i = n + j) (hv : b.getD j d = v) : (a ++ b).getD i d = v := by
  rw [getD_app, if_neg (by omega), show i - a.length = j by omega]; exact hv
theorem at_cons1 (h : i = 0) : (x :: l).getD i d = x := by subst h; rfl
theorem at_cons2 (h : i = j + 1) (hv : l.getD j d = v) : (x :: l).getD i d = v := by subst h; exact hv
theorem at_take1 (h : i < n) (hv : l.getD i d = v) : (l.take n).getD i d = v := by rw [getD_take, if_pos h]; exact hv
theorem at_take2 (h : n ≤ i) : (l.take n).getD i d = d := by rw [getD_take, if_neg (by omega)]
theorem at_drop (h : j = n + i) (hv : l.getD j d = v) : (l.drop n).getD i d = v := by rw [getD_drop, ← h]; exact hv
theorem at_rep1 (h : i < n) : (List.replicate n x).getD i d = x := by rw [getD_rep, if_pos h]
theorem at_rep2 (h : n ≤ i) : (List.replicate n x).getD i d = d := by rw [getD_rep, if_neg (by omega)]
theorem at_last1 (hn : l.length = n) (h : i < n - 1) (hv : l.getD i d = v) : l.dropLast.getD i d = v := by rw [getD_dropLast, if_pos (by omega)]; exact hv
theorem at_last2 (hn : l.length = n) (h : n - 1 ≤ i) : l.dropLast.getD i d = d := by rw [getD_dropLast, if_neg (by omega)]
theorem at_map1 {f : BitVec 8 → BitVec 8} (hn : l.length = n) (h : i < n) (hv : l.getD i d = v) : (l.map f).getD i d = f v := by
  rw [getD_map, if_pos (by omega), hv]
theorem at_map2 {f : BitVec 8 → BitVec 8} (hn : l.length = n) (h : n ≤ i) : (l.map f).getD i d = d := by rw [getD_map, if_neg (by omega)]
theorem at_same (h : i = j) : l.getD i d = l.getD j d := by rw [h]
end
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

theorem byte_of {f : Nat → Nat} {x v : Nat} {b : BitVec 8} (h : f x = v) (h' : v = b.toNat) : BitVec.ofNat 8 (f x) = b := by rw [h, h', ofNat_self]
theorem byte_num {f : Nat → Nat} {x v : Nat} (h : f x = v) : BitVec.ofNat 8 (f x) = BitVec.ofNat 8 v := by rw [h]
theorem with_out {Φ : Bs → Prop} (f : Nat → Nat) (p n : Nat)
    (h : ∀ L : Bs, L.length = n → (∀ i, i < n → L.getD i 0 = BitVec.ofNat 8 (f (p + i))) → Φ L) : Φ (outL f p n) :=
  h _ (length_outL f p n) fun _ hi => getD_outL hi

/-! ### numbers as linear forms -/

abbrev NatT : Expr := mkConst ``Nat
def M32 : Nat := 4294967296
def natE (n : Nat) : Expr := mkNatLit n
def addE (a b : Expr) : Expr := mkNatAdd a b
def modE (a : Expr) (m : Nat) : Expr := mkApp6 (mkConst ``HMod.hMod [0,0,0]) NatT NatT NatT (mkApp2 (mkConst ``instHMod [0]) NatT (mkConst ``Nat.instMod)) a (natE m)
def divE (a : Expr) (m : Nat) : Expr := mkApp6 (mkConst ``HDiv.hDiv [0,0,0]) NatT NatT NatT (mkApp2 (mkConst ``instHDiv [0]) NatT (mkConst ``Nat.instDiv)) a (natE m)
def eqE (a b : Expr) : Expr := mkApp3 (mkConst ``Eq [1]) NatT a b
def leE (a b : Expr) : Expr := mkNatLE a b
def ltE (a b : Expr) : Expr := mkApp4 (mkConst ``LT.lt [0]) (mkConst ``Nat) (mkConst ``instLTNat) a b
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
  deriving Inhabited

structure Rc where
  M : Expr
  hb : Nat
  regs : Array Reg
  f0 : Expr
  sz : Expr
  tmax : Nat
  /-- side conditions are taken as true: first trial run only -/
  loose : Bool := false
  back : Option (IO.Ref (Array Back)) := none
  /-- in the body of a loop with a summary: a load has one value, with conditions if need be -/
  merge : Bool := false
  /-- conditions in the value of the load at hand -/
  conds : Nat := 0
  /-- conditions in all parts of that value -/
  merges : IO.Ref Nat
  /-- case distinctions that loads made on this path -/
  splits : Nat := 0
  /-- rounds of the loop at hand that were unrolled on this path -/
  round : Nat := 0
  /-- hypotheses up to here are not conditions of the path of a trial run -/
  base : Nat := 0
  own : IO.Ref (Array (Nat × Nat))
  /-- `sub l : within l own = true` for every `l`: an assumption of the run, which is replaced by proofs for the lists `l` that were used
      when `own` is known -/
  sub : Expr
  /-- the obligation at a return, given `post` applied -/
  fin : MVarId → MetaM Unit
  used : IO.Ref Nat
  trials : IO.Ref Nat
  steps : IO.Ref Nat
  rounds : IO.Ref Nat
  need : IO.Ref (Option (Option Nat))
  /-- the globals at the start -/
  glo0 : Array Expr
  /-- the data segments (start, bytes), whether they may be assumed, the fact about them, and the fact that the host has no table -/
  dat : List (Nat × Nat)
  rom : List (Nat × Nat × Nat)
  datP : Expr
  tabP : Expr
  /-- `G i` is the unknown start value of global `i` -/
  gfun : Expr
  say : MessageData → MetaM Unit
  /-- a run by rounds: loops are followed round by round, every computed word gets a name, and the contract is evaluated as far as the path has come -/
  walk : Option Rounds.Walk := none
abbrev L := ReaderT Rc MetaM

initialize clock : IO.Ref (Std.HashMap String (Nat × Nat)) ← IO.mkRef {}
/-- time spent in `x`, summed under a name -/
def timed {α} (what : String) (x : L α) : L α := do
  let t0 ← IO.monoNanosNow
  let r ← x
  let t1 ← IO.monoNanosNow
  clock.modify fun m => m.insert what (((m.getD what (0, 0)).1 + 1), (m.getD what (0, 0)).2 + (t1 - t0) / 1000)
  return r
/-- `p` from the hypotheses `hs` by linear arithmetic: `omega` without the tactic around it, which looks at the whole context -/
def omWith (hs : Array Expr) (p : Expr) : MetaM (Option Expr) := do
  let g ← mkFreshExprSyntheticOpaqueMVar p
  let st ← saveState
  try
    let n := (← getLCtx).numIndices
    if let some g' ← g.mvarId!.falseOrByContra then
      g'.withContext do
        let mut hs := hs.toList
        for d in ← getLCtx do if d.index ≥ n && !d.isImplementationDetail then hs := d.toExpr :: hs
        let m ← mkFreshExprSyntheticOpaqueMVar (← g'.getType)
        Tactic.Omega.omega hs m.mvarId!
        -- a theorem of its own, because these proofs are long
        g'.assign (← mkAuxTheorem (← g'.getType) (← instantiateMVars m) (zetaDelta := true))
    return some (← instantiateMVars g)
  catch _ => st.restore; return none

/-- the value of a statement about numbers without variables -/
partial def evalP? (p : Expr) : Option Bool := do
  match p.getAppFnArgs with
  | (``Eq, #[_, a, b]) => return (← num a) == (← num b)
  | (``LE.le, #[_, _, a, b]) => return (← num a) ≤ (← num b)
  | (``LT.lt, #[_, _, a, b]) => return (← num a) < (← num b)
  | (``Not, #[q]) => return !(← evalP? q)
  | (``Or, #[a, b]) => return (← evalP? a) || (← evalP? b)
  | (``Iff, #[a, b]) => return (← evalP? a) == (← evalP? b)
  | _ => none
where
  num (e : Expr) : Option Nat := do
    if let some n := lit? e then return n
    match e.getAppFnArgs with
    | (``HAdd.hAdd, #[_, _, _, _, a, b]) => return (← num a) + (← num b)
    | (``HSub.hSub, #[_, _, _, _, a, b]) => return (← num a) - (← num b)
    | (``HMul.hMul, #[_, _, _, _, a, b]) => return (← num a) * (← num b)
    | (``HMod.hMod, #[_, _, _, _, a, b]) => return (← num a) % (← num b)
    | (``HDiv.hDiv, #[_, _, _, _, a, b]) => return (← num a) / (← num b)
    | _ => none

/-- Statements proved so far, and statements that did not follow, with the last hypothesis at that time.  A proof is used again where its
    hypotheses are there. -/
initialize known : IO.Ref (Std.HashMap Expr Expr) ← IO.mkRef {}
initialize unknown_ : IO.Ref (Std.HashMap Expr FVarId) ← IO.mkRef {}

/-- Linear arithmetic, first with the hypotheses that speak about the same numbers and have no alternatives, then with all. -/
partial def om (p : Expr) : L (Option Expr) := do
  let p ← instantiateMVars p
  if p.hasMVar then return none
  if !p.hasFVar then if let some b := evalP? p then
    if !b then return none
    let i ← synthInstance (mkApp (mkConst ``Decidable) p)
    return some (mkApp3 (mkConst ``of_decide_eq_true) p i (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)))
  if let some (_, a, b) := p.eq? then if a == b then return some (← mkEqRefl a)
  let l ← getLCtx
  if let some h := (← known.get)[p]? then
    -- its theorems must be there as well: those of a trial run are thrown away with it
    let env ← getEnv
    if !(h.hasAnyFVar fun f => !l.contains f) && h.getUsedConstants.all env.contains then return some h
  let some last := l.lastDecl | return none
  if (← unknown_.get)[p]? == some last.fvarId then return none
  let r ← om' p
  match r with
  | some h => known.modify (·.insert p h)
  | none => unknown_.modify (·.insert p last.fvarId)
  return r
where om' (p : Expr) : L (Option Expr) := do
  let mut near := #[]
  let mut all := #[]
  let vars := (collectFVars {} p).fvarSet
  for d in ← getLCtx do
    if d.isImplementationDetail || d.type.isForall then continue
    let t ← instantiateMVars d.type
    let u := match t.getAppFnArgs with | (``Not, #[u]) => u | _ => t
    unless u.isAppOf ``Eq || u.isAppOf ``LE.le || u.isAppOf ``LT.lt || u.isAppOf ``Or || u.isAppOf ``And do continue
    if t.isAppOf ``Or then
      -- two regions are apart: of use only for a statement about both, and each alternative costs a case
      unless (← read).regs.all fun r => (t.find? (· == r.addr)).isNone || (p.find? (· == r.addr)).isSome || p.isConstOf ``False do continue
      all := all.push d.toExpr
      continue
    all := all.push d.toExpr
    if t.hasAnyFVar vars.contains || t.isConstOf ``False then near := near.push d.toExpr
  let r ← timed "omega near" (omWith near p)
  if r.isSome || near.size == all.size then return r
  let r ← timed "omega all" (omWith all p)
  if r.isNone then clock.modify fun m => m.insert "omega no" ((m.getD "omega no" (0, 0)).1 + 1, 0)
  return r

def sorryP (p : Expr) : MetaM Expr := mkSorry p true
/-- proof of a statement about numbers, if there is one -/
def try? (p : Expr) : L (Option Expr) := do
  if (← read).loose then return none
  om p
/-- a side condition -/
def must (p : Expr) (what : String) : L Expr := do
  if (← read).loose then return ← sorryP p
  if let some h ← om p then return h
  let lc := (← getLCtx).foldl (init := #[]) fun a d => if d.isImplementationDetail then a else a.push d.type
  let lc ← lc.filterM fun t => do isProp (← inferType t) <&> fun _ => !(t.isAppOf ``Start) && !t.isForall
  throwError "{what}: {p}\nfrom {lc.toList.take 40}"
/-- a candidate that may be wrong: in the first trial run the first candidate is taken -/
def may (p : Expr) : L (Option Expr) := do
  if (← read).loose then return some (← sorryP p)
  om p

def tick : L Unit := do
  Core.checkSystem "loops"
  -- several times what any proof so far has needed; a run that goes on beyond this is lost, and its memory grows
  if (← (← read).steps.modifyGet fun n => (n, n+1)) ≥ 25000 then throwError "too many steps"
  if (← IO.monoMsNow) > (← read).tmax then throwError "time limit"

/-- Applies a theorem: arguments are given by name, the others are unified or come back by name. -/
def rule' (g : MVarId) (nm : Name) (args : List (Name × Expr)) : MetaM (Name → MetaM MVarId) := g.withContext do
  let info ← getConstInfo nm
  let ls ← mkFreshLevelMVars info.levelParams.length
  let c := mkConst nm ls
  let (ms, bis, concl) ← forallMetaTelescope (info.type.instantiateLevelParams info.levelParams ls)
  let mut names := #[]
  for m in ms do names := names.push (← m.mvarId!.getDecl).userName
  let find (n : Name) : Option Nat := names.findIdx? (· == n)
  let pre := args.filter fun (n, _) => match find n with | some i => !(bis[i]! == .default && i > 0 && (n.toString.startsWith "h")) | none => false
  for (n, v) in pre do
    let some i := find n | throwError "{nm} has no {n}"
    unless ← isDefEq ms[i]! v do throwError "{nm}: {n}"
  unless ← isDefEq concl (← g.getType) do throwError "{nm} does not apply"
  for (n, v) in args do
    let some i := find n | throwError "{nm} has no {n}"
    unless ← ms[i]!.mvarId!.isAssigned do ms[i]!.mvarId!.assign v
  for (m, bi) in ms.zip bis do
    if bi.isInstImplicit then unless ← m.mvarId!.isAssigned do m.mvarId!.assign (← synthInstance (← instantiateMVars (← m.mvarId!.getType)))
  g.assign (mkAppN c ms)
  return fun n => match find n with
    | some i => pure ms[i]!.mvarId!
    | none => throwError "{nm} has no {n}"

def litW (e : Expr) : MetaM Nat := do
  match lit? (← whnf e) with
  | some n => return n
  | none => throwError "literal {e}"

def rule (g : MVarId) (nm : Name) (args : List (Name × Expr)) : L (Name → MetaM MVarId) := timed "rule" (rule' g nm args)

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
    let mut d := d.headBeta
    while d.isAppOf ``St.mem do
      let s ← whnf d.appArg!
      unless s.isAppOfArity ``St.mk 4 do throwError "memory"
      d := s.appArg!.headBeta
    return d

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
  if let (some m, some n) := (lit? a, lit? b) then
    if let some o := opOf on then
      let v := natE (bin32 o (.ofNat 32 m) (.ofNat 32 n)).toNat
      return (v, ← mkExpectedTypeHint (← mkEqRefl v) (eqE x (modE v M32)), #[])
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
      else ends (mkAppN (mkConst ``shr32_at) #[a, b, k, p, hb, hp]) (if n == 0 then [cn a] else
        -- the parts that are multiples, without what is below them
        let l := lin a
        let p : Int := 2 ^ n
        let hi : Lin := ⟨l.c / p, l.ts.filterMap fun (t, k) => if k % p == 0 then some (t, k / p) else none⟩
        [hi.toE, divE (cn a) (2 ^ n)])
    | none =>
      if on == ``IBinOp.shrU then return ← ends (norm ``b32_shrU) []
      let p ← mkAppM ``HPow.hPow #[natE 2, k]
      let some hk ← may (ltE k (natE 32)) | ends (norm ``b32_shl) []
      let fact := (ltE p (natE M32), mkApp2 (mkConst ``pow_lt32) k hk)
      let v := match (lin a).const? with | some c => ((lin p).scale c).toE | none => mkNatMul a p
      -- the fact is needed for the value
      let r ← withLocalDeclD `hf fact.1 fun hf => withLocalDeclD `hp (ltE (natE 0) p) fun hp => do
        let (r, h, _) ← ends (mkAppN (mkConst ``shl32_at) #[a, b, k, p, hb, ← mkEqRefl p]) [v]
        return (r, (← mkLambdaFVars #[hf, hp] h).beta #[fact.2, mkApp (mkConst ``Nat.two_pow_pos) k])
      -- `omega` knows no sign of a power
      return (r.1, r.2, #[fact, (ltE (natE 0) p, mkApp (mkConst ``Nat.two_pow_pos) k)])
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
      -- a mask that clears low bits
      if let some k := powOf? (M32 - n) then if !sw && n < M32 then
        if let some ha ← may (ltE a (natE M32)) then
          let p := natE (2 ^ k)
          let pw ← mkAppM ``HPow.hPow #[natE 2, natE k]
          let hb ← mkExpectedTypeHint (← mkEqRefl b) (eqE (modE b M32) (mkNatSub (natE M32) pw))
          let hp ← mkExpectedTypeHint (← mkEqRefl p) (eqE pw p)
          let hk ← mkDecideProof (leE (natE k) (natE 32))
          return ← ends (mkAppN (mkConst ``and32_high) #[a, b, natE k, p, ha, hk, hb, hp]) [((lin (divE (cn a) (2 ^ k))).scale (2 ^ k)).toE]
      ends (norm ``b32_and) []
    | none => ends (norm ``b32_and) []
  | ``IBinOp.or => ends (norm ``b32_or) []
  | ``IBinOp.xor => ends (norm ``b32_xor) []
  | _ => return (x, mkApp (mkConst ``self32) x.appArg!, #[])
where
  opOf (n : Name) : Option IBinOp := match n with
    | ``IBinOp.add => some .add | ``IBinOp.sub => some .sub | ``IBinOp.mul => some .mul | ``IBinOp.divU => some .divU | ``IBinOp.remU => some .remU
    | ``IBinOp.and => some .and | ``IBinOp.or => some .or | ``IBinOp.xor => some .xor | ``IBinOp.shl => some .shl | ``IBinOp.shrU => some .shrU
    | ``IBinOp.shrS => some .shrS | _ => none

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

/-- `m = n`: by omega, or the same byte of a list at places that are equal by omega -/
partial def eqN? (m n : Expr) : L (Option Expr) := do
  if m == n then return some (← mkEqRefl m)
  if let (some (l, i, d), some (l', j, d')) := (byte? m, byte? n) then
    if l == l' && d == d' then
      let some h ← eqN? i j | return none
      let f := mkLambda `i .default NatT (mkApp2 (mkConst ``BitVec.toNat) (natE 8) (mkApp4 (mkConst ``List.getD [0]) (mkApp (mkConst ``BitVec) (natE 8)) l (.bvar 0) d))
      return some (← mkExpectedTypeHint (← mkCongrArg f h) (eqE m n))
  if let (``ite, #[t, p, d, a, b], ``ite, #[_, p', _, a', b']) := (m.getAppFn.constName?.getD .anonymous, m.getAppArgs, n.getAppFn.constName?.getD .anonymous, n.getAppArgs) then
    if p == p' then
      let some h1 ← eqN? a a' | return none
      let some h2 ← eqN? b b' | return none
      let _ := t
      return some (← mkExpectedTypeHint (mkAppN (mkConst ``ite_eq2) #[p, d, a, b, a', b', h1, h2]) (eqE m n))
  try? (eqE m n)
where
  byte? (e : Expr) : Option (Expr × Expr × Expr) := do
    let (``BitVec.toNat, #[_, g]) := e.getAppFnArgs | none
    let (``List.getD, #[_, l, i, d]) := g.getAppFnArgs | none
    return (l, i, d)

mutual
/-- `(v, proof of f b = v)`.  In the body of a loop with a summary a case distinction becomes part of the value: what an iteration
    stores has to be one function of the index. -/
partial def readAt (f b : Expr) : L Rd := do
  let r ← readAt0 f b
  let .split p := r | return r
  unless (← read).merge do return r
  -- both sides of every condition are read, so without a limit on their number a load could take all memory
  let c ← read
  if c.conds == 0 then c.merges.set 0
  if c.conds ≥ 14 || (← c.merges.modifyGet fun n => (n, n+1)) ≥ 60 then throwError "a load with too many cases"
  let side (q : Expr) : L (Option (Expr × Expr)) := withLocalDeclD `hc q fun h => withReader (fun c => { c with conds := c.conds + 1 }) do
    let .val v pf ← readAt f b | return none
    if v.containsFVar h.fvarId! then return none
    return some (v, ← mkLambdaFVars #[h] pf)
  let some (v1, h1) ← side p | return r
  let some (v2, h2) ← side (mkApp (mkConst ``Not) p) | return r
  let d ← synthInstance (mkApp (mkConst ``Decidable) p)
  let v := mkApp5 (mkConst ``ite [1]) NatT p d v1 v2
  return .val v (mkAppN (mkConst ``val_ite) #[p, d, .app f b, v1, v2, h1, h2])
partial def readAt0 (f b : Expr) : L Rd := do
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
    if n == 1 then return .split (eqE b (cn a))
    if (← try? (leE a b)).isNone then return .split (ltE b (cn a))
    for j in [0:n] do
      let p := eqE b (cn (addE a (natE j)))
      if (← try? (mkApp (mkConst ``Not) p)).isNone then return .split p
    throwError "place of a load"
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
        -- the normal form of the value, if it is the same term or proved equal; otherwise the value as it is
        if v == (Expr.app gf d).headBeta then return .val v (mkAppN (mkConst ``fil_in) #[f', gf, a, n, b, d, v, h1, h2, hv])
        let w := v
        let v := (Expr.app gf d).headBeta
        if let some h ← eqN? v w then return .val w (mkAppN (mkConst ``fil_in) #[f', gf, a, n, b, d, w, h1, h2, h])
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
    -- a data segment
    if f == c.f0 && !c.loose then
      if let some a := lit? b' then
        if c.dat.any fun (s, n) => s ≤ a && a < s + n then
          let some x := romB c.rom a | (do c.need.set (some none); throwError "needs a start value: the data segments")
          let o ← mkAppM ``Option.some #[natE x]
          let ty := (← instantiateMVars (← inferType c.datP))
          let .forallE _ _ (.forallE _ _ (.forallE _ hty _ _) _) _ := ty | throwError "data"
          let h ← mkExpectedTypeHint (← mkEqRefl o) (hty.instantiateRev #[b, natE x])
          return .val (natE x) (mkApp3 c.datP b (natE x) h)
      else
        if c.walk.isSome then if let some r ← tableAt c b b' then return r
        for (s, n) in c.dat do
          if (← try? (orE (ltE b' (natE s)) (leE (natE (s + n)) b'))).isNone then throwError "a data segment at a place that is not known"
    -- a byte nothing is known of
    if b' == b then return .val (.app f b) (← mkEqRefl (.app f b))
    let some h ← may (eqE b b') | return .val (.app f b) (← mkEqRefl (.app f b))
    return .val (.app f b') (← mkCongrArg f h)
where
  b8 (n : Nat) : Expr := mkApp2 (mkConst ``BitVec.ofNat) (natE 8) (natE n)
  /-- a byte of a data segment at a place `c0 + Σ k * x` with a bound for every `x` -/
  tableAt (c : Rc) (b b' : Expr) : L (Option Rd) := do
    let l := lin b'
    if l.c < 0 || l.ts.isEmpty then return none
    let c0 := l.c.toNat
    let some (s, n) := c.dat.find? fun (s, n) => s ≤ c0 && c0 < s + n | return none
    let mut N := 1
    for (t, k) in l.ts do
      if k ≤ 0 then return none
      let mut up : Option Nat := none
      for d in ← getLCtx do
        if let some x := Rounds.ofFact? (← instantiateMVars d.type) d.toExpr then if x.x == t then up := lit? x.B
      let some B := up | return none
      N := N + k.toNat * B
    unless c0 + N ≤ s + n && N ≤ 4096 do return none
    let i := (Lin.mk 0 l.ts).toE
    let some h1 ← try? (eqE b (addE (natE c0) i)) | return none
    let some h2 ← try? (ltE i (natE N)) | return none
    let some bs := (List.range N).mapM fun j => romB c.rom (c0 + j) | (do c.need.set (some none); throwError "needs a start value: the data segments")
    let tbl := natE (bs.foldr (fun b r => b + 256 * r) 0)
    let some rom := (← instantiateMVars (← inferType c.datP)).find? fun e => e.isAppOfArity ``romB 2 | throwError "data"
    let rom := rom.appFn!.appArg!
    let ok ← mkExpectedTypeHint (← mkEqRefl (mkConst ``Bool.true)) (mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) (mkApp4 (mkConst ``tabOk) rom (natE c0) tbl (natE N)) (mkConst ``Bool.true))
    c.say m!"a table of {N} bytes"
    return some (.val (mkApp2 (mkConst ``tab) tbl i) (mkAppN (mkConst ``at_tab) #[rom, c.f0, c.datP, natE c0, tbl, natE N, ok, b, i, h1, h2]))

end

/-- `n` bytes from `a` on as one number -/
partial def readW (f a : Expr) (n : Nat) : L Rd := do
  match n with
  | 0 => return .val (natE 0) (← mkExpectedTypeHint (← mkEqRefl (natE 0)) (eqE (mkApp3 (mkConst ``rdB) f a (natE 0)) (natE 0)))
  | n+1 =>
    let r1 ← readAt f a
    let .val x h1 := r1 | return r1
    let a' := cn (addE a (natE 1))
    let r2 ← readW f a' n
    let .val y h2 := r2 | return r2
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
  if n == 1 then if let (``ite, #[_, p, d, a, b]) := x.getAppFnArgs then
    let (v, hv) ← low a
    let (w, hw) ← low b
    let u := mkApp5 (mkConst ``ite [1]) NatT p d v w
    let h := mkAppN (mkConst ``ite_low) #[p, d, a, b, v, w, hv, hw]
    return (#[u], mkApp4 (mkConst ``And.intro) (eqE (modE x 256) u) (mkConst ``True) h (mkConst ``True.intro))
  go x (lin x) n
where
  /-- `(v, x % 256 = v)` -/
  low (x : Expr) : L (Expr × Expr) := do
    if let (``ite, #[_, p, d, a, b]) := x.getAppFnArgs then
      let (v, hv) ← low a
      let (w, hw) ← low b
      return (mkApp5 (mkConst ``ite [1]) NatT p d v w, mkAppN (mkConst ``ite_low) #[p, d, a, b, v, w, hv, hw])
    if let some h ← may (eqE (modE x 256) x) then return (x, h)
    return (modE x 256, ← mkEqRefl (modE x 256))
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
      let h ← (do if let some h ← eqN? m n then return h else must (eqE m n) "value of a local")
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
        let hv? ← if v == gn || cn v == cn gn then eqN? v gn else eqN? v gn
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
    let hg ← withLocalDeclD `j NatT fun x => withLocalDeclD `hj (ltE x n) fun h => do
      let u := (Expr.app g x).headBeta
      let v := (Expr.app g' x).headBeta
      let p ← if u == v then mkEqRefl u else (do if let some h ← eqN? u v then return h else must (eqE u v) "stored value")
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
  /-- locals that do not grow but are a function of the iteration, such as a byte that is read ahead -/
  funs : Array (Option Expr) := #[]
  deriving Inhabited
def Plan.fn (p : Plan) (k : Nat) : Option Expr := (p.funs[k]?).join
/-- can local `k` hold anything at the head? -/
def Plan.free (p : Plan) (k : Nat) : Bool := (p.step.getD k (some 0)).isNone && (p.fn k).isNone

def tauT : Expr := .forallE `k NatT NatT .default

/-- locals of iteration `i` -/
def Plan.locs (p : Plan) (init : Array Expr) (i t : Expr) : MetaM (Array Expr) := do
  let mut out := #[]
  let mut k := 0
  for ((v, s), j) in (init.zip p.step).zipIdx do
    let (w, n) ← valOf v
    match s with
    | some 0 => out := out.push v
    | some d => out := out.push (avE w (((lin n).add ((lin i).scale d)).toE))
    | none => match p.fn j with
      | some f => out := out.push (avE w (Expr.app f i).headBeta)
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
  for (v, k) in loc.zipIdx do if p.free k then out := out.push (← valOf v).2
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
  -- a step that divides a literal
  let per (k : Int) (r : Lin) (up : Bool) : Option Lin := do
    if k == 1 then return r
    let c ← r.const?
    guard (k > 1 && c ≥ 0)
    if up then return ⟨(c + k - 1) / k, #[]⟩ else guard (c % k == 0); return ⟨c / k, #[]⟩
  -- the first `i` at which the condition fails
  let first : Option Lin := (match q.getAppFnArgs with
    | (``Eq, #[_, a, b]) => do
      guard neg
      let (k, r) ← one ((lin a).sub (lin b))
      if k > 0 then per k (r.scale (-1)) false else per (-k) r false
    | (n, #[_, _, a, b]) => do
      guard (n == ``LT.lt || n == ``LE.le)
      -- `x < y` or `x ≤ y` with `x - y` growing
      let strict := (n == ``LT.lt) != neg
      let (x, y) := if neg then (b, a) else (a, b)
      let (k, r) ← one ((lin x).sub (lin y))
      guard (k ≥ 1)
      let r := r.scale (-1)
      per k (if strict then r else r.add ⟨1, #[]⟩) true
    | _ => none)
  return ((← first).add ⟨1, #[]⟩).toE

def propsFrom (base : Nat) : MetaM (Array Expr) := do
  let mut out := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail || d.index < base then continue
    let t ← instantiateMVars d.type
    if ← isProp t then out := out.push t
  return out

/-- For debugging (`W2L_CHECK=1`): the kernel checks a part of the proof at once, and the note names the theorem whose argument it refuses. -/
def checkPart (g : MVarId) (pf : Expr) : L Unit := g.withContext do
  if (← IO.getEnv "W2L_CHECK").isNone || (← read).loose || (← read).back.isSome then return
  let say (s : String) : L Unit := do (← read).say m!"refused {s}"; throwError "the kernel refuses a part"
  let ty ← instantiateMVars (← g.getType)
  let lc ← instantiateLCtxMVars (← getLCtx)
  match Kernel.check (← getEnv) lc pf with
  | .ok t =>
    match Kernel.isDefEq (← getEnv) lc t ty with
    | .ok true => return
    | _ => say s!"type of a part: {ty.getAppFn.constName?}"
  | .error (.appTypeMismatch _ _ e _ _) => say s!"argument {e.getAppNumArgs} of {e.getAppFn.constName?}"
  | .error (.declTypeMismatch ..) => say "declaration"
  | .error (.deterministicTimeout) => say "timeout"
  | .error (.unknownConstant _ n) => say s!"constant {n}"
  | .error (.other m) => say s!"other {m}"
  | .error .deepRecursion => say "recursion"
  | .error (.exprTypeMismatch ..) => say "expression"
  | .error (.funExpected ..) => say "function expected"
  | .error _ => say "something else"

/-- Proves `g` by `act`, and keeps of all metavariables made on the way only those that are still open.  A path of a run makes thousands, each
    with its context; without this the memory grows with the number of paths. -/
def alone (g : MVarId) (act : L Unit) : L Unit := do
  let before ← getMCtx
  act
  let t1 ← IO.monoNanosNow
  let pf ← instantiateMVars (.mvar g)
  clock.modify fun m => m.insert "close" ((m.getD "close" (0, 0)).1 + 1, (m.getD "close" (0, 0)).2)
  let open_ := (← getMVars pf)
  if open_.isEmpty then checkPart g pf
  if let some m := open_[0]? then
    -- the innermost ones: neither assigned nor waiting for another
    for m in (← getMVarsNoDelayed pf) do
      (← read).say m!"open: {(← m.getDecl).kind matches .syntheticOpaque} {(← m.getDecl).userName}"
    let _ := m
    throwError "open part"
  let mctx ← getMCtx
  let decls := open_.filterMap fun m => (mctx.decls.find? m).map fun d => (m, d)
  setMCtx before
  let t2 ← IO.monoNanosNow
  clock.modify fun m => m.insert "close" ((m.getD "close" (0, 0)).1, (m.getD "close" (0, 0)).2 + (t2 - t1) / 1000)
  clock.modify fun m => m.insert "alone" ((m.getD "alone" (0, 0)).1 + 1, 0)
  for (m, d) in decls do
    unless before.decls.contains m do modifyMCtx fun c => { c with decls := c.decls.insert m d }
  modify fun s => { s with cache := {} }
  g.assign pf

def rsOk (s : Expr) : Expr := mkApp (mkConst ``Rs.ok) s

/-- `l.idxOf v` in the hypotheses, for the number `v` -/
def firstOf? (l : Expr) (v : Nat) : MetaM (Option Expr) := do
  for d in ← getLCtx do
    if d.isImplementationDetail || d.type.isForall then continue
    if let some e := (← instantiateMVars d.type).find? fun e => match e.getAppFnArgs with
        | (``List.idxOf, #[_, _, c, l']) => l' == l && (match c.getAppFnArgs with | (``BitVec.ofNat, #[_, n]) => lit? n == some v | _ => c.nat? == some v)
        | _ => false then return some e
  return none
/-- `(list, place, number, equal)` for a hypothesis `(l.getD j _).toNat = v` or its negation -/
def byteIs? (p : Expr) : Option (Expr × Expr × Nat × Bool) := do
  let (yes, q) := match p.getAppFnArgs with | (``Not, #[q]) => (false, q) | _ => (true, p)
  let (``Eq, #[_, a, b]) := q.getAppFnArgs | none
  let v ← lit? b
  let (``BitVec.toNat, #[_, g]) := a.getAppFnArgs | none
  let (``List.getD, #[_, l, j, _]) := g.getAppFnArgs | none
  return (l, j, v, yes)
/-- what the hypothesis `h : p` about one byte says about the first place of that byte -/
def firstFact (p h : Expr) : MetaM (Option (Expr × Expr)) := do
  let some (l, _, v, yes) := byteIs? p | return none
  let some e ← firstOf? l v | return none
  let #[_, inst, c, _] := e.getAppArgs | return none
  let q := if yes then p else p.appArg!
  let some (_, a, _) := q.eq? | return none
  let g := a.appArg!
  let .app (.app (.app (.app _ _) _) j) d := g | return none
  let lw ← synthInstance (mkApp2 (mkConst ``LawfulBEq [0]) (mkApp (mkConst ``BitVec) (natE 8)) inst)
  let ct := mkApp2 (mkConst ``BitVec.toNat) (natE 8) c
  let q' := eqE a ct
  let h ← mkExpectedTypeHint h (if yes then q' else mkApp (mkConst ``Not) q')
  let pf := mkAppN (mkConst (if yes then ``first_le else ``first_ne)) #[inst, lw, l, c, d, j, h]
  let n := mkApp2 (mkConst ``List.length [0]) (mkApp (mkConst ``BitVec) (natE 8)) l
  return some (if yes then orE (leE n j) (leE e j) else orE (leE n e) (mkApp (mkConst ``Not) (eqE j e)), pf)

/-! ### names for computed values (runs by rounds) -/

/-- the bound of an operand as a literal, with proof: a literal, a name, an argument, a condition -/
partial def boundOf? (e : Expr) : L (Option (Nat × Expr)) := do
  if let some n := lit? e then return some (n, mkApp (mkConst ``Nat.le_refl) e)
  if e.isFVar then
    let mut best : Option (Nat × Expr) := none
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let t ← instantiateMVars d.type
      -- the bound of the name, or a smaller one from a condition of the path
      let new : Option (Nat × Expr) := (do
        if let some n := Rounds.ofFact? t d.toExpr then
          guard (n.x == e)
          return (← lit? n.B, mkApp4 (mkConst ``Nm.ub) n.x n.v n.B n.h)
        let (no, u) := match t.getAppFnArgs with | (``Not, #[u]) => (true, u) | _ => (false, t)
        let (f, a) := u.getAppFnArgs
        guard (a.size == 4 && (f == ``LT.lt || f == ``LE.le))
        let (x, y) := (a[2]!, a[3]!)
        if no then
          guard (y == e)
          let k ← lit? x
          if f == ``LT.lt then return (k, mkApp3 (mkConst ``Nat.le_of_not_lt) x y d.toExpr)
          guard (k > 0)
          return (k-1, mkApp3 (mkConst ``ub_not_le) y x d.toExpr)
        else
          guard (x == e)
          let k ← lit? y
          if f == ``LE.le then return (k, d.toExpr)
          guard (k > 0)
          return (k-1, mkApp3 (mkConst ``ub_lt) x y d.toExpr))
      if let some (k, h) := new then if best.all fun b => k < b.1 then best := some (k, h)
    let some (k, h) := best | return none
    return some (k, ← mkExpectedTypeHint h (leE e (natE k)))
  match e.getAppFnArgs with
  | (``BitVec.toNat, #[w, x]) => match lit? w with
    | some 32 => return some (4294967295, mkApp (mkConst ``ub32) x)
    | some 64 => return some (18446744073709551615, mkApp (mkConst ``ub64) x)
    | _ => return none
  | (``ite, #[_, p, d, a, b]) =>
    let some (A, ha) ← boundOf? a | return none
    let some (B, hb) ← boundOf? b | return none
    let S := max A B
    let up (x : Expr) (X : Nat) (h : Expr) : MetaM Expr := do
      if X == S then return h
      return mkApp5 (mkConst ``Nat.le_trans) x (natE X) (natE S) h (← mkDecideProof (leE (natE X) (natE S)))
    return some (S, mkAppN (mkConst ``ub_ite) #[p, d, a, b, natE S, ← up a A ha, ← up b B hb])
  | _ => return none
/-- the value that a name stands for -/
def valueOf? (e : Expr) : MetaM (Option (Expr × Expr)) := do
  unless e.isFVar do return none
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    if let some n := Rounds.ofFact? (← instantiateMVars d.type) d.toExpr then
      if n.x == e then return some (n.v, mkApp4 (mkConst ``Nm.val) n.x n.v n.B n.h)
  return none
/-- is this operand a value of a run by rounds: a name, or a condition -/
def isNamed (e : Expr) : L Bool := do
  if (← read).walk.isNone then return false
  if e.isAppOf ``ite then return true
  return (← valueOf? e).isSome

/-- a name for `v`, which is at most `B` by `hb` -/
def giveName (g : MVarId) (v : Expr) (B : Nat) (hb : Expr) (k : MVarId → Expr → Expr → L Unit) : L Unit := g.withContext do
  let G ← g.getType
  let ty ← withLocalDeclD `x NatT fun x => do mkForallFVars #[x] (← mkArrow (mkApp3 (mkConst ``Nm) x v (natE B)) G)
  let m ← mkFreshExprSyntheticOpaqueMVar ty
  g.assign (mkApp5 (mkConst ``named) G v (natE B) hb m)
  let (fs, g) ← m.mvarId!.introN 2 [`x, `hx]
  g.withContext do k g (.fvar fs[0]!) (.fvar fs[1]!)

/-- the result of an operation: a number that is there already, or a value that wants a name -/
inductive Val
  /-- `raw = r % M` -/
  | old (r pf : Expr)
  /-- `raw = v % M`, `v ≤ B` -/
  | new (v : Expr) (B : Nat) (hb pf : Expr)

/-- A binary operation of width 32 or 64 on operands with bounds. -/
def opN (wide : Bool) (op a b : Expr) : L Val := do
  let M : Nat := if wide then 2 ^ 64 else M32
  let w := if wide then 64 else 32
  let nm (x y : Name) := if wide then x else y
  let raw := mkApp2 (mkConst ``BitVec.toNat) (natE w) (mkApp3 (mkConst (nm ``bin64 ``bin32)) op (mkApp2 (mkConst ``BitVec.ofNat) (natE w) a) (mkApp2 (mkConst ``BitVec.ofNat) (natE w) b))
  let opq : MetaM Val := return .new raw (M-1) (mkApp (mkConst (nm ``ub64 ``ub32)) raw.appArg!) (mkApp (mkConst (nm ``self64 ``self32)) raw.appArg!)
  let hint (h u : Expr) : MetaM Expr := mkExpectedTypeHint h (eqE raw (modE u M))
  let dec (p : Expr) : MetaM Expr := mkDecideProof p
  let rfl' (a b : Expr) : MetaM Expr := do mkExpectedTypeHint (← mkEqRefl b) (← mkEq a b)
  if let (some x, some y) := (lit? a, lit? b) then
    if let some o := binV.opOf op.constName! then
      let v := natE (if wide then (bin64 o (.ofNat 64 x) (.ofNat 64 y)).toNat else (bin32 o (.ofNat 32 x) (.ofNat 32 y)).toNat)
      return .old v (← hint (← mkEqRefl v) v)
  let some (A, ha) ← boundOf? a | throwError "an operand without a bound: {a}"
  let some (B, hb) ← boundOf? b | throwError "an operand without a bound: {b}"
  let lt (x : Expr) (X : Nat) (h : Expr) (N : Nat) : MetaM Expr := do return mkApp5 (mkConst ``lt_of_ub) x (natE X) (natE N) h (← dec (ltE (natE X) (natE N)))
  unless A < M && B < M do throwError "an operand over the width"
  -- `raw = u % M`, `u ≤ U`
  let fit (u : Expr) (U : Nat) (hu e : Expr) : MetaM Val := do
    if U < M then return .new u U hu e
    let v := modE u M
    return .new v (M-1) (mkApp4 (mkConst ``ub_mod) u (natE M) (natE (M-1)) (← rfl' (natE M) (addE (natE (M-1)) (natE 1)))) (mkApp4 (mkConst ``mod_twice) raw u (natE M) e)
  -- the same word for an equal number
  let same (u v e h : Expr) : Expr := mkAppN (mkConst ``word_eq) #[raw, u, v, natE M, e, h]
  let two (n : Name) : Expr := mkApp2 (mkConst n) a b
  match op.constName! with
  | ``IBinOp.add =>
    let e := two (nm ``b64_add ``b32_add)
    if lit? b == some 0 then return .old a (← hint e a)
    if lit? a == some 0 then return .old b (same (addE a b) b e (← mkExpectedTypeHint (mkApp (mkConst ``Nat.zero_add) b) (eqE (addE a b) b)))
    fit (addE a b) (A + B) (mkAppN (mkConst ``ub_add) #[a, b, natE A, natE B, natE (A+B), ha, hb, ← rfl' (addE (natE A) (natE B)) (natE (A+B))]) e
  | ``IBinOp.mul =>
    let e := two (nm ``b64_mul ``b32_mul)
    if lit? b == some 0 then return .old b (← hint e b)
    if lit? a == some 0 then return .old a (same (mkNatMul a b) a e (← mkExpectedTypeHint (mkApp (mkConst ``Nat.zero_mul) b) (eqE (mkNatMul a b) a)))
    fit (mkNatMul a b) (A * B) (mkAppN (mkConst ``ub_mul) #[a, b, natE A, natE B, natE (A*B), ha, hb, ← rfl' (mkNatMul (natE A) (natE B)) (natE (A*B))]) e
  | ``IBinOp.sub =>
    if lit? b == some 0 then return .old a (← hint (mkApp3 (mkConst (nm ``sub64_z ``sub32_z)) a b (← rfl' b (natE 0))) a)
    let e := mkApp3 (mkConst (nm ``sub64_n ``sub32_n)) a b (← lt b B hb M)
    match lit? b with
    | some k =>
      let u := addE a (natE (M - k))
      fit u (A + (M - k)) (mkAppN (mkConst ``ub_add) #[a, natE (M-k), natE A, natE (M-k), natE (A+(M-k)), ha, mkApp (mkConst ``Nat.le_refl) (natE (M-k)), ← rfl' (addE (natE A) (natE (M-k))) (natE (A+(M-k)))])
        (← hint e u)
    | none =>
      let u := addE a (mkNatSub (natE M) b)
      return .new (modE u M) (M-1) (mkApp4 (mkConst ``ub_mod) u (natE M) (natE (M-1)) (← rfl' (natE M) (addE (natE (M-1)) (natE 1)))) (mkApp4 (mkConst ``mod_twice) raw u (natE M) e)
  | ``IBinOp.and =>
    if let some m := lit? b then
      if m == 0 then return .old b (← hint (mkApp4 (mkConst (nm ``and64_n ``and32_n)) a b (← lt a A ha M) (← lt b B hb M)) (mkApp6 (mkConst ``HAnd.hAnd [0,0,0]) NatT NatT NatT (← synthInstance (← mkAppM ``HAnd #[NatT, NatT, NatT])) a b) |> fun h => h)
      if let some k := powOf? (m+1) then
        let p := natE (m+1)
        let pw ← mkAppM ``HPow.hPow #[natE 2, natE k]
        let e := mkAppN (mkConst (nm ``and64_mask ``and32_mask)) #[a, b, natE k, p, ← dec (leE (natE k) (natE w)), ← rfl' pw p, ← rfl' p (addE b (natE 1))]
        if A ≤ m then return .old a (same (modE a (m+1)) a e (mkApp3 (mkConst ``Nat.mod_eq_of_lt) a p (← lt a A ha (m+1))))
        return .new (modE a (m+1)) m (mkApp4 (mkConst ``ub_mod) a p (natE m) (← rfl' p (addE (natE m) (natE 1)))) e
    let u ← mkAppM ``HAnd.hAnd #[a, b]
    let e := mkApp4 (mkConst (nm ``and64_n ``and32_n)) a b (← lt a A ha M) (← lt b B hb M)
    -- a mask of few runs of bits: a sum of digits
    if let some m := lit? b then
      if let some (v, h) ← runs a m 4 then
        return .new v m (mkAppN (mkConst ``ub_of_eq) #[u, v, natE m, h, mkApp4 (mkConst ``ub_and') a b (natE m) (mkApp (mkConst ``Nat.le_refl) b)]) (same u v e h)
    if A ≤ B then return .new u A (mkApp4 (mkConst ``ub_and) a b (natE A) ha) e
    return .new u B (mkApp4 (mkConst ``ub_and') a b (natE B) hb) e
  | ``IBinOp.or =>
    let e := mkApp4 (mkConst (nm ``or64_n ``or32_n)) a b (← lt a A ha M) (← lt b B hb M)
    let u ← mkAppM ``HOr.hOr #[a, b]
    if lit? b == some 0 then return .old a (← hint e a)
    -- parts without a common bit
    let parts (a b : Expr) (B : Nat) (hb : Expr) : L (Option Expr) := do
      let some (v, hv) ← valueOf? a | return none
      let (``HMul.hMul, #[_, _, _, _, c, p]) := v.getAppFnArgs | return none
      let some pn := lit? p | return none
      let some k := powOf? pn | return none
      unless B < pn do return none
      let pw ← mkAppM ``HPow.hPow #[natE 2, natE k]
      return some (mkAppN (mkConst ``or_sum) #[a, b, c, p, natE k, ← rfl' pw p, hv, ← lt b B hb pn])
    if let some h ← parts a b B hb then
      return ← fit (addE a b) (A + B) (mkAppN (mkConst ``ub_add) #[a, b, natE A, natE B, natE (A+B), ha, hb, ← rfl' (addE (natE A) (natE B)) (natE (A+B))]) (same u (addE a b) e h)
    if let some h ← parts b a A ha then
      return ← fit (addE b a) (B + A) (mkAppN (mkConst ``ub_add) #[b, a, natE B, natE A, natE (B+A), hb, ha, ← rfl' (addE (natE B) (natE A)) (natE (B+A))])
        (same u (addE b a) e (← mkEqTrans (mkApp2 (mkConst ``Nat.or_comm) a b) h))
    let k := max (bits A) (bits B)
    return .new u (2^k - 1) (← bitsProof ``ub_or a b A B k ha hb) e
  | ``IBinOp.xor =>
    let e := mkApp4 (mkConst (nm ``xor64_n ``xor32_n)) a b (← lt a A ha M) (← lt b B hb M)
    if lit? b == some 0 then return .old a (← hint e a)
    if lit? b == some (M-1) then
      return .new (mkNatSub b a) (M-1) (mkApp2 (mkConst ``Nat.sub_le) b a) (mkApp2 (mkConst (nm ``xor64_ones ``xor32_ones)) a (← lt a A ha M))
    let k := max (bits A) (bits B)
    return .new (← mkAppM ``HXor.hXor #[a, b]) (2^k - 1) (← bitsProof ``ub_xor a b A B k ha hb) e
  | ``IBinOp.shl | ``IBinOp.shrU =>
    let some n := lit? b | opq
    let k := n % w
    if k == 0 then return ← opq
    let p := natE (2^k)
    let pw ← mkAppM ``HPow.hPow #[natE 2, natE k]
    let hk ← rfl' (modE (modE b M) w) (natE k)
    let hp ← rfl' pw p
    if op.isConstOf ``IBinOp.shl then
      let e := mkAppN (mkConst (nm ``shl64_n ``shl32_n)) #[a, b, natE k, p, hk, hp]
      if A * 2^k < M then
        return .new (mkNatMul a p) (A * 2^k) (mkAppN (mkConst ``ub_mul) #[a, p, natE A, p, natE (A * 2^k), ha, mkApp (mkConst ``Nat.le_refl) p, ← rfl' (mkNatMul (natE A) p) (natE (A * 2^k))]) e
      let q := M / 2^k
      let e := mkAppN (mkConst ``shl_low) #[a, raw, p, natE q, natE M, e, ← rfl' (mkNatMul (natE q) p) (natE M), ← dec (ltE (natE 0) (natE q))]
      let r := modE a q
      let hr := mkApp4 (mkConst ``ub_mod) a (natE q) (natE (q-1)) (← rfl' (natE q) (addE (natE (q-1)) (natE 1)))
      return .new (mkNatMul r p) ((q-1) * 2^k) (mkAppN (mkConst ``ub_mul) #[r, p, natE (q-1), p, natE ((q-1)*2^k), hr, mkApp (mkConst ``Nat.le_refl) p, ← rfl' (mkNatMul (natE (q-1)) p) (natE ((q-1)*2^k))]) e
    let e := mkAppN (mkConst (nm ``shr64_n ``shr32_n)) #[a, b, natE k, p, ← lt a A ha M, hk, hp]
    return .new (divE a (2^k)) (A / 2^k) (mkAppN (mkConst ``ub_div) #[a, p, natE A, natE (A / 2^k), ha, ← rfl' (divE (natE A) (2^k)) (natE (A / 2^k))]) e
  | ``IBinOp.divU | ``IBinOp.remU | ``IBinOp.divS | ``IBinOp.remS => throwError "a division in a run by rounds"
  | _ => opq
where
  bits (n : Nat) : Nat := if n == 0 then 0 else Nat.log2 n + 1
  /-- `(v, proof of a &&& K = v)` for a mask of at most `n` runs of bits -/
  runs (a : Expr) (K n : Nat) : MetaM (Option (Expr × Expr)) := do
    let refl (l r : Expr) : MetaM Expr := do mkExpectedTypeHint (← mkEqRefl r) (eqE l r)
    let pw (j : Nat) : MetaM Expr := mkAppM ``HPow.hPow #[natE 2, natE j]
    match n with
    | 0 => return none
    | n+1 =>
      if K == 0 then return none
      if let some j := powOf? (K+1) then
        let p := natE (2^j)
        return some (modE a (2^j), mkAppN (mkConst ``and_ones) #[a, natE K, p, natE j, ← refl (← pw j) p, ← refl (natE K) (mkNatSub p (natE 1))])
      let one := K % 2 == 1
      let j := ((List.range 64).find? fun i => (K >>> i) % 2 != K % 2).getD 64
      let p := natE (2^j)
      let H := K / 2^j
      let some (v, hv) ← runs (divE a (2^j)) H n | return none
      let args := #[a, natE K, natE H, p, natE j, v, ← refl (← pw j) p, ← refl (modE (natE K) (2^j)) (if one then mkNatSub p (natE 1) else natE 0), ← refl (divE (natE K) (2^j)) (natE H), hv]
      if one then return some (addE (modE a (2^j)) (mkNatMul p v), mkAppN (mkConst ``and_run1) args)
      return some (mkNatMul p v, mkAppN (mkConst ``and_run0) args)
  bitsProof (n : Name) (a b : Expr) (A B k : Nat) (ha hb : Expr) : L Expr := do
    let pw ← mkAppM ``HPow.hPow #[natE 2, natE k]
    let S := 2^k - 1
    return mkAppN (mkConst n) #[a, b, natE A, natE B, natE k, natE S, ha, hb, ← mkDecideProof (ltE (natE A) pw), ← mkDecideProof (ltE (natE B) pw),
      ← mkExpectedTypeHint (← mkEqRefl (natE (2^k))) (eqE pw (addE (natE S) (natE 1)))]

/-- An unsigned comparison of two operands with bounds: `(P, proof of rel ↔ P)`. -/
def relN (wide : Bool) (op a b : Expr) : L (Option (Expr × Expr)) := do
  let M : Nat := if wide then 2 ^ 64 else M32
  let some (A, ha) ← boundOf? a | return none
  let some (B, hb) ← boundOf? b | return none
  unless A < M && B < M do return none
  -- the sign of a word
  if !wide then
    let half := natE (2 ^ 31)
    let sign : Option (Expr × Name) := match op.constName!, lit? b with
      | ``IRelOp.ltS, some 0 => some (leE half a, ``rel32_neg)
      | ``IRelOp.geS, some 0 => some (ltE a half, ``rel32_geS0)
      | ``IRelOp.gtS, some 4294967295 => some (ltE a half, ``rel32_pos)
      | ``IRelOp.leS, some 4294967295 => some (leE half a, ``rel32_leSm)
      | _, _ => none
    if let some (P, n) := sign then
      return some (P, mkApp2 (mkConst n) a (mkApp5 (mkConst ``lt_of_ub) a (natE A) (natE M) ha (← mkDecideProof (ltE (natE A) (natE M)))))
  let some (P, n, n') := (match op.constName! with
    | ``IRelOp.eq => some (eqE a b, ``rel64_eq, ``rel32_eq)
    | ``IRelOp.ne => some (mkApp (mkConst ``Not) (eqE a b), ``rel64_ne, ``rel32_ne)
    | ``IRelOp.ltU => some (ltE a b, ``rel64_ltU, ``rel32_ltU)
    | ``IRelOp.gtU => some (ltE b a, ``rel64_gtU, ``rel32_gtU)
    | ``IRelOp.leU => some (leE a b, ``rel64_leU, ``rel32_leU)
    | ``IRelOp.geU => some (leE b a, ``rel64_geU, ``rel32_geU)
    | _ => none) | return none
  let lt (x : Expr) (X : Nat) (h : Expr) : MetaM Expr := do return mkApp5 (mkConst ``lt_of_ub) x (natE X) (natE M) h (← mkDecideProof (ltE (natE X) (natE M)))
  return some (P, mkApp4 (mkConst (if wide then n else n')) a b (← lt a A ha) (← lt b B hb))

/-- the word whose bytes `vs` are -/
def wordOf? (vs : Array Expr) : Option Expr := do
  let v ← vs[0]?
  let (``HMod.hMod, #[_, _, _, _, x, m]) := v.getAppFnArgs | none
  guard (lit? m == some 256 && vs == wordBytes x vs.size)
  return x
where wordBytes (x : Expr) (n : Nat) : Array Expr := (Array.range n).map fun j => modE (if j == 0 then x else divE x (256 ^ j)) 256

/-- `n` bytes from `A` on in a run by rounds: `(v, proof of rdB f A n = v, proof of the bound if v is not known yet)` -/
partial def readN (f A : Expr) (n : Nat) : L (Option (Expr × Expr × Option (Nat × Expr))) := do
  let c ← read
  match f.getAppFnArgs with
  | (``ups, #[f', a, vs]) =>
    let es ← listElems vs
    if a == A && es.size == n then
      if let some x := wordOf? es then
        let some rn := (match n with | 1 => some ``rd_back1 | 4 => some ``rd_back4 | 8 => some ``rd_back8 | _ => none) | return none
        if let some (X, hx) ← boundOf? x then
          if X < 256 ^ n then
            let M := 256 ^ n
            return some (x, mkApp4 (mkConst rn) f' a x (mkApp5 (mkConst ``lt_of_ub) x (natE X) (natE M) hx (← mkDecideProof (ltE (natE X) (natE M)))), none)
    let some h ← try? (orE (leE (addE A (natE n)) a) (leE (addE a (natE es.size)) A)) | return none
    let some (v, hv, b) ← readN f' A n | return none
    let hk ← mkExpectedTypeHint (← mkEqRefl (natE es.size)) (eqE (lenE' vs) (natE es.size))
    return some (v, mkAppN (mkConst ``rd_skip) #[f', a, A, natE es.size, vs, hk, natE n, h, v, hv], b)
  | _ =>
    unless f == c.f0 do return none
    let .val v hv ← readW f A n | return none
    if (lit? v).isSome || (← isNamed v) then return some (v, hv, none)
    for d in ← getLCtx do
      if d.type.isAppOf ``Start then
        let hf ← mkAppM ``Start.lt #[d.toExpr]
        let B := 256 ^ n - 1
        let pw ← mkAppM ``HPow.hPow #[natE 256, natE n]
        let hB ← mkExpectedTypeHint (← mkEqRefl (natE (B+1))) (eqE pw (addE (natE B) (natE 1)))
        return some (v, hv, some (B, mkAppN (mkConst ``ub_read) #[f, hf, natE n, A, v, natE B, hv, hB]))
    return none
where lenE' (vs : Expr) : Expr := mkApp2 (mkConst ``List.length [0]) NatT vs

/-- a store over an older one at the same place: `(m', proof of ups m a vs = m')` -/
partial def over? (m a vs : Expr) (n : Nat) : L (Option (Expr × Expr)) := do
  unless there m do return none
  go m
where
  there (m : Expr) : Bool := match m.getAppFnArgs with | (``ups, #[f, b, _]) => b == a || there f | _ => false
  go (m : Expr) : L (Option (Expr × Expr)) := do
    let (``ups, #[f, b, ws]) := m.getAppFnArgs | return none
    let k := (← listElems ws).size
    let whole := mkApp3 (mkConst ``ups) m a vs
    if b == a && k == n then
      let h ← mkExpectedTypeHint (← mkEqRefl (natE n)) (eqE (lenE ws) (lenE vs))
      return some (mkApp3 (mkConst ``ups) f a vs, mkAppN (mkConst ``ups_same) #[f, a, ws, vs, h])
    let some h ← try? (orE (leE (addE b (natE k)) a) (leE (addE a (natE n)) b)) | return none
    let some (f', p) ← go f | return none
    let h ← mkExpectedTypeHint h (orE (leE (addE b (lenE ws)) a) (leE (addE a (lenE vs)) b))
    let mid := mkApp3 (mkConst ``ups) (mkApp3 (mkConst ``ups) f a vs) b ws
    let out := mkApp3 (mkConst ``ups) f' b ws
    return some (out, trans whole mid out (mkAppN (mkConst ``ups_ups_comm) #[f, b, a, ws, vs, h])
      (mkAppN (mkConst ``ups_congr) #[mkApp3 (mkConst ``ups) f a vs, f', b, ws, p]))

/-- In a run by rounds, an address with the sums and multiples that names in it stand for, and what linear arithmetic has to know of them. -/
partial def knownPlace (g : MVarId) (a : Expr) : L (MVarId × Expr) := g.withContext do
  unless ← isNamed a do return (g, a)
  let facts ← IO.mkRef (#[] : Array (Expr × Expr))
  let rec go (e : Expr) (n : Nat) : L Expr := do
    if n > 0 then if let some (v, h) ← valueOf? e then
      let v' ← match v.getAppFnArgs with
        | (``HAdd.hAdd, #[_, _, _, _, x, y]) => pure (some (addE (← go x (n-1)) (← go y (n-1))))
        | (``HMul.hMul, #[_, _, _, _, x, y]) => if (lit? y).isSome then pure (some (mkNatMul (← go x (n-1)) y)) else pure none
        | _ => pure none
      if let some v' := v' then
        facts.modify (·.push (eqE e v, h))
        return v'
    if let some (B, h) ← boundOf? e then unless (lit? e).isSome do facts.modify (·.push (leE e (natE B), h))
    return e
  let a' ← go a 6
  let mut g := g
  for (p, h) in ← facts.get do g ← g.withContext do addFact g p h
  return (g, a')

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
    if n ≥ 1000 || c.round ≥ 40 then throwError "too many rounds of a loop without a summary"
    let mut g := g
    if let some w := c.walk then
      c.say m!"round {c.round}"
      match ← timed "precondition" (Rounds.head w g) with
      | some g' => g := g'
      | none =>
        c.say m!"the precondition ends the loop"
        return
    g.withContext do
    let r ← rule g ``WL.round []
    withReader (fun c => { c with round := c.round + 1 }) do go (← r `h)
  | _ => goQ g

/-- prove `Q r` -/
partial def goQ (g : MVarId) : L Unit := g.withContext do
  let c ← read
  let t := (← instantiateMVars (← g.getType)).consumeMData
  if t.isConstOf ``True then g.assign (mkConst ``True.intro); return
  unless t.isApp do throwError "goal {t}"
  let r := t.appArg!
  let Q := t.appFn!
  if Q.isLambda then
    let t := t.headBeta
    if t.isConstOf ``True then g.assign (mkConst ``True.intro); return
    let g ← changeTo g t
    return ← go g
  let (kind, l, s) : Nat × Nat × Expr ← match r.getAppFnArgs with
    | (``Rs.ok, #[s]) => pure (0, 0, s)
    | (``Rs.br, #[l, s]) => pure (1, ← litW l, s)
    | (``Rs.ret, #[s]) => pure (2, 0, s)
    | _ => throwError "outcome: {r}"
  let S ← msOf s
  let sE := S.toE
  let rE (k l : Nat) (s : Expr) : Expr := match k with | 0 => rsOk s | 1 => mkApp2 (mkConst ``Rs.br) (natE l) s | _ => mkApp (mkConst ``Rs.ret) s
  let outOf (Q' : Expr) (nr below : Expr) : L Unit := do
    let some n := lit? (← whnf nr) | throwError "arity"
    let below ← listElems below
    goQ (← changeTo g (.app Q' (rsOk (MS.toE { S with stk := S.stk.extract 0 n ++ below }))))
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
          goQ (← changeTo g (.app Q' (rsOk (MS.toE { S with stk := S.stk.extract 0 n ++ (← listElems below) }))))
        else goQ (← changeTo g (.app Q' (rE kind (l-1) S.toE)))
      if B.isLambda && B.bindingBody!.isAppOf ``And then leaveLoop g S B kind l fun g S => withReader (fun c => { c with merge := false }) (go' g S) else go' g S
  | (``callQ, #[σ, C, rts, below, loc, Q']) =>
    if kind == 1 && l > 0 then throwError "label"
    let n := (← listElems rts).size
    let Q'' := Expr.app Q' (rsOk (MS.toE ⟨S.stk.extract 0 n ++ (← listElems below), ← listElems loc, S.glo, S.mem⟩))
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
      let nf (v : Expr) : L Expr := do let (w, n) ← valOf v; return avE w (cn n)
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
  let one (g : MVarId) : L Unit := alone g do
    let (_, g) ← g.intro1P
    k g
  one g1.mvarId!
  one g2.mvarId!

/-- the two ways on a condition: `h1 : q % 2^32 ≠ 0 → …`, `h2 : q % 2^32 = 0 → …`.  One of them may be impossible. -/
partial def ways (g1 g2 : MVarId) (q : Expr) (k : MVarId → L Unit) : L Unit := do
  let q := q.consumeMData
  let q0 := eqE (modE q M32) (natE 0)
  let P? : Option (Expr × Expr) := match q.getAppFnArgs with
    | (``ite, #[_, P, d, a, b]) => if lit? a == some 1 && lit? b == some 0 then some (P, d) else none
    | _ => none
  -- for a plain number: `(P, proof of (q % 2^32 = 0) ↔ P)`
  let N? : Option (Expr × Expr) ← g1.withContext do
    if P?.isSome then return none
    if ← isNamed q then
      if let some (B, h) ← boundOf? q then
        if B < M32 then return some (eqE q (natE 0), mkApp3 (mkConst ``eqz_iff) q (natE M32) (mkApp5 (mkConst ``lt_of_ub) q (natE B) (natE M32) h (← mkDecideProof (ltE (natE B) (natE M32)))))
    let P := eqE (cn q) (natE 0)
    return (← may (mkApp2 (mkConst ``Iff) q0 P)).map fun h => (P, h)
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
        | none => match N? with
          | some (P, iff) =>
            if yes then (mkApp (mkConst ``Not) P, mkApp4 (mkConst ``ne_of_iff) q0 P iff h) else (P, mkApp4 (mkConst ``Iff.mp) q0 P iff h)
          | none => (if yes then mkApp (mkConst ``Not) q0 else q0, h)
      let (p, pf) := match p.getAppFnArgs with
        | (``Not, #[p']) => match p'.getAppFnArgs with
          | (``Not, #[q]) => (q, mkApp2 (mkConst ``of_nn) q pf)
          | _ => (p, pf)
        | _ => (p, pf)
      let g ← addFact g p pf
      let g ← g.tryClear f
      let g ← g.withContext do
        let some d := (← getLCtx).lastDecl | return g
        if d.type != p then return g
        let some (p', pf') ← firstFact p d.toExpr | return g
        addFact g p' pf'
      g.withContext do
        unless (← read).loose do
          if let some h ← om (mkConst ``False) then
            g.assign (← mkFalseElim (← g.getType) h)
            return
        k g
  alone g1 (one g1 true)
  alone g2 (one g2 false)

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
    if let .app gf j := (← valOf x).2 then
      if gf == c.gfun then
        c.need.set (some (lit? j))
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
    let wide := !(← whnf ia[0]!).isConstOf ``Width.w32
    if wide && c.walk.isNone then throwError "64-bit arithmetic"
    let op ← whnf ia[1]!
    let (_, b) ← top 0
    let (_, a) ← top 1
    if wide || (← isNamed a) || (← isNamed b) then
      let nm := if wide then ``WI.bin64 else ``WI.bin32
      let M := natE (if wide then 2 ^ 64 else M32)
      let ht ← mkEqRefl (mkConst ``Bool.true)
      match ← opN wide op a b with
      | .old r h => return ← q (← rule g nm [(`r, r), (`ht, ht), (`h, h)]) `hQ
      | .new v B hb e =>
        let some (_, raw, _) := (← instantiateMVars (← inferType e)).eq? | throwError "value"
        return ← giveName g v B hb fun g x hx => do
          q (← rule g nm [(`r, x), (`ht, ht), (`h, mkAppN (mkConst ``Nm.word) #[x, v, natE B, raw, M, hx, e])]) `hQ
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
    let wide := !(← whnf ia[0]!).isConstOf ``Width.w32
    if wide && c.walk.isNone then throwError "64-bit comparison"
    let op ← whnf ia[1]!
    let (_, b) ← top 0
    let (_, a) ← top 1
    if wide || (← isNamed a) || (← isNamed b) then
      if let some (P, h) ← relN wide op a b then
        return ← q (← rule g (if wide then ``WI.rel64 else ``WI.rel32) [(`P, P), (`h, h)]) `hQ
      if wide then throwError "a signed comparison of 64 bits"
    let (P, h) ← relV op a b
    q (← rule g ``WI.rel32 [(`P, P), (`h, h)]) `hQ
  | ``Instr.ieqz =>
    let wide := !(← whnf ia[0]!).isConstOf ``Width.w32
    if wide && c.walk.isNone then throwError "64-bit comparison"
    let (_, a) ← top 0
    if wide || (!a.isAppOf ``ite && (← isNamed a)) then
      let some (A, ha) ← boundOf? a | throwError "an operand without a bound: {a}"
      let M := if wide then 2 ^ 64 else M32
      let h := mkApp3 (mkConst ``eqz_iff) a (natE M) (mkApp5 (mkConst ``lt_of_ub) a (natE A) (natE M) ha (← mkDecideProof (ltE (natE A) (natE M))))
      return ← q (← rule g (if wide then ``WI.eqz64 else ``WI.eqz32) [(`P, eqE a (natE 0)), (`h, h)]) `hQ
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
      if ← isNamed a then
        let some (A, _) ← boundOf? a | throwError "an operand without a bound: {a}"
        if A < M32 then return ← q (← rule g ``WI.wrap [(`r, a), (`h, ← mkEqRefl (modE a M32))]) `hQ
        let v := modE a M32
        let hb := mkApp4 (mkConst ``ub_mod) a (natE M32) (natE (M32-1)) (← mkExpectedTypeHint (← mkEqRefl (natE M32)) (eqE (natE M32) (addE (natE (M32-1)) (natE 1))))
        return ← giveName g v (M32-1) hb fun g x hx => do
          let e := mkApp4 (mkConst ``mod_twice) v a (natE M32) (← mkEqRefl v)
          q (← rule g ``WI.wrap [(`r, x), (`h, mkAppN (mkConst ``Nm.word) #[x, v, natE (M32-1), v, natE M32, hx, e])]) `hQ
      let r := cn a
      let r := if (← may (eqE (modE a M32) (modE r M32))).isSome then r else a
      q (← rule g ``WI.wrap [(`r, r), (`h, ← must (eqE (modE a M32) (modE r M32)) "wrap")]) `hQ
    | ``CvtOp.extendI32U =>
      if ← isNamed a then
        let some (A, ha) ← boundOf? a | throwError "an operand without a bound: {a}"
        unless A < M32 do throwError "an operand over the width"
        let h := mkApp2 (mkConst ``small32) a (mkApp5 (mkConst ``lt_of_ub) a (natE A) (natE M32) ha (← mkDecideProof (ltE (natE A) (natE M32))))
        if a.isFVar then return ← q (← rule g ``WI.extU [(`r, a), (`h, h)]) `hQ
        return ← giveName g a A ha fun g x hx => do
          let e ← mkEqTrans h (← mkEqSymm (mkApp4 (mkConst ``Nm.val) x a (natE A) hx))
          q (← rule g ``WI.extU [(`r, x), (`h, e)]) `hQ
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
    if c.walk.isSome && a != b && (← isNamed v) then
      if let (some (A, _), some (B, _)) := (← boundOf? a, ← boundOf? b) then
        let (P, d, h) ← (do
          if let (``ite, #[_, P, d, x, y]) := v.getAppFnArgs then
            if lit? x == some 1 && lit? y == some 0 then return (P, d, mkApp2 (mkConst ``ite_ne) P d)
          let some (V, hv) ← boundOf? v | throwError "select"
          let P := mkApp (mkConst ``Not) (eqE v (natE 0))
          let d ← synthInstance (mkApp (mkConst ``Decidable) P)
          return (P, d, mkApp3 (mkConst ``nz_iff) v (natE M32) (mkApp5 (mkConst ``lt_of_ub) v (natE V) (natE M32) hv (← mkDecideProof (ltE (natE V) (natE M32))))))
        let val := mkApp5 (mkConst ``ite [1]) NatT P d a b
        let some (S, hS) ← boundOf? val | throwError "select"
        let _ := A; let _ := B
        return ← giveName g val S hS fun g x hx => do
          let wE := mkConst (if w then ``Bool.true else ``Bool.false)
          q (← rule g ``WI.select_one [(`w, wE), (`x, x), (`a, a), (`b, b), (`P, P), (`h, h), (`hx, mkApp4 (mkConst ``Nm.val) x val (natE S) hx)]) `hQ
    let y := avE w b; let x := avE w a
    let ty (n : Name) : MetaM Expr := do
      let t := mkConst n
      withLocalDeclD `a NatT fun p => withLocalDeclD `b NatT fun q => do
        mkAppM ``Exists #[← mkLambdaFVars #[p] (← mkAppM ``Exists #[← mkLambdaFVars #[q] (← mkAppM ``And #[← mkEq x (.app t p), ← mkEq y (.app t q)])])]
    let l ← ty ``AV.i32
    let r ← ty ``AV.i64
    let ex (T : Expr) : MetaM Expr := do
      -- `⟨a, b, rfl, rfl⟩`
      let (``Exists, #[t1, f1]) := T.getAppFnArgs | throwError "select"
      let T2 := (Expr.app f1 a).headBeta
      let (``Exists, #[t2, f2]) := T2.getAppFnArgs | throwError "select"
      let (``And, #[e1, e2]) := (Expr.app f2 b).headBeta.getAppFnArgs | throwError "select"
      let h := mkApp4 (mkConst ``And.intro) e1 e2 (← mkEqRefl x) (← mkEqRefl y)
      return mkApp4 (mkConst ``Exists.intro [1]) t1 f1 a (mkApp4 (mkConst ``Exists.intro [1]) t2 f2 b h)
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
    let (g, place) ← knownPlace g a
    g.withContext do
    let A := cn (addE (← small place) (natE off))
    let hA ← must (eqE (addE (modE a M32) (natE off)) A) "address"
    let hs ← must (leE (addE A (natE n)) c.sz) "load outside the memory"
    if c.walk.isSome then
      if let some (v, hv, new) ← readN S.mem A n then
        let wE := mkConst (if w then ``Bool.true else ``Bool.false)
        let o ← mkAppM ``Option.some #[← mkAppM ``Prod.mk #[natE n, wE]]
        let args (r h : Expr) : MetaM (List (Name × Expr)) := do return [(`n, natE n), (`w, wE), (`A, A), (`v, r), (`hk, ← mkEqRefl o), (`hA, hA), (`hs, hs), (`hv, h)]
        match new with
        | none => return ← q (← rule g ``WI.load (← args v hv)) `hQ
        | some (B, hB) => return ← giveName g v B hB fun g x hx => do
          q (← rule g ``WI.load (← args x (← mkEqTrans hv (← mkEqSymm (mkApp4 (mkConst ``Nm.val) x v (natE B) hx))))) `hQ
    match ← readW S.mem A n with
    | .split p =>
      c.say m!"split on {p}"
      if c.splits ≥ 24 then throwError "too many case distinctions for loads on one path"
      withReader (fun c => { c with splits := c.splits + 1 }) do cases g p goI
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
    let (g, place) ← knownPlace g a
    g.withContext do
    let A := cn (addE (← small place) (natE off))
    let hA ← must (eqE (addE (modE a M32) (natE off)) A) "address"
    let hs ← must (leE (addE A (natE n)) c.sz) "store outside the memory"
    let word? ← if (← isNamed x) && x.isFVar then pure (match n with | 1 => some ``bytes1 | 4 => some ``bytes4 | 8 => some ``bytes8 | _ => none) else pure none
    let (vs, hv) ← match word? with
      | some h => pure (wordOf?.wordBytes x n, mkApp (mkConst h) x)
      | none => bytesV x n
    let wE := mkConst (if w then ``Bool.true else ``Bool.false)
    let o ← mkAppM ``Option.some #[← mkAppM ``Prod.mk #[natE n, wE]]
    if c.walk.isSome then
      if let some (m', hm) ← over? S.mem A (mkL NatT vs) n then
        return ← q (← rule g ``WI.store_to [(`n, natE n), (`w, wE), (`A, A), (`x, x), (`vs, mkL NatT vs), (`hk, ← mkEqRefl o), (`hA, hA), (`hs, hs),
          (`hl, ← mkEqRefl (natE n)), (`hv, hv), (`hm, hm), (Name.mkSimple "f'", m')]) `hQ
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
  | ``Instr.callIndirect =>
    let ty ← litOf ia[0]!
    unless (← litOf ia[1]!) == 0 do throwError "another table"
    let (_, a) ← top 0
    let some k := lit? a | throwError "a call through the table at a place that is not known"
    let f ← whnf (← mkAppM ``tableLookupImpl #[← mkAppM ``Module.elems #[c.M], natE k])
    let (``Option.some, #[_, gf]) := f.getAppFnArgs | throwError "an empty entry of the table"
    let gf ← litOf gf
    let (``Option.some, #[_, ft]) := (← whnf (← mkAppM ``GetElem?.getElem? #[← mkAppM ``Module.types #[c.M], natE ty])).getAppFnArgs | throwError "type"
    let ft ← whnf ft
    let o ← mkEqRefl (← mkAppM ``Option.some #[ft])
    let r ← rule g ``WI.callInd [(`g, natE gf), (`ft, ft), (`h1, o), (`h2, ← mkEqRefl (mkConst ``Bool.true)), (`h3, ← mkEqRefl (← mkAppM ``Option.some #[natE gf])), (`h4, o),
      (`hh, c.tabP)]
    goI (← r `h)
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
  -- does the loop have a small literal number of iterations? then it can be unrolled
  let few ← IO.mkRef false
  let plan ← if c.walk.isSome then pure none else (do
    let st ← (saveState : MetaM _)
    try
      let r ← planLoop g S body nr few
      (st.restore : MetaM Unit)
      return r
    catch e =>
      let m ← e.toMessageData.toString
      (st.restore : MetaM Unit)
      if (← c.need.get).isSome then throw e
      if (← IO.monoMsNow) > c.tmax then throw e
      c.say m!"no summary: {m}"
      unless ← few.get do throw e
      return none)
  let (``WI, #[σ, C, _, _, Q]) := (← instantiateMVars (← g.getType)).getAppFnArgs | throwError "loop"
  match plan with
  | none =>
    let r ← rule g ``WI.unroll [(`nr, natE nr), (`hp, ← mkEqRefl (natE 0)), (`h3, ← mkEqRefl (natE nr))]
    let _ := σ; let _ := C; let _ := Q
    let g ← r `h
    withReader (fun c => { c with round := 0 }) do go g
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
    let mut hm0 := refl S.mem
    let mut m := S.mem
    for (b, gf) in p.segs.zip p.gens do
      let m' := mkApp4 (mkConst ``fil) m b (natE 0) gf
      hm0 := trans m' m S.mem (mkAppN (mkConst ``fil_nil) #[m, gf, b, natE 0, ← mkEqRefl (natE 0)]) hm0
      m := m'
    let hm ← mkExpectedTypeHint hm0 (← mkEq (mkApp (mkConst ``St.mem) (mkApp2 SE (natE 0) t0)) S.mem)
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
      let g ← changeTo g (mkApp5 (mkConst ``W) σ C b (← msOf s.headBeta).toE Q)
      withReader (fun c => { c with merge := true }) (go g)

/-- loads of a trial run from the unknown memory `fh`, read from the memory `m` before the loop -/
partial def atHead (m fh h : Expr) : L Expr := withReader (fun c => { c with loose := true, merge := true }) do
  let rec go (e : Expr) (n : Nat) : L Expr := do
    if n == 0 then return e
    let some t := e.find? fun t => t.isApp && t.appFn! == fh && !t.hasLooseBVars && (t.appArg!.find? (· == fh)).isNone | return e
    let .val v _ ← readAt m t.appArg! | return e
    go (e.replace fun u => if u == t then some v else none) (n-1)
  go h 20

/-- the guess, from trial runs whose proofs are thrown away -/
partial def planLoop (g : MVarId) (S : MS) (body : Expr) (nr : Nat) (few : IO.Ref Bool) : L (Option Plan) := g.withContext do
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
  let decls := (Array.range S.loc.size).map fun k => (Name.mkSimple s!"x{k}", fun (_ : Array Expr) => (pure NatT : L Expr))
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
    let init ← S.loc.mapM fun v => return (← valOf v).2
    -- the bound
    let bounds ← withLocalDeclD `i NatT fun i => do
      let mut out := #[]
      let mut now := #[]
      for v in init, s in step, x in xs do
        now := now.push (match s with | some d => ((lin v).add ((lin i).scale d)).toE | none => x)
      for b in bs do
        for h in b.hyps do
          let h := h.replaceFVars xs now
          let h ← atHead S.mem fh h
          if let some (l, j, v, false) := byteIs? h then
            if let some e ← firstOf? l v then
              let d := (lin e).sub (lin j)
              if let some k := d.ts.findIdx? (·.1 == i) then
                if d.ts[k]!.2 == -1 then
                  let N := (Lin.add ⟨d.c, d.ts.eraseIdx! k⟩ ⟨1, #[]⟩).toE
                  unless out.contains N do out := out.push N
            continue
          if h.hasAnyFVar fun f => xs.any (·.fvarId! == f) || f == fh.fvarId! then continue
          if let some N := boundOf h i then unless out.contains N do out := out.push N
      return out
    if let some n := bounds.findSome? lit? then
      if n ≤ 40 then few.set true
      if n ≤ 16 then throwError "a loop of {n} iterations is unrolled"
    -- places
    let first := bs[0]!
    let stores ← newStores fh first.mem
    for b in bs do
      unless (← newStores fh b.mem).map (·.1) == stores.map (·.1) do throwError "stores differ from path to path"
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
    if bounds.isEmpty then throwError "no condition bounds the number of iterations: {(bs.map (·.hyps)).toList}"
    return { step, segs, bounds }
  c.say m!"plan: steps {p.step}, bounds {p.bounds}, filled from {p.segs}"
  -- 2. from the state of iteration `i`, for the bytes; the first bound that is proved to hold
  let mut last : Option Exception := none
  for N in p.bounds do
    let st ← (saveState : MetaM _)
    try
      let trial (p : Plan) : L (Plan × Bool) := withLocalDeclD `i NatT fun i => withLocalDeclD `t tauT fun t => withLocalDeclD `hi (ltE i N) fun _ => do
        discard <| must (ltE (natE 0) N) "a loop that may not run"
        let gs := p.segs.mapIdx fun k _ => (Name.mkSimple s!"g{k}", fun (_ : Array Expr) => (pure memT : L Expr))
        withLocalDeclsD gs fun gs => do
          let ref ← IO.mkRef #[]
          let base := (← getLCtx).numIndices
          let loc ← p.locs S.loc i t
          let m1 := p.memAt S.mem i gs
          withReader (fun c => { c with back := some ref, base := base, merge := true }) do go (← goal ⟨#[], loc, S.glo, m1⟩)
          let backs ← ref.get
          let own (v : Expr) : Bool := v.hasAnyFVar fun f => f == t.fvarId! || gs.any (·.fvarId! == f)
          -- a local that can hold anything so far: is it one function of the iteration that starts with its value before the loop?
          if p.funs.isEmpty then
            let mut funs := #[]
            for k in [0:S.loc.size] do
              let mut f? : Option Expr := none
              if p.free k then
                let vs ← backs.mapM fun b => return (← valOf b.loc[k]!).2
                if let some v := vs[0]? then
                  if vs.all (· == v) && !own v then
                    let f ← mkLambdaFVars #[i] (cn (v.replaceFVar i ((lin i).sub ⟨1, #[]⟩).toE))
                    if cn (Expr.app f (natE 0)).headBeta == cn (← valOf S.loc[k]!).2 then f? := some f
              funs := funs.push f?
            if funs.any (·.isSome) then return ({ p with funs }, true)
          let mut gens : Array Expr := #[]
          for b in backs do
            let vals ← (← newStores m1 b.mem).mapM fun (_, vs) => do
              let v := (← listElems vs)[0]!
              if own v then throwError "a stored value depends on earlier iterations: {v}"
              mkLambdaFVars #[i] v
            if gens.isEmpty then gens := vals
            else unless gens == vals do throwError "the stored values differ from path to path"
          return ({ p with bounds := #[N], gens := gens }, false)
      let (r, again) ← trial p
      let (r, _) ← if again then trial r else pure (r, false)
      return some r
    catch e =>
      (st.restore : MetaM Unit)
      if (← c.need.get).isSome then throw e
      last := some e
  match last with | some e => throw e | none => return none
end

/-! ### the end of a run -/

/-- every range of `l` lies in one of `own` -/
def within (l own : List (Nat × Nat)) : Bool := l.all fun r => own.any fun s => Nat.ble s.1 r.1 && Nat.ble r.2 s.2
theorem within_out {l own : List (Nat × Nat)} {a : Nat} (h : within l own = true) (ho : ∀ r ∈ own, a < r.1 ∨ r.2 ≤ a) : ∀ r ∈ l, a < r.1 ∨ r.2 ≤ a := by
  intro r hr
  have h1 := List.all_eq_true.mp h r hr
  obtain ⟨s, hs, h2⟩ := List.any_eq_true.mp h1
  simp only [Bool.and_eq_true] at h2
  have h3 := Nat.le_of_ble_eq_true h2.1
  have h4 := Nat.le_of_ble_eq_true h2.2
  have := ho s hs
  omega

def B8 : Expr := mkApp (mkConst ``BitVec) (natE 8)
def bvE (n : Expr) : Expr := mkApp2 (mkConst ``BitVec.ofNat) (natE 8) n

def runTac (g : MVarId) (s : TSyntax `tactic) : MetaM (List MVarId) :=
  (Term.withoutErrToSorry <| Tactic.run g (Tactic.withoutRecover (Tactic.evalTactic s))).run'
def byTac (g : MVarId) (s : TSyntax `tactic) : MetaM Bool := do
  let t0 ← IO.monoNanosNow
  let r ← go
  let t1 ← IO.monoNanosNow
  clock.modify fun m => m.insert "tac" ((m.getD "tac" (0, 0)).1 + 1, (m.getD "tac" (0, 0)).2 + (t1 - t0) / 1000)
  return r
where go : MetaM Bool := do
  let st ← (saveState : MetaM _)
  try
    if (← runTac g s).isEmpty then return true
    (st.restore : MetaM Unit); return false
  catch _ => (st.restore : MetaM Unit); return false

/-- the parts of the module's own memory that were written -/
partial def ownRanges (m : Expr) (acc : IO.Ref (Array (Nat × Nat))) : L Unit := do
  let c ← read
  let one (a n : Expr) : L Unit := do
    let l := lin a
    if l.ts.any fun (t, _) => c.regs.any (·.addr == t) then return
    let lo := l.c.toNat
    unless (← try? (leE (natE lo) a)).isSome do throwError "a store below the regions at {a}"
    let e := cn (addE a n)
    let ok (u : Nat) : L Bool := return (← try? (leE e (natE u))).isSome
    let hi ← (do
      if let some k := lit? e then return k
      unless ← ok c.hb do throwError "a store at {a} may leave the module's own memory"
      let mut a := lo
      let mut b := c.hb
      while a < b do
        let m := (a + b) / 2
        if ← ok m then b := m else a := m + 1
      return b)
    if hi > c.hb then throwError "a store at {a} leaves the module's own memory"
    acc.modify (·.push (lo, hi))
  match m.getAppFnArgs with
  | (``ups, #[f, a, vs]) => one a (natE (← listElems vs).size); ownRanges f acc
  | (``fil, #[f, b, n, _]) => one b n; ownRanges f acc
  | _ => return

def merge (l : Array (Nat × Nat)) : List (Nat × Nat) := Id.run do
  let mut out : Array (Nat × Nat) := #[]
  for (a, b) in (l.filter fun (a, b) => a < b).qsort fun x y => x.1 < y.1 || (x.1 == y.1 && x.2 < y.2) do
    match out.back? with
    | some (c, d) => if a ≤ d then out := out.set! (out.size - 1) (c, max b d) else out := out.push (a, b)
    | none => out := out.push (a, b)
  return out.toList

/-- `f a = f0 a` where nothing was written -/
partial def same (f a : Expr) : L Expr := do
  match f.getAppFnArgs with
  | (``ups, #[f', b, vs]) =>
    let n := (← listElems vs).size
    let h ← must (orE (ltE a b) (leE (addE b (natE n)) a)) "a byte that must stay as it is"
    return mkAppN (mkConst ``ups_out) #[f', b, a, natE n, .app (← read).f0 a, vs, ← mkExpectedTypeHint (← mkEqRefl (natE n)) (eqE (lenE vs) (natE n)), h, ← same f' a]
  | (``fil, #[f', b, n, g]) =>
    let h ← must (orE (ltE a b) (leE (addE b n) a)) "a byte that must stay as it is"
    return mkAppN (mkConst ``fil_out) #[f', g, b, n, a, .app (← read).f0 a, h, ← same f' a]
  | _ => mkEqRefl (.app f a)

/-- nothing but the regions and `own` changed -/
def frame (g : MVarId) (mem : Expr) (own : List (Nat × Nat)) (rs : Expr) : L Unit := do
  let (fs, g) ← g.introNP 3
  let mut g := g
  let a := Expr.fvar fs[0]!
  let c ← read
  for (r, k) in c.regs.zipIdx do
    let pf ← g.withContext do
      let hk ← mkDecideProof (ltE (natE k) (natE c.regs.size))
      let hk ← mkExpectedTypeHint hk (ltE (natE k) (← mkAppM ``List.length #[rs]))
      return mkApp2 (.fvar fs[1]!) (natE k) hk
    g ← addFact g (orE (ltE a r.addr) (leE (addE r.addr r.len) a)) pf
  for r in own do
    let pf ← g.withContext do
      let hm ← mkDecideProof (← mkAppM ``Membership.mem #[toExpr own, toExpr r])
      return mkApp2 (← mkAppM ``within_out #[.app c.sub (toExpr own), .fvar fs[2]!]) (toExpr r) hm
    g ← addFact g (orE (ltE a (natE r.1)) (leE (natE r.2) a)) pf
  g.withContext do g.assign (← same mem a)

/-- splits on the conditions in `t` that omega does not decide; `k` gets `t` without conditions and the proof of equality -/
partial def noIte (g : MVarId) (t : Expr) (k : MVarId → Expr → Expr → L Unit) : L Unit := g.withContext do
  match t.getAppFnArgs with
  | (``ite, #[ty, p, d, a, b]) =>
    let lv := t.getAppFn.constLevels!
    if let some h ← try? p then
      return ← noIte g a fun g r pf => do k g r (← g.withContext <| mkEqTrans (mkAppN (mkConst ``if_pos lv) #[p, d, h, ty, a, b]) pf)
    if let some h ← try? (mkApp (mkConst ``Not) p) then
      return ← noIte g b fun g r pf => do k g r (← g.withContext <| mkEqTrans (mkAppN (mkConst ``if_neg lv) #[p, d, h, ty, a, b]) pf)
    cases g p fun g => noIte g t k
  | _ => k g t (← mkEqRefl t)

/-- the length of a list in numbers, with proof -/
def lenOf (l : Expr) : L (Expr × Expr) := timed "len" do
  let mut st : SimpTheorems := {}
  for n in [``List.length_dropLast, ``List.length_map, ``List.length_append, ``List.length_replicate, ``List.length_take, ``List.length_drop, ``List.length_cons, ``List.length_nil] do
    st ← st.addConst n
  let sc ← Simp.mkContext (config := { failIfUnchanged := false }) (simpTheorems := #[st]) (congrTheorems := ← getSimpCongrTheorems)
  let (res, _) ← simp (mkApp2 (mkConst ``List.length [0]) B8 l) sc #[← Simp.getSimprocs]
  return (res.expr, ← res.getProof)

/-- place `i` of a list that is put together from others: the value with the proof of `l.getD i d = v`, or a condition to split on -/
partial def lget (l i d : Expr) : L Rd := do
  tick
  -- one of two sides, decided by omega
  let two (p q : Expr) (x : Expr → L Rd) (y : Expr → L Rd) : L Rd := do
    if let some h ← try? p then return ← x h
    if let some h ← try? q then return ← y h
    return .split p
  let sub (n : Expr) : Expr := ((lin i).sub (lin n)).toE
  match l.getAppFnArgs with
  | (``HAppend.hAppend, #[_, _, _, _, a, b]) =>
    let (n, hn) ← lenOf a
    let j := sub n
    two (ltE i n) (eqE i (addE n j))
      (fun h => do
        let rr ← lget a i d
        let .val v hv := rr | return rr
        return .val v (mkAppN (mkConst ``at_app1) #[a, b, i, n, v, d, hn, h, hv]))
      (fun h => do
        let rr ← lget b j d
        let .val v hv := rr | return rr
        return .val v (mkAppN (mkConst ``at_app2) #[a, b, i, j, n, v, d, hn, h, hv]))
  | (``List.cons, #[_, x, l']) =>
    -- past a row of elements at once
    let mut row := #[x]
    let mut rest := l'
    while rest.isAppOfArity ``List.cons 3 do
      row := row.push rest.appFn!.appArg!
      rest := rest.appArg!
    if row.size > 2 then
      if let some k := lit? i then
        if let some y := row[k]? then return .val y (← mkExpectedTypeHint (← mkEqRefl y) (← mkEq (mkApp4 (mkConst ``List.getD [0]) B8 l i d) y))
      let n := natE row.size
      let j := sub n
      if let some h ← try? (eqE i (addE n j)) then
        let rr ← lget rest j d
        let .val v hv := rr | return rr
        let a := mkL B8 row
        let hn ← mkExpectedTypeHint (← mkEqRefl n) (eqE (mkApp2 (mkConst ``List.length [0]) B8 a) n)
        return .val v (← mkExpectedTypeHint (mkAppN (mkConst ``at_app2) #[a, rest, i, j, n, v, d, hn, h, hv]) (← mkEq (mkApp4 (mkConst ``List.getD [0]) B8 l i d) v))
    let j := sub (natE 1)
    two (eqE i (natE 0)) (eqE i (addE j (natE 1)))
      (fun h => return .val x (mkAppN (mkConst ``at_cons1) #[l', i, x, d, h]))
      (fun h => do
        let rr ← lget l' j d
        let .val v hv := rr | return rr
        return .val v (mkAppN (mkConst ``at_cons2) #[l', i, j, x, v, d, h, hv]))
  | (``List.nil, _) => return .val d (← mkEqRefl d)
  | (``List.take, #[_, n, l']) =>
    two (ltE i n) (leE n i)
      (fun h => do
        let rr ← lget l' i d
        let .val v hv := rr | return rr
        return .val v (mkAppN (mkConst ``at_take1) #[l', i, n, v, d, h, hv]))
      (fun h => return .val d (mkAppN (mkConst ``at_take2) #[l', i, n, d, h]))
  | (``List.drop, #[_, n, l']) =>
    let j := cn (addE n i)
    let h ← must (eqE j (addE n i)) "place"
    let rr ← lget l' j d
    let .val v hv := rr | return rr
    return .val v (mkAppN (mkConst ``at_drop) #[l', i, j, n, v, d, h, hv])
  | (``List.replicate, #[_, n, x]) =>
    two (ltE i n) (leE n i)
      (fun h => return .val x (mkAppN (mkConst ``at_rep1) #[i, n, x, d, h]))
      (fun h => return .val d (mkAppN (mkConst ``at_rep2) #[i, n, x, d, h]))
  | (``List.dropLast, #[_, l']) =>
    let (n, hn) ← lenOf l'
    two (ltE i (mkNatSub n (natE 1))) (leE (mkNatSub n (natE 1)) i)
      (fun h => do
        let rr ← lget l' i d
        let .val v hv := rr | return rr
        return .val v (mkAppN (mkConst ``at_last1) #[l', i, n, v, d, hn, h, hv]))
      (fun h => return .val d (mkAppN (mkConst ``at_last2) #[l', i, n, d, hn, h]))
  | (``List.map, #[_, _, f, l']) =>
    let (n, hn) ← lenOf l'
    two (ltE i n) (leE n i)
      (fun h => do
        let rr ← lget l' i d
        let .val v hv := rr | return rr
        return .val (Expr.app f v).headBeta (mkAppN (mkConst ``at_map1) #[l', i, n, v, d, f, hn, h, hv]))
      (fun h => return .val d (mkAppN (mkConst ``at_map2) #[l', i, n, d, f, hn, h]))
  | _ =>
    let j := cn i
    let v := mkApp4 (mkConst ``List.getD [0]) B8 l j d
    if let some h ← try? (eqE i j) then return .val v (mkAppN (mkConst ``at_same) #[l, i, j, d, h])
    let v := mkApp4 (mkConst ``List.getD [0]) B8 l i d
    return .val v (← mkEqRefl v)

/-- one byte of a region of any length: `ofNat 8 (mem x) = rhs` -/
partial def byteGoal (g : MVarId) (mem x rhs : Expr) : L Unit := g.withContext do
  tick
  match ← readAt mem x with
  | .split p => cases g p fun g => byteGoal g mem x rhs
  | .val _ _ =>
    let (``List.getD, #[_, l, i, d]) := rhs.getAppFnArgs | throwError "a byte of the result: {rhs}"
    let rd ← timed "lget" (lget l i d)
    if let .split p := rd then return ← cases g p fun g => byteGoal g mem x rhs
    let .val r0 pf0 := rd | throwError "a byte of the result"
    noIte g r0 fun g r pf1 => g.withContext do
    let pf ← mkEqTrans pf0 pf1
    match ← readAt mem x with
    | .split p => cases g p fun g => byteGoal g mem x rhs
    | .val v0 h0 => noIte g v0 fun g v pv => g.withContext do
      let h1 := mkAppN (mkConst ``byte_num) #[mem, x, v, ← mkEqTrans h0 pv]
      let l := bvE v
      let h2 ← (do
        if ← withReducible <| isDefEq l r then return ← mkEqRefl l
        -- the same byte of a list, the index in another form
        if let (``BitVec.toNat, #[_, e]) := v.getAppFnArgs then
          match e.getAppFnArgs, r.getAppFnArgs with
          | (``List.getD, #[ty, l1, i, d]), (``List.getD, #[_, l2, j, _]) =>
            if l1 == l2 then
              let hi ← must (eqE i j) "place in a region"
              let f := mkLambda `i .default NatT (mkApp4 (mkConst ``List.getD [0]) ty l1 (.bvar 0) d)
              let h9 := mkAppN (mkConst ``byte_self) #[e, v, ← mkEqRefl v]
              return ← mkEqTrans h9 (← mkExpectedTypeHint (← mkCongrArg f hi) (← mkEq e r))
          | _, _ => pure ()
        let _ := ()
        let m ← mkFreshExprSyntheticOpaqueMVar (← mkEq l r) `byTactic
        if ← byTac m.mvarId! (← `(tactic| first | with_reducible rfl | bv_omega | (simp; done) | (simp_all; done) | (simp_all; bv_omega) | (apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, msk1, msk2, msk3, msk4, msk5, msk6, msk7]; done) | (apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, msk1, msk2, msk3, msk4, msk5, msk6, msk7]; omega))) then return ← instantiateMVars m
        throwError "a byte of the result: {l} = {r}")
      g.assign (← mkEqTrans h1 (← mkEqTrans h2 (← mkEqSymm pf)))

/-- places where stored parts of the region at `addr` begin and end, as far as they are literal -/
partial def cuts (mem addr : Expr) (acc : Array Nat := #[]) : MetaM (Array Nat) := do
  let at_ (a : Expr) : Option Nat := ((lin a).sub (lin addr)).const?.bind fun k => if 0 < k then some k.toNat else none
  let add (acc : Array Nat) (l : List (Option Nat)) : Array Nat := l.foldl (fun acc k => match k with | some k => if acc.contains k then acc else acc.push k | none => acc) acc
  match mem.getAppFnArgs with
  | (``ups, #[f, a, vs]) => cuts f addr (add acc [at_ a, at_ (addE a (natE (← listElems vs).size))])
  | (``fil, #[f, a, n, _]) => cuts f addr (add acc [at_ a, at_ (addE a n)])
  | _ => return acc

/-- Byte `i` of the region at `addr` (`i` a variable): first the stored part that it is in, and in a short part each place on its own,
    so that the conditions on the way are about literals. -/
partial def partGoal (g : MVarId) (i : FVarId) (lo : Nat) (cs : List Nat) (k : MVarId → L Unit) : L Unit := g.withContext do
  let ie := Expr.fvar i
  let each (g : MVarId) (lo hi : Nat) : L Unit := do
    let rec one (g : MVarId) (v : Nat) (n : Nat) : L Unit := g.withContext do
      match n with
      | 0 => match ← try? (mkConst ``False) with
        | some h => g.assign (← mkFalseElim (← g.getType) h)
        | none => k g
      | n+1 =>
        let p := eqE ie (natE v)
        let t ← g.getType
        let g1 ← mkFreshExprSyntheticOpaqueMVar (.forallE `hc p t .default)
        let g2 ← mkFreshExprSyntheticOpaqueMVar (.forallE `hc (mkApp (mkConst ``Not) p) t .default)
        g.assign (mkApp5 (mkConst ``dite [0]) t p (mkApp2 (mkConst ``instDecidableEqNat) ie (natE v)) g1 g2)
        alone g1.mvarId! do
          let (h, g) ← g1.mvarId!.intro1P
          k (← subst g h)
        alone g2.mvarId! do
          let (_, g) ← g2.mvarId!.intro1P
          one g (v+1) n
    one g lo (hi - lo)
  match cs with
  | [] => k g
  | c :: cs =>
    let p := ltE ie (natE c)
    let t ← g.getType
    let g1 ← mkFreshExprSyntheticOpaqueMVar (.forallE `hc p t .default)
    let g2 ← mkFreshExprSyntheticOpaqueMVar (.forallE `hc (mkApp (mkConst ``Not) p) t .default)
    g.assign (mkApp5 (mkConst ``dite [0]) t p (mkApp2 (mkConst ``Nat.decLt) ie (natE c)) g1 g2)
    alone g1.mvarId! do
      let (_, g) ← g1.mvarId!.intro1P
      if c - lo ≤ 16 then each g lo c else k g
    alone g2.mvarId! do
      let (_, g) ← g2.mvarId!.intro1P
      partGoal g i c cs k

/-- a region afterwards: its new contents, a variable, with the memory that they come from -/
structure Out where
  list : Expr
  get : Expr       -- `∀ i, i < len → list.getD i 0 = ofNat 8 (mem (addr + i))`
  mem : Expr
  addr : Expr
  deriving Inhabited

/-- equal lists, byte by byte -/
partial def listGoal (g : MVarId) (outs : Array Out) : L Unit := g.withContext do
  let some (_, a, b) := (← instantiateMVars (← g.getType)).eq? | throwError "lists"
  -- the new contents on the left
  if !(outs.any (·.list == a)) && outs.any (·.list == b) then
    let m ← mkFreshExprSyntheticOpaqueMVar (← mkEq b a)
    g.assign (← mkEqSymm m)
    return ← listGoal m.mvarId! outs
  let r ← rule g ``lists_eq []
  let hl ← r `hl
  unless ← byTac hl (← `(tactic| first | omega | (simp; done) | (simp; omega) | (simp_all; done) | (simp_all; omega))) do
    throwError "the length of a region: {← hl.getType}"
  let (fs, g) ← (← r `h).introNP 2
  g.withContext do
    let some (_, l, r) := (← instantiateMVars (← g.getType)).eq? | throwError "bytes"
    let i := Expr.fvar fs[0]!
    let some o := outs.find? (·.list == a) | throwError "a list that is no region: {a}"
    let _ := l
    let _ := i
    let cs := (← cuts o.mem o.addr).qsort (· < ·)
    -- places next to each other that are written one by one count as one part
    let mut keep := #[]
    for (c, j) in cs.zipIdx do
      let next := cs[j+1]?
      if next.isNone || next.any (· > c + 4) || (keep.back?.getD 0) + 12 ≤ c then keep := keep.push c
    partGoal g fs[0]! 0 keep.toList fun g => timed "byte" <| g.withContext do
      let some (_, l, r) := (← instantiateMVars (← g.getType)).eq? | throwError "bytes"
      let i := l.getAppArgs[2]!
      let len := (← instantiateMVars (← inferType o.get)).bindingBody!.bindingDomain!.getAppArgs[3]!
      let hi ← must (ltE i len) "index"
      let x := addE o.addr i
      let m ← mkFreshExprSyntheticOpaqueMVar (← mkEq (bvE (.app o.mem x)) r) `ofPart
      g.assign (← mkEqTrans (mkApp2 o.get i hi) m)
      byteGoal m.mvarId! o.mem x r

/-- tests of an argument in the target that the path has decided, as hypotheses `hc` -/
partial def decided (g : MVarId) : L MVarId := timed "decided" <| g.withContext do
  let t ← instantiateMVars (← g.getType)
  let ps : Array Expr := Id.run <| t.foldlM (init := (#[] : Array Expr)) fun out e =>
    if e.isAppOfArity ``Eq 3 && !e.hasLooseBVars && e.appArg!.isAppOf ``BitVec.ofNat && !out.contains e &&
      (e.appFn!.appArg!.isFVar || (e.appFn!.appArg!.isAppOf ``BitVec.setWidth && e.appFn!.appArg!.appArg!.isFVar)) then out.push e else out
  let mut g := g
  for p in ps do
    for q in [p, mkApp (mkConst ``Not) p] do
      let r ← g.withContext do
        let m ← mkFreshExprSyntheticOpaqueMVar q
        if ← byTac m.mvarId! (← `(tactic| bv_omega)) then return some (← instantiateMVars m) else return none
      if let some h := r then
        g := (← (← g.assert `hc q h).intro `hc).2
        break
  return g

/-- the postcondition after `simp`: conjunctions, conditions, equal lists, numbers -/
partial def postGoal (g : MVarId) (outs : Array Out) (depth : Nat := 12) : L Unit := g.withContext do
  tick
  let t := (← instantiateMVars (← g.getType)).consumeMData
  if depth == 0 then throwError "postcondition: {t}"
  if t.isConstOf ``True then g.assign (mkConst ``True.intro); return
  if let (``And, #[a, b]) := t.getAppFnArgs then
    let x ← mkFreshExprSyntheticOpaqueMVar a
    let y ← mkFreshExprSyntheticOpaqueMVar b
    g.assign (mkApp4 (mkConst ``And.intro) a b x y)
    postGoal x.mvarId! outs depth
    return ← postGoal y.mvarId! outs depth
  if t.isForall then
    let (_, g) ← g.intro1P
    return ← postGoal g outs depth
  -- a condition: first decided, then both ways
  if let some e := t.find? fun e => e.isAppOfArity ``ite 5 && !e.hasLooseBVars then
    let p := e.getAppArgs[1]!
    return ← cases g p fun g => do
      -- the path may exclude this side
      if ← byTac g (← `(tactic| (exfalso; first | omega | bv_omega))) then return
      let g ← simpWith g #[] #[]
      if let some g := g then postGoal g outs (depth-1)
  if let some (ty, a, b) := t.eq? then
    if (← whnfR ty).isAppOf ``List then
      if outs.any fun o => o.list == a || o.list == b then return ← listGoal g outs
  if ← byTac g (← `(tactic| first | omega | bv_omega | assumption | (simp_all; done) | (simp_all; omega))) then return
  throwError "postcondition: {t}"
where
  simpWith (g : MVarId) (extra unf : Array Name) : MetaM (Option MVarId) := g.withContext do
    let mut s ← getSimpTheorems
    for n in extra do s ← s.addConst n
    for n in unf do s ← s.addDeclToUnfold n
    let mut st := #[s]
    let mut hs : SimpTheorems := {}
    let mut ids := #[]
    for d in ← getLCtx do
      if d.userName.eraseMacroScopes == `hc then hs ← hs.add (.fvar d.fvarId) #[] d.toExpr; ids := ids.push d.fvarId
    st := st.push hs
    let c ← Simp.mkContext (config := { failIfUnchanged := false }) (simpTheorems := st) (congrTheorems := ← getSimpCongrTheorems)
    return (← simpGoal g c #[← Simp.getSimprocs]).1.map (·.2)

structure Input where
  M : Expr
  m : Module
  f : Nat
  hb : Nat
  A : Assume
  pk : List PK
  ret : Option Nat
  unf : Array Name
  tmax : Nat
  /-- a run by rounds: names for computed words, loops unrolled, the contract evaluated along the path (`Rounds`) -/
  rounds : Bool := false

/-- the obligation at a return -/
partial def finish (inp : Input) (rs : Expr) (c : Rc) (g : MVarId) : MetaM Unit := g.withContext do
  let t ← instantiateMVars (← g.getType)
  let (``FinP, #[own, ret, nr, post, xs, _, _, _, g0, s]) := t.getAppFnArgs | throwError "return"
  let S ← msOf s
  let some n := lit? (← whnf nr) | throwError "arity"
  let some t1 ← Meta.unfoldDefinition? t | throwError "return"
  let (``And, #[a1, r1]) := t1.headBeta.getAppFnArgs | throwError "return"
  let (``And, #[a2, a3]) := r1.getAppFnArgs | throwError "return"
  let act : L Unit := do
    c.say "a return"
    let wr ← IO.mkRef #[]
    ownRanges S.mem wr
    let wr := merge (← wr.get)
    c.own.modify (· ++ wr.toArray)
    let _ := g0
    let h1 ← mkExpectedTypeHint (← listEq S.glo c.glo0) a1
    let a2' : Expr ← withLocalDeclD `a NatT fun a => do
      let .forallE _ _ b _ := a2 | throwError "return"
      let b := b.instantiate1 a
      let (d1, d2) ← match b with
        | .forallE _ d1 (.forallE _ d2 _ _) _ => pure (d1, d2)
        | _ => throwError "return"
      mkForallFVars #[a] (.forallE `h1 d1 (.forallE `h2 d2 (eqE (.app S.mem a) (.app c.f0 a)) .default) .default)
    let m2 ← mkFreshExprSyntheticOpaqueMVar a2'
    timed "frame" (frame m2.mvarId! S.mem wr rs)
    -- the result
    let v64 (x : Expr) : Expr := mkApp2 (mkConst ``BitVec.ofNat) (natE 64) x
    let r ← match inp.ret with
      | none => pure (v64 (natE 0))
      | some w => do
        let some v := S.stk[0]? | throwError "result"
        let v := (← valOf v).2
        pure (if w ≤ 32 then v64 (modE v (2 ^ w)) else v64 v)
    let _ := ret; let _ := n
    let (``Exists, #[ty, bd]) := a3.getAppFnArgs | throwError "return"
    let (``And, #[b1, _]) := (Expr.app bd r).headBeta.getAppFnArgs | throwError "return"
    let hret ← mkExpectedTypeHint (← mkEqRefl (← mkAppM ``Option.some #[r])) b1
    let bs := mkConst ``Bs
    let P0 (ls : Array Expr) : Expr := mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) (mkAppN post #[xs, rs, r, mkL bs ls]).headBeta (mkConst ``Bool.true)
    let raw := c.regs.map fun r => mkApp3 (mkConst ``outL) S.mem r.addr r.len
    let m3 ← mkFreshExprSyntheticOpaqueMVar (P0 raw)
    let b2 := P0 raw
    let hx := mkApp4 (mkConst ``Exists.intro [1]) ty bd r (← mkExpectedTypeHint (mkApp4 (mkConst ``And.intro) b1 b2 hret m3) (Expr.app bd r).headBeta)
    g.assign (mkApp4 (mkConst ``And.intro) a1 r1 h1 (mkApp4 (mkConst ``And.intro) a2 a3 m2 hx))
    regions S.mem raw P0 m3.mvarId! 0 #[]
  act.run c
where
  regions (mem : Expr) (ls : Array Expr) (P0 : Array Expr → Expr) (g : MVarId) (k : Nat) (outs : Array Out) : L Unit := g.withContext do
    let c ← read
    if h : k < c.regs.size then
      let r := c.regs[k]
      if r.list.isAppOf ``List.cons then
        -- written out: every byte
        let some n := lit? r.len | throwError "length"
        let rec bytes (p : Expr) (n : Nat) : L (Except Expr (Expr × Expr)) := do
          match n with
          | 0 =>
            let nil := mkL B8 #[]
            return .ok (nil, ← mkExpectedTypeHint (← mkEqRefl nil) (← mkEq (mkApp3 (mkConst ``outL) mem p (natE 0)) nil))
          | n+1 =>
            match ← readAt mem p with
            | .split q => return .error q
            | .val v h =>
              match ← bytes (addE p (natE 1)) n with
              | .error q => return .error q
              | .ok (l, hl) =>
                let (b, hb) ← match v.getAppFnArgs with
                  | (``BitVec.toNat, #[_, e]) => pure (e, mkAppN (mkConst ``byte_of) #[mem, p, v, e, h, ← mkEqRefl v])
                  | _ => pure (bvE v, mkAppN (mkConst ``byte_num) #[mem, p, v, h])
                return .ok (mkApp3 (mkConst ``List.cons [0]) B8 b l, mkAppN (mkConst ``outL_cons) #[mem, p, natE n, b, l, hb, hl])
        match ← bytes r.addr n with
        | .error q => cases g q fun g => regions mem ls P0 g k outs
        | .ok (l, h) =>
          let ls' := ls.set! k l
          let m ← mkFreshExprSyntheticOpaqueMVar (P0 ls')
          let f ← withLocalDeclD `x (mkConst ``Bs) fun x => mkLambdaFVars #[x] (P0 (ls.set! k x))
          let e ← mkExpectedTypeHint (← mkCongrArg f h) (← mkEq (P0 ls) (P0 ls'))
          g.assign (← mkEqMPR e m)
          regions mem ls' P0 m.mvarId! (k+1) outs
      else
        let Φ ← withLocalDeclD `x (mkConst ``Bs) fun x => mkLambdaFVars #[x] (P0 (ls.set! k x))
        let ty ← instantiateMVars (← inferType (mkApp4 (mkConst ``with_out) Φ mem r.addr r.len))
        let m ← mkFreshExprSyntheticOpaqueMVar (ty.bindingDomain!)
        g.assign (mkApp5 (mkConst ``with_out) Φ mem r.addr r.len m)
        let (fs, g) ← m.mvarId!.introN 3 [Name.mkSimple s!"o{k}", `hlen, `hget]
        g.withContext do
          let g ← changeTo g (← instantiateMVars (← g.getType)).headBeta
          regions mem (ls.set! k (.fvar fs[0]!)) P0 g (k+1) (outs.push { list := .fvar fs[0]!, get := .fvar fs[2]!, mem, addr := r.addr })
    else
      (← read).say "regions done"
      if let some w := (← read).walk then
        return ← timed "postcondition" (Rounds.last w g)
      let some g ← timed "simp post" (postGoal.simpWith g #[``Bool.and_eq_true, ``beq_iff_eq, ``decide_eq_true_eq] inp.unf) | return
      (← read).say "simp done"
      let g ← decided g
      let some g ← timed "simp post 2" (postGoal.simpWith g #[] #[]) | return
      (← read).say "simp 2 done"
      timed "post" (postGoal g outs)
      (← read).say "return done"

/-- `Res …` for all lengths at once.  The hypotheses are the precondition after `simp`, scalars and regions are variables. -/
def core (inp : Input) (g : MVarId) (subH : Expr) (need : IO.Ref (Option (Option Nat))) (say : MessageData → MetaM Unit) : MetaM (List (Nat × Nat)) :=
  -- information for editors would keep every state in which a tactic ran
  withEnableInfoTree false <| g.withContext do
  let mut g := g
  -- a run by rounds needs only what the precondition says about lengths here; the rest of it is in the fact that is kept, and would unfold to all its rounds
  if inp.rounds then g ← g.withContext do
    let mut out := g
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let t ← instantiateMVars d.type
      unless ← isProp t do continue
      if t.isAppOf ``Kept || t.isAppOf ``Typed || d.toExpr == subH then continue
      let u := match t.getAppFnArgs with | (``Not, #[u]) => u | _ => t
      let num := match u.getAppFnArgs with
        | (``LE.le, #[ty, _, _, _]) | (``LT.lt, #[ty, _, _, _]) | (``Eq, #[ty, _, _]) => ty.isConstOf ``Nat && u.approxDepth < 16
        | _ => false
      unless num do out ← out.tryClear d.fvarId
    return out
  -- regions of a small known length are written out
  let t := (← instantiateMVars (← g.getType)).consumeMData
  unless t.isAppOfArity ``Res 10 do throwError "not a goal of the prover: {t}"
  let rs0 := t.getAppArgs[9]!
  for r in ← listElems rs0 do
    g ← g.withContext do
      unless r.isFVar do return g
      let len := mkApp2 (mkConst ``List.length [0]) B8 r
      let mut n? : Option (Nat × Expr) := none
      for d in ← getLCtx do
        if d.isImplementationDetail then continue
        if let some (_, a, b) := (← instantiateMVars d.type).eq? then
          if let (true, some n) := (a == len, lit? b) then n? := some (n, d.toExpr)
      let some (n, h) := n? | return g
      if n > 64 then return g
      let pf := mkApp3 (mkConst ``rg_exact) r (natE n) h
      let (f, g) ← (← g.assert `hx (← inferType pf) pf).intro1
      let #[s] ← g.cases f | throwError "cases"
      let b := s.fields[0]!
      let l := mkL B8 ((Array.range n).map fun i => mkApp b (natE i))
      s.mvarId.withContext do
        let e := s.fields[1]!
        let he ← mkExpectedTypeHint e (← mkEq r l)
        let (f', g) ← (← s.mvarId.assert `hl (← mkEq r l) he).intro1
        let g ← g.clear e.fvarId!
        subst g f'
  let some g1 ← simpAt g (if inp.rounds then #[] else inp.unf) | return []
  g := g1
  -- `omega` knows no sign of a power
  for p in ← g.withContext powers do
    g ← g.withContext do addFact g (ltE (natE 0) p) (mkApp (mkConst ``Nat.two_pow_pos) p.appArg!)
  g.withContext do
    let t := (← instantiateMVars (← g.getType)).consumeMData
    let a := t.getAppArgs
    let xs := a[8]!
    let rs := a[9]!
    let scal ← listElems xs
    let regs ← listElems rs
    let imp := inp.m.nImportedFuncs
    let (``Option.some, #[_, fn]) := (← whnf (← mkAppM ``GetElem?.getElem? #[← mkAppM ``Module.funcs #[inp.M], natE (inp.f - imp)])).getAppFnArgs | throwError "function"
    let fn ← whnf fn
    let some fv := inp.m.funcs[inp.f - imp]? | throwError "function"
    let zs ← fv.locals.mapM fun t => match t with
      | .i32 => pure (avE false (natE 0)) | .i64 => pure (avE true (natE 0)) | _ => throwError "a local of another type"
    let zs := mkL avT zs.toArray
    let nr := inp.m.nResults fv.type
    let tr ← mkEqRefl (mkConst ``Bool.true)
    -- the scalars fit
    let ty ← mkFreshExprSyntheticOpaqueMVar (mkApp2 (mkConst ``Typed) (toExpr inp.pk) xs)
    unless ← byTac ty.mvarId! (← `(tactic| (simp only [Typed]; repeat' apply And.intro; all_goals first | trivial | assumption | omega))) do throwError "scalars"
    let r ← rule' g ``res_of_W [(`fn, fn), (`zs, zs), (`nr, natE nr), (`hglo, tr), (`hdat, tr), (`hreg, ← mkEqRefl (natE regs.size)), (`hty, ty),
      (`hi, ← mkDecideProof (leE (natE imp) (natE inp.f))), (`hf, ← mkEqRefl (← mkAppM ``Option.some #[fn])), (`hr, ← mkEqRefl (natE nr)),
      (`hz, ← mkEqRefl (← mkAppM ``List.map #[mkConst ``AV.con, zs]))]
    let (fs, g) ← (← r `h).introN 11 [`σ, `host, `w, `sz, `mp, `P, `f0, `G, `start, `htab, `hrom]
    let sz := Expr.fvar fs[3]!
    let P := Expr.fvar fs[5]!
    let f0 := Expr.fvar fs[6]!
    let G := Expr.fvar fs[7]!
    let start := Expr.fvar fs[8]!
    let n := regs.size
    let mut g := g
    g ← g.withContext do addFact g (leE (natE inp.hb) sz) (← mkAppM ``Start.low #[start])
    g ← g.withContext do addFact g (leE sz (natE M32)) (← mkAppM ``Start.top #[start])
    let mut rgs : Array Reg := #[]
    let lt (k : Nat) : MetaM Expr := do mkExpectedTypeHint (← mkDecideProof (ltE (natE k) (natE n))) (ltE (natE k) (← mkAppM ``List.length #[rs]))
    for (l, k) in regs.zipIdx do
      let p := mkApp P (natE k)
      let len ← if l.isAppOf ``List.cons || l.isAppOf ``List.nil then pure (natE (← listElems l).size) else pure (mkApp2 (mkConst ``List.length [0]) B8 l)
      let h ← g.withContext do mkAppM ``Start.reg #[start, natE k, ← lt k]
      let c1 := leE (natE inp.hb) p
      let c2 := leE (addE p len) sz
      let c3 := ltE p (natE M32)
      let h ← mkExpectedTypeHint h (mkApp2 (mkConst ``And) c1 (mkApp2 (mkConst ``And) c2 c3))
      g ← g.withContext do addFact g c1 (← mkAppM ``And.left #[h])
      g ← g.withContext do addFact g c2 (← mkAppM ``And.left #[← mkAppM ``And.right #[h]])
      g ← g.withContext do addFact g c3 (← mkAppM ``And.right #[← mkAppM ``And.right #[h]])
      for (r', j) in rgs.zipIdx do
        let pf ← g.withContext do
          let ne ← mkDecideProof (mkApp (mkConst ``Not) (eqE (natE j) (natE k)))
          mkAppM ``Start.apart #[start, natE j, natE k, ← lt j, ← lt k, ne]
        g ← g.withContext do addFact g (orE (leE (addE r'.addr r'.len) p) (leE (addE p len) r'.addr)) pf
      let bt ← g.withContext <| withLocalDeclD `i NatT fun i => withLocalDeclD `hi (ltE i len) fun hi => do
        let v := mkApp2 (mkConst ``BitVec.toNat) (natE 8) (mkApp4 (mkConst ``List.getD [0]) B8 l i (bvE (natE 0)))
        let pf ← mkExpectedTypeHint (← mkAppM ``Start.bytes #[start, natE k, i, ← lt k, hi]) (eqE (.app f0 (addE p i)) v)
        mkLambdaFVars #[i, hi] pf
      let bty ← g.withContext do instantiateMVars (← inferType bt)
      let (hB, g') ← (← g.assert `hB bty bt).intro1P
      g := g'
      rgs := rgs.push { addr := p, len, list := l, bytes := .fvar hB }
    g.withContext do
      -- the first state, written out
      let mut args := #[]
      let mut i := 0
      let mut k := 0
      for p in inp.pk do
        match p with
        | .reg => args := args.push (avE false (mkApp P (natE k))); k := k + 1
        | .sc w sg =>
          let x := scal[i]!
          let xn := mkApp2 (mkConst ``BitVec.toNat) (natE 64) x
          i := i + 1
          if w > 32 then args := args.push (avE true xn)
          else if sg && w < 32 then
            args := args.push (avE false (mkApp2 (mkConst ``BitVec.toNat) (natE 32) (mkApp3 (mkConst ``BitVec.signExtend) (natE w) (natE 32) (mkApp3 (mkConst ``BitVec.setWidth) (natE 64) (natE w) x))))
          else args := args.push (avE false xn)
      let glo := inp.m.globals.zipIdx.map fun (gl, i) =>
        let free := freeG inp.A.glo i gl
        match gl.init with
        | .cons (.i64Const x) .nil => avE true (if free then mkApp G (natE i) else natE x.toNat)
        | .cons (.i32Const x) .nil => avE false (if free then mkApp G (natE i) else natE x.toNat)
        | _ => avE false (natE 0)
      let (``W, #[σ, C, b, _, Q]) := (← instantiateMVars (← g.getType)).getAppFnArgs | throwError "start"
      let S : MS := ⟨#[], args ++ (← listElems zs), glo.toArray, f0⟩
      let g ← changeTo g (mkApp5 (mkConst ``W) σ C (← whnf b) S.toE Q)
      let own ← IO.mkRef #[]
      known.set {}
      unknown_.set {}
      Rounds.envRef.set (some (← getEnv))
      let cx : Rc := { M := inp.M, hb := inp.hb, regs := rgs, f0 := f0, sz := sz, tmax := inp.tmax, own := own, sub := subH, fin := (fun _ => pure ()), used := ← IO.mkRef 0, merges := ← IO.mkRef 0, trials := ← IO.mkRef 0, steps := ← IO.mkRef 0, rounds := ← IO.mkRef 0, need := need, gfun := G, glo0 := glo.toArray, dat := inp.m.datas.filterMap (fun d => match d.mode with | .active _ (.cons (.i32Const o) .nil) => some (o.toNat, d.bytes.length) | _ => none), rom := romA inp.A inp.m, datP := .fvar fs[10]!, tabP := .fvar fs[9]!, say := say }
      let walk ← if inp.rounds then some <$> walkOf inp say else pure none
      let cx := { cx with walk := walk }
      let cx := { cx with fin := finish inp rs cx }
      -- by rounds the arguments have names from the start: numbers with the bound of their width
      let rec args (g : MVarId) (k : Nat) (ps : List PK) (loc : Array Expr) : L Unit := g.withContext do
        match ps with
        | [] => go (← changeTo g (mkApp5 (mkConst ``W) σ C (← whnf b) { S with loc := loc }.toE Q))
        | .reg :: r => args g (k+1) r loc
        | .sc w _ :: r =>
          let (wide, x) ← valOf loc[k]!
          let some h ← om (leE x (natE (2 ^ w - 1))) | args g (k+1) r loc
          giveName g x (2 ^ w - 1) h fun g y hy => do
            let e := mkApp4 (mkConst ``Nm.val) y x (natE (2 ^ w - 1)) hy
            -- the state with the name in place of the argument
            let P ← withLocalDeclD `z NatT fun z => do mkLambdaFVars #[z] (mkApp5 (mkConst ``W) σ C (← whnf b) { S with loc := loc.set! k (avE wide z) }.toE Q)
            let m ← mkFreshExprSyntheticOpaqueMVar (P.beta #[y])
            g.assign (← mkExpectedTypeHint (← mkEqMP (← mkCongrArg P e) m) (← g.getType))
            args m.mvarId! (k+1) r (loc.set! k (avE wide y))
      if inp.rounds then (args g 0 inp.pk S.loc).run cx else (go g).run cx
      let ranges := merge (← own.get)
      say m!"clock {(← clock.get).toList}"
      say m!"loops: {← cx.used.get} summaries, {← cx.trials.get} trial runs, {← cx.rounds.get} rounds unrolled, {← cx.steps.get} steps"
      return ranges
where
  walkOf (inp : Input) (say : MessageData → MetaM Unit) : MetaM Rounds.Walk := do
    let mut s ← getSimpTheorems
    for n in [``Bool.and_eq_true, ``beq_iff_eq, ``decide_eq_true_eq, ``Nat.div_div_eq_div_mul] do s ← s.addConst n
    for n in inp.unf do s ← s.addDeclToUnfold n
    let c ← Simp.mkContext (config := { failIfUnchanged := false }) (simpTheorems := #[s]) (congrTheorems := ← getSimpCongrTheorems)
    return { simp := c, procs := #[← Simp.getSimprocs], defs := ← inp.unf.filterM fun n => do return !(`CC2Lean).isPrefixOf n && (← isRecursiveDefinition n), say := say }
  /-- the powers of two with an unknown exponent in the hypotheses -/
  powers : MetaM (Array Expr) := do
    let mut out := #[]
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let t ← instantiateMVars d.type
      if ← isProp t then out := (t.foldlM (m := Id) (init := out) fun out e => match e.getAppFnArgs with
        | (``HPow.hPow, #[ty, _, _, _, a, k]) => if ty.isConstOf ``Nat && lit? a == some 2 && (lit? k).isNone && !k.hasLooseBVars && !out.contains e then out.push e else out
        | _ => out)
    return out
  simpAt (g : MVarId) (unf : Array Name) : MetaM (Option MVarId) := g.withContext do
    let mut ids := #[]
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      if (← isProp d.type) && !d.type.isAppOf ``Kept then ids := ids.push d.fvarId
    let mut s ← getSimpTheorems
    for n in unf do s ← s.addDeclToUnfold n
    let c ← Simp.mkContext (config := { failIfUnchanged := false }) (simpTheorems := #[s]) (congrTheorems := ← getSimpCongrTheorems)
    let some (_, g) := (← simpGoal g c #[← Simp.getSimprocs] (simplifyTarget := false) (fvarIdsToSimp := ids)).1 | return none
    ands g
  ands (g : MVarId) : MetaM MVarId := g.withContext do
    let mut g := g
    let mut again := true
    while again do
      again := false
      let found ← g.withContext do
        for d in ← getLCtx do
          if d.isImplementationDetail then continue
          if (← instantiateMVars d.type).isAppOf ``And then return some d.fvarId
        return none
      if let some f := found then
        let #[s] ← g.cases f | return g
        g := s.mvarId
        again := true
    return g

/-- As `core`, for a goal with the open list `ownM` of the written parts of the module's own memory, which gets its value. -/
def run (inp : Input) (g : MVarId) (ownM : Expr) (need : IO.Ref (Option (Option Nat))) (say : MessageData → MetaM Unit) : MetaM (List (Nat × Nat)) := g.withContext do
  let t := (← instantiateMVars (← g.getType)).consumeMData
  let lt ← inferType ownM
  let (pf, ranges) ← withLocalDeclD `own lt fun own => do
    let st ← withLocalDeclD `l lt fun l => do mkForallFVars #[l] (← mkEq (mkApp2 (mkConst ``within) l own) (mkConst ``Bool.true))
    withLocalDeclD `sub st fun sub => do
      let m ← mkFreshExprSyntheticOpaqueMVar (mkAppN t.getAppFn (t.getAppArgs.set! 4 own))
      let ranges ← core inp m.mvarId! sub need say
      say "run done"
      let pf ← instantiateMVars m
      say m!"proof of {← pf.numObjs} terms"
      if pf.hasExprMVar then
        for m in (← getMVars pf) do say m!"open {← (try pure s!"{(← m.getDecl).userName} {(← m.getType).getAppFn}" catch _ => pure "without a declaration")}"
        throwError "open parts are left"
      let o := toExpr ranges
      -- the assumption is used for lists that are literals only, and there it is a computation
      let tr := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
      let pf := pf.replace fun e => if e.isApp && e.appFn! == sub then
          some (mkApp2 (mkConst ``id [0]) (mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) (mkApp2 (mkConst ``within) e.appArg! o) (mkConst ``Bool.true)) tr) else none
      let pf := pf.replaceFVar own o
      -- `find?` visits shared parts once
      if (pf.find? (· == sub)).isSome then throwError "written ranges"
      return (pf, ranges)
  unless ← isDefEq ownM (toExpr ranges) do throwError "written ranges"
  g.assign pf
  say "ranges put in"
  return ranges

end Wasm2Lean.Contract.Lp
