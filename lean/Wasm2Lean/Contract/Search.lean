/-
  Wasm2Lean.Contract.Search — the untrusted side: runs the symbolic executor in compiled
  code, decides which branches are possible, and says which inputs must be split on.
-/
import Wasm2Lean.Contract.Exec
import Wasm2Lean.Decode
import Wasm2Lean.Run
namespace Wasm2Lean.Contract
open T

/-- lower and upper bounds -/
abbrev Rng := Nat × Nat

structure Hints where
  /-- known bounds of input variables -/
  rng : List (Nat × Nat × Nat) := []
  maxBr : Nat := 40
  /-- learn from conditions with the constant on the left as well.  Only for the question whether a number has a value left: with it in
      every decision the search opens far larger trees -/
  left : Bool := false

/-- the relation with its sides exchanged -/
def flipRel : IRelOp → IRelOp
  | .ltU => .gtU | .gtU => .ltU | .leU => .geU | .geU => .leU
  | .ltS => .gtS | .gtS => .ltS | .leS => .geS | .geS => .leS
  | op => op

mutual
/-- bounds of a term under the conditions passed so far -/
partial def bnd (H : Hints) (pc : List (T × Bool)) (t : T) : Rng :=
  let g := bnd0 H pc t
  pc.foldl (fun (lo, hi) (q, b) => refine H lo hi t q b) g
partial def refine (H : Hints) (lo hi : Nat) (t q : T) (b : Bool) : Rng :=
  if same q t then (if b then (max lo 1, hi) else (0, 0)) else
  match q with
  | r32 op a (c y) => if same a t then app lo hi (if b then op else negRel op) y else (lo, hi)
  | r64 op a (c y) => if same a t then app lo hi (if b then op else negRel op) y else (lo, hi)
  -- the constant may be on the left
  | r32 op (c y) a => if H.left && same a t then app lo hi (flipRel (if b then op else negRel op)) y else (lo, hi)
  | r64 op (c y) a => if H.left && same a t then app lo hi (flipRel (if b then op else negRel op)) y else (lo, hi)
  | _ => (lo, hi)
partial def app (lo hi : Nat) (op : IRelOp) (y : Nat) : Rng :=
  match op with
  | .eq => (y, y)
  | .ne => if y == lo then (lo+1, hi) else if y == hi then (lo, hi-1) else (lo, hi)
  | .ltU => (lo, min hi (y-1))
  | .leU => (lo, min hi y)
  | .gtU => (max lo (y+1), hi)
  | .geU => (max lo y, hi)
  | _ => (lo, hi)
partial def bnd0 (H : Hints) (pc : List (T × Bool)) (t : T) : Rng :=
  let top := (0, 2 ^ wd t - 1)
  match t with
  | c n => (n, n)
  | v w i => match H.rng.lookup i with
    | some (a, b) => (a, min b (2 ^ w - 1))
    | none => top
  | o32 op a b => bin top (2^32) op (bnd H pc a) (bnd H pc b)
  | o64 op a b => bin top (2^64) op (bnd H pc a) (bnd H pc b)
  | cat a r => let x := bnd H pc a; let y := bnd H pc r; (x.1 + 256 * y.1, x.2 + 256 * y.2)
  | r32 op a b => rel op (bnd H pc a) (bnd H pc b) (2^31) (2^32) (same a b)
  | r64 op a b => rel op (bnd H pc a) (bnd H pc b) (2^63) (2^64) (same a b)
  | tr a => let x := bnd H pc a; if x.2 < 2^32 then x else top
  | by8 0 a => let x := bnd H pc a; if x.2 < 256 then x else top
  | T.ite _ a b => let x := bnd H pc a; let y := bnd H pc b; (min x.1 y.1, max x.2 y.2)
  | _ => top
partial def bin (top : Rng) (m : Nat) (op : IBinOp) (x y : Rng) : Rng :=
  match op with
  | .add => if x.2 + y.2 < m then (x.1 + y.1, x.2 + y.2) else if x.1 + y.1 ≥ m && x.2 + y.2 < 2 * m then (x.1 + y.1 - m, x.2 + y.2 - m) else top
  | .sub => if y.2 ≤ x.1 then (x.1 - y.2, x.2 - y.1) else top
  | .mul => if x.2 * y.2 < m then (x.1 * y.1, x.2 * y.2) else top
  | .divU => if y.1 > 0 then (x.1 / y.2, x.2 / y.1) else top
  | .remU => if y.1 > 0 then (0, min x.2 (y.2 - 1)) else top
  | .and => (0, min x.2 y.2)
  | .shl => if y.1 == y.2 && x.2 * 2^y.1 < m then (x.1 * 2^y.1, x.2 * 2^y.1) else top
  | .shrU => if y.1 == y.2 then (x.1 / 2^y.1, x.2 / 2^y.1) else (0, x.2)
  | _ => top
partial def rel (op : IRelOp) (x y : Rng) (h m : Nat) (sm : Bool) : Rng :=
  let dec (tt ff : Bool) : Rng := if tt then (1, 1) else if ff then (0, 0) else (0, 1)
  let sg (r : Rng) : Option (Int × Int) :=
    if r.2 < h then some (r.1, r.2) else if r.1 ≥ h then some ((r.1 : Int) - m, (r.2 : Int) - m) else none
  let sdec (f : Int × Int → Int × Int → Rng) : Rng := match sg x, sg y with | some a, some b => f a b | _, _ => (0, 1)
  match op with
  | .eq => dec (sm || (x.1 == x.2 && y == x)) (x.2 < y.1 || y.2 < x.1)
  | .ne => dec (x.2 < y.1 || y.2 < x.1) (sm || (x.1 == x.2 && y == x))
  | .ltU => dec (x.2 < y.1) (sm || y.2 ≤ x.1)
  | .leU => dec (sm || x.2 ≤ y.1) (y.2 < x.1)
  | .gtU => dec (y.2 < x.1) (sm || x.2 ≤ y.1)
  | .geU => dec (sm || y.2 ≤ x.1) (x.2 < y.1)
  | .ltS => sdec fun x y => dec (x.2 < y.1) (sm || y.2 ≤ x.1)
  | .leS => sdec fun x y => dec (sm || x.2 ≤ y.1) (y.2 < x.1)
  | .gtS => sdec fun x y => dec (y.2 < x.1) (sm || x.2 ≤ y.1)
  | .geS => sdec fun x y => dec (sm || y.2 ≤ x.1) (x.2 < y.1)
end

/-- can `t` be true, can it be false? -/
def feas (H : Hints) (n : Nat) (pc : List (T × Bool)) (t : T) : Nat :=
  -- a number with no value left: go no further, whatever the loop would do
  let none (a : T) : Bool := let r := bnd { H with left := true } pc a; r.1 > r.2
  if (match t with | r32 _ a b | r64 _ a b => none a || none b | t => none t) then 4 else
  if n > H.maxBr then 3 else
  let r := bnd H pc t
  if r.1 ≥ 1 then 1 else if r.2 == 0 then 2 else 0

def Tree.dec {α : Type} : Tree α → Dec
  | .br _ l .dead => .tt l.dec
  | .br _ l (.bad 12 _) => l.dec      -- the condition of a table read takes no decision
  | .br _ .dead r => .ff r.dec
  | .br _ l r => .bo l.dec r.dec
  | _ => .no
partial def Tree.leaves {α : Type} : Tree α → Nat
  | .br _ l r => l.leaves + r.leaves
  | .dead => 0
  | _ => 1
partial def Tree.bads {α : Type} : Tree α → List (Nat × T)
  | .br _ l r => l.bads ++ r.bads
  | .bad n t => [(n, t)]
  | _ => []

def bigLE (bs : List Nat) : Nat := bs.foldr (fun b r => b + 256 * r) 0
/-- the same, halves first: byte by byte it is quadratic.  Up to 1,024 bytes the direct way is the faster one, and there is no split: without
    this test every call makes all 2^16 pieces, whatever the length. -/
def bigLEF : Nat → List Nat → Nat
  | 0, bs => bs.foldr (fun b r => b + 256 * r) 0
  | k+1, bs =>
    if bs.length ≤ 1024 then bs.foldr (fun b r => b + 256 * r) 0
    else bigLEF k (bs.take (2 ^ (k + 6))) + 256 ^ (bs.take (2 ^ (k + 6))).length * bigLEF k (bs.drop (2 ^ (k + 6)))
def bigLEfast (bs : List Nat) : Nat := bigLEF 16 bs
theorem bigLE_app : ∀ a b : List Nat, bigLE (a ++ b) = bigLE a + 256 ^ a.length * bigLE b
  | [], b => by simp [bigLE]
  | x :: a, b => by
    have := bigLE_app a b
    simp only [bigLE, List.cons_append, List.foldr_cons, List.length_cons] at this ⊢
    rw [this, Nat.pow_succ', Nat.mul_add, Nat.mul_assoc]; omega
theorem bigLEF_eq : ∀ (k : Nat) (bs : List Nat), bigLEF k bs = bigLE bs
  | 0, _ => rfl
  | k+1, bs => by
    rw [bigLEF]
    split
    · rfl
    · rw [bigLEF_eq k, bigLEF_eq k, ← bigLE_app, List.take_append_drop]
@[csimp] theorem bigLE_fast : @bigLE = @bigLEfast := by funext bs; exact (bigLEF_eq 16 bs).symm
def romOf (m : Module) : List (Nat × Nat × Nat) :=
  m.datas.filterMap fun d => match d.mode with
    | .active _ (.cons (.i32Const o) .nil) => some (o.toNat, d.bytes.length, bigLE d.bytes)
    | _ => none
/-- start and length of the data segments: `romOf` without the bytes, for questions about places only -/
def romSpans (m : Module) : List (Nat × Nat) :=
  m.datas.filterMap fun d => match d.mode with
    | .active _ (.cons (.i32Const o) .nil) => some (o.toNat, d.bytes.length)
    | _ => none
def heapBase (m : Module) : Nat :=
  let nm := "__heap_base".toUTF8.toList.map (·.toNat)
  match m.exports.find? (fun e => e.kind == 3 && e.name == nm) with
  | some e => match m.globals[e.idx]? with
    | some ⟨_, _, .cons (.i32Const x) .nil⟩ => x.toNat
    | _ => 0
  | none => 0
/-- can global `i` differ from its start value?  Only if it is mutable and not in `keep`. -/
def freeG (keep : List Nat) (i : Nat) (g : Global) : Bool := g.mutable && !(keep.any (Nat.beq i))
/-- the unknown value of global `i`: numbered after all addresses of the module's own memory -/
def gvar (i : Nat) : Nat := bvar 0 (Nat.add 8589934592 i)
def gloL (keep : List Nat) : Nat → List Global → List SV
  | _, [] => []
  | i, g :: r => (match g.init with
    | .cons (.i32Const x) .nil => .i32 (bif freeG keep i g then v 32 (gvar i) else c x.toNat)
    | .cons (.i64Const x) .nil => .i64 (bif freeG keep i g then v 64 (gvar i) else c x.toNat)
    | _ => .i32 (c 0)) :: gloL keep (Nat.add i 1) r
def gloOf (keep : List Nat) (m : Module) : List SV := gloL keep 0 m.globals

/-- parameter kinds: a scalar with its width and sign, or a region -/
inductive PK
  | sc (w : Nat) (sg : Bool)
  | reg
  deriving Repr, Inhabited, DecidableEq

/-- scalar argument `i` of `w` bits; `fix` may give it a value -/
def scT (fix : List (Nat × Nat)) (w i : Nat) : T :=
  match look fix (svar i) with | some n => c n | none => v w (svar i)

/-- the arguments of the call; `fix` gives scalars a value -/
def argsOf (fix : List (Nat × Nat)) : List PK → Nat → Nat → List SV
  | [], _, _ => []
  | .sc w sg :: r, i, k =>
    (bif Nat.ble w 32 then .i32 (bif sg && Nat.blt w 32 then mkSx w 32 (scT fix w i) else scT fix w i) else .i64 (scT fix w i)) :: argsOf fix r (i+1) k
  | .reg :: r, i, k => .i32 (v 32 (pvar k)) :: argsOf fix r i (k+1)

/-- what is kept of a final state: results, first bytes of the regions, words of the module's
    own memory that were written -/
structure Out where
  res : List SV
  regs : List (List T)
  glo : List SV
  wr : List Nat
  deriving Repr, Inhabited

def regsOf (L : Lay) (t : Tr) : Nat → List Nat → List (List T)
  | _, [] => []
  | k, n :: r => L.rdG t (Nat.add k 1) n 0 :: regsOf L t (Nat.add k 1) r
def ownW : List Nat → List Nat
  | [] => []
  | k :: r => bif Nat.beq (Nat.mod k 8) 0 then Nat.div k 8 :: ownW r else ownW r

def runC (C : Cfg) (ps : List PK) (F f : Nat) (d : Dec) : Tree Out :=
  sinv C F f (argsOf C.L.fix ps 0 0) (gloOf C.L.glo C.m) .nil d fun rs glo mem _ =>
    .done ⟨rs, regsOf C.L mem 0 C.L.lens, glo, ownW (mem.keys [])⟩

partial def vars : T → List (Nat × Nat)
  | c _ => []
  | v w i => [(w, i)]
  | o32 _ a b | o64 _ a b | r32 _ a b | r64 _ a b | cat a b => vars a ++ vars b
  | u32 _ a | u64 _ a | T.sx _ _ a | by8 _ a | tr a | rd a _ => vars a
  | T.ite q a b => vars q ++ vars a ++ vars b

end Wasm2Lean.Contract
