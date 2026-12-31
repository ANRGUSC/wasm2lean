/-
  Wasm2Lean.Contract.Exec — symbolic execution of decoded Wasm code.

  `sx` follows the reference semantics `execK` clause by clause, on terms instead of values.
  It returns a tree: inner nodes are branches on symbolic conditions, leaves are final states.
  Nothing here is trusted: `Contract.Sound` proves that the tree describes every run.
-/
import Wasm2Lean.Contract.Mem
import Wasm2Lean.Direct
namespace Wasm2Lean.Contract
open T

inductive SV
  | i32 (t : T) | i64 (t : T) | f32 (t : T) | f64 (t : T)
  deriving Repr, Inhabited

/-- What to do at the next symbolic branches: take only the true side, only the false side, both.
    `auto` decides on the way (the search), and carries the conditions passed so far. -/
inductive Dec
  | no
  | tt (d : Dec)
  | ff (d : Dec)
  | bo (d e : Dec)
  | auto (n : Nat) (pc : List (T × Bool))
  deriving Repr, Inhabited

inductive Tree (α : Type)
  | done (a : α)
  | bad (code : Nat) (t : T)
  | dead
  | br (t : T) (l r : Tree α)
  deriving Repr, Inhabited

structure S where
  stk : List SV
  loc : List SV
  glo : List SV
  mem : Tr
  dec : Dec

inductive SR
  | ok (s : S)
  | br (l : Nat) (s : S)
  | ret (s : S)

structure Cfg where
  m : Module
  L : Lay
  /-- make a conditional term for `select` instead of a branch -/
  sel : Bool
  /-- search only: 0 both sides possible, 1 only true, 2 only false, 3 give up, 4 neither, so the path is impossible -/
  feas : Nat → List (T × Bool) → T → Nat

variable {α : Type}

def branch (C : Cfg) (t : T) (s : S) (kt kf : S → Tree α) : Tree α :=
  match t with
  | c n => match n with
    | 0 => kf s
    | _+1 => kt s
  | t => match s with
    | ⟨stk, loc, glo, mem, dec⟩ =>
      match dec with
      | .no => .bad 1 t
      | .tt d => .br t (kt ⟨stk, loc, glo, mem, d⟩) .dead
      | .ff d => .br t .dead (kf ⟨stk, loc, glo, mem, d⟩)
      | .bo d e => .br t (kt ⟨stk, loc, glo, mem, d⟩) (kf ⟨stk, loc, glo, mem, e⟩)
      | .auto n pc => match C.feas n pc t with
        | 0 => .br t (kt ⟨stk, loc, glo, mem, .auto (n+1) ((t, true) :: pc)⟩) (kf ⟨stk, loc, glo, mem, .auto (n+1) ((t, false) :: pc)⟩)
        | 1 => .br t (kt ⟨stk, loc, glo, mem, .auto n ((t, true) :: pc)⟩) .dead
        | 2 => .br t .dead (kf ⟨stk, loc, glo, mem, .auto n ((t, false) :: pc)⟩)
        | 4 => .bad 1 t
        | _ => .bad 9 t

/-- where an access of `n` bytes at `a + off` goes -/
def resolve (L : Lay) (a : T) (off n : Nat) : Option (Nat × Nat) :=
  match a with
  | c x => bif Nat.ble (Nat.add (Nat.add x off) n) L.hb then some (0, Nat.add x off) else none
  | v 32 i =>
    bif Nat.beq (Nat.mod i 4) 2 && Nat.blt (Nat.div i 4) L.lens.length && Nat.ble (Nat.add off n) (L.len (Nat.add (Nat.div i 4) 1))
    then some (Nat.add (Nat.div i 4) 1, off) else none
  | o32 .add (v 32 i) (c x) =>
    bif Nat.beq (Nat.mod i 4) 2 && Nat.blt (Nat.div i 4) L.lens.length && Nat.ble (Nat.add (Nat.add x off) n) (L.len (Nat.add (Nat.div i 4) 1))
    then some (Nat.add (Nat.div i 4) 1, Nat.add x off) else none
  | _ => none

def ldSize : LoadOp → Nat
  | .i32 | .f32 | .i64_32s | .i64_32u => 4
  | .i64 | .f64 => 8
  | .i32_8s | .i32_8u | .i64_8s | .i64_8u => 1
  | .i32_16s | .i32_16u | .i64_16s | .i64_16u => 2
def ldVal (op : LoadOp) (x : T) : SV :=
  match op with
  | .i32 => .i32 x | .f32 => .f32 x | .i64 => .i64 x | .f64 => .f64 x
  | .i64_32s => .i64 (mkSx 32 64 x) | .i64_32u => .i64 x
  | .i32_8s => .i32 (mkSx 8 32 x) | .i32_8u => .i32 x
  | .i64_8s => .i64 (mkSx 8 64 x) | .i64_8u => .i64 x
  | .i32_16s => .i32 (mkSx 16 32 x) | .i32_16u => .i32 x
  | .i64_16s => .i64 (mkSx 16 64 x) | .i64_16u => .i64 x
def stBytes : StoreOp → SV → Option (List T)
  | .i32, .i32 x => some (bys 4 x)
  | .i64, .i64 x => some (bys 8 x)
  | .f32, .f32 x => some (bys 4 x)
  | .f64, .f64 x => some (bys 8 x)
  | .i32_8, .i32 x => some (bys 1 x)
  | .i32_16, .i32 x => some (bys 2 x)
  | .i64_8, .i64 x => some (bys 1 x)
  | .i64_16, .i64 x => some (bys 2 x)
  | .i64_32, .i64 x => some (bys 4 x)
  | _, _ => none

def svZero : ValType → Option SV
  | .i32 => some (.i32 (c 0)) | .i64 => some (.i64 (c 0)) | .f32 => some (.f32 (c 0)) | .f64 => some (.f64 (c 0))
  | _ => none
def svZeros : List ValType → Option (List SV)
  | [] => some []
  | t :: ts => match svZero t, svZeros ts with | some a, some b => some (a :: b) | _, _ => none
def tyOK : List ValType → List SV → Bool
  | [], [] => true
  | .i32 :: ts, .i32 _ :: vs => tyOK ts vs
  | .i64 :: ts, .i64 _ :: vs => tyOK ts vs
  | .f32 :: ts, .f32 _ :: vs => tyOK ts vs
  | .f64 :: ts, .f64 _ :: vs => tyOK ts vs
  | _, _ => false

def sbin (C : Cfg) (l : Bool) (op : IBinOp) (a b : T) (s : S) (k : S → T → Tree α) : Tree α :=
  match op with
  | .divU | .remU => branch C b s (fun s => k s (mkBin l op a b)) (fun _ => .bad 3 b)
  | .remS => branch C b s (fun s => k s (mkBin l op a b)) (fun _ => .bad 3 b)
  | .divS => branch C b s (fun s =>
      branch C (mkRel l .ne b (c (Nat.sub (M l) 1))) s (fun s => k s (mkBin l op a b)) (fun s =>
        branch C (mkRel l .ne a (c (Nat.div (M l) 2))) s (fun s => k s (mkBin l op a b)) (fun _ => .bad 3 b)))
      (fun _ => .bad 3 b)
  | op => k s (mkBin l op a b)

/-- `br_table` on a symbolic index -/
def sbrt (C : Cfg) (i : T) (d : Nat) (s : S) (k : Nat → S → Tree α) : List Nat → Nat → Tree α
  | [], _ => k d s
  | l :: ls, j => branch C (mkRel false .eq i (c j)) s (fun s => k l s) (fun s => sbrt C i d s k ls (Nat.add j 1))

/-- continue after a call -/
abbrev CK (α : Type) := List SV → List SV → Tr → Dec → Tree α

def splain : Instr → Cfg → (Nat → List SV → List SV → Tr → Dec → CK α → Tree α) → S → (SR → Tree α) → Tree α
  | .unreachable => fun _ _ _ _ => .bad 4 (c 0)
  | .nop => fun _ _ s k => k (.ok s)
  | .br l => fun _ _ s k => k (.br l s)
  | .brIf l => fun C _ s k =>
    match s with
    | ⟨.i32 q :: stk, loc, glo, mem, dec⟩ => branch C q ⟨stk, loc, glo, mem, dec⟩ (fun s => k (.br l s)) (fun s => k (.ok s))
    | _ => .bad 5 (c 0)
  | .brTable ls d => fun C _ s k =>
    match s with
    | ⟨.i32 q :: stk, loc, glo, mem, dec⟩ =>
      bif Nat.blt ls.length 0x100000000 then sbrt C q d ⟨stk, loc, glo, mem, dec⟩ (fun l s => k (.br l s)) ls 0 else .bad 5 (c 0)
    | _ => .bad 5 (c 0)
  | .ret => fun _ _ s k => k (.ret s)
  | .call f => fun C call s k =>
    match C.m.funcType f with
    | some ft =>
      bif Nat.blt f C.m.nImportedFuncs then .bad 6 (c f) else
      match s with
      | ⟨stk, loc, glo, mem, dec⟩ =>
        call f ((stk.take ft.params.length).reverse) glo mem dec fun rs glo mem dec =>
          bif tyOK ft.results rs && tyOK C.m.globalTypes glo then
            k (.ok ⟨rs.reverse ++ stk.drop ft.params.length, loc, glo, mem, dec⟩)
          else .bad 5 (c 0)
    | none => .bad 5 (c 0)
  | .callIndirect ty tb => fun C call s k =>
    match C.m.types[ty]?, s with
    | some ft, ⟨.i32 (c i) :: stk, loc, glo, mem, dec⟩ =>
      match tb, C.m.staticTable, tableLookupImpl C.m.elems i with
      | 0, true, some f =>
        bif decide (C.m.funcType f = some ft) && !Nat.blt f C.m.nImportedFuncs then
          call f ((stk.take ft.params.length).reverse) glo mem dec fun rs glo mem dec =>
            bif tyOK ft.results rs && tyOK C.m.globalTypes glo then
              k (.ok ⟨rs.reverse ++ stk.drop ft.params.length, loc, glo, mem, dec⟩)
            else .bad 5 (c 0)
        else .bad 6 (c i)
      | _, _, _ => .bad 6 (c i)
    | _, ⟨.i32 i :: _, _, _, _, _⟩ => .bad 7 i
    | _, _ => .bad 5 (c 0)
  | .drop => fun _ _ s k =>
    match s with
    | ⟨_ :: stk, loc, glo, mem, dec⟩ => k (.ok ⟨stk, loc, glo, mem, dec⟩)
    | _ => .bad 5 (c 0)
  | .select _ => fun C _ s k =>
    match s with
    | ⟨.i32 q :: .i32 b :: .i32 a :: stk, loc, glo, mem, dec⟩ =>
      bif C.sel then k (.ok ⟨.i32 (mkIte q a b) :: stk, loc, glo, mem, dec⟩)
      else branch C q ⟨stk, loc, glo, mem, dec⟩ (fun s => k (.ok ⟨.i32 a :: s.stk, s.loc, s.glo, s.mem, s.dec⟩)) (fun s => k (.ok ⟨.i32 b :: s.stk, s.loc, s.glo, s.mem, s.dec⟩))
    | ⟨.i32 q :: .i64 b :: .i64 a :: stk, loc, glo, mem, dec⟩ =>
      bif C.sel then k (.ok ⟨.i64 (mkIte q a b) :: stk, loc, glo, mem, dec⟩)
      else branch C q ⟨stk, loc, glo, mem, dec⟩ (fun s => k (.ok ⟨.i64 a :: s.stk, s.loc, s.glo, s.mem, s.dec⟩)) (fun s => k (.ok ⟨.i64 b :: s.stk, s.loc, s.glo, s.mem, s.dec⟩))
    | _ => .bad 5 (c 0)
  | .localGet i => fun _ _ s k =>
    match s with
    | ⟨stk, loc, glo, mem, dec⟩ => match loc[i]? with
      | some x => k (.ok ⟨x :: stk, loc, glo, mem, dec⟩)
      | none => .bad 5 (c 0)
  | .localSet i => fun _ _ s k =>
    match s with
    | ⟨x :: stk, loc, glo, mem, dec⟩ => k (.ok ⟨stk, loc.set i x, glo, mem, dec⟩)
    | _ => .bad 5 (c 0)
  | .localTee i => fun _ _ s k =>
    match s with
    | ⟨x :: stk, loc, glo, mem, dec⟩ => k (.ok ⟨x :: stk, loc.set i x, glo, mem, dec⟩)
    | _ => .bad 5 (c 0)
  | .globalGet i => fun _ _ s k =>
    match s with
    | ⟨stk, loc, glo, mem, dec⟩ => match glo[i]? with
      | some x => k (.ok ⟨x :: stk, loc, glo, mem, dec⟩)
      | none => .bad 5 (c 0)
  | .globalSet i => fun _ _ s k =>
    match s with
    | ⟨x :: stk, loc, glo, mem, dec⟩ => k (.ok ⟨stk, loc, glo.set i x, mem, dec⟩)
    | _ => .bad 5 (c 0)
  | .load op _ off => fun C _ s k =>
    match s with
    | ⟨.i32 a :: stk, loc, glo, mem, dec⟩ =>
      match resolve C.L a off (ldSize op) with
      | some (sp, o) => k (.ok ⟨ldVal op (fuse (C.L.rdN mem sp (ldSize op) o)) :: stk, loc, glo, mem, dec⟩)
      | none => match C.L.tabAt mem a off (ldSize op) with
        | some (x, y) => k (.ok ⟨ldVal op (fuse (Lay.tabB x y (ldSize op) 0)) :: stk, loc, glo, mem, dec⟩)
        | none => match C.L.tabG mem a off (ldSize op) with
          | some (x, y, b) => .br (r32 .leU x (c b)) (k (.ok ⟨ldVal op (fuse (Lay.tabB x y (ldSize op) 0)) :: stk, loc, glo, mem, dec⟩)) (.bad 12 a)
          | none => .bad 2 a
    | _ => .bad 5 (c 0)
  | .store op _ off => fun C _ s k =>
    match s with
    | ⟨x :: .i32 a :: stk, loc, glo, mem, dec⟩ =>
      match stBytes op x with
      | some l => match resolve C.L a off l.length with
        | some (sp, o) => k (.ok ⟨stk, loc, glo, C.L.wrN mem sp l o, dec⟩)
        | none => .bad 2 a
      | none => .bad 5 (c 0)
    | _ => .bad 5 (c 0)
  | .memoryCopy => fun C _ s k =>
    match s with
    | ⟨.i32 n :: .i32 a :: .i32 d :: stk, loc, glo, mem, dec⟩ =>
      match n with
      | c 0 => .bad 8 n
      | c n => match resolve C.L a 0 n, resolve C.L d 0 n with
        | some (sp, o), some (sp', o') => k (.ok ⟨stk, loc, glo, C.L.wrG mem sp' (C.L.rdG mem sp n o) o', dec⟩)
        | none, _ => .bad 2 a
        | _, none => .bad 2 d
      | n => .bad 8 n
    | _ => .bad 5 (c 0)
  | .memoryFill => fun C _ s k =>
    match s with
    | ⟨.i32 n :: .i32 x :: .i32 d :: stk, loc, glo, mem, dec⟩ =>
      match n with
      | c 0 => .bad 8 n
      | c n => match resolve C.L d 0 n with
        | some (sp, o) => k (.ok ⟨stk, loc, glo, C.L.wrG mem sp (List.replicate n (mkBy 0 x)) o, dec⟩)
        | none => .bad 2 d
      | n => .bad 8 n
    | _ => .bad 5 (c 0)
  | .i32Const n => fun _ _ s k =>
    match s with
    | ⟨stk, loc, glo, mem, dec⟩ => k (.ok ⟨.i32 (c n.toNat) :: stk, loc, glo, mem, dec⟩)
  | .i64Const n => fun _ _ s k =>
    match s with
    | ⟨stk, loc, glo, mem, dec⟩ => k (.ok ⟨.i64 (c n.toNat) :: stk, loc, glo, mem, dec⟩)
  | .f32Const n => fun _ _ s k =>
    match s with
    | ⟨stk, loc, glo, mem, dec⟩ => k (.ok ⟨.f32 (c n.toNat) :: stk, loc, glo, mem, dec⟩)
  | .f64Const n => fun _ _ s k =>
    match s with
    | ⟨stk, loc, glo, mem, dec⟩ => k (.ok ⟨.f64 (c n.toNat) :: stk, loc, glo, mem, dec⟩)
  | .iunop .w32 op => fun _ _ s k =>
    match s with
    | ⟨.i32 a :: stk, loc, glo, mem, dec⟩ => k (.ok ⟨.i32 (mkUn false op a) :: stk, loc, glo, mem, dec⟩)
    | _ => .bad 5 (c 0)
  | .iunop .w64 op => fun _ _ s k =>
    match s with
    | ⟨.i64 a :: stk, loc, glo, mem, dec⟩ => k (.ok ⟨.i64 (mkUn true op a) :: stk, loc, glo, mem, dec⟩)
    | _ => .bad 5 (c 0)
  | .ibinop .w32 op => fun C _ s k =>
    match s with
    | ⟨.i32 b :: .i32 a :: stk, loc, glo, mem, dec⟩ =>
      sbin C false op a b ⟨stk, loc, glo, mem, dec⟩ fun s x => k (.ok ⟨.i32 x :: s.stk, s.loc, s.glo, s.mem, s.dec⟩)
    | _ => .bad 5 (c 0)
  | .ibinop .w64 op => fun C _ s k =>
    match s with
    | ⟨.i64 b :: .i64 a :: stk, loc, glo, mem, dec⟩ =>
      sbin C true op a b ⟨stk, loc, glo, mem, dec⟩ fun s x => k (.ok ⟨.i64 x :: s.stk, s.loc, s.glo, s.mem, s.dec⟩)
    | _ => .bad 5 (c 0)
  | .ieqz .w32 => fun _ _ s k =>
    match s with
    | ⟨.i32 a :: stk, loc, glo, mem, dec⟩ => k (.ok ⟨.i32 (mkRel false .eq a (c 0)) :: stk, loc, glo, mem, dec⟩)
    | _ => .bad 5 (c 0)
  | .ieqz .w64 => fun _ _ s k =>
    match s with
    | ⟨.i64 a :: stk, loc, glo, mem, dec⟩ => k (.ok ⟨.i32 (mkRel true .eq a (c 0)) :: stk, loc, glo, mem, dec⟩)
    | _ => .bad 5 (c 0)
  | .irelop .w32 op => fun _ _ s k =>
    match s with
    | ⟨.i32 b :: .i32 a :: stk, loc, glo, mem, dec⟩ => k (.ok ⟨.i32 (mkRel false op a b) :: stk, loc, glo, mem, dec⟩)
    | _ => .bad 5 (c 0)
  | .irelop .w64 op => fun _ _ s k =>
    match s with
    | ⟨.i64 b :: .i64 a :: stk, loc, glo, mem, dec⟩ => k (.ok ⟨.i32 (mkRel true op a b) :: stk, loc, glo, mem, dec⟩)
    | _ => .bad 5 (c 0)
  | .cvt .wrapI64 => fun _ _ s k =>
    match s with
    | ⟨.i64 a :: stk, loc, glo, mem, dec⟩ => k (.ok ⟨.i32 (mkTr a) :: stk, loc, glo, mem, dec⟩)
    | _ => .bad 5 (c 0)
  | .cvt .extendI32U => fun _ _ s k =>
    match s with
    | ⟨.i32 a :: stk, loc, glo, mem, dec⟩ => k (.ok ⟨.i64 a :: stk, loc, glo, mem, dec⟩)
    | _ => .bad 5 (c 0)
  | .cvt .extendI32S => fun _ _ s k =>
    match s with
    | ⟨.i32 a :: stk, loc, glo, mem, dec⟩ => k (.ok ⟨.i64 (mkSx 32 64 a) :: stk, loc, glo, mem, dec⟩)
    | _ => .bad 5 (c 0)
  | _ => fun _ _ _ _ => .bad 10 (c 0)

abbrev seqS (cont : S → Tree α) (k : SR → Tree α) : SR → Tree α
  | .ok s => cont s
  | r => k r
abbrev blockS (n : Nat) (below : List SV) (k : SR → Tree α) : SR → Tree α
  | .ok ⟨stk, loc, glo, mem, dec⟩ => k (.ok ⟨stk.take n ++ below, loc, glo, mem, dec⟩)
  | .br 0 ⟨stk, loc, glo, mem, dec⟩ => k (.ok ⟨stk.take n ++ below, loc, glo, mem, dec⟩)
  | .br (l+1) s => k (.br l s)
  | r => k r
abbrev loopStepS (again : S → Tree α) (np nr : Nat) (below : List SV) (k : SR → Tree α) : SR → Tree α
  | .ok ⟨stk, loc, glo, mem, dec⟩ => k (.ok ⟨stk.take nr ++ below, loc, glo, mem, dec⟩)
  | .br 0 ⟨stk, loc, glo, mem, dec⟩ => again ⟨stk.take np, loc, glo, mem, dec⟩
  | .br (l+1) s => k (.br l s)
  | r => k r
def loopS (body : S → (SR → Tree α) → Tree α) (np nr : Nat) (below : List SV) (k : SR → Tree α) : Nat → S → Tree α
  | 0, _ => .bad 11 (c 0)
  | f+1, s => body s (loopStepS (loopS body np nr below k f) np nr below k)

mutual
  def sx : Instrs → Cfg → Nat → (Nat → List SV → List SV → Tr → Dec → CK α → Tree α) → S → (SR → Tree α) → Tree α
    | .nil => fun _ _ _ s k => k (.ok s)
    | .cons i is => fun C F call s k => sxI i C F call s (seqS (fun s' => sx is C F call s' k) k)
  def sxI : Instr → Cfg → Nat → (Nat → List SV → List SV → Tr → Dec → CK α → Tree α) → S → (SR → Tree α) → Tree α
    | .block bt body => fun C F call s k =>
      match s with
      | ⟨stk, loc, glo, mem, dec⟩ =>
        sx body C F call ⟨stk.take (C.m.blockParams bt), loc, glo, mem, dec⟩
          (blockS (C.m.blockResults bt) (stk.drop (C.m.blockParams bt)) k)
    | .loop bt body => fun C F call s k =>
      match s with
      | ⟨stk, loc, glo, mem, dec⟩ =>
        loopS (fun s' k' => sx body C F call s' k') (C.m.blockParams bt) (C.m.blockResults bt)
          (stk.drop (C.m.blockParams bt)) k F ⟨stk.take (C.m.blockParams bt), loc, glo, mem, dec⟩
    | .ite bt thn els => fun C F call s k =>
      match s with
      | ⟨.i32 q :: stk, loc, glo, mem, dec⟩ =>
        branch C q ⟨stk.take (C.m.blockParams bt), loc, glo, mem, dec⟩
          (fun s => sx thn C F call s (blockS (C.m.blockResults bt) (stk.drop (C.m.blockParams bt)) k))
          (fun s => sx els C F call s (blockS (C.m.blockResults bt) (stk.drop (C.m.blockParams bt)) k))
      | _ => .bad 5 (c 0)
    | i => fun C _ call s k => splain i C call s k
end

def sfin (n : Nat) (k : CK α) : SR → Tree α
  | .ok s => k ((s.stk.take n).reverse) s.glo s.mem s.dec
  | .ret s => k ((s.stk.take n).reverse) s.glo s.mem s.dec
  | .br 0 s => k ((s.stk.take n).reverse) s.glo s.mem s.dec
  | .br (_+1) _ => .bad 5 (c 0)

def sinv (C : Cfg) : Nat → Nat → List SV → List SV → Tr → Dec → CK α → Tree α
  | 0, _, _, _, _, _, _ => .bad 11 (c 0)
  | F+1, f, args, glo, mem, dec, k =>
    bif Nat.blt f C.m.nImportedFuncs then .bad 6 (c f) else
    match C.m.funcs[Nat.sub f C.m.nImportedFuncs]? with
    | some fn => match svZeros fn.locals with
      | some zs => sx fn.body C F (sinv C F) ⟨[], args ++ zs, glo, mem, dec⟩ (sfin (C.m.nResults fn.type) k)
      | none => .bad 5 (c 0)
    | none => .bad 5 (c 0)

end Wasm2Lean.Contract
