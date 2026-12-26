/-
  Wasm2Lean.Sim.Step — the machine on symbolic states.

  `sstep` runs one step of the machine on terms. Where the next state depends on a value it
  answers with a fork on a 0/1 term. `sstep_sound`: whatever the variables stand for, the machine
  does what the symbolic step says. A step the checker has no rule for is `bad`, and claims nothing.
-/
import Wasm2Lean.Sim.Term
import Wasm2Lean.Frame
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace Wasm2Lean
namespace Sim

variable {σ : Type}

inductive SCtl
  | blk (n : Nat) (below : List Tm) (rest : Instrs)
  | lp (np nr : Nat) (below : List Tm) (body rest : Instrs)

structure SFr where
  code : Instrs
  stack : List Tm
  ctls : List SCtl
  locals : List Tm
  rts : List ValType

structure SSt where
  fr : SFr
  up : List SFr
  mem : Tm
  gs : List Tm
  w : Tm

inductive SOut
  | next (s : SSt)
  | ok (vs : List Tm) (mem : Tm) (gs : List Tm) (w : Tm)
  | trap (mem : Tm) (gs : List Tm) (w : Tm)
  | fork (t : Tm) (y n : SOut)
  | bad

section
variable (I : Interp σ) (ρ : Nat → D σ)

def vl (t : Tm) : Value := (eval I ρ t).val
def vls (l : List Tm) : List Value := l.map (vl I ρ)

def dCtl : SCtl → Ctl
  | .blk n b r => .blk n (vls I ρ b) r
  | .lp np nr b body r => .lp np nr (vls I ρ b) body r
def dFr (f : SFr) : Fr := ⟨f.code, vls I ρ f.stack, f.ctls.map (dCtl I ρ), vls I ρ f.locals, f.rts⟩

def DStore (mem : Tm) (gs : List Tm) (w : Tm) (st : Store σ) : Prop :=
  eval I ρ mem = .m st.mem ∧ st.globals = vls I ρ gs ∧ eval I ρ w = .w st.world

def Den (s : SSt) (c : St σ) : Prop :=
  c.fr = dFr I ρ s.fr ∧ c.up = s.up.map (dFr I ρ) ∧ DStore I ρ s.mem s.gs s.w c.store

def DOut : SOut → Out σ → Prop
  | .next s, o => ∃ c, o = .next c ∧ Den I ρ s c
  | .ok vs m g w, o => ∃ st, o = .done (.ok (vls I ρ vs) st) ∧ DStore I ρ m g w st
  | .trap m g w, o => ∃ st, o = .done (.trap st) ∧ DStore I ρ m g w st
  | .fork t y n, o => bif (eval I ρ t).tb then DOut y o else DOut n o
  | .bad, _ => True

theorem vls_append (a b : List Tm) : vls I ρ (a ++ b) = vls I ρ a ++ vls I ρ b := List.map_append
theorem vls_take (n : Nat) (a : List Tm) : vls I ρ (a.take n) = (vls I ρ a).take n := List.map_take
theorem vls_drop (n : Nat) (a : List Tm) : vls I ρ (a.drop n) = (vls I ρ a).drop n := List.map_drop
theorem vls_reverse (a : List Tm) : vls I ρ a.reverse = (vls I ρ a).reverse := List.map_reverse
theorem vls_cons (a : Tm) (b : List Tm) : vls I ρ (a :: b) = vl I ρ a :: vls I ρ b := rfl

theorem vl_ty {t : Tm} {T : ValType} (h : ty t = some T) : tyOf (vl I ρ t) = T := by
  obtain ⟨v, e, hv⟩ := ty_sound I ρ t T h
  simp only [vl, e, D.val]; exact hv

theorem vl_i32 {t : Tm} (h : ty t = some .i32) : vl I ρ t = .i32 ((eval I ρ t).bv .w32) := by
  have := eval_int I ρ .w32 t h
  simp only [vl]; rw [this]; rfl
theorem vl_i64 {t : Tm} (h : ty t = some .i64) : vl I ρ t = .i64 ((eval I ρ t).bv .w64) := by
  have := eval_int I ρ .w64 t h
  simp only [vl]; rw [this]; rfl

theorem isZero_tb (t : Tm) : I32.isZero ((eval I ρ t).bv .w32) = !(eval I ρ t).tb := by
  rw [I32.isZero_eq, D.tb, Bool.not_not]
end

/-- do the terms have these types? -/
def tysOk : List Tm → List ValType → Bool
  | [], [] => true
  | t :: ts, T :: Ts => decide (ty t = some T) && tysOk ts Ts
  | _, _ => false

theorem tysOk_sound (I : Interp σ) (ρ : Nat → D σ) : ∀ {ts : List Tm} {Ts : List ValType}, tysOk ts Ts = true →
    (vls I ρ ts).map tyOf = Ts
  | [], [], _ => rfl
  | t :: ts, T :: Ts, h => by
    simp only [tysOk, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [vls_cons, List.map_cons, vl_ty I ρ h.1, tysOk_sound I ρ h.2]
  | [], _ :: _, h => by simp [tysOk] at h
  | _ :: _, [], h => by simp [tysOk] at h

theorem encodeTuple_dec : ∀ (ts : List ValType) (vs : List Value) (x : Tuple ts),
    decodeTuple ts vs = some x → encodeTuple ts x = vs := by
  open Frame in exact encodeTuple_decodeTuple

theorem decodeVal_ty (t : ValType) (v : Value) (h : tyOf v = t) : ∃ x, decodeVal t v = some x := by
  subst h; cases v <;> exact ⟨_, rfl⟩
theorem decodeTuple_ty : ∀ (ts : List ValType) (vs : List Value), vs.map tyOf = ts →
    ∃ x, decodeTuple ts vs = some x ∧ encodeTuple ts x = vs
  | [], [], _ => ⟨(), rfl, rfl⟩
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | t :: ts, v :: vs, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    obtain ⟨a, ha⟩ := decodeVal_ty t v h.1
    obtain ⟨b, hb, _⟩ := decodeTuple_ty ts vs h.2
    have e : decodeTuple (t :: ts) (v :: vs) = some (a, b) := by simp only [decodeTuple, ha, hb]; rfl
    exact ⟨(a, b), e, encodeTuple_dec _ _ _ e⟩

/-- `resume` of a normal return with well-typed values -/
theorem resume_ok (gts : List ValType) (vs : List Value) (st : Store σ) (rts : List ValType) (c : Fr) (up : List Fr)
    (h1 : vs.map tyOf = rts) (h2 : st.globals.map tyOf = gts) :
    resume gts (.ok vs st) rts (c :: up) = .next ⟨{ c with stack := vs.reverse ++ c.stack }, up, st⟩ := by
  obtain ⟨a, ha, ea⟩ := decodeTuple_ty rts vs h1
  obtain ⟨b, hb, eb⟩ := decodeTuple_ty gts st.globals h2
  simp only [resume, ha, hb, ea, eb]

/-! ### control -/

def retS (gts : List ValType) (vs : List Tm) (mem : Tm) (gs : List Tm) (w : Tm) (rts : List ValType) : List SFr → SOut
  | [] => .ok vs mem gs w
  | c :: up =>
    bif tysOk vs rts && tysOk gs gts then .next ⟨{ c with stack := vs.reverse ++ c.stack }, up, mem, gs, w⟩ else .bad

def branchS (gts : List ValType) (stk ls : List Tm) (mem : Tm) (gs : List Tm) (w : Tm) (rts : List ValType)
    (up : List SFr) : Nat → List SCtl → SOut
  | 0, [] => retS gts (stk.take rts.length).reverse mem gs w rts up
  | _+1, [] => .bad
  | 0, .blk n below rest :: cs => .next ⟨⟨rest, stk.take n ++ below, cs, ls, rts⟩, up, mem, gs, w⟩
  | 0, .lp np nr below body rest :: cs =>
    .next ⟨⟨body, stk.take np, .lp np nr below body rest :: cs, ls, rts⟩, up, mem, gs, w⟩
  | l+1, _ :: cs => branchS gts stk ls mem gs w rts up l cs

def fallS (gts : List ValType) (stk ls : List Tm) (mem : Tm) (gs : List Tm) (w : Tm) (rts : List ValType)
    (up : List SFr) : List SCtl → SOut
  | [] => retS gts (stk.take rts.length).reverse mem gs w rts up
  | .blk n below rest :: cs => .next ⟨⟨rest, stk.take n ++ below, cs, ls, rts⟩, up, mem, gs, w⟩
  | .lp _ nr below _ rest :: cs => .next ⟨⟨rest, stk.take nr ++ below, cs, ls, rts⟩, up, mem, gs, w⟩

section
variable (I : Interp σ) (ρ : Nat → D σ) {mem : Tm} {gs : List Tm} {w : Tm} {st : Store σ}

theorem retS_sound (hs : DStore I ρ mem gs w st) (gts : List ValType) (vs : List Tm) (rts : List ValType) :
    ∀ up : List SFr, DOut I ρ (retS gts vs mem gs w rts up)
      (resume gts (.ok (vls I ρ vs) st) rts (up.map (dFr I ρ)))
  | [] => ⟨st, rfl, hs⟩
  | c :: up => by
    unfold retS
    cases h : (tysOk vs rts && tysOk gs gts) with
    | false => trivial
    | true =>
      simp only [Bool.and_eq_true] at h
      simp only [Bool.cond_true, List.map_cons]
      rw [resume_ok gts _ st rts _ _ (tysOk_sound I ρ h.1) (by rw [hs.2.1]; exact tysOk_sound I ρ h.2)]
      refine ⟨_, rfl, ?_, rfl, hs⟩
      simp only [dFr, vls_append, vls_reverse]

theorem ret_take (hs : DStore I ρ mem gs w st) (gts : List ValType) (stk : List Tm) (rts : List ValType) (up : List SFr) :
    DOut I ρ (retS gts (stk.take rts.length).reverse mem gs w rts up)
      (resume gts (.ok (((vls I ρ stk).take rts.length).reverse) st) rts (up.map (dFr I ρ))) := by
  have := retS_sound I ρ hs gts (stk.take rts.length).reverse rts up
  rw [vls_reverse, vls_take] at this
  exact this

theorem branchS_sound (hs : DStore I ρ mem gs w st) (gts : List ValType) (stk ls : List Tm) (rts : List ValType)
    (up : List SFr) : ∀ (l : Nat) (cs : List SCtl),
    DOut I ρ (branchS gts stk ls mem gs w rts up l cs)
      (branch gts (vls I ρ stk) (vls I ρ ls) st rts (up.map (dFr I ρ)) l (cs.map (dCtl I ρ)))
  | 0, [] => ret_take I ρ hs gts stk rts up
  | _+1, [] => trivial
  | 0, .blk n below rest :: cs => by
    refine ⟨_, rfl, ?_, rfl, hs⟩
    simp only [dFr, vls_append, vls_take]
  | 0, .lp np nr below body rest :: cs => by
    refine ⟨_, rfl, ?_, rfl, hs⟩
    simp only [dFr, vls_take, List.map_cons, dCtl]
  | l+1, c :: cs => by
    have := branchS_sound hs gts stk ls rts up l cs
    cases c <;> exact this

theorem fallS_sound (hs : DStore I ρ mem gs w st) (gts : List ValType) (stk ls : List Tm) (rts : List ValType)
    (up : List SFr) : ∀ (cs : List SCtl),
    DOut I ρ (fallS gts stk ls mem gs w rts up cs)
      (fall gts (vls I ρ stk) (vls I ρ ls) st rts (up.map (dFr I ρ)) (cs.map (dCtl I ρ)))
  | [] => ret_take I ρ hs gts stk rts up
  | .blk n below rest :: cs => by
    refine ⟨_, rfl, ?_, rfl, hs⟩
    simp only [dFr, vls_append, vls_take]
  | .lp np nr below body rest :: cs => by
    refine ⟨_, rfl, ?_, rfl, hs⟩
    simp only [dFr, vls_append, vls_take]
end

/-! ### instructions -/

def zeroS : ValType → Option Tm
  | .i32 => some (cst .w32 0) | .i64 => some (cst .w64 0)
  | .f32 => some (.leaf .cf32 0) | .f64 => some (.leaf .cf64 0)
  | _ => none

def zerosS : List ValType → Option (List Tm)
  | [] => some []
  | t :: ts => match zeroS t, zerosS ts with
    | some a, some b => some (a :: b)
    | _, _ => none

theorem zerosS_sound (I : Interp σ) (ρ : Nat → D σ) : ∀ {ts : List ValType} {l : List Tm}, zerosS ts = some l →
    vls I ρ l = ts.map ValType.zero
  | [], l, h => by simp only [zerosS, Option.some.injEq] at h; subst h; rfl
  | t :: ts, l, h => by
    simp only [zerosS] at h
    split at h
    · rename_i a b ha hb
      cases h
      simp only [vls_cons, List.map_cons, zerosS_sound I ρ hb]
      congr 1
      cases t <;> simp only [zeroS, Option.some.injEq, reduceCtorEq] at ha <;> subst ha <;> rfl
    · contradiction

/-- enter a function of the module -/
def enterS (m : Module) (f : Nat) (is : Instrs) (stk : List Tm) (cs : List SCtl) (ls : List Tm)
    (rts : List ValType) (up : List SFr) (mem : Tm) (gs : List Tm) (w : Tm) : SOut :=
  match m.funcs[f - m.nImportedFuncs]?, m.funcType f with
  | some fn, some ft =>
    match zerosS fn.locals with
    | some z => .next ⟨⟨fn.body, [], [], (stk.take ft.params.length).reverse ++ z, ft.results⟩,
                       ⟨is, stk.drop ft.params.length, cs, ls, rts⟩ :: up, mem, gs, w⟩
    | none => .bad
  | _, _ => .bad

/-- operand types of the float instructions with one operand, and with two -/
def fArg : FOp → ValType
  | .rel .w32 _ => .f32 | .rel .w64 _ => .f64
  | .un .w32 _ => .f32 | .un .w64 _ => .f64
  | .bin .w32 _ => .f32 | .bin .w64 _ => .f64
  | .trunc _ .w32 _ => .f32 | .trunc _ .w64 _ => .f64
  | .truncSat _ .w32 _ => .f32 | .truncSat _ .w64 _ => .f64
  | .convert _ .w32 _ => .i32 | .convert _ .w64 _ => .i64
  | .demote => .f64 | .promote => .f32

inductive FKind | one | two | part
def fKind : FOp → FKind
  | .rel _ _ => .two | .bin _ _ => .two | .trunc _ _ _ => .part | _ => .one

/-- the function state of the instruction being run -/
structure Ctx where
  is : Instrs
  cs : List SCtl
  rts : List ValType
  up : List SFr
  gts : List ValType

def Ctx.k (x : Ctx) (stk ls : List Tm) (mem : Tm) (gs : List Tm) (w : Tm) : SOut :=
  .next ⟨⟨x.is, stk, x.cs, ls, x.rts⟩, x.up, mem, gs, w⟩

def fopS (x : Ctx) (o : FOp) (stk ls : List Tm) (mem : Tm) (gs : List Tm) (w : Tm) : SOut :=
  match fKind o, stk with
  | .two, b :: a :: stk =>
    bif decide (ty a = some (fArg o)) && decide (ty b = some (fArg o)) then
      x.k (.node (.f2 o) 0 a b .nil :: stk) ls mem gs w else .bad
  | .one, a :: stk =>
    bif decide (ty a = some (fArg o)) then x.k (.node (.f1 o) 0 a .nil .nil :: stk) ls mem gs w else .bad
  | .part, a :: stk =>
    bif decide (ty a = some (fArg o)) then
      .fork (.node (.fdom o) 0 a .nil .nil) (x.k (.node (.f1 o) 0 a .nil .nil :: stk) ls mem gs w) (.trap mem gs w)
    else .bad
  | _, _ => .bad

def brTableS (br : Nat → SOut) (i : Tm) (d : Nat) : List Nat → Nat → SOut
  | [], _ => br d
  | l :: ls, j => bif Nat.blt j (2 ^ 32) then
      .fork (mkEq .w32 i (cst .w32 j)) (br l) (brTableS br i d ls (j+1)) else .bad

def isTy (t : Tm) (T : ValType) : Bool := decide (ty t = some T)

def binS (x : Ctx) (wd : Width) (op : IBinOp) (a b : Tm) (stk ls : List Tm) (mem : Tm) (gs : List Tm) (w : Tm) : SOut :=
  let r := x.k (mkBin wd op a b :: stk) ls mem gs w
  match op with
  | .divU | .remU | .remS => .fork (mkNot (mkEqz wd b)) r (.trap mem gs w)
  | .divS => .fork (mkNot (mkEqz wd b)) (.fork (.node (.ovf wd) 0 a b .nil) (.trap mem gs w) r) (.trap mem gs w)
  | _ => r

/-- one instruction that is neither structured nor a call -/
def plainS (x : Ctx) (i : Instr) (stk ls : List Tm) (mem : Tm) (gs : List Tm) (w : Tm) : SOut :=
  match i, stk with
  | .unreachable, _ => .trap mem gs w
  | .nop, stk => x.k stk ls mem gs w
  | .br l, stk => branchS x.gts stk ls mem gs w x.rts x.up l x.cs
  | .brIf l, c :: stk =>
    bif isTy c .i32 then .fork (mkNz c) (branchS x.gts stk ls mem gs w x.rts x.up l x.cs) (x.k stk ls mem gs w)
    else .bad
  | .brTable t d, c :: stk =>
    bif isTy c .i32 then brTableS (fun l => branchS x.gts stk ls mem gs w x.rts x.up l x.cs) c d t 0 else .bad
  | .ret, stk => retS x.gts (stk.take x.rts.length).reverse mem gs w x.rts x.up
  | .drop, _ :: stk => x.k stk ls mem gs w
  | .select _, c :: b :: a :: stk =>
    bif isTy c .i32 && (ty a).isSome && decide (ty a = ty b) then x.k (mkSel c a b :: stk) ls mem gs w else .bad
  | .localGet i, stk => match ls[i]? with
    | some v => x.k (v :: stk) ls mem gs w
    | none => .bad
  | .localSet i, v :: stk => x.k stk (ls.set i v) mem gs w
  | .localTee i, v :: stk => x.k (v :: stk) (ls.set i v) mem gs w
  | .globalGet i, stk => match gs[i]? with
    | some v => x.k (v :: stk) ls mem gs w
    | none => .bad
  | .globalSet i, v :: stk => x.k stk ls mem (gs.set i v) w
  | .load op _ off, a :: stk =>
    bif isTy a .i32 then
      .fork (mkInb mem a (off + lsz op)) (x.k (mkFwd op off mem a :: stk) ls mem gs w) (.trap mem gs w)
    else .bad
  | .store op _ off, v :: a :: stk =>
    bif isTy a .i32 && isTy v (sty op) then
      .fork (mkInb mem a (off + ssz op)) (x.k stk ls (mkSto op off mem a v) gs w) (.trap mem gs w)
    else .bad
  | .memorySize, stk => x.k (mkMsz mem :: stk) ls mem gs w
  | .memoryGrow, n :: stk =>
    bif isTy n .i32 then
      .fork (mkGrok mem n) (x.k (mkMsz mem :: stk) ls (.node .grow 0 mem n .nil) gs w)
        (x.k (cst .w32 0xFFFFFFFF :: stk) ls mem gs w)
    else .bad
  | .memoryCopy, n :: s :: d :: stk =>
    bif isTy n .i32 && isTy s .i32 && isTy d .i32 then
      .fork (mkInbn mem s n)
        (.fork (mkInbn mem d n) (x.k stk ls (.node .copy 0 mem d (.node .pair 0 s n .nil)) gs w) (.trap mem gs w))
        (.trap mem gs w)
    else .bad
  | .memoryFill, n :: v :: d :: stk =>
    bif isTy n .i32 && isTy v .i32 && isTy d .i32 then
      .fork (mkInbn mem d n) (x.k stk ls (.node .fill 0 mem d (.node .pair 0 v n .nil)) gs w) (.trap mem gs w)
    else .bad
  | .i32Const v, stk => x.k (cst .w32 v.toNat :: stk) ls mem gs w
  | .i64Const v, stk => x.k (cst .w64 v.toNat :: stk) ls mem gs w
  | .f32Const v, stk => x.k (.leaf .cf32 v.toNat :: stk) ls mem gs w
  | .f64Const v, stk => x.k (.leaf .cf64 v.toNat :: stk) ls mem gs w
  | .iunop wd op, a :: stk => bif isTy a (wty wd) then x.k (mkUn wd op a :: stk) ls mem gs w else .bad
  | .ibinop wd op, b :: a :: stk =>
    bif isTy a (wty wd) && isTy b (wty wd) then binS x wd op a b stk ls mem gs w else .bad
  | .ieqz wd, a :: stk => bif isTy a (wty wd) then x.k (mkEqz wd a :: stk) ls mem gs w else .bad
  | .irelop wd op, b :: a :: stk =>
    bif isTy a (wty wd) && isTy b (wty wd) then x.k (mkRel wd op a b :: stk) ls mem gs w else .bad
  | .cvt op, a :: stk =>
    bif isTy a (match op with
      | .wrapI64 => .i64 | .extendI32S => .i32 | .extendI32U => .i32 | .i32ReinterpretF32 => .f32
      | .i64ReinterpretF64 => .f64 | .f32ReinterpretI32 => .i32 | .f64ReinterpretI64 => .i64)
    then x.k (mkCvt op a :: stk) ls mem gs w else .bad
  | .fnum op, stk => match FOp.ofOpcode op with
    | some o => fopS x o stk ls mem gs w
    | none => .bad
  | .other opc sub imms, stk => match FOp.ofOther opc sub imms with
    | some o => fopS x o stk ls mem gs w
    | none => .bad
  | _, _ => .bad

/-- one step of the machine on terms; `priv` says that the table is the module's own -/
def sstep (m : Module) (priv : Bool) (s : SSt) : SOut :=
  match s with
  | ⟨⟨.nil, stk, cs, ls, rts⟩, up, mem, gs, w⟩ => fallS m.globalTypes stk ls mem gs w rts up cs
  | ⟨⟨.cons i is, stk, cs, ls, rts⟩, up, mem, gs, w⟩ =>
    match i with
    | .block bt b =>
      .next ⟨⟨b, stk.take (m.blockParams bt), .blk (m.blockResults bt) (stk.drop (m.blockParams bt)) is :: cs,
              ls, rts⟩, up, mem, gs, w⟩
    | .loop bt b =>
      .next ⟨⟨b, stk.take (m.blockParams bt),
              .lp (m.blockParams bt) (m.blockResults bt) (stk.drop (m.blockParams bt)) b is :: cs, ls, rts⟩,
              up, mem, gs, w⟩
    | .ite bt t e =>
      match stk with
      | v :: stk =>
        bif isTy v .i32 then
          let go := fun b => SOut.next ⟨⟨b, stk.take (m.blockParams bt),
            .blk (m.blockResults bt) (stk.drop (m.blockParams bt)) is :: cs, ls, rts⟩, up, mem, gs, w⟩
          .fork (mkNz v) (go t) (go e)
        else .bad
      | _ => .bad
    | .call f => bif Nat.blt f m.nImportedFuncs then .bad else enterS m f is stk cs ls rts up mem gs w
    | .callIndirect t tb =>
      match m.types[t]?, stk with
      | some ft, v :: stk =>
        match num .w32 v with
        | some n =>
          bif priv && Nat.beq tb 0 && m.staticTable && Nat.blt n (2 ^ 32) then
            match tableLookupImpl m.elems n with
            | none => .trap mem gs w
            | some f =>
              bif decide (m.funcType f = some ft) then
                bif Nat.blt f m.nImportedFuncs then .bad else enterS m f is stk cs ls rts up mem gs w
              else .trap mem gs w
          else .bad
        | none => .bad
      | _, _ => .bad
    | i => plainS ⟨is, cs, rts, up, m.globalTypes⟩ i stk ls mem gs w

/-! ### soundness -/

section
variable (I : Interp σ) (ρ : Nat → D σ) (m : Module) {mem : Tm} {gs : List Tm} {w : Tm} {st : Store σ}

local notation "gts" => (Module.globalTypes m)
local notation "V" => vls I ρ

theorem k_sound (x : Ctx) (stk ls : List Tm) {mem' : Tm} {gs' : List Tm} {st' : Store σ}
    (hs : DStore I ρ mem' gs' w st') :
    DOut I ρ (x.k stk ls mem' gs' w)
      (after x.gts x.is (x.cs.map (dCtl I ρ)) x.rts (x.up.map (dFr I ρ)) (.ok ⟨V stk, V ls, st'⟩)) :=
  ⟨_, rfl, rfl, rfl, hs⟩

theorem trap_sound (x : Ctx) (hs : DStore I ρ mem gs w st) :
    DOut I ρ (.trap mem gs w)
      (after x.gts x.is (x.cs.map (dCtl I ρ)) x.rts (x.up.map (dFr I ρ)) (.trap st)) :=
  ⟨st, rfl, hs⟩

theorem fork_sound {t : Tm} {y n : SOut} {o o' : Out σ} {c : Bool} (hc : (eval I ρ t).tb = c)
    (hy : DOut I ρ y o) (hn : DOut I ρ n o') : DOut I ρ (.fork t y n) (bif c then o else o') := by
  subst hc
  simp only [DOut]
  cases (eval I ρ t).tb
  · exact hn
  · exact hy

/-- the same, where each way may use the outcome of the test -/
theorem fork_sound' {t : Tm} {y n : SOut} {o o' : Out σ} {c : Bool} (hc : (eval I ρ t).tb = c)
    (hy : c = true → DOut I ρ y o) (hn : DOut I ρ n o') : DOut I ρ (.fork t y n) (bif c then o else o') := by
  subst hc
  simp only [DOut]
  cases h : (eval I ρ t).tb
  · exact hn
  · exact hy h

theorem isTy_i32 {a : Tm} (h : isTy a .i32 = true) : vl I ρ a = .i32 ((eval I ρ a).bv .w32) :=
  vl_i32 I ρ (of_decide_eq_true h)

theorem isTy_w {wd : Width} {a : Tm} (h : isTy a (wty wd) = true) : eval I ρ a = D.ofBv wd ((eval I ρ a).bv wd) :=
  eval_int I ρ wd a (of_decide_eq_true h)

theorem selectV_same (c : BitVec 32) (a b : Value) (h : tyOf a = tyOf b) :
    selectV c a b = some (bif I32.isZero c then b else a) := by
  cases a <;> cases b <;> simp only [tyOf, reduceCtorEq] at h <;> simp only [selectV] <;> cases I32.isZero c <;> rfl

theorem brTableS_sound (x : Ctx) (br : Nat → SOut) (o : Nat → Out σ) (hbr : ∀ l, DOut I ρ (br l) (o l))
    (i : Tm) (d : Nat) : ∀ (ls : List Nat) (j : Nat),
    DOut I ρ (brTableS br i d ls j) (brTableK ((eval I ρ i).bv .w32) d o ls j)
  | [], _ => hbr d
  | l :: ls, j => by
    simp only [brTableS, brTableK]
    cases hj : Nat.blt j (2 ^ 32) with
    | false => trivial
    | true =>
      have hj : j < 2 ^ 32 := Nat.le_of_ble_eq_true hj
      simp only [Bool.cond_true]
      apply fork_sound I ρ
      · rw [eval_mkEq, tb_b, eval_cst, D.bv_ofBv, I32.isIdx_eq]
        apply Bool.eq_iff_iff.mpr
        simp only [beq_iff_eq]
        constructor
        · intro h; rw [h]; simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hj
        · intro h; apply BitVec.eq_of_toNat_eq; rw [h]; simp only [BitVec.toNat_ofNat]; exact (Nat.mod_eq_of_lt hj).symm
      · exact hbr l
      · exact brTableS_sound x br o hbr i d ls (j+1)

theorem after_brTable (x : Ctx) (i : BitVec 32) (d : Nat) (c : Config σ) : ∀ (ls : List Nat) (j : Nat),
    after x.gts x.is (x.cs.map (dCtl I ρ)) x.rts (x.up.map (dFr I ρ)) (brTableK i d (fun l => Res.br l c) ls j) =
    brTableK i d (fun l => branch x.gts c.stack c.locals c.store x.rts (x.up.map (dFr I ρ)) l (x.cs.map (dCtl I ρ))) ls j
  | [], _ => rfl
  | l :: ls, j => by
    simp only [brTableK]
    cases I32.isIdx i j
    · exact after_brTable x i d c ls (j+1)
    · rfl

/-- a float instruction on operands of the right types -/
theorem fopK_one {α : Type} (nan : NanChoice) (o : FOp) (h : fKind o = .one) (a : Value) (ha : tyOf a = fArg o)
    (s : List Value) (ok : List Value → α) (trap inv : α) :
    fopK nan o (a :: s) ok trap inv = ok (fopT nan o [a] :: s) := by
  cases o with
  | rel w op => simp [fKind] at h
  | bin w op => simp [fKind] at h
  | trunc a b c => simp [fKind] at h
  | un w op => cases w <;> cases a <;> simp only [tyOf, fArg, reduceCtorEq] at ha <;> rfl
  | truncSat d s' sg => cases d <;> cases s' <;> cases a <;> simp only [tyOf, fArg, reduceCtorEq] at ha <;> rfl
  | convert d s' sg => cases d <;> cases s' <;> cases a <;> simp only [tyOf, fArg, reduceCtorEq] at ha <;> rfl
  | demote => cases a <;> simp only [tyOf, fArg, reduceCtorEq] at ha <;> rfl
  | promote => cases a <;> simp only [tyOf, fArg, reduceCtorEq] at ha <;> rfl

theorem fopK_two {α : Type} (nan : NanChoice) (o : FOp) (h : fKind o = .two) (a b : Value) (ha : tyOf a = fArg o)
    (hb : tyOf b = fArg o) (s : List Value) (ok : List Value → α) (trap inv : α) :
    fopK nan o (b :: a :: s) ok trap inv = ok (fopT nan o [b, a] :: s) := by
  cases o with
  | rel w op =>
    cases w <;> cases a <;> simp only [tyOf, fArg, reduceCtorEq] at ha <;>
      cases b <;> simp only [tyOf, fArg, reduceCtorEq] at hb <;> rfl
  | bin w op =>
    cases w <;> cases a <;> simp only [tyOf, fArg, reduceCtorEq] at ha <;>
      cases b <;> simp only [tyOf, fArg, reduceCtorEq] at hb <;> rfl
  | _ => simp [fKind] at h

theorem fopK_part {α : Type} (nan : NanChoice) (o : FOp) (h : fKind o = .part) (a : Value) (ha : tyOf a = fArg o)
    (s : List Value) (ok : List Value → α) (trap inv : α) :
    fopK nan o (a :: s) ok trap inv =
      bif fopK nan o [a] (fun _ => true) false false then ok (fopT nan o [a] :: s) else trap := by
  cases o with
  | trunc d s' sg =>
    cases d <;> cases s' <;> cases a <;> simp only [tyOf, fArg, reduceCtorEq] at ha <;>
      simp only [fopK, fopT, fTy, optK] <;> split <;> rfl
  | _ => simp [fKind] at h

theorem fopS_sound (x : Ctx) (o : FOp) (stk ls : List Tm) (hs : DStore I ρ mem gs w st) :
    DOut I ρ (fopS x o stk ls mem gs w)
      (after x.gts x.is (x.cs.map (dCtl I ρ)) x.rts (x.up.map (dFr I ρ))
        (fopK I.host.nan o (V stk) (fun s => Res.ok ⟨s, V ls, st⟩) (.trap st) .invalid)) := by
  unfold fopS
  split
  · rename_i b a stk hk
    cases h : (decide (ty a = some (fArg o)) && decide (ty b = some (fArg o))) with
    | false => trivial
    | true =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      simp only [Bool.cond_true, vls_cons]
      rw [fopK_two _ o hk _ _ (vl_ty I ρ h.1) (vl_ty I ρ h.2)]
      exact k_sound I ρ x (.node (.f2 o) 0 a b .nil :: stk) ls hs
  · rename_i a stk hk
    cases h : decide (ty a = some (fArg o)) with
    | false => trivial
    | true =>
      simp only [Bool.cond_true, vls_cons]
      rw [fopK_one _ o hk _ (vl_ty I ρ (of_decide_eq_true h))]
      exact k_sound I ρ x (.node (.f1 o) 0 a .nil .nil :: stk) ls hs
  · rename_i a stk hk
    cases h : decide (ty a = some (fArg o)) with
    | false => trivial
    | true =>
      simp only [Bool.cond_true, vls_cons]
      rw [fopK_part _ o hk _ (vl_ty I ρ (of_decide_eq_true h))]
      have := fork_sound I ρ (t := .node (.fdom o) 0 a .nil .nil) rfl
        (k_sound I ρ x (.node (.f1 o) 0 a .nil .nil :: stk) ls hs) (trap_sound I ρ x hs)
      have e : (eval I ρ (.node (.fdom o) 0 a .nil .nil)).tb =
        fopK I.host.nan o [vl I ρ a] (fun _ => true) false false := by simp only [eval, evalNode, tb_b]; rfl
      rw [e] at this
      cases hd : fopK I.host.nan o [vl I ρ a] (fun _ => true) false false <;> rw [hd] at this <;> exact this
  · trivial

theorem tb_not_eqz (wd : Width) (b : Tm) :
    (eval I ρ (mkNot (mkEqz wd b))).tb = !((eval I ρ b).bv wd == 0#(wb wd)) := by
  rw [eval_mkNot, tb_b, eval_mkEqz, tb_b]

theorem binS_sound (x : Ctx) (wd : Width) (op : IBinOp) (a b : Tm) (stk ls : List Tm) (hs : DStore I ρ mem gs w st)
    (o : Out σ)
    (ho : o = after x.gts x.is (x.cs.map (dCtl I ρ)) x.rts (x.up.map (dFr I ρ))
      (match wd with
       | .w32 => I32.binopK op ((eval I ρ a).bv .w32) ((eval I ρ b).bv .w32)
           (fun r => Res.ok ⟨.i32 r :: V stk, V ls, st⟩) (.trap st)
       | .w64 => I64.binopK op ((eval I ρ a).bv .w64) ((eval I ρ b).bv .w64)
           (fun r => Res.ok ⟨.i64 r :: V stk, V ls, st⟩) (.trap st))) :
    DOut I ρ (binS x wd op a b stk ls mem gs w) o := by
  subst ho
  have key := k_sound I ρ x (mkBin wd op a b :: stk) ls hs
  have tr := trap_sound I ρ x hs
  rw [vls_cons] at key
  have hv : vl I ρ (mkBin wd op a b) = (D.ofBv wd (binT wd op ((eval I ρ a).bv wd) ((eval I ρ b).bv wd)) : D σ).val := by
    simp only [vl, eval_mkBin]
  rw [hv] at key
  have hz := tb_not_eqz I ρ wd b
  have ho : (eval I ρ (.node (.ovf wd) 0 a b .nil)).tb = ovfT wd ((eval I ρ a).bv wd) ((eval I ρ b).bv wd) := by
    simp only [eval, evalNode, tb_b]
  unfold binS
  cases wd <;> cases op <;> simp only [I32.binopK, I64.binopK] <;>
    simp only [binT, I32.binopK, I64.binopK, id, D.ofBv, D.val, ovfT] at key ho <;>
    first
      | exact key
      | (have := fork_sound I ρ hz key tr
         rw [I32.isZero_eq] at *
         cases hb : ((eval I ρ b).bv .w32 == 0#32) <;> simp only [hb, Bool.not_true, Bool.not_false, Bool.cond_true, Bool.cond_false] at this key ⊢ <;> exact this)
      | (have := fork_sound I ρ hz key tr
         rw [I64.isZero_eq] at *
         cases hb : ((eval I ρ b).bv .w64 == 0#64) <;> simp only [hb, Bool.not_true, Bool.not_false, Bool.cond_true, Bool.cond_false] at this key ⊢ <;> exact this)
      | (rw [I32.isZero_eq] at *
         have := fork_sound I ρ hz (fork_sound I ρ ho tr key) tr
         cases hb : ((eval I ρ b).bv .w32 == 0#32) <;>
           cases hd : I32.divSOvf ((eval I ρ a).bv .w32) ((eval I ρ b).bv .w32) <;>
           simp only [hb, hd, Bool.not_true, Bool.not_false, Bool.cond_true, Bool.cond_false] at this key ⊢ <;> exact this)
      | (rw [I64.isZero_eq] at *
         have := fork_sound I ρ hz (fork_sound I ρ ho tr key) tr
         cases hb : ((eval I ρ b).bv .w64 == 0#64) <;>
           cases hd : I64.divSOvf ((eval I ρ a).bv .w64) ((eval I ρ b).bv .w64) <;>
           simp only [hb, hd, Bool.not_true, Bool.not_false, Bool.cond_true, Bool.cond_false] at this key ⊢ <;> exact this)

theorem ite_cond {α : Type} (p : Prop) [Decidable p] (a b : α) : (if p then a else b) = bif decide p then a else b := by
  by_cases h : p <;> simp [h]

theorem mem_of (hs : DStore I ρ mem gs w st) : (eval I ρ mem).mem = st.mem := by rw [hs.1]; rfl

theorem plainS_sound (hs : DStore I ρ mem gs w st) (x : Ctx) (i : Instr) (stk ls : List Tm)
    (hx : x.gts = gts) :
    DOut I ρ (plainS x i stk ls mem gs w)
      (after x.gts x.is (x.cs.map (dCtl I ρ)) x.rts (x.up.map (dFr I ρ)) (step i (idle m I.host) ⟨V stk, V ls, st⟩)) := by
  have hm := mem_of I ρ hs
  unfold plainS
  split
  case h_1 => exact trap_sound I ρ x hs
  case h_2 => exact k_sound I ρ x _ ls hs
  case h_3 => exact branchS_sound I ρ hs x.gts _ ls x.rts x.up _ x.cs
  case h_4 l c stk =>
    cases h : isTy c .i32 with
    | false => trivial
    | true =>
      simp only [Bool.cond_true, vls_cons, isTy_i32 I ρ h, step, isZero_tb]
      have := fork_sound I ρ (t := mkNz c) (c := (eval I ρ c).tb) (by rw [eval_mkNz, tb_b])
        (branchS_sound I ρ hs x.gts stk ls x.rts x.up l x.cs) (k_sound I ρ x stk ls hs)
      cases hc : (eval I ρ c).tb <;> rw [hc] at this <;> exact this
  case h_5 t d c stk =>
    cases h : isTy c .i32 with
    | false => trivial
    | true =>
      simp only [Bool.cond_true, vls_cons, isTy_i32 I ρ h, step]
      rw [after_brTable]
      exact brTableS_sound I ρ x _ _ (fun l => branchS_sound I ρ hs x.gts stk ls x.rts x.up l x.cs) c d t 0
  case h_6 => exact ret_take I ρ hs x.gts _ x.rts x.up
  case h_7 => exact k_sound I ρ x _ ls hs
  case h_8 T c b a stk =>
    cases h : (isTy c .i32 && (ty a).isSome && decide (ty a = ty b)) with
    | false => trivial
    | true =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      obtain ⟨T', hT⟩ := Option.isSome_iff_exists.mp h2
      have he : tyOf (vl I ρ a) = tyOf (vl I ρ b) := by
        rw [vl_ty I ρ hT, vl_ty I ρ (h3 ▸ hT)]
      simp only [Bool.cond_true, vls_cons, isTy_i32 I ρ h1, step, selectV_same _ _ _ he, isZero_tb]
      have := k_sound I ρ x (mkSel c a b :: stk) ls hs
      rw [vls_cons] at this
      have e : vl I ρ (mkSel c a b) = bif !(eval I ρ c).tb then vl I ρ b else vl I ρ a := by
        simp only [vl, eval_mkSel]; cases (eval I ρ c).tb <;> rfl
      rw [e] at this; exact this
  case h_9 _ i =>
    simp only [step]
    have e : (V ls)[i]? = (ls[i]?).map (vl I ρ) := List.getElem?_map
    rw [e]
    cases ls[i]? with
    | none => trivial
    | some v => exact k_sound I ρ x (v :: stk) ls hs
  case h_10 i v stk =>
    have := k_sound I ρ x stk (ls.set i v) hs
    have e : V (ls.set i v) = (V ls).set i (vl I ρ v) := List.map_set
    rw [e] at this; exact this
  case h_11 i v stk =>
    have := k_sound I ρ x (v :: stk) (ls.set i v) hs
    have e : V (ls.set i v) = (V ls).set i (vl I ρ v) := List.map_set
    rw [e] at this; exact this
  case h_12 _ i =>
    simp only [step]
    have e : st.globals[i]? = (gs[i]?).map (vl I ρ) := by rw [hs.2.1]; exact List.getElem?_map
    rw [e]
    cases gs[i]? with
    | none => trivial
    | some v => exact k_sound I ρ x (v :: stk) ls hs
  case h_13 i v stk =>
    refine k_sound I ρ x stk ls (st' := ⟨st.mem, st.globals.set i (vl I ρ v), st.world⟩) ⟨hs.1, ?_, hs.2.2⟩
    show st.globals.set i (vl I ρ v) = _
    rw [hs.2.1]; exact List.map_set.symm
  case h_14 op _ off a stk =>
    cases h : isTy a .i32 with
    | false => trivial
    | true =>
      simp only [Bool.cond_true, vls_cons, isTy_i32 I ρ h, step, loadK_rd, ite_cond]
      have := fork_sound' I ρ (t := mkInb mem a (off + lsz op))
        (c := decide (((eval I ρ a).bv .w32).toNat + off + lsz op ≤ st.mem.size))
        (y := x.k (mkFwd op off mem a :: stk) ls mem gs w)
        (o := after x.gts x.is (x.cs.map (dCtl I ρ)) x.rts (x.up.map (dFr I ρ))
          (.ok ⟨rd op st.mem (((eval I ρ a).bv .w32).toNat + off) :: V stk, V ls, st⟩))
        (by rw [eval_mkInb, tb_b, hm, Nat.add_assoc])
        (by
          intro hc
          have key := k_sound I ρ x (mkFwd op off mem a :: stk) ls hs
          have e : vl I ρ (mkFwd op off mem a) = rd op st.mem (((eval I ρ a).bv .w32).toNat + off) := by
            simp only [vl]
            rw [eval_mkFwd I ρ op off mem a (by rw [hm]; exact of_decide_eq_true hc), hm]
            rfl
          rw [vls_cons, e] at key
          exact key)
        (trap_sound I ρ x hs)
      cases hc : decide (((eval I ρ a).bv .w32).toNat + off + lsz op ≤ st.mem.size) <;> rw [hc] at this <;> exact this
  case h_15 op _ off v a stk =>
    cases h : (isTy a .i32 && isTy v (sty op)) with
    | false => trivial
    | true =>
      simp only [Bool.and_eq_true] at h
      simp only [Bool.cond_true, vls_cons, isTy_i32 I ρ h.1, step, storeD_eq]
      rw [storeK_wr _ _ _ _ _ _ _ (vl_ty I ρ (of_decide_eq_true h.2)), ite_cond]
      have := fork_sound I ρ (t := mkInb mem a (off + ssz op))
        (c := decide (((eval I ρ a).bv .w32).toNat + off + ssz op ≤ st.mem.size))
        (by rw [eval_mkInb, tb_b, hm, Nat.add_assoc])
        (k_sound I ρ x stk ls (mem' := mkSto op off mem a v)
          (st' := ⟨wr op st.mem (((eval I ρ a).bv .w32).toNat + off) (vl I ρ v), st.globals, st.world⟩)
          ⟨by rw [eval_mkSto, hm]; rfl, hs.2.1, hs.2.2⟩) (trap_sound I ρ x hs)
      cases hc : decide (((eval I ρ a).bv .w32).toNat + off + ssz op ≤ st.mem.size) <;> rw [hc] at this <;> exact this
  case h_16 _ =>
    have := k_sound I ρ x (mkMsz mem :: stk) ls hs
    have e : vl I ρ (mkMsz mem) = .i32 (BitVec.ofNat 32 st.mem.pages) := by simp only [vl, eval_mkMsz, hm]; rfl
    rw [vls_cons, e] at this; exact this
  case h_17 n stk =>
    cases h : isTy n .i32 with
    | false => trivial
    | true =>
      simp only [Bool.cond_true, vls_cons, isTy_i32 I ρ h, step, growKD_eq]
      have e : vl I ρ (mkMsz mem) = .i32 (BitVec.ofNat 32 st.mem.pages) := by simp only [vl, eval_mkMsz, hm]; rfl
      have := fork_sound I ρ (t := mkGrok mem n)
        (c := decide (st.mem.pages + ((eval I ρ n).bv .w32).toNat ≤ st.mem.maxPages))
        (by rw [eval_mkGrok, tb_b, hm])
        (k_sound I ρ x (mkMsz mem :: stk) ls (mem' := .node .grow 0 mem n .nil)
          (st' := ⟨st.mem.grown ((eval I ρ n).bv .w32).toNat, st.globals, st.world⟩)
          ⟨by simp only [eval, evalNode, hm], hs.2.1, hs.2.2⟩)
        (k_sound I ρ x (cst .w32 0xFFFFFFFF :: stk) ls hs)
      rw [vls_cons, e, vls_cons] at this
      have e2 : vl I ρ (cst .w32 0xFFFFFFFF) = .i32 0xFFFFFFFF#32 := by simp only [vl, eval_cst]; rfl
      rw [e2] at this
      by_cases hc : st.mem.pages + ((eval I ρ n).bv .w32).toNat ≤ st.mem.maxPages
      · simp only [growK, Mem.grow_eq_some hc]
        simp only [hc, decide_true, Bool.cond_true] at this; exact this
      · simp only [growK, Mem.grow_eq_none (Nat.lt_of_not_le hc)]
        simp only [hc, decide_false, Bool.cond_false] at this; exact this
  case h_18 n s d stk =>
    cases h : (isTy n .i32 && isTy s .i32 && isTy d .i32) with
    | false => trivial
    | true =>
      simp only [Bool.and_eq_true] at h
      simp only [Bool.cond_true, vls_cons, isTy_i32 I ρ h.1.1, isTy_i32 I ρ h.1.2, isTy_i32 I ρ h.2, step, copyD_eq]
      have := fork_sound I ρ (t := mkInbn mem s n)
        (c := decide (((eval I ρ s).bv .w32).toNat + ((eval I ρ n).bv .w32).toNat ≤ st.mem.size))
        (by rw [eval_mkInbn, tb_b, hm])
        (fork_sound I ρ (t := mkInbn mem d n)
          (c := decide (((eval I ρ d).bv .w32).toNat + ((eval I ρ n).bv .w32).toNat ≤ st.mem.size))
          (by rw [eval_mkInbn, tb_b, hm])
          (k_sound I ρ x stk ls (mem' := .node .copy 0 mem d (.node .pair 0 s n .nil))
            (st' := ⟨st.mem.copied ((eval I ρ d).bv .w32).toNat ((eval I ρ s).bv .w32).toNat ((eval I ρ n).bv .w32).toNat,
              st.globals, st.world⟩)
            ⟨by simp only [eval, evalNode, hm], hs.2.1, hs.2.2⟩) (trap_sound I ρ x hs)) (trap_sound I ρ x hs)
      by_cases h1 : ((eval I ρ s).bv .w32).toNat + ((eval I ρ n).bv .w32).toNat ≤ st.mem.size
      · by_cases h2 : ((eval I ρ d).bv .w32).toNat + ((eval I ρ n).bv .w32).toNat ≤ st.mem.size
        · rw [Mem.copy_eq_some h1 h2]
          simp only [h1, h2, decide_true, Bool.cond_true] at this; exact this
        · rw [Mem.copy_eq_none (Or.inr (Nat.lt_of_not_le h2))]
          simp only [h1, h2, decide_true, decide_false, Bool.cond_true, Bool.cond_false] at this; exact this
      · rw [Mem.copy_eq_none (Or.inl (Nat.lt_of_not_le h1))]
        simp only [h1, decide_false, Bool.cond_false] at this; exact this
  case h_19 n v d stk =>
    cases h : (isTy n .i32 && isTy v .i32 && isTy d .i32) with
    | false => trivial
    | true =>
      simp only [Bool.and_eq_true] at h
      simp only [Bool.cond_true, vls_cons, isTy_i32 I ρ h.1.1, isTy_i32 I ρ h.1.2, isTy_i32 I ρ h.2, step, fillD_eq]
      have := fork_sound I ρ (t := mkInbn mem d n)
        (c := decide (((eval I ρ d).bv .w32).toNat + ((eval I ρ n).bv .w32).toNat ≤ st.mem.size))
        (by rw [eval_mkInbn, tb_b, hm])
        (k_sound I ρ x stk ls (mem' := .node .fill 0 mem d (.node .pair 0 v n .nil))
          (st' := ⟨st.mem.filled ((eval I ρ d).bv .w32).toNat ((eval I ρ v).bv .w32) ((eval I ρ n).bv .w32).toNat,
            st.globals, st.world⟩)
          ⟨by simp only [eval, evalNode, hm], hs.2.1, hs.2.2⟩) (trap_sound I ρ x hs)
      by_cases h2 : ((eval I ρ d).bv .w32).toNat + ((eval I ρ n).bv .w32).toNat ≤ st.mem.size
      · rw [Mem.fill_eq_some h2]
        simp only [h2, decide_true, Bool.cond_true] at this; exact this
      · rw [Mem.fill_eq_none (Nat.lt_of_not_le h2)]
        simp only [h2, decide_false, Bool.cond_false] at this; exact this
  case h_20 _ v =>
    have := k_sound I ρ x (cst .w32 v.toNat :: stk) ls hs
    have e : vl I ρ (cst .w32 v.toNat) = .i32 v := by
      simp only [vl, eval_cst, D.ofBv, D.val]; congr 1; apply BitVec.eq_of_toNat_eq; simp
    rw [vls_cons, e] at this; exact this
  case h_21 _ v =>
    have := k_sound I ρ x (cst .w64 v.toNat :: stk) ls hs
    have e : vl I ρ (cst .w64 v.toNat) = .i64 v := by
      simp only [vl, eval_cst, D.ofBv, D.val]; congr 1; apply BitVec.eq_of_toNat_eq; simp
    rw [vls_cons, e] at this; exact this
  case h_22 _ v =>
    have := k_sound I ρ x (.leaf .cf32 v.toNat :: stk) ls hs
    have e : vl I ρ (.leaf .cf32 v.toNat) = .f32 v := by
      simp only [vl, eval, evalLeaf, D.val]; congr 1; apply BitVec.eq_of_toNat_eq; simp
    rw [vls_cons, e] at this; exact this
  case h_23 _ v =>
    have := k_sound I ρ x (.leaf .cf64 v.toNat :: stk) ls hs
    have e : vl I ρ (.leaf .cf64 v.toNat) = .f64 v := by
      simp only [vl, eval, evalLeaf, D.val]; congr 1; apply BitVec.eq_of_toNat_eq; simp
    rw [vls_cons, e] at this; exact this
  case h_24 wd op a stk =>
    cases h : isTy a (wty wd) with
    | false => trivial
    | true =>
      have := k_sound I ρ x (mkUn wd op a :: stk) ls hs
      have ha := isTy_w I ρ h
      rw [vls_cons] at this
      simp only [Bool.cond_true, vls_cons]
      have e : vl I ρ a = (D.ofBv wd ((eval I ρ a).bv wd) : D σ).val := by unfold vl; rw [← ha]
      have e2 : vl I ρ (mkUn wd op a) = (D.ofBv wd (unT wd op ((eval I ρ a).bv wd)) : D σ).val := by
        simp only [vl, eval_mkUn]
      rw [e2] at this
      rw [e]
      cases wd <;> exact this
  case h_25 wd op b a stk =>
    cases h : (isTy a (wty wd) && isTy b (wty wd)) with
    | false => trivial
    | true =>
      simp only [Bool.and_eq_true] at h
      simp only [Bool.cond_true, vls_cons]
      have ea : vl I ρ a = (D.ofBv wd ((eval I ρ a).bv wd) : D σ).val := by unfold vl; rw [← isTy_w I ρ h.1]
      have eb : vl I ρ b = (D.ofBv wd ((eval I ρ b).bv wd) : D σ).val := by unfold vl; rw [← isTy_w I ρ h.2]
      rw [ea, eb]
      apply binS_sound I ρ x wd op a b stk ls hs
      cases wd <;> rfl
  case h_26 wd a stk =>
    cases h : isTy a (wty wd) with
    | false => trivial
    | true =>
      have := k_sound I ρ x (mkEqz wd a :: stk) ls hs
      rw [vls_cons] at this
      simp only [Bool.cond_true, vls_cons]
      have e : vl I ρ a = (D.ofBv wd ((eval I ρ a).bv wd) : D σ).val := by unfold vl; rw [← isTy_w I ρ h]
      rw [e]
      have e2 : vl I ρ (mkEqz wd a) = .i32 (I32.ofBool ((eval I ρ a).bv wd == 0#(wb wd))) := by
        simp only [vl, eval_mkEqz]; rfl
      rw [e2] at this
      cases wd <;> exact this
  case h_27 wd op b a stk =>
    cases h : (isTy a (wty wd) && isTy b (wty wd)) with
    | false => trivial
    | true =>
      simp only [Bool.and_eq_true] at h
      have := k_sound I ρ x (mkRel wd op a b :: stk) ls hs
      rw [vls_cons] at this
      simp only [Bool.cond_true, vls_cons]
      have ea : vl I ρ a = (D.ofBv wd ((eval I ρ a).bv wd) : D σ).val := by unfold vl; rw [← isTy_w I ρ h.1]
      have eb : vl I ρ b = (D.ofBv wd ((eval I ρ b).bv wd) : D σ).val := by unfold vl; rw [← isTy_w I ρ h.2]
      rw [ea, eb]
      have e2 : vl I ρ (mkRel wd op a b) = .i32 (I32.ofBool (relT wd op ((eval I ρ a).bv wd) ((eval I ρ b).bv wd))) := by
        simp only [vl, eval_mkRel]; rfl
      rw [e2] at this
      cases wd <;> exact this
  case h_28 op a stk =>
    generalize hT : (match op with
      | .wrapI64 => ValType.i64 | .extendI32S => .i32 | .extendI32U => .i32 | .i32ReinterpretF32 => .f32
      | .i64ReinterpretF64 => .f64 | .f32ReinterpretI32 => .i32 | .f64ReinterpretI64 => .i64) = T
    cases h : isTy a T with
    | false => trivial
    | true =>
      obtain ⟨v, e, hv⟩ := ty_sound I ρ a T (of_decide_eq_true h)
      have key := k_sound I ρ x (mkCvt op a :: stk) ls hs
      have e1 : vl I ρ a = v := by simp only [vl, e, D.val]
      have e2 : vl I ρ (mkCvt op a) = cvtT op (.v v : D σ) := by simp only [vl, eval_mkCvt, e, D.val]
      rw [vls_cons, e2] at key
      simp only [Bool.cond_true, vls_cons, e1]
      subst hT
      cases op <;> cases v <;> simp only [tyOf, reduceCtorEq] at hv <;> exact key
  case h_29 _ op =>
    simp only [step]
    cases FOp.ofOpcode op with
    | none => trivial
    | some o => exact fopS_sound I ρ x o stk ls hs
  case h_30 _ opc sub imms =>
    simp only [step]
    cases FOp.ofOther opc sub imms with
    | none => trivial
    | some o => exact fopS_sound I ρ x o stk ls hs
  case h_31 => trivial

theorem enterS_sound (hs : DStore I ρ mem gs w st) (f : Nat) (is : Instrs) (stk : List Tm) (cs : List SCtl)
    (ls : List Tm) (rts : List ValType) (up : List SFr) :
    DOut I ρ (enterS m f is stk cs ls rts up mem gs w)
      (enter m f is (V stk) (cs.map (dCtl I ρ)) (V ls) rts (up.map (dFr I ρ)) st) := by
  unfold enterS enter
  cases m.funcs[f - m.nImportedFuncs]? with
  | none => trivial
  | some fn =>
    cases m.funcType f with
    | none => trivial
    | some ft =>
      simp only []
      cases hz : zerosS fn.locals with
      | none => trivial
      | some z =>
        refine ⟨_, rfl, ?_, ?_, hs⟩
        · simp only [dFr, vls_append, vls_reverse, vls_take, zerosS_sound I ρ hz]; rfl
        · simp only [List.map_cons, dFr, vls_drop]

/-- **The machine does what the symbolic step says.** -/
theorem sstep_sound {priv : Bool} {s : SSt} {c : St σ} (hd : Den I ρ s c)
    (hp : priv = true → I.host.indirect = none) : DOut I ρ (sstep m priv s) (mstep m I.host c) := by
  obtain ⟨⟨code, stk, cs, ls, rts⟩, up, mem, gs, w⟩ := s
  obtain ⟨fr, u, st⟩ := c
  obtain ⟨h1, h2, hs⟩ := hd
  simp only at h1 h2 hs
  subst h1; subst h2
  show DOut I ρ _ (mstep m I.host ⟨⟨code, V stk, cs.map (dCtl I ρ), V ls, rts⟩, up.map (dFr I ρ), st⟩)
  cases code with
  | nil => exact fallS_sound I ρ hs gts stk ls rts up cs
  | cons i is =>
    have gen := plainS_sound I ρ m hs ⟨is, cs, rts, up, gts⟩ i stk ls rfl
    cases i with
    | block bt b =>
      refine ⟨_, rfl, ?_, rfl, hs⟩
      simp only [dFr, vls_take, List.map_cons, dCtl, vls_drop]
    | loop bt b =>
      refine ⟨_, rfl, ?_, rfl, hs⟩
      simp only [dFr, vls_take, List.map_cons, dCtl, vls_drop]
    | ite bt t e =>
      rcases stk with _ | ⟨v, stk⟩
      · trivial
      · simp only [sstep]
        cases h : isTy v .i32 with
        | false => trivial
        | true =>
          simp only [Bool.cond_true, mstep, vls_cons, isTy_i32 I ρ h, isZero_tb]
          have go : ∀ b, DOut I ρ (.next ⟨⟨b, stk.take (m.blockParams bt),
              .blk (m.blockResults bt) (stk.drop (m.blockParams bt)) is :: cs, ls, rts⟩, up, mem, gs, w⟩)
              (.next ⟨⟨b, (V stk).take (m.blockParams bt),
                .blk (m.blockResults bt) ((V stk).drop (m.blockParams bt)) is :: cs.map (dCtl I ρ), V ls, rts⟩,
                up.map (dFr I ρ), st⟩) := by
            intro b
            refine ⟨_, rfl, ?_, rfl, hs⟩
            simp only [dFr, vls_take, List.map_cons, dCtl, vls_drop]
          have := fork_sound I ρ (t := mkNz v) (c := (eval I ρ v).tb) (by rw [eval_mkNz, tb_b]) (go t) (go e)
          cases hc : (eval I ρ v).tb <;> rw [hc] at this <;> exact this
    | call f =>
      simp only [sstep, mstep]
      cases hf : Nat.blt f m.nImportedFuncs with
      | true => trivial
      | false =>
        have hf' : ¬ f < m.nImportedFuncs := by
          intro hlt
          have : Nat.blt f m.nImportedFuncs = true := Nat.ble_eq_true_of_le hlt
          rw [this] at hf; contradiction
        rw [if_neg hf']
        exact enterS_sound I ρ m hs f is stk cs ls rts up
    | callIndirect t tb =>
      simp only [sstep]
      cases ht : m.types[t]? with
      | none => trivial
      | some ft =>
        rcases stk with _ | ⟨v, stk⟩
        · trivial
        · simp only []
          cases hn : num .w32 v with
          | none => trivial
          | some n =>
            simp only []
            cases hb : (priv && Nat.beq tb 0 && m.staticTable && Nat.blt n (2 ^ 32)) with
            | false => trivial
            | true =>
              simp only [Bool.and_eq_true] at hb
              obtain ⟨⟨⟨b1, b2⟩, b3⟩, b4⟩ := hb
              have b2 := Nat.eq_of_beq_eq_true b2
              subst b2
              have b4 : n < 2 ^ 32 := Nat.le_of_ble_eq_true b4
              have hv : vl I ρ v = .i32 (BitVec.ofNat 32 n) := by simp only [vl, num_sound I ρ hn]; rfl
              have hnn : (BitVec.ofNat 32 n).toNat = n := by
                rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt b4
              have key : mstep m I.host ⟨⟨.cons (.callIndirect t 0) is, V (v :: stk), cs.map (dCtl I ρ), V ls, rts⟩,
                  up.map (dFr I ρ), st⟩ =
                  match tableLookupImpl m.elems n with
                  | none => .done (.trap st)
                  | some f => if m.funcType f = some ft then
                      (if f < m.nImportedFuncs then
                        after gts is (cs.map (dCtl I ρ)) rts (up.map (dFr I ρ))
                          (step (.call f) (idle m I.host) ⟨V stk, V ls, st⟩)
                      else enter m f is (V stk) (cs.map (dCtl I ρ)) (V ls) rts (up.map (dFr I ρ)) st)
                    else .done (.trap st) := by
                simp only [mstep, hp b1, ht, vls_cons, hv, hnn, b3, tableLookup_eq, ne_eq, not_true_eq_false,
                  Bool.true_eq_false, or_self, ↓reduceIte]
                first
                  | rfl
                  | (cases tableLookupImpl m.elems n with
                      | none => rfl
                      | some f => simp only []; split <;> rfl)
              rw [key]
              simp only [Bool.cond_true]
              cases tableLookupImpl m.elems n with
              | none => exact ⟨st, rfl, hs⟩
              | some f =>
                simp only []
                by_cases hft : m.funcType f = some ft
                · simp only [hft, decide_true, Bool.cond_true, ↓reduceIte]
                  cases hf : Nat.blt f m.nImportedFuncs with
                  | true => trivial
                  | false =>
                    have hf' : ¬ f < m.nImportedFuncs := by
                      intro hlt
                      have : Nat.blt f m.nImportedFuncs = true := Nat.ble_eq_true_of_le hlt
                      rw [this] at hf; contradiction
                    rw [if_neg hf']
                    exact enterS_sound I ρ m hs f is stk cs ls rts up
                · simp only [hft, decide_false, Bool.cond_false, ↓reduceIte]
                  exact ⟨st, rfl, hs⟩
    | _ => exact gen

end
end Sim
end Wasm2Lean
