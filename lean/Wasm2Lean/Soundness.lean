/-
  Wasm2Lean.Soundness — a valid module never reaches the outcome `invalid`.

  The interpreter tests operand types as it runs and answers `invalid` for code that is ill
  typed.  `validate` decides the typing rules on the text of the module.  Here the two are
  tied together: if `validate m = .ok ()`, then calling any function of `m` on arguments of
  its parameter types, from a store whose globals have their declared types, never gives
  `invalid`; and when it returns, the results have the result types, and the globals still
  have theirs (`validate_sound`, `validate_sound_closed`).

  What the host does is outside the module, so it is a hypothesis (`HostTyped`): asked with
  well-typed arguments it answers with well-typed results.  `I` is an invariant of the host
  state that the host may rely on and has to keep.  A module without imports whose table is
  private asks the host for nothing, and needs no hypothesis.

  Nothing here is trusted.
-/
import Wasm2Lean.Validate
import Wasm2Lean.Direct
import Wasm2Lean.Frame
import Wasm2Lean.Summary
import Wasm2Lean.Run
namespace Wasm2Lean
namespace Sound
open Validate Frame

variable {σ : Type}

/-! ### types of values -/

def tyOf : Value → ValType
  | .i32 _ => .i32 | .i64 _ => .i64 | .f32 _ => .f32 | .f64 _ => .f64
  | .v128 _ => .v128 | .funcref _ => .funcref | .externref _ => .externref

theorem ty_i32 {v : Value} : tyOf v = .i32 ↔ ∃ x, v = .i32 x := by cases v <;> simp [tyOf]
theorem ty_i64 {v : Value} : tyOf v = .i64 ↔ ∃ x, v = .i64 x := by cases v <;> simp [tyOf]
theorem ty_f32 {v : Value} : tyOf v = .f32 ↔ ∃ x, v = .f32 x := by cases v <;> simp [tyOf]
theorem ty_f64 {v : Value} : tyOf v = .f64 ↔ ∃ x, v = .f64 x := by cases v <;> simp [tyOf]
theorem ty_v128 {v : Value} : tyOf v = .v128 ↔ ∃ x, v = .v128 x := by cases v <;> simp [tyOf]

theorem tyOf_zero (t : ValType) : tyOf t.zero = t := by cases t <;> rfl
theorem tyOf_encodeVal (t : ValType) (x : t.denote) : tyOf (encodeVal t x) = t := by cases t <;> rfl

theorem map_tyOf_encodeTuple : ∀ (ts : List ValType) (x : Tuple ts), (encodeTuple ts x).map tyOf = ts
  | [], _ => rfl
  | t :: ts, x => by
    simp only [encodeTuple, List.map_cons, tyOf_encodeVal, map_tyOf_encodeTuple ts]

theorem decodeVal_isSome (v : Value) : ∃ x, decodeVal (tyOf v) v = some x := by
  cases v <;> exact ⟨_, rfl⟩

theorem decodeTuple_isSome : ∀ (vs : List Value), ∃ x, decodeTuple (vs.map tyOf) vs = some x
  | [] => ⟨(), rfl⟩
  | v :: vs => by
    obtain ⟨a, ha⟩ := decodeVal_isSome v
    obtain ⟨b, hb⟩ := decodeTuple_isSome vs
    refine ⟨(a, b), ?_⟩
    have h := decodeTuple_cons (tyOf v) (vs.map tyOf) v vs
    rw [ha, hb] at h
    exact h

theorem decodeTuple_of_types {ts : List ValType} {vs : List Value} (h : vs.map tyOf = ts) :
    ∃ x, decodeTuple ts vs = some x := by subst h; exact decodeTuple_isSome vs

theorem map_eq_cons {t : ValType} {ts : List ValType} {vs : List Value} :
    vs.map tyOf = t :: ts ↔ ∃ v r, vs = v :: r ∧ tyOf v = t ∧ r.map tyOf = ts := by
  cases vs with
  | nil => simp
  | cons v r =>
    simp only [List.map_cons, List.cons.injEq]
    exact ⟨fun h => ⟨v, r, ⟨rfl, rfl⟩, h.1, h.2⟩, fun ⟨_, _, ⟨h1, h2⟩, h3, h4⟩ => by subst h1; subst h2; exact ⟨h3, h4⟩⟩

/-! ### the validator's monad -/

@[simp] theorem bind_ok {α β : Type} {x : V α} {f : α → V β} {b : β} :
    (x >>= f) = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp [bind, Except.bind]
@[simp] theorem pure_ok {α : Type} {a b : α} : (pure a : V α) = .ok b ↔ a = b := by simp [pure, Except.pure]
@[simp] theorem need_ok {b : Bool} {w : String} {u : Unit} : need b w = .ok u ↔ b = true := by
  cases b <;> simp [need, bad]
@[simp] theorem bad_ok {α : Type} {w : String} {a : α} : (bad w : V α) = .ok a ↔ False := by simp [bad]
@[simp] theorem unk_ok {α : Type} {w : String} {a : α} : (unk w : V α) = .ok a ↔ False := by simp [unk]

theorem each_ok {α : Type} {f : α → V Unit} : ∀ {l : List α} {u : Unit}, each f l = .ok u → ∀ x ∈ l, f x = .ok ()
  | [], _, _, _, hx => by cases hx
  | y :: l, u, h, x, hx => by
    simp only [each, bind_ok] at h
    obtain ⟨_, h1, h2⟩ := h
    cases hx with
    | head => exact h1
    | tail _ hx => exact each_ok h2 x hx

/-! ### the validator's stack is the image of the stack of the interpreter -/

/-- the state of the validator at a point that execution reaches with the operands `vs` -/
def ofStack (vs : List Value) : St := ⟨vs.map (fun v => some (tyOf v)), false⟩

theorem ofStack_nil : ofStack [] = ⟨[], false⟩ := rfl

theorem popAny_of {vs : List Value} {t : Opd} {s' : St} (h : popAny (ofStack vs) = .ok (t, s')) :
    ∃ v r, vs = v :: r ∧ t = some (tyOf v) ∧ s' = ofStack r := by
  cases vs with
  | nil => simp [popAny, ofStack] at h
  | cons v r =>
    simp only [popAny, ofStack, List.map_cons, Except.ok.injEq, Prod.mk.injEq] at h
    exact ⟨v, r, rfl, h.1.symm, h.2.symm⟩

theorem pop_of {t : ValType} {vs : List Value} {s' : St} (h : pop t (ofStack vs) = .ok s') :
    ∃ v r, vs = v :: r ∧ tyOf v = t ∧ s' = ofStack r := by
  simp only [pop, bind_ok] at h
  obtain ⟨⟨t', s1⟩, h1, h2⟩ := h
  obtain ⟨v, r, rfl, rfl, rfl⟩ := popAny_of h1
  simp only at h2
  split at h2
  · rename_i he; exact ⟨v, r, rfl, he, (Except.ok.inj h2).symm⟩
  · simp at h2

theorem popAll_eq (ts : List ValType) (s : St) : popAll ts s = popAll.popAll' ts s := by cases ts <;> rfl

theorem popAll'_of : ∀ {ts : List ValType} {vs : List Value} {s' : St}, popAll.popAll' ts (ofStack vs) = .ok s' →
    ∃ a r, vs = a ++ r ∧ a.map tyOf = ts.reverse ∧ s' = ofStack r
  | [], vs, s', h => ⟨[], vs, rfl, rfl, (Except.ok.inj h).symm⟩
  | t :: ts, vs, s', h => by
    simp only [popAll.popAll', bind_ok] at h
    obtain ⟨s1, h1, h2⟩ := h
    obtain ⟨a, r, rfl, ha, rfl⟩ := popAll'_of h1
    obtain ⟨v, r, rfl, hv, rfl⟩ := pop_of h2
    exact ⟨a ++ [v], r, by simp, by simp [ha, hv], rfl⟩

theorem popAll_of {ts : List ValType} {vs : List Value} {s' : St} (h : popAll ts (ofStack vs) = .ok s') :
    ∃ a r, vs = a ++ r ∧ a.map tyOf = ts.reverse ∧ s' = ofStack r := popAll'_of (popAll_eq ts _ ▸ h)

theorem push_of {rs : List ValType} {b r : List Value} (h : b.map tyOf = rs.reverse) :
    push rs (ofStack r) = ofStack (b ++ r) := by
  simp only [push, ofStack, List.map_append, ← h, List.map_map]; rfl

theorem sig_of {ps rs : List ValType} {vs : List Value} {s' : St} (h : sig ps rs (ofStack vs) = .ok s') :
    ∃ a r, vs = a ++ r ∧ a.map tyOf = ps.reverse ∧ ∀ b, b.map tyOf = rs.reverse → s' = ofStack (b ++ r) := by
  simp only [sig, bind_ok, pure_ok] at h
  obtain ⟨s1, h1, h2⟩ := h
  obtain ⟨a, r, rfl, ha, rfl⟩ := popAll_of h1
  exact ⟨a, r, rfl, ha, fun b hb => by rw [← h2, push_of hb]⟩

/-- the operands on top of the stack have the types `ts`, last one on top -/
def Top (ts : List ValType) (stk : List Value) : Prop := ∃ a r, stk = a ++ r ∧ a.map tyOf = ts.reverse

theorem popAll_top {ts : List ValType} {vs : List Value} {s' : St} (h : popAll ts (ofStack vs) = .ok s') : Top ts vs := by
  obtain ⟨a, r, h1, h2, _⟩ := popAll_of h
  exact ⟨a, r, h1, h2⟩

theorem Top.take {ts : List ValType} {stk : List Value} (h : Top ts stk) :
    (stk.take ts.length).map tyOf = ts.reverse := by
  obtain ⟨a, r, rfl, ha⟩ := h
  have : ts.length = a.length := by simpa using (congrArg List.length ha).symm
  rw [this, List.take_left, ha]

/-- a sequence that ends with exactly the operands `ts` -/
theorem popAll_empty {ts : List ValType} {vs : List Value} {s' : St} (h : popAll ts (ofStack vs) = .ok s')
    (he : s'.stack.isEmpty = true) : vs.map tyOf = ts.reverse := by
  obtain ⟨a, r, rfl, ha, rfl⟩ := popAll_of h
  cases r with
  | nil => simpa using ha
  | cons => simp [ofStack] at he

/-! ### instruction families, for any predicate on the outcome -/

theorem selectV_ty {c : BitVec 32} {a b : Value} (h : tyOf a = tyOf b) :
    ∃ v, selectV c a b = some v ∧ tyOf v = tyOf b := by
  cases a <;> cases b <;> first | exact ⟨_, rfl, rfl⟩ | cases h

/-- splits the operands of known types into constructors -/
macro "operands " h:ident : tactic =>
  `(tactic| (simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, map_eq_cons, List.map_eq_nil_iff,
      ty_i32, ty_i64, ty_f32, ty_f64, ty_v128, Validate.width, Validate.fwidth, Validate.laneTy] at $h:ident))

theorem fopK_typed {α : Type} (Q : α → Prop) (nan : NanChoice) (o : FOp) {a : List Value} (r : List Value)
    {ok : List Value → α} {trap invalid : α} (h : a.map tyOf = (fopTy o).1.reverse)
    (hok : ∀ v, tyOf v = (fopTy o).2 → Q (ok (v :: r))) (ht : Q trap) : Q (fopK nan o (a ++ r) ok trap invalid) := by
  rcases o with ⟨w, _⟩ | ⟨w, _⟩ | ⟨w, _⟩ | ⟨w, w', _⟩ | ⟨w, w', _⟩ | ⟨w, w', _⟩ | _ | _ <;> try cases w <;> try cases w'
  all_goals
    simp only [fopTy] at h hok
    operands h
    first
      | obtain ⟨_, _, rfl, ⟨_, rfl⟩, _, _, rfl, ⟨_, rfl⟩, rfl⟩ := h
      | obtain ⟨_, _, rfl, ⟨_, rfl⟩, rfl⟩ := h
    first
      | exact hok _ rfl
      | exact optK_elim Q _ _ _ (fun _ _ => hok _ rfl) ht

theorem vopK_typed {α : Type} (Q : α → Prop) (nan : NanChoice) (o : VOp) (m : Mem) {a : List Value} (r : List Value)
    {ok : List Value → α} {okm : List Value → Mem → α} {trap invalid : α} (h : a.map tyOf = (vopTy o).1.reverse)
    (hok : ∀ b, b.map tyOf = (vopTy o).2.1.reverse → Q (ok (b ++ r)))
    (hokm : ∀ b m', b.map tyOf = (vopTy o).2.1.reverse → Q (okm (b ++ r) m')) (ht : Q trap) :
    Q (vopK nan o m (a ++ r) ok okm trap invalid) := by
  rcases o with v | l | ⟨l, sg, i⟩ | ⟨l, i⟩ | op | op | _ | op | op | ⟨op, off⟩ | ⟨sh, off, i⟩ | off | ⟨sh, off, i⟩
  case const => simp [vopTy] at h; subst h; exact hok [_] rfl
  case load =>
    rcases op with _ | ⟨sh, sg⟩ | sh | w
    case splat => cases sh <;> (simp only [vopTy] at h hok; operands h; obtain ⟨_, _, rfl, ⟨_, rfl⟩, rfl⟩ := h; exact optK_elim Q _ _ _ (fun _ _ => hok [.v128 _] (by rfl)) ht)
    case zero => cases w <;> (simp only [vopTy] at h hok; operands h; obtain ⟨_, _, rfl, ⟨_, rfl⟩, rfl⟩ := h; exact optK_elim Q _ _ _ (fun _ _ => hok [.v128 _] (by rfl)) ht)
    all_goals
      simp only [vopTy] at h hok
      operands h
      obtain ⟨_, _, rfl, ⟨_, rfl⟩, rfl⟩ := h
      exact optK_elim Q _ _ _ (fun x _ => hok [.v128 _] (by rfl)) ht
  all_goals
    try cases l
    try cases sh
    all_goals
      simp only [vopTy] at h hok hokm
      operands h
      first
        | obtain ⟨_, _, rfl, ⟨_, rfl⟩, _, _, rfl, ⟨_, rfl⟩, _, _, rfl, ⟨_, rfl⟩, rfl⟩ := h
        | obtain ⟨_, _, rfl, ⟨_, rfl⟩, _, _, rfl, ⟨_, rfl⟩, rfl⟩ := h
        | obtain ⟨_, _, rfl, ⟨_, rfl⟩, rfl⟩ := h
      first
        | exact hok [_] rfl
        | exact optK_elim Q _ _ _ (fun _ _ => hok [_] rfl) ht
        | exact optK_elim Q _ _ _ (fun _ _ => hokm [] _ rfl) ht

theorem loadK_typed {α : Type} (Q : α → Prop) (op : LoadOp) (m : Mem) (ea : Nat) {ok : Value → α} {trap : α}
    (hok : ∀ v, tyOf v = (loadTy op).1 → Q (ok v)) (ht : Q trap) : Q (loadK op m ea ok trap) := by
  cases op <;> exact optK_elim Q _ _ _ (fun _ _ => hok _ rfl) ht

theorem storeK_typed {α : Type} (Q : α → Prop) (op : StoreOp) (m : Mem) (ea : Nat) {v : Value} {ok : Mem → α} {trap invalid : α}
    (h : tyOf v = (storeTy op).1) (hok : ∀ m', Q (ok m')) (ht : Q trap) : Q (storeK op m ea v ok trap invalid) := by
  cases op <;> cases v <;> simp only [tyOf, storeTy, reduceCtorEq] at h <;> exact optK_elim Q _ _ _ (fun _ _ => hok _) ht

/-! ### well-typed outcomes -/

/-- globals of the declared types, and a host state inside the invariant -/
def StoreOK (m : Module) (I : σ → Prop) (st : Store σ) : Prop :=
  st.globals.map tyOf = m.globalTypes ∧ I st.world.hs

/-- an answer of the host: results of the types `rs`, globals of their types, never `invalid` -/
def HGood (m : Module) (I : σ → Prop) (rs : List ValType) : HRes σ → Prop
  | .ok vals _ g hs => vals.map tyOf = rs ∧ g.map tyOf = m.globalTypes ∧ I hs
  | .trap _ g hs | .exit _ _ g hs => g.map tyOf = m.globalTypes ∧ I hs
  | .oof | .unsupported => True
  | .invalid => False

/-- the tables and segments that `o` names exist in the module -/
def inScope (m : Module) : TOp → Prop
  | .refNull _ | .refIsNull | .refFunc _ => True
  | .tableGet t | .tableSet t | .tableSize t | .tableGrow t | .tableFill t => (m.tableType t).isSome = true
  | .tableCopy a b => (m.tableType a).isSome = true ∧ (m.tableType b).isSome = true
  | .tableInit e t => e < m.elems.length ∧ (m.tableType t).isSome = true
  | .elemDrop e => e < m.elems.length
  | .memoryInit d | .dataDrop d => d < m.datas.length

/-- The host answers well-typed calls with well-typed results. -/
structure HostTyped (m : Module) (I : σ → Prop) (h : Host σ) : Prop where
  call : ∀ f ft args mem g hs, f < m.nImportedFuncs → m.funcType f = some ft → args.map tyOf = ft.params →
    g.map tyOf = m.globalTypes → I hs → HGood m I ft.results (h.call f args mem g hs)
  indirect : ∀ k, h.indirect = some k → ∀ tb ft i args mem g hs, (m.tableType tb).isSome = true → args.map tyOf = ft.params →
    g.map tyOf = m.globalTypes → I hs → HGood m I ft.results (k tb ft i args mem g hs)
  table : h.indirect.isSome = true → ∀ o ft args mem g hs, inScope m o → o.sig m = some ft → args.map tyOf = ft.params →
    g.map tyOf = m.globalTypes → I hs → HGood m I ft.results (h.table o args mem g hs)

/-- the outcome of a call with results `rs` -/
def FGood (m : Module) (I : σ → Prop) (rs : List ValType) : FRes σ → Prop
  | .ok vals st => vals.map tyOf = rs ∧ StoreOK m I st
  | .trap st | .exit _ st => StoreOK m I st
  | .oof | .unsupported => True
  | .invalid => False

theorem hostRes_good {m : Module} {I : σ → Prop} {rs : List ValType} {r : HRes σ} (h : HGood m I rs r)
    (who : Callee) (args : List Value) (st : Store σ) : FGood m I rs (hostRes r who args st) := by
  cases r <;> first | exact h | exact h.elim

/-- the outcome of code of a function whose context is `c`, inside the labels `ls`, that the
    validator leaves in the state `s'` -/
def Good (c : Ctx) (m : Module) (I : σ → Prop) (ls : List (List ValType)) (s' : St) : Res σ → Prop
  | .ok k => s' = ofStack k.stack ∧ k.locals.map tyOf = c.locals.toList ∧ StoreOK m I k.store
  | .br l k => (∃ ts, ls[l]? = some ts ∧ Top ts k.stack) ∧ k.locals.map tyOf = c.locals.toList ∧ StoreOK m I k.store
  | .ret k => Top c.results k.stack ∧ StoreOK m I k.store
  | .trap st | .exit _ st => StoreOK m I st
  | .oof | .unsupported => True
  | .invalid => False

/-- what the validator knows is true of the environment -/
structure CtxOK (c : Ctx) (env : Env σ) (I : σ → Prop) : Prop where
  types : c.types = env.module.types
  funcs : ∀ f ft, c.funcs[f]? = some (some ft) → env.module.funcType f = some ft
  tables : ∀ t ty, c.tables[t]? = some ty → env.module.tableType t = some ty
  globals : c.globals.toList.map (·.1) = env.module.globalTypes
  elems : c.elems.length = env.module.elems.length
  datas : ∀ n, c.dataCount = some n → n = env.module.datas.length
  host : HostTyped env.module I env.host
  call : ∀ f ft args st, ¬ f < env.module.nImportedFuncs → env.module.funcType f = some ft → args.map tyOf = ft.params →
    StoreOK env.module I st → FGood env.module I ft.results (env.call f args st)

def CfgOK (c : Ctx) (m : Module) (I : σ → Prop) (k : Config σ) : Prop :=
  k.locals.map tyOf = c.locals.toList ∧ StoreOK m I k.store

section
variable {c : Ctx} {env : Env σ} {I : σ → Prop}

/-! ### calls -/

theorem callFn_good (hc : CtxOK c env I) {f : Nat} {ft : FuncType} (hf : env.module.funcType f = some ft)
    {args : List Value} (ha : args.map tyOf = ft.params) {st : Store σ} (hs : StoreOK env.module I st) :
    FGood env.module I ft.results (callFn env f args st) := by
  unfold callFn
  split
  · rename_i hi; exact hostRes_good (hc.host.call f ft args _ _ _ hi hf ha hs.1 hs.2) _ _ _
  · rename_i hi; exact hc.call f ft args st hi hf ha hs

theorem callIndirect_good (hc : CtxOK c env I) {tb : Nat} (htb : (env.module.tableType tb).isSome = true) (ft : FuncType) (i : BitVec 32)
    {args : List Value} (ha : args.map tyOf = ft.params) {st : Store σ} (hs : StoreOK env.module I st) :
    FGood env.module I ft.results (callIndirectFn env tb ft i args st) := by
  unfold callIndirectFn
  split
  · rename_i k hk; exact hostRes_good (hc.host.indirect k hk tb ft i args _ _ _ htb ha hs.1 hs.2) _ _ _
  · split
    · trivial
    · split
      · exact hs
      · split
        · rename_i hf; exact callFn_good hc hf ha hs
        · exact hs

theorem tableFn_good (hc : CtxOK c env I) {o : TOp} {ft : FuncType} (hi : inScope env.module o) (ho : o.sig env.module = some ft)
    {args : List Value} (ha : args.map tyOf = ft.params) {st : Store σ} (hs : StoreOK env.module I st) :
    FGood env.module I ft.results (tableFn env o args st) := by
  unfold tableFn
  split
  · rename_i k hk; exact hostRes_good (hc.host.table (by rw [hk]; rfl) o ft args _ _ _ hi ho ha hs.1 hs.2) _ _ _
  · trivial

/-- a call: the operands `a` for the parameters, `r` below them -/
theorem callD_good {ls : List (List ValType)} {s' : St} {ft : FuncType} {run : List Value → Store σ → FRes σ}
    {a r locals : List Value} {st : Store σ} (ha : a.map tyOf = ft.params.reverse)
    (hl : locals.map tyOf = c.locals.toList)
    (hr : ∀ args, args.map tyOf = ft.params → FGood env.module I ft.results (run args st))
    (hs : ∀ b, b.map tyOf = ft.results.reverse → s' = ofStack (b ++ r)) :
    Good c env.module I ls s' (callD env ft run (a ++ r) locals st) := by
  have hn : ft.params.length = a.length := by simpa using (congrArg List.length ha).symm
  have h := hr a.reverse (by rw [List.map_reverse, ha, List.reverse_reverse])
  simp only [callD, hn, List.take_left, List.drop_left]
  cases hx : run a.reverse st with
  | ok vals st' =>
    rw [hx] at h
    obtain ⟨x, hx1⟩ := decodeTuple_of_types h.1
    obtain ⟨y, hy1⟩ := decodeTuple_of_types h.2.1
    simp only [callRetK, hx1, hy1]
    exact ⟨hs _ (by rw [List.map_reverse, map_tyOf_encodeTuple]), hl, map_tyOf_encodeTuple _ _, h.2.2⟩
  | trap st' => rw [hx] at h; exact h
  | exit x st' => rw [hx] at h; exact h
  | oof => trivial
  | unsupported => trivial
  | invalid => rw [hx] at h; exact h.elim

/-! ### one instruction -/

def plain : Instr → Bool
  | .block _ _ | .loop _ _ | .ite _ _ _ => false
  | _ => true

theorem execInstr_plain {i : Instr} (h : plain i = true) (k : Config σ) : execInstr i env k = step i env k := by
  cases i <;> first | rfl | cases h

theorem label_ok {ls : List (List ValType)} {l : Nat} {t : List ValType} (h : label ls l = .ok t) : ls[l]? = some t := by
  unfold label at h; split at h
  · rename_i h'; rw [h', Except.ok.inj h]
  · simp at h

theorem table_ok {t : Nat} {ty : ValType} (h : c.table t = .ok ty) : c.tables[t]? = some ty := by
  unfold Ctx.table at h; split at h
  · rename_i h'; rw [h', Except.ok.inj h]
  · simp at h

theorem getElem?_ty {vs : List Value} {ts : List ValType} (h : vs.map tyOf = ts) {i : Nat} {t : ValType} (ht : ts[i]? = some t) :
    ∃ v, vs[i]? = some v ∧ tyOf v = t := by
  subst h
  simpa using ht

theorem set_ty {vs : List Value} {ts : List ValType} (h : vs.map tyOf = ts) {i : Nat} {v : Value} (ht : ts[i]? = some (tyOf v)) :
    (vs.set i v).map tyOf = ts := by
  subst h
  rw [List.map_set]
  apply List.ext_getElem?
  intro j
  rw [List.getElem?_set]
  split
  · rename_i hj; subst hj
    split
    · exact ht.symm
    · rename_i hlt; rw [List.getElem?_eq_none (by omega)]
  · rfl

/-- an instruction that takes the operands `ps` and leaves the operands `rs` -/
theorem ok_good {ls : List (List ValType)} {s' : St} {rs : List ValType} {b r locals : List Value} {st : Store σ}
    (hs : ∀ b, b.map tyOf = rs.reverse → s' = ofStack (b ++ r)) (hb : b.map tyOf = rs.reverse)
    (hl : locals.map tyOf = c.locals.toList) (hst : StoreOK env.module I st) :
    Good c env.module I ls s' (.ok ⟨b ++ r, locals, st⟩) := ⟨hs b hb, hl, hst⟩

theorem other_good (hc : CtxOK c env I) {ls : List (List ValType)} {k : Config σ} {s' : St} (hk : CfgOK c env.module I k)
    {opc sub : Nat} {imms : List Nat} (h : other c opc sub imms (ofStack k.stack) = .ok s') :
    Good c env.module I ls s' (step (.other opc sub imms) env k) := by
  obtain ⟨stack, locals, st⟩ := k
  obtain ⟨hl, hst⟩ := hk
  simp only at hl hst h
  simp only [step]
  cases hF : FOp.ofOther opc sub imms with
  | some o =>
    simp only [other, hF] at h
    obtain ⟨a, r, rfl, ha, hs⟩ := sig_of h
    exact fopK_typed (Good c env.module I ls s') _ o r ha (fun v hv => ok_good hs (b := [v]) (by simp [hv]) hl hst) hst
  | none =>
    cases hV : VOp.ofOther opc sub imms with
    | some o =>
      simp only [other, hF, hV] at h
      have h : sig (vopTy o).1 (vopTy o).2.1 (ofStack stack) = .ok s' := by
        split at h
        · simp only [bind_ok] at h; exact h.choose_spec.2
        · exact h
      obtain ⟨a, r, rfl, ha, hs⟩ := sig_of h
      simp only [vopD_eq]
      exact vopK_typed (Good c env.module I ls s') _ o _ r ha (fun b hb => ok_good hs hb hl hst)
        (fun b m' hb => ok_good hs hb hl hst) hst
    | none =>
      cases hT : TOp.ofOther opc sub imms with
      | none => trivial
      | some o =>
        simp only [other, hF, hV] at h
        have go : ∀ {ft : FuncType}, inScope env.module o → o.sig env.module = some ft → sig ft.params ft.results (ofStack stack) = .ok s' →
            Good c env.module I ls s' (match o.sig env.module with
              | some ft => callD env ft (tableFn env o) stack locals st
              | none => .invalid) := by
          intro ft hi ho h
          obtain ⟨a, r, rfl, ha, hs⟩ := sig_of h
          rw [ho]
          exact callD_good ha hl (fun args h => tableFn_good hc hi ho h hst) hs
        have ty : ∀ {t : Nat} {r : ValType}, c.table t = .ok r → env.module.tableType t = some r :=
          fun h => hc.tables _ _ (table_ok h)
        have sm : ∀ {t : Nat} {r : ValType}, c.table t = .ok r → (env.module.tableType t).isSome = true :=
          fun h => by rw [ty h]; rfl
        have el : ∀ {e : Nat} {r : ValType}, c.elem e = .ok r → e < env.module.elems.length := by
          intro e r h
          rw [← hc.elems]
          unfold Ctx.elem at h
          split at h
          · rename_i h'; exact (List.getElem?_eq_some_iff.mp h').1
          · simp at h
        have same : sig [] [] (ofStack stack) = .ok (ofStack stack) := rfl
        unfold TOp.ofOther at hT
        split at hT <;> simp only [Option.some.injEq, reduceCtorEq] at hT <;> subst hT <;>
          simp only [bind_ok, need_ok, pure_ok, decide_eq_true_eq] at h <;> simp only [refK]
        · -- ref.null
          rename_i t _ _
          obtain ⟨a, h1, rfl⟩ := h
          unfold refType at h1
          split at h1
          · cases h1; exact ⟨rfl, hl, hst⟩
          · cases h1; exact ⟨rfl, hl, hst⟩
          · simp at h1
        · -- ref.is_null
          obtain ⟨⟨t, s1⟩, h1, h2⟩ := h
          obtain ⟨v, r, rfl, rfl, rfl⟩ := popAny_of h1
          simp only [bind_ok, need_ok, pure_ok] at h2
          obtain ⟨_, h2, rfl⟩ := h2
          cases v <;> first | exact ⟨rfl, hl, hst⟩ | cases h2
        · obtain ⟨_, _, _, _, rfl⟩ := h; exact ⟨rfl, hl, hst⟩
        · obtain ⟨a, h1, h⟩ := h; exact go (ft := ⟨[.i32], [a]⟩) (sm h1) (by simp only [TOp.sig, ty h1, Option.map_some]) h
        · obtain ⟨a, h1, h⟩ := h; exact go (ft := ⟨[.i32, a], []⟩) (sm h1) (by simp only [TOp.sig, ty h1, Option.map_some]) h
        · obtain ⟨_, _, h⟩ := h
          split at h <;> simp only [bind_ok, need_ok, decide_eq_true_eq, bad_ok, false_and, exists_false] at h
          rename_i n hn
          obtain ⟨_, hd, h⟩ := h
          exact go (ft := ⟨[.i32, .i32, .i32], []⟩) (Nat.lt_of_lt_of_eq hd (hc.datas n hn)) rfl h
        · split at h <;> simp only [bind_ok, need_ok, decide_eq_true_eq, pure_ok, bad_ok, false_and, exists_false] at h
          rename_i n hn
          obtain ⟨_, hd, rfl⟩ := h; exact go (ft := ⟨[], []⟩) (Nat.lt_of_lt_of_eq hd (hc.datas n hn)) rfl same
        · obtain ⟨_, h1, _, h2, _, _, h⟩ := h; exact go (ft := ⟨[.i32, .i32, .i32], []⟩) ⟨el h2, sm h1⟩ rfl h
        · obtain ⟨_, h1, rfl⟩ := h; exact go (ft := ⟨[], []⟩) (el h1) rfl same
        · obtain ⟨_, h1, _, h2, _, _, h⟩ := h; exact go (ft := ⟨[.i32, .i32, .i32], []⟩) ⟨sm h1, sm h2⟩ rfl h
        · obtain ⟨a, h1, h⟩ := h; exact go (ft := ⟨[a, .i32], [.i32]⟩) (sm h1) (by simp only [TOp.sig, ty h1, Option.map_some]) h
        · obtain ⟨_, h1, h⟩ := h; exact go (ft := ⟨[], [.i32]⟩) (sm h1) rfl h
        · obtain ⟨a, h1, h⟩ := h; exact go (ft := ⟨[.i32, a, .i32], []⟩) (sm h1) (by simp only [TOp.sig, ty h1, Option.map_some]) h

/-- one operand -/
theorem sig1 {p : ValType} {rs : List ValType} {vs : List Value} {s' : St} (h : sig [p] rs (ofStack vs) = .ok s') :
    ∃ x r, vs = x :: r ∧ tyOf x = p ∧ ∀ b, b.map tyOf = rs.reverse → s' = ofStack (b ++ r) := by
  obtain ⟨a, r, rfl, ha, hs⟩ := sig_of h
  operands ha
  obtain ⟨x, _, rfl, hx, rfl⟩ := ha
  exact ⟨x, r, rfl, hx, hs⟩

/-- two operands, the second on top -/
theorem sig2 {p q : ValType} {rs : List ValType} {vs : List Value} {s' : St} (h : sig [p, q] rs (ofStack vs) = .ok s') :
    ∃ y x r, vs = y :: x :: r ∧ tyOf y = q ∧ tyOf x = p ∧ ∀ b, b.map tyOf = rs.reverse → s' = ofStack (b ++ r) := by
  obtain ⟨a, r, rfl, ha, hs⟩ := sig_of h
  operands ha
  obtain ⟨y, _, rfl, hy, x, _, rfl, hx, rfl⟩ := ha
  exact ⟨y, x, r, rfl, hy, hx, hs⟩

/-- three operands, the last on top -/
theorem sig3 {p q t : ValType} {rs : List ValType} {vs : List Value} {s' : St} (h : sig [p, q, t] rs (ofStack vs) = .ok s') :
    ∃ z y x r, vs = z :: y :: x :: r ∧ tyOf z = t ∧ tyOf y = q ∧ tyOf x = p ∧ ∀ b, b.map tyOf = rs.reverse → s' = ofStack (b ++ r) := by
  obtain ⟨a, r, rfl, ha, hs⟩ := sig_of h
  operands ha
  obtain ⟨z, _, rfl, hz, y, _, rfl, hy, x, _, rfl, hx, rfl⟩ := ha
  exact ⟨z, y, x, r, rfl, hz, hy, hx, hs⟩

theorem select_of {vs : List Value} {s' : St} (h : select (ofStack vs) = .ok s') :
    ∃ x b a r, vs = .i32 x :: b :: a :: r ∧ tyOf a = tyOf b ∧ s' = ofStack (b :: r) := by
  simp only [select, bind_ok] at h
  obtain ⟨s1, h1, ⟨tb, s2⟩, h2, ⟨ta, s3⟩, h3, h⟩ := h
  obtain ⟨v, r, rfl, hv, rfl⟩ := pop_of h1
  obtain ⟨x, rfl⟩ := ty_i32.mp hv
  obtain ⟨b, r, rfl, rfl, rfl⟩ := popAny_of h2
  obtain ⟨a, r, rfl, rfl, rfl⟩ := popAny_of h3
  simp only at h
  split at h
  · simp at h
  · rename_i hne
    split at h
    · simp at h
    · simp only [pure_ok] at h
      have he : tyOf b = tyOf a := Decidable.not_not.mp hne
      exact ⟨x, b, a, r, rfl, he.symm, h.symm⟩

theorem brTable_of {ls : List (List ValType)} {ts : List Nat} {d : Nat} {vs : List Value} {s' : St}
    (h : brTable ls ts d (ofStack vs) = .ok s') :
    ∃ x r, vs = .i32 x :: r ∧ ∀ l, l = d ∨ l ∈ ts → ∃ t, ls[l]? = some t ∧ Top t r := by
  simp only [brTable, bind_ok] at h
  obtain ⟨s1, h1, td, h2, _, h3, s2, h4, _⟩ := h
  obtain ⟨v, r, rfl, hv, rfl⟩ := pop_of h1
  obtain ⟨x, rfl⟩ := ty_i32.mp hv
  refine ⟨x, r, rfl, fun l hl => ?_⟩
  rcases hl with rfl | hl
  · exact ⟨td, label_ok h2, popAll_top h4⟩
  · have := each_ok h3 l hl
    simp only [bind_ok] at this
    obtain ⟨t, ht, _, _, s3, h5, _⟩ := this
    exact ⟨t, label_ok ht, popAll_top h5⟩

theorem brTableK_good {α : Type} (Q : α → Prop) (i : BitVec 32) (d : Nat) (f : Nat → α) :
    ∀ (ls : List Nat) (j : Nat), (∀ l, l = d ∨ l ∈ ls → Q (f l)) → Q (brTableK i d f ls j)
  | [], _, h => h d (.inl rfl)
  | l :: ls, j, h => cond_elim Q _ _ _ (h l (.inr List.mem_cons_self))
      (brTableK_good Q i d f ls (j + 1) fun l' hl => h l' (hl.imp id (List.mem_cons_of_mem l)))

theorem step_good (hc : CtxOK c env I) {ls : List (List ValType)} {k : Config σ} {s' : St} (i : Instr) (hp : plain i = true)
    (hk : CfgOK c env.module I k) (h : instr c ls i (ofStack k.stack) = .ok s') :
    Good c env.module I ls s' (step i env k) := by
  obtain ⟨stack, locals, st⟩ := k
  obtain ⟨hl, hst⟩ := hk
  simp only at hl hst h
  have gl : ∀ {i : Nat} {t : ValType} {mu : Bool}, c.globals[i]? = some (t, mu) → env.module.globalTypes[i]? = some t := by
    intro i t mu h
    rw [← hc.globals, List.getElem?_map, Array.getElem?_toList, h]; rfl
  have lo : ∀ {i : Nat} {t : ValType}, c.locals[i]? = some t → c.locals.toList[i]? = some t := by
    intro i t h; rw [Array.getElem?_toList, h]
  cases i with
  | other opc sub imms => simp only [instr] at h; exact other_good hc ⟨hl, hst⟩ h
  | block => cases hp
  | loop => cases hp
  | ite => cases hp
  | unreachable => exact hst
  | nop => exact ⟨(Except.ok.inj h).symm, hl, hst⟩
  | br l =>
    simp only [instr, bind_ok] at h
    obtain ⟨t, h1, _, h2, _⟩ := h
    exact ⟨⟨t, label_ok h1, popAll_top h2⟩, hl, hst⟩
  | brIf l =>
    simp only [instr, bind_ok] at h
    obtain ⟨t, h1, s1, h2, h3⟩ := h
    obtain ⟨v, r, rfl, hv, rfl⟩ := pop_of h2
    obtain ⟨x, rfl⟩ := ty_i32.mp hv
    obtain ⟨a, r, rfl, ha, hs⟩ := sig_of h3
    exact cond_elim _ _ _ _ (ok_good hs ha hl hst) ⟨⟨t, label_ok h1, a, r, rfl, ha⟩, hl, hst⟩
  | brTable ts d =>
    obtain ⟨x, r, rfl, ht⟩ := brTable_of h
    exact brTableK_good _ _ _ _ _ _ fun l hl' => ⟨ht l hl', hl, hst⟩
  | ret =>
    simp only [instr, bind_ok] at h
    obtain ⟨_, h1, _⟩ := h
    exact ⟨popAll_top h1, hst⟩
  | call f =>
    simp only [instr] at h
    split at h
    · rename_i ft hf
      obtain ⟨a, r, rfl, ha, hs⟩ := sig_of h
      simp only [step, hc.funcs f ft hf]
      exact callD_good ha hl (fun args h => by rw [callFnD_eq]; exact callFn_good hc (hc.funcs f ft hf) h hst) hs
    · simp at h
    · simp at h
  | callIndirect ty tb =>
    simp only [instr, bind_ok] at h
    obtain ⟨_, h0, _, _, h⟩ := h
    have htb : (env.module.tableType tb).isSome = true := by rw [hc.tables _ _ (table_ok h0)]; rfl
    split at h
    · rename_i ft hf
      simp only [bind_ok] at h
      obtain ⟨s1, h1, h⟩ := h
      obtain ⟨v, r, rfl, hv, rfl⟩ := pop_of h1
      obtain ⟨x, rfl⟩ := ty_i32.mp hv
      obtain ⟨a, r, rfl, ha, hs⟩ := sig_of h
      rw [hc.types] at hf
      simp only [step, hf]
      exact callD_good ha hl (fun args h => callIndirect_good hc htb ft x h hst) hs
    · simp at h
  | drop =>
    simp only [instr, bind_ok, pure_ok] at h
    obtain ⟨⟨t, s1⟩, h1, rfl⟩ := h
    obtain ⟨v, r, rfl, _, rfl⟩ := popAny_of h1
    exact ⟨rfl, hl, hst⟩
  | select t =>
    have : ∃ x b a r, stack = .i32 x :: b :: a :: r ∧ tyOf a = tyOf b ∧ s' = ofStack (b :: r) := by
      cases t with
      | none => exact select_of h
      | some t =>
        obtain ⟨x, b, a, r, rfl, hx, hb, ha, hs⟩ := sig3 h
        obtain ⟨x, rfl⟩ := ty_i32.mp hx
        exact ⟨x, b, a, r, rfl, by rw [ha, hb], hs [b] (by simp [hb])⟩
    obtain ⟨x, b, a, r, rfl, hab, rfl⟩ := this
    obtain ⟨v, hv, ht⟩ := selectV_ty (c := x) hab
    simp only [step, hv]
    exact ⟨by simp only [ofStack, List.map_cons, ht], hl, hst⟩
  | localGet i =>
    simp only [instr] at h
    split at h
    · rename_i t ht
      obtain ⟨v, hv, hvt⟩ := getElem?_ty hl (lo ht)
      simp only [step, hv]
      exact ⟨by rw [← Except.ok.inj h, push_of (b := [v]) (by simp [hvt])]; rfl, hl, hst⟩
    · simp at h
  | localSet i =>
    simp only [instr] at h
    split at h
    · rename_i t ht
      obtain ⟨v, r, rfl, rfl, rfl⟩ := pop_of h
      exact ⟨rfl, set_ty hl (lo ht), hst⟩
    · simp at h
  | localTee i =>
    simp only [instr] at h
    split at h
    · rename_i t ht
      obtain ⟨v, r, rfl, rfl, hs⟩ := sig1 h
      exact ⟨hs [v] rfl, set_ty hl (lo ht), hst⟩
    · simp at h
  | globalGet i =>
    simp only [instr] at h
    split at h
    · rename_i t mu ht
      obtain ⟨v, hv, hvt⟩ := getElem?_ty hst.1 (gl ht)
      simp only [step, hv]
      exact ⟨by rw [← Except.ok.inj h, push_of (b := [v]) (by simp [hvt])]; rfl, hl, hst⟩
    · simp at h
  | globalSet i =>
    simp only [instr] at h
    split at h
    · rename_i t mu ht
      simp only [bind_ok] at h
      obtain ⟨_, _, h⟩ := h
      obtain ⟨v, r, rfl, rfl, rfl⟩ := pop_of h
      exact ⟨rfl, hl, set_ty hst.1 (gl ht), hst.2⟩
    · simp at h
  | load op al off =>
    simp only [instr, bind_ok] at h
    obtain ⟨_, _, h⟩ := h
    obtain ⟨x, r, rfl, hx, hs⟩ := sig1 h
    obtain ⟨x, rfl⟩ := ty_i32.mp hx
    exact loadK_typed _ op _ _ (fun v hv => ok_good hs (b := [v]) (by simp [hv]) hl hst) hst
  | store op al off =>
    simp only [instr, bind_ok] at h
    obtain ⟨_, _, h⟩ := h
    obtain ⟨y, x, r, rfl, hy, hx, hs⟩ := sig2 h
    obtain ⟨x, rfl⟩ := ty_i32.mp hx
    simp only [step, storeD_eq]
    exact storeK_typed _ op _ _ hy (fun m' => ok_good hs (b := []) rfl hl hst) hst
  | memorySize =>
    simp only [instr, bind_ok, pure_ok] at h
    obtain ⟨_, _, rfl⟩ := h
    exact ⟨rfl, hl, hst⟩
  | memoryGrow =>
    simp only [instr, bind_ok] at h
    obtain ⟨_, _, h⟩ := h
    obtain ⟨x, r, rfl, hx, hs⟩ := sig1 h
    obtain ⟨x, rfl⟩ := ty_i32.mp hx
    simp only [step, growKD_eq]
    exact growK_elim _ _ _ _ (fun _ => ok_good hs (b := [.i32 _]) rfl hl hst) (fun _ => ok_good hs (b := [.i32 _]) rfl hl hst)
  | memoryCopy =>
    simp only [instr, bind_ok] at h
    obtain ⟨_, _, h⟩ := h
    obtain ⟨z, y, x, r, rfl, hz, hy, hx, hs⟩ := sig3 h
    obtain ⟨z, rfl⟩ := ty_i32.mp hz; obtain ⟨y, rfl⟩ := ty_i32.mp hy; obtain ⟨x, rfl⟩ := ty_i32.mp hx
    simp only [step, copyD_eq]
    exact optK_elim _ _ _ _ (fun _ _ => ok_good hs (b := []) rfl hl hst) hst
  | memoryFill =>
    simp only [instr, bind_ok] at h
    obtain ⟨_, _, h⟩ := h
    obtain ⟨z, y, x, r, rfl, hz, hy, hx, hs⟩ := sig3 h
    obtain ⟨z, rfl⟩ := ty_i32.mp hz; obtain ⟨y, rfl⟩ := ty_i32.mp hy; obtain ⟨x, rfl⟩ := ty_i32.mp hx
    simp only [step, fillD_eq]
    exact optK_elim _ _ _ _ (fun _ _ => ok_good hs (b := []) rfl hl hst) hst
  | i32Const v => exact ⟨(Except.ok.inj h).symm, hl, hst⟩
  | i64Const v => exact ⟨(Except.ok.inj h).symm, hl, hst⟩
  | f32Const v => exact ⟨(Except.ok.inj h).symm, hl, hst⟩
  | f64Const v => exact ⟨(Except.ok.inj h).symm, hl, hst⟩
  | iunop w op =>
    obtain ⟨x, r, rfl, hx, hs⟩ := sig1 h
    cases w
    · obtain ⟨x, rfl⟩ := ty_i32.mp hx; exact ok_good hs (b := [.i32 _]) rfl hl hst
    · obtain ⟨x, rfl⟩ := ty_i64.mp hx; exact ok_good hs (b := [.i64 _]) rfl hl hst
  | ibinop w op =>
    obtain ⟨y, x, r, rfl, hy, hx, hs⟩ := sig2 h
    cases w
    · obtain ⟨x, rfl⟩ := ty_i32.mp hx; obtain ⟨y, rfl⟩ := ty_i32.mp hy
      simp only [step]
      exact i32binopK_elim (Good c env.module I ls s') _ _ _ _ (.trap st) (fun _ => ok_good hs (b := [.i32 _]) rfl hl hst) hst
    · obtain ⟨x, rfl⟩ := ty_i64.mp hx; obtain ⟨y, rfl⟩ := ty_i64.mp hy
      simp only [step]
      exact i64binopK_elim (Good c env.module I ls s') _ _ _ _ (.trap st) (fun _ => ok_good hs (b := [.i64 _]) rfl hl hst) hst
  | ieqz w =>
    obtain ⟨x, r, rfl, hx, hs⟩ := sig1 h
    cases w
    · obtain ⟨x, rfl⟩ := ty_i32.mp hx; exact ok_good hs (b := [.i32 _]) rfl hl hst
    · obtain ⟨x, rfl⟩ := ty_i64.mp hx; exact ok_good hs (b := [.i32 _]) rfl hl hst
  | irelop w op =>
    obtain ⟨y, x, r, rfl, hy, hx, hs⟩ := sig2 h
    cases w
    · obtain ⟨x, rfl⟩ := ty_i32.mp hx; obtain ⟨y, rfl⟩ := ty_i32.mp hy; exact ok_good hs (b := [.i32 _]) rfl hl hst
    · obtain ⟨x, rfl⟩ := ty_i64.mp hx; obtain ⟨y, rfl⟩ := ty_i64.mp hy; exact ok_good hs (b := [.i32 _]) rfl hl hst
  | cvt op =>
    obtain ⟨x, r, rfl, hx, hs⟩ := sig1 h
    cases op <;> cases x <;> simp only [tyOf, cvtTy, reduceCtorEq] at hx
    all_goals first
      | exact ok_good hs (b := [.i32 _]) rfl hl hst
      | exact ok_good hs (b := [.i64 _]) rfl hl hst
      | exact ok_good hs (b := [.f32 _]) rfl hl hst
      | exact ok_good hs (b := [.f64 _]) rfl hl hst
  | fnum op =>
    simp only [instr] at h
    simp only [step]
    split at h
    · rename_i o ho
      obtain ⟨a, r, rfl, ha, hs⟩ := sig_of h
      simp only [ho]
      exact fopK_typed (Good c env.module I ls s') _ o r ha (fun v hv => ok_good hs (b := [v]) (by simp [hv]) hl hst) hst
    · trivial

/-! ### blocks and sequences -/

theorem block_ok (hc : CtxOK c env I) {bt : BlockType} {ps rs : List ValType} (h : c.block bt = .ok (ps, rs)) :
    env.module.blockParams bt = ps.length ∧ env.module.blockResults bt = rs.length := by
  cases bt with
  | empty => cases h; exact ⟨rfl, rfl⟩
  | val t => cases h; exact ⟨rfl, rfl⟩
  | idx i =>
    simp only [Ctx.block, hc.types] at h
    simp only [Module.blockParams, Module.blockResults]
    split at h
    · rename_i ft hft; cases h; simp only [hft]; exact ⟨trivial, trivial⟩
    · simp at h

theorem blockR_good {ls : List (List ValType)} {rs : List ValType} {s s'' : St} {below : List Value} {r : Res σ}
    (h : Good c env.module I (rs :: ls) s r) (he : popAll rs s = .ok s'') (hz : s''.stack.isEmpty = true) :
    Good c env.module I ls (push rs (ofStack below)) (blockR rs.length below r) := by
  cases r with
  | ok k =>
    obtain ⟨rfl, hl, hst⟩ := h
    have ht := popAll_empty he hz
    have hn : rs.length = k.stack.length := by simpa using (congrArg List.length ht).symm
    simp only [blockR, hn, List.take_length]
    exact ⟨push_of ht, hl, hst⟩
  | br l k =>
    obtain ⟨⟨ts, hts, htop⟩, hl, hst⟩ := h
    cases l with
    | zero => cases hts; exact ⟨push_of htop.take, hl, hst⟩
    | succ l => exact ⟨⟨ts, by simpa using hts, htop⟩, hl, hst⟩
  | ret k => exact h
  | trap st => exact h
  | exit x st => exact h
  | oof => trivial
  | unsupported => trivial
  | invalid => exact h.elim

theorem loopD_good {ls : List (List ValType)} {ps rs : List ValType} {s s'' : St} {below : List Value}
    {body : Config σ → Res σ}
    (hb : ∀ k, k.stack.map tyOf = ps.reverse → CfgOK c env.module I k → Good c env.module I (ps :: ls) s (body k))
    (he : popAll rs s = .ok s'') (hz : s''.stack.isEmpty = true) :
    ∀ (n : Nat) (k : Config σ), k.stack.map tyOf = ps.reverse → CfgOK c env.module I k →
      Good c env.module I ls (push rs (ofStack below)) (loopD body ps.length rs.length below n k)
  | 0, _, _, _ => trivial
  | n + 1, k, hs, hk => by
    have h := hb k hs hk
    simp only [loopD]
    cases hr : body k with
    | ok k' =>
      rw [hr] at h
      obtain ⟨rfl, hl, hst⟩ := h
      have ht := popAll_empty he hz
      have hn : rs.length = k'.stack.length := by simpa using (congrArg List.length ht).symm
      simp only [hn, List.take_length]
      exact ⟨push_of ht, hl, hst⟩
    | br l k' =>
      rw [hr] at h
      obtain ⟨⟨ts, hts, htop⟩, hl, hst⟩ := h
      cases l with
      | zero => cases hts; exact loopD_good hb he hz n _ htop.take ⟨hl, hst⟩
      | succ l => exact ⟨⟨ts, by simpa using hts, htop⟩, hl, hst⟩
    | ret k' => rw [hr] at h; exact h
    | trap st => rw [hr] at h; exact h
    | exit x st => rw [hr] at h; exact h
    | oof => trivial
    | unsupported => trivial
    | invalid => rw [hr] at h; exact h.elim

theorem enter {ps : List ValType} {a : List Value} (h : a.map tyOf = ps.reverse) : push ps ⟨[], false⟩ = ofStack a := by
  have := push_of (r := []) h
  simpa [ofStack_nil] using this

mutual
theorem instrs_good (hc : CtxOK c env I) : ∀ (is : Instrs) (ls : List (List ValType)) (k : Config σ) (s' : St),
    CfgOK c env.module I k → instrs c ls is (ofStack k.stack) = .ok s' → Good c env.module I ls s' (exec is env k)
  | .nil, ls, k, s', hk, h => ⟨(Except.ok.inj h).symm, hk⟩
  | .cons i is, ls, k, s', hk, h => by
    simp only [instrs, bind_ok] at h
    obtain ⟨s1, h1, h2⟩ := h
    have hg := instr_good hc i ls k s1 hk h1
    simp only [exec]
    cases hr : execInstr i env k with
    | ok k' =>
      rw [hr] at hg
      obtain ⟨rfl, hk'⟩ := hg
      exact instrs_good hc is ls k' s' hk' h2
    | br l k' => rw [hr] at hg; exact hg
    | ret k' => rw [hr] at hg; exact hg
    | trap st => rw [hr] at hg; exact hg
    | exit x st => rw [hr] at hg; exact hg
    | oof => trivial
    | unsupported => trivial
    | invalid => rw [hr] at hg; exact hg.elim

theorem instr_good (hc : CtxOK c env I) : ∀ (i : Instr) (ls : List (List ValType)) (k : Config σ) (s' : St),
    CfgOK c env.module I k → instr c ls i (ofStack k.stack) = .ok s' → Good c env.module I ls s' (execInstr i env k)
  | .block bt body, ls, k, s', hk, h => by
    simp only [instr, bind_ok, need_ok, pure_ok] at h
    obtain ⟨⟨ps, rs⟩, hb, s1, h1, s2, h2, s3, h3, _, hz, rfl⟩ := h
    obtain ⟨a, r, hs, ha, rfl⟩ := popAll_of h1
    obtain ⟨hp, hr⟩ := block_ok hc hb
    have hn : ps.length = a.length := by simpa using (congrArg List.length ha).symm
    simp only [execInstr, hp, hr, hs, hn, List.take_left, List.drop_left]
    rw [enter ha] at h2
    exact blockR_good (instrs_good hc body (rs :: ls) _ s2 hk h2) h3 hz
  | .loop bt body, ls, k, s', hk, h => by
    simp only [instr, bind_ok, need_ok, pure_ok] at h
    obtain ⟨⟨ps, rs⟩, hb, s1, h1, s2, h2, s3, h3, _, hz, rfl⟩ := h
    obtain ⟨a, r, hs, ha, rfl⟩ := popAll_of h1
    obtain ⟨hp, hr⟩ := block_ok hc hb
    have hn : ps.length = a.length := by simpa using (congrArg List.length ha).symm
    simp only [execInstr, hp, hr, hs]
    have hd : (a ++ r).drop ps.length = r := by rw [hn, List.drop_left]
    have ht : (a ++ r).take ps.length = a := by rw [hn, List.take_left]
    rw [hd, ht]
    refine loopD_good (fun k' hs' hk' => ?_) h3 hz env.fuel ⟨a, k.locals, k.store⟩ ha hk
    rw [enter hs'] at h2
    exact instrs_good hc body (ps :: ls) k' s2 hk' h2
  | .ite bt thn els, ls, k, s', hk, h => by
    simp only [instr, bind_ok, need_ok, pure_ok] at h
    obtain ⟨⟨ps, rs⟩, hb, s0, h0, s1, h1, s2, h2, s3, h3, _, hz, s4, h4, s5, h5, _, hz', rfl⟩ := h
    obtain ⟨v, stk, hs, hv, rfl⟩ := pop_of h0
    obtain ⟨x, rfl⟩ := ty_i32.mp hv
    obtain ⟨a, r, rfl, ha, rfl⟩ := popAll_of h1
    obtain ⟨hp, hr⟩ := block_ok hc hb
    have hn : ps.length = a.length := by simpa using (congrArg List.length ha).symm
    simp only [execInstr, hp, hr, hs, hn, List.take_left, List.drop_left]
    rw [enter ha] at h2 h4
    exact cond_elim _ _ _ _ (blockR_good (instrs_good hc els (rs :: ls) _ s4 hk h4) h5 hz')
      (blockR_good (instrs_good hc thn (rs :: ls) _ s2 hk h2) h3 hz)
  | .unreachable, ls, k, s', hk, h => step_good hc _ rfl hk h
  | .nop, ls, k, s', hk, h => step_good hc _ rfl hk h
  | .br _, ls, k, s', hk, h => step_good hc _ rfl hk h
  | .brIf _, ls, k, s', hk, h => step_good hc _ rfl hk h
  | .brTable _ _, ls, k, s', hk, h => step_good hc _ rfl hk h
  | .ret, ls, k, s', hk, h => step_good hc _ rfl hk h
  | .call _, ls, k, s', hk, h => step_good hc _ rfl hk h
  | .callIndirect _ _, ls, k, s', hk, h => step_good hc _ rfl hk h
  | .drop, ls, k, s', hk, h => step_good hc _ rfl hk h
  | .select _, ls, k, s', hk, h => step_good hc _ rfl hk h
  | .localGet _, ls, k, s', hk, h => step_good hc _ rfl hk h
  | .localSet _, ls, k, s', hk, h => step_good hc _ rfl hk h
  | .localTee _, ls, k, s', hk, h => step_good hc _ rfl hk h
  | .globalGet _, ls, k, s', hk, h => step_good hc _ rfl hk h
  | .globalSet _, ls, k, s', hk, h => step_good hc _ rfl hk h
  | .load _ _ _, ls, k, s', hk, h => step_good hc _ rfl hk h
  | .store _ _ _, ls, k, s', hk, h => step_good hc _ rfl hk h
  | .memorySize, ls, k, s', hk, h => step_good hc _ rfl hk h
  | .memoryGrow, ls, k, s', hk, h => step_good hc _ rfl hk h
  | .memoryCopy, ls, k, s', hk, h => step_good hc _ rfl hk h
  | .memoryFill, ls, k, s', hk, h => step_good hc _ rfl hk h
  | .i32Const _, ls, k, s', hk, h => step_good hc _ rfl hk h
  | .i64Const _, ls, k, s', hk, h => step_good hc _ rfl hk h
  | .f32Const _, ls, k, s', hk, h => step_good hc _ rfl hk h
  | .f64Const _, ls, k, s', hk, h => step_good hc _ rfl hk h
  | .iunop _ _, ls, k, s', hk, h => step_good hc _ rfl hk h
  | .ibinop _ _, ls, k, s', hk, h => step_good hc _ rfl hk h
  | .ieqz _, ls, k, s', hk, h => step_good hc _ rfl hk h
  | .irelop _ _, ls, k, s', hk, h => step_good hc _ rfl hk h
  | .cvt _, ls, k, s', hk, h => step_good hc _ rfl hk h
  | .fnum _, ls, k, s', hk, h => step_good hc _ rfl hk h
  | .other _ _ _, ls, k, s', hk, h => step_good hc _ rfl hk h
end

end
/-! ### the module -/

theorem FGood.not_invalid {m : Module} {I : σ → Prop} {rs : List ValType} {r : FRes σ} (h : FGood m I rs r) : r ≠ .invalid := by
  intro he; rw [he] at h; exact h

theorem filterMap_ext {α β : Type} {f g : α → Option β} (h : ∀ x, f x = g x) {l : List α} : l.filterMap f = l.filterMap g := by
  rw [funext h]

theorem tableType_ctx' (m : Module) (t : Nat) : (ctx m).tables[t]? = m.tableType t := by
  simp only [ctx, baseCtx, Module.tableType, importedTables, List.map_append, List.map_filterMap]
  congr 2
  exact filterMap_ext fun i => by cases i.desc <;> rfl

theorem tableType_ctx {m : Module} {t : Nat} {ty : ValType} (h : (ctx m).tables[t]? = some ty) : m.tableType t = some ty :=
  tableType_ctx' m t ▸ h

/-- the parts of a successful validation that the proof uses -/
theorem validate_funcs {m : Module} (h : validate m = .ok ()) : ∀ f ∈ m.funcs, func (ctx m) f = .ok () := by
  simp only [validate, bind_ok] at h
  obtain ⟨_, _, _, _, _, _, _, _, h⟩ := h
  split at h <;> simp only [bind_ok, unk_ok, false_and, exists_false] at h
  obtain ⟨_, _, _, _, _, _, _, hf, _⟩ := h
  exact each_ok hf

theorem validate_dataCount {m : Module} (h : validate m = .ok ()) {n : Nat} (hn : m.dataCount = some n) : n = m.datas.length := by
  simp only [validate, bind_ok] at h
  obtain ⟨_, _, _, _, _, _, _, _, h⟩ := h
  split at h <;> simp only [bind_ok, unk_ok, false_and, exists_false] at h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩ := h
  rw [hn] at h
  simpa using h

theorem validate_globals {m : Module} (h : validate m = .ok ()) : Validate.globals (baseCtx m) m.globals = .ok () := by
  simp only [validate, bind_ok] at h
  obtain ⟨_, _, _, _, _, _, _, _, h⟩ := h
  split at h <;> simp only [bind_ok, unk_ok, false_and, exists_false] at h
  obtain ⟨_, hg, _⟩ := h
  exact hg

/-- tables hold references -/
theorem validate_tables {m : Module} (h : validate m = .ok ()) {t : Nat} {ty : ValType} (ht : m.tableType t = some ty) :
    isRef ty = true := by
  simp only [validate, bind_ok] at h
  obtain ⟨_, _, _, _, _, h, _⟩ := h
  rw [← tableType_ctx' m t] at ht
  simp only [ctx, baseCtx, List.getElem?_map] at ht
  cases hx : (importedTables m ++ m.tables)[t]? with
  | none => rw [hx] at ht; cases ht
  | some tb =>
    rw [hx] at ht
    have := each_ok h tb (List.mem_of_getElem? hx)
    simp only [bind_ok, need_ok] at this
    cases ht
    exact this.choose_spec.1

theorem funcType_ctx {m : Module} {f : Nat} {ft : FuncType} (h : (ctx m).funcs[f]? = some (some ft)) :
    m.funcType f = some ft := by
  simp only [ctx, baseCtx, List.getElem?_toArray, List.getElem?_append, List.length_map] at h
  simp only [Module.funcType, Module.nImportedFuncs]
  split at h
  · rename_i hlt
    simp only [List.getElem?_map, List.getElem?_eq_getElem hlt, Option.map_some, Option.some.injEq] at h
    simp only [List.getElem?_eq_getElem hlt]
    exact h
  · rename_i hge
    rw [List.getElem?_eq_none (by omega)]
    simp only [List.getElem?_map] at h
    cases hx : m.funcs[f - m.importedFuncTypes.length]? with
    | none => rw [hx] at h; cases h
    | some fn => rw [hx] at h; simpa using h

/-- the start function takes and gives nothing -/
theorem validate_start {m : Module} (h : validate m = .ok ()) {f : Nat} (hf : m.start = some f) :
    ∃ ft, m.funcType f = some ft ∧ ft.params = [] ∧ ft.results = [] := by
  simp only [validate, bind_ok] at h
  obtain ⟨_, _, _, _, _, _, _, _, h⟩ := h
  split at h <;> simp only [bind_ok, unk_ok, false_and, exists_false] at h
  obtain ⟨_, _, _, _, _, _, _, _, _, h, _⟩ := h
  rw [hf] at h
  simp only [start] at h
  split at h
  · rename_i ft hc
    simp only [need_ok, Bool.and_eq_true, List.isEmpty_iff] at h
    exact ⟨ft, funcType_ctx hc, h.1, h.2⟩
  · simp at h

theorem globals_ctx (m : Module) : (ctx m).globals.toList.map (·.1) = m.globalTypes := by
  simp only [ctx, Module.globalTypes, Module.importedGlobalTypes, importedGlobals, List.map_append, List.map_filterMap, List.map_map]
  congr 1
  exact filterMap_ext fun i => by cases i.desc <;> rfl

/-- **Soundness of validation**, for the direct interpreter. -/
theorem invokeD_good {m : Module} {I : σ → Prop} {host : Host σ} (hv : validate m = .ok ()) (hh : HostTyped m I host) :
    ∀ (fuel f : Nat) (ft : FuncType) (args : List Value) (st : Store σ), m.funcType f = some ft → args.map tyOf = ft.params →
      StoreOK m I st → FGood m I ft.results (invokeD host fuel m f args st)
  | 0, _, _, _, _, _, _, _ => trivial
  | fuel + 1, f, ft, args, st, hf, ha, hs => by
    simp only [invokeD]
    split
    · rename_i hi
      rw [hostCallD_eq]
      exact hostRes_good (hh.call f ft args _ _ _ hi hf ha hs.1 hs.2) _ _ _
    · rename_i hi
      have hn : m.importedFuncTypes[f]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hi)
      simp only [Module.funcType, hn] at hf
      cases hx : m.funcs[f - m.nImportedFuncs]? with
      | none => rw [hx] at hf; cases hf
      | some fn =>
        rw [hx] at hf
        simp only at hf ⊢
        have hfn := validate_funcs hv fn (List.mem_of_getElem? hx)
        have hct : (ctx m).types[fn.type]? = some ft := hf
        simp only [func, hct, bind_ok, need_ok] at hfn
        obtain ⟨s1, h1, s2, h2, hz⟩ := hfn
        have hr : m.nResults fn.type = ft.results.length := by simp only [Module.nResults, hf]
        have hc : CtxOK ((ctx m).body ft fn.locals) (⟨m, invokeD host fuel m, host, fuel⟩ : Env σ) I :=
          { types := rfl
            funcs := fun f ft h => funcType_ctx h
            tables := fun t ty h => tableType_ctx h
            globals := globals_ctx m
            elems := by simp [Ctx.body, ctx, baseCtx]
            datas := fun n hn => validate_dataCount hv hn
            host := hh
            call := fun f ft args st _ hf ha hs => invokeD_good hv hh fuel f ft args st hf ha hs }
        have hl : (args ++ fn.locals.map ValType.zero).map tyOf = ((ctx m).body ft fn.locals).locals.toList := by
          simp only [Ctx.body, List.map_append, ha, List.map_map]
          congr 1
          exact (List.map_congr_left fun t _ => tyOf_zero t).trans (List.map_id _)
        have hg := instrs_good hc fn.body [ft.results] ⟨[], args ++ fn.locals.map ValType.zero, st⟩ s1 ⟨hl, hs⟩ h1
        rw [hr]
        cases hres : exec fn.body (⟨m, invokeD host fuel m, host, fuel⟩ : Env σ) ⟨[], args ++ fn.locals.map ValType.zero, st⟩ with
        | ok k =>
          rw [hres] at hg
          obtain ⟨rfl, _, hst⟩ := hg
          have ht : Top ft.results k.stack := popAll_top h2
          exact ⟨by rw [List.map_reverse, ht.take, List.reverse_reverse], hst⟩
        | ret k =>
          rw [hres] at hg
          exact ⟨by rw [List.map_reverse, Top.take (ts := ft.results) hg.1, List.reverse_reverse], hg.2⟩
        | br l k =>
          rw [hres] at hg
          obtain ⟨⟨ts, hts, ht⟩, _, hst⟩ := hg
          cases l with
          | zero => cases hts; exact ⟨by rw [List.map_reverse, ht.take, List.reverse_reverse], hst⟩
          | succ l => cases hts
        | trap st => rw [hres] at hg; exact hg
        | exit x st => rw [hres] at hg; exact hg
        | oof => trivial
        | unsupported => trivial
        | invalid => rw [hres] at hg; exact hg.elim

/-! ### start-up: the initial globals have their types -/

theorem constRun_good {c : Ctx} {gs : List Value}
    (hg : ∀ (g : Nat) (t : ValType) (mu : Bool), c.globals[g]? = some (t, mu) → ∃ v, gs[g]? = some v ∧ tyOf v = t) (i : Nat) :
    ∀ (is : Instrs) (vs : List Value) (s' : St), constExpr.ok c is = .ok () → instrs c [] is (ofStack vs) = .ok s' →
      ∃ ws, constRun i gs is vs = some ws ∧ s' = ofStack ws
  | .nil, vs, s', _, h => ⟨vs, rfl, (Except.ok.inj h).symm⟩
  | .cons j is, vs, s', hk, h => by
    simp only [constExpr.ok] at hk
    simp only [instrs, bind_ok] at h
    obtain ⟨s1, h2, h⟩ := h
    split at hk
    · cases h2; exact constRun_good hg i is (.i32 _ :: vs) s' hk h
    · cases h2; exact constRun_good hg i is (.i64 _ :: vs) s' hk h
    · cases h2; exact constRun_good hg i is (.f32 _ :: vs) s' hk h
    · cases h2; exact constRun_good hg i is (.f64 _ :: vs) s' hk h
    · rename_i w
      obtain ⟨y, x, r, rfl, hy, hx, hs⟩ := sig2 h2
      cases w
      · obtain ⟨x, rfl⟩ := ty_i32.mp hx; obtain ⟨y, rfl⟩ := ty_i32.mp hy
        rw [hs [.i32 0#32] rfl] at h
        exact constRun_good hg i is (.i32 _ :: r) s' hk h
      · obtain ⟨x, rfl⟩ := ty_i64.mp hx; obtain ⟨y, rfl⟩ := ty_i64.mp hy
        rw [hs [.i64 0#64] rfl] at h
        exact constRun_good hg i is (.i64 _ :: r) s' hk h
    · rename_i w
      obtain ⟨y, x, r, rfl, hy, hx, hs⟩ := sig2 h2
      cases w
      · obtain ⟨x, rfl⟩ := ty_i32.mp hx; obtain ⟨y, rfl⟩ := ty_i32.mp hy
        rw [hs [.i32 0#32] rfl] at h
        exact constRun_good hg i is (.i32 _ :: r) s' hk h
      · obtain ⟨x, rfl⟩ := ty_i64.mp hx; obtain ⟨y, rfl⟩ := ty_i64.mp hy
        rw [hs [.i64 0#64] rfl] at h
        exact constRun_good hg i is (.i64 _ :: r) s' hk h
    · rename_i w
      obtain ⟨y, x, r, rfl, hy, hx, hs⟩ := sig2 h2
      cases w
      · obtain ⟨x, rfl⟩ := ty_i32.mp hx; obtain ⟨y, rfl⟩ := ty_i32.mp hy
        rw [hs [.i32 0#32] rfl] at h
        exact constRun_good hg i is (.i32 _ :: r) s' hk h
      · obtain ⟨x, rfl⟩ := ty_i64.mp hx; obtain ⟨y, rfl⟩ := ty_i64.mp hy
        rw [hs [.i64 0#64] rfl] at h
        exact constRun_good hg i is (.i64 _ :: r) s' hk h
    · -- global.get
      rename_i g
      split at hk <;> simp only [bind_ok, bad_ok, false_and, exists_false] at hk
      rename_i t mu hc
      simp only [instr, hc] at h2
      obtain ⟨v, hv, hvt⟩ := hg g t mu hc
      rw [← Except.ok.inj h2, push_of (b := [v]) (by simp [hvt])] at h
      simp only [constRun, hv]
      exact constRun_good hg i is (v :: vs) s' hk.choose_spec.2 h
    · -- v128.const
      rename_i bs
      have hF : FOp.ofOther 0xFD 12 bs = none := rfl
      simp only [instr, other, hF] at h2
      cases hV : VOp.ofOther 0xFD 12 bs with
      | none => rw [hV] at h2; simp at h2
      | some o =>
        have ho : ∃ v, o = .const v := by
          rcases bs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩
          iterate 4 · exact nomatch (show (none : Option VOp) = some o from hV)
          exact ⟨_, (Option.some.inj hV).symm⟩
        obtain ⟨v, rfl⟩ := ho
        rw [hV] at h2
        cases h2
        exact constRun_good hg i is (.v128 _ :: vs) s' hk h
    · -- ref.null
      rename_i sub imms
      have hF : FOp.ofOther 0xD0 sub imms = none := rfl
      have hV : VOp.ofOther 0xD0 sub imms = none := rfl
      rcases imms with _ | ⟨t, _ | ⟨_, _⟩⟩ <;> simp only [instr, other, hF, hV, bind_ok, pure_ok, unk_ok] at h2
      obtain ⟨ty, h1, rfl⟩ := h2
      unfold refType at h1
      split at h1
      · cases h1; exact constRun_good hg i is (.funcref none :: vs) s' hk h
      · cases h1; exact constRun_good hg i is (.externref none :: vs) s' hk h
      · simp at h1
    · -- ref.func
      rename_i sub imms
      have hF : FOp.ofOther 0xD2 sub imms = none := rfl
      have hV : VOp.ofOther 0xD2 sub imms = none := rfl
      rcases imms with _ | ⟨f, _ | ⟨_, _⟩⟩ <;> simp only [instr, other, hF, hV, bind_ok, pure_ok, unk_ok] at h2
      obtain ⟨_, _, _, _, rfl⟩ := h2
      exact constRun_good hg i is (.funcref (some (i, f)) :: vs) s' hk h
    · split at hk <;> simp only [bind_ok, bad_ok, unk_ok, false_and, exists_false] at hk
    · simp only [bind_ok, bad_ok, false_and, exists_false] at hk

/-- a constant expression that validates has a value of its type -/
theorem constVal_good {c : Ctx} {gs : List Value}
    (hg : ∀ (g : Nat) (t : ValType) (mu : Bool), c.globals[g]? = some (t, mu) → ∃ v, gs[g]? = some v ∧ tyOf v = t) (i : Nat) {t : ValType}
    {is : Instrs} (h : Validate.constExpr c t is = .ok ()) : ∃ v, constVal i gs is = some v ∧ tyOf v = t := by
  simp only [Validate.constExpr, bind_ok, need_ok] at h
  obtain ⟨_, h0, s1, h1, s2, h2, he⟩ := h
  obtain ⟨ws, hw, rfl⟩ := constRun_good hg i is [] s1 h0 h1
  obtain ⟨v, r, rfl, hv, rfl⟩ := pop_of h2
  cases r with
  | nil => exact ⟨v, by simp only [constVal, hw], hv⟩
  | cons => simp [ofStack] at he

theorem seen {c : Ctx} {gs : List Value} (hg : gs.map tyOf = c.globals.toList.map (·.1)) (g : Nat) (t : ValType) (mu : Bool)
    (h : c.globals[g]? = some (t, mu)) : ∃ v, gs[g]? = some v ∧ tyOf v = t := by
  have : (c.globals.toList.map (·.1))[g]? = some t := by
    rw [List.getElem?_map, Array.getElem?_toList, h]; rfl
  exact getElem?_ty hg this

/-- the short cuts of `constExpr` agree with `constVal` -/
theorem constExpr_eq {gs : List Value} {is : Instrs} {v : Value} (h : constVal 0 gs is = some v) : Wasm2Lean.constExpr gs is = v := by
  unfold Wasm2Lean.constExpr
  split
  case h_9 => rw [h]; rfl
  case h_8 g =>
    simp only [constVal, constRun] at h
    cases hg : gs[g]? with
    | none => rw [hg] at h; cases h
    | some w => rw [hg] at h; rw [List.getD_eq_getElem?_getD, hg]; exact Option.some.inj h
  all_goals exact Option.some.inj h

theorem globals_good : ∀ (l : List Global) (c : Ctx) (gs : List Value), gs.map tyOf = c.globals.toList.map (·.1) →
    Validate.globals c l = .ok () →
    (l.foldl (fun gs g => gs ++ [Wasm2Lean.constExpr gs g.init]) gs).map tyOf = c.globals.toList.map (·.1) ++ l.map (·.type)
  | [], c, gs, hg, _ => by simpa using hg
  | g :: l, c, gs, hg, h => by
    simp only [Validate.globals, bind_ok] at h
    obtain ⟨_, h1, h2⟩ := h
    obtain ⟨v, hv, ht⟩ := constVal_good (seen hg) 0 h1
    simp only [List.foldl_cons, constExpr_eq hv]
    rw [globals_good l _ (gs ++ [v]) (by simp [hg, ht]) h2]
    simp

/-- a valid module starts with globals of their declared types -/
theorem initStore_good {m : Module} (hv : validate m = .ok ()) (hs : σ) :
    (m.initStore hs).globals.map tyOf = m.globalTypes := by
  simp only [validate, bind_ok] at hv
  obtain ⟨_, _, _, _, _, _, _, _, h⟩ := hv
  split at h <;> simp only [bind_ok, unk_ok, false_and, exists_false] at h
  obtain ⟨_, hg, _⟩ := h
  have h0 : (m.importedGlobalTypes.map ValType.zero).map tyOf = (baseCtx m).globals.toList.map (·.1) := by
    simp only [baseCtx, importedGlobals, Module.importedGlobalTypes, List.map_filterMap]
    exact filterMap_ext fun i => by cases i.desc <;> simp [tyOf_zero]
  have := globals_good m.globals (baseCtx m) _ h0 hg
  simp only [Module.initStore, Module.globalTypes]
  rw [this, ← h0]
  simp [List.map_map, Function.comp_def, tyOf_zero]

end Sound

open Sound

/-- **A valid module never reaches `invalid`.**  Call any function of a valid module on
    arguments of its parameter types, with globals of their declared types and a host that keeps
    to its types: the outcome is well typed.  In particular it is not `invalid`, and results have
    the result types. -/
theorem validate_sound {m : Module} {I : σ → Prop} {host : Host σ} (hv : validate m = .ok ()) (hh : HostTyped m I host)
    (fuel f : Nat) (ft : FuncType) (args : List Value) (st : Store σ) (hf : m.funcType f = some ft)
    (ha : args.map tyOf = ft.params) (hs : StoreOK m I st) : FGood m I ft.results (invoke host fuel m f args st) := by
  rw [invoke_eq]; exact invokeD_good hv hh fuel f ft args st hf ha hs

/-- a module without imported functions, on a host that leaves the table private, asks nothing of the host -/
theorem HostTyped.closed {m : Module} {host : Host σ} (h0 : m.nImportedFuncs = 0) (hp : host.indirect = none) :
    HostTyped m (fun _ => True) host where
  call := fun f _ _ _ _ _ hf => by omega
  indirect := fun k hk => by rw [hp] at hk; cases hk
  table := fun h => by rw [hp] at h; cases h

/-- the same without a hypothesis on the host, for a module that imports no function -/
theorem validate_sound_closed {m : Module} {host : Host σ} (hv : validate m = .ok ()) (h0 : m.nImportedFuncs = 0)
    (hp : host.indirect = none) (fuel f : Nat) (ft : FuncType) (args : List Value) (st : Store σ)
    (hf : m.funcType f = some ft) (ha : args.map tyOf = ft.params) (hg : st.globals.map tyOf = m.globalTypes) :
    invoke host fuel m f args st ≠ .invalid :=
  (validate_sound hv (HostTyped.closed h0 hp) fuel f ft args st hf ha ⟨hg, trivial⟩).not_invalid

/-- **A valid module that imports no function runs without `invalid` from its initial store**, whatever is
    called: the first call by this theorem, later ones by `validate_sound`, whose conclusion gives its
    hypothesis on the store back. -/
theorem validate_sound_fresh {m : Module} {host : Host σ} (hv : validate m = .ok ()) (h0 : m.nImportedFuncs = 0)
    (hp : host.indirect = none) (hs : σ) (fuel f : Nat) (ft : FuncType) (args : List Value)
    (hf : m.funcType f = some ft) (ha : args.map tyOf = ft.params) :
    FGood m (fun _ => True) ft.results (invoke host fuel m f args (m.initStore hs)) :=
  validate_sound hv (HostTyped.closed h0 hp) fuel f ft args _ hf ha ⟨initStore_good hv hs, trivial⟩

end Wasm2Lean
