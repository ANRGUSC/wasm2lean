/-
  Wasm2Lean.Props — properties that Lean derives from lifted equations without help.

  Nothing here is trusted: definitions of what is observed of an outcome, rewriting
  rules, and tactics.  Every theorem the commands of this file add is checked by the
  kernel like any other.

  A function without loops whose callees have none either is, after its node equations
  and the equations of its callees are substituted into each other, one finite tree:
  tests (`bif`), memory accesses (`optK`), leaves (`.ok`, `.trap`).  `w2l_summary`
  (see `Wasm2Lean.Summary`) computes that tree and adds it as an equation `f.ix`.  The
  properties are observations of the tree, pushed to its leaves:

    FRes.isTrap   does the function trap?            `f.trapsx : isTrap (f …) = <test>`
    FRes.isOof    does it run out of fuel?           `f.oofx   : isOof  (f …) = <test>`
    FRes.obs      what a caller sees of the outcome  `f.obsx   : obs    (f …) = <tree>`

  When the test is `false` the function never traps (never runs out of fuel).  When it is
  not, the equation still holds and says exactly for which inputs it does: that test is
  the residual goal.  Two builds are equivalent when their `obs` trees are equal.
-/
import Wasm2Lean.Summary
import Std.Tactic.BVDecide
namespace Wasm2Lean

variable {σ : Type}

/-! ### observations -/

/-- What a caller sees of an outcome when it does not look at the memory or the globals:
    the kind of outcome, the results, the exit code, and the world (the state of the
    host and the trace of calls made to it). -/
inductive FObs (σ : Type)
  | ok (vals : List Value) (world : World σ)
  | trap (world : World σ)
  | exit (code : BitVec 32) (world : World σ)
  | oof | invalid | unsupported

def FRes.obs : FRes σ → FObs σ
  | .ok vs st => .ok vs st.world
  | .trap st => .trap st.world
  | .exit c st => .exit c st.world
  | .oof => .oof
  | .invalid => .invalid
  | .unsupported => .unsupported

def FRes.isTrap : FRes σ → Bool
  | .trap _ => true
  | _ => false

def FRes.isOof : FRes σ → Bool
  | .oof => true
  | _ => false

/-- the observation of a view (a stack-free summary is stated about `FRes.view`) -/
def FView.obs : FView σ → FObs σ
  | .ok vs _ _ w => .ok vs w
  | .trap w => .trap w
  | .exit c w => .exit c w
  | .oof => .oof
  | .invalid => .invalid
  | .unsupported => .unsupported

def FView.isTrap : FView σ → Bool
  | .trap _ => true
  | _ => false

def FView.isOof : FView σ → Bool
  | .oof => true
  | _ => false

/-- What a caller sees of an outcome when it also looks at the store: the kind of outcome,
    the results or the exit code, the memory outside the range `[lo, hi)` (the dead stack
    frames below the stack pointer), the globals and the world.  Unlike `FRes.view` the
    memory and the globals are kept on a trap and an exit too: a trap leaves the store as it
    is and the embedder can read it.

    Two builds of one program need not have the same globals (an optimiser removes a stack
    pointer that no function uses), so the globals compared are chosen by position: `gsel`
    after a return, `tsel` after a trap or an exit.  The command that states an equivalence
    picks the globals that correspond in the two builds (the same export, or the stack
    pointer) and says which; `tsel` leaves out the stack pointer, because a build that keeps
    a stack frame stops with the frame still allocated and one that keeps none does not. -/
inductive FState (σ : Type)
  | ok (vals : List Value) (mem : MemView) (globals : List Value) (world : World σ)
  | trap (mem : MemView) (globals : List Value) (world : World σ)
  | exit (code : BitVec 32) (mem : MemView) (globals : List Value) (world : World σ)
  | oof | invalid | unsupported

/-- the globals at positions `sel` (a position that does not exist reads as `.i32 0`; the
    commands only name positions that exist) -/
def Value.pick (sel : List Nat) (gs : List Value) : List Value := sel.map fun i => gs.getD i (.i32 0)

def FRes.state (lo hi : Nat) (gsel tsel : List Nat) : FRes σ → FState σ
  | .ok vs st => .ok vs (st.mem.outside lo hi) (Value.pick gsel st.globals) st.world
  | .trap st => .trap (st.mem.outside lo hi) (Value.pick tsel st.globals) st.world
  | .exit c st => .exit c (st.mem.outside lo hi) (Value.pick tsel st.globals) st.world
  | .oof => .oof
  | .invalid => .invalid
  | .unsupported => .unsupported

/-- what a caller sees without the store (`FRes.obs`) is a function of the state -/
def FState.obs : FState σ → FObs σ
  | .ok vs _ _ w => .ok vs w
  | .trap _ _ w => .trap w
  | .exit c _ _ w => .exit c w
  | .oof => .oof
  | .invalid => .invalid
  | .unsupported => .unsupported

theorem FRes.obs_state (lo hi : Nat) (gsel tsel : List Nat) (r : FRes σ) : (r.state lo hi gsel tsel).obs = r.obs := by
  cases r <;> rfl

/-- equal states give equal observations: an equivalence of states is also one of `FRes.obs` -/
theorem FRes.obs_eq_of_state {lo hi : Nat} {gs ts gs' ts' : List Nat} {a b : FRes σ}
    (h : a.state lo hi gs ts = b.state lo hi gs' ts') : a.obs = b.obs := by
  rw [← FRes.obs_state lo hi gs ts a, ← FRes.obs_state lo hi gs' ts' b, h]

theorem FRes.obs_view (lo hi : Nat) (r : FRes σ) : (r.view lo hi).obs = r.obs := by cases r <;> rfl
theorem FRes.isTrap_view (lo hi : Nat) (r : FRes σ) : (r.view lo hi).isTrap = r.isTrap := by cases r <;> rfl
theorem FRes.isOof_view (lo hi : Nat) (r : FRes σ) : (r.view lo hi).isOof = r.isOof := by cases r <;> rfl

/-! ### pushing an observation to the leaves -/

section rules
variable {β : Type}

@[w2l_obs] theorem FRes.obs_ok (vs : List Value) (m : Mem) (gs : List Value) (w : World σ) :
    FRes.obs (.ok vs ⟨m, gs, w⟩) = .ok vs w := rfl
@[w2l_obs] theorem FRes.obs_trap (m : Mem) (gs : List Value) (w : World σ) : FRes.obs (.trap ⟨m, gs, w⟩) = .trap w := rfl
@[w2l_obs] theorem FRes.obs_exit (c : BitVec 32) (m : Mem) (gs : List Value) (w : World σ) :
    FRes.obs (.exit c ⟨m, gs, w⟩) = .exit c w := rfl
@[w2l_obs] theorem FRes.obs_oof : FRes.obs (.oof : FRes σ) = .oof := rfl
@[w2l_obs] theorem FRes.obs_invalid : FRes.obs (.invalid : FRes σ) = .invalid := rfl
@[w2l_obs] theorem FRes.obs_unsupported : FRes.obs (.unsupported : FRes σ) = .unsupported := rfl
@[w2l_obs] theorem FRes.obs_cond (c : Bool) (a b : FRes σ) :
    FRes.obs (bif c then a else b) = bif c then FRes.obs a else FRes.obs b := by cases c <;> rfl
@[w2l_obs] theorem FRes.obs_ite (c : Prop) [Decidable c] (a b : FRes σ) :
    FRes.obs (if c then a else b) = if c then FRes.obs a else FRes.obs b := by by_cases h : c <;> simp [h]
@[w2l_obs] theorem FRes.obs_optK (o : Option β) (f : β → FRes σ) (d : FRes σ) :
    FRes.obs (optK o f d) = optK o (fun v => FRes.obs (f v)) (FRes.obs d) := by cases o <;> rfl

@[w2l_obs] theorem FRes.isTrap_ok (vs : List Value) (st : Store σ) : FRes.isTrap (.ok vs st) = false := rfl
@[w2l_obs] theorem FRes.isTrap_trap (st : Store σ) : FRes.isTrap (.trap st) = true := rfl
@[w2l_obs] theorem FRes.isTrap_exit (c : BitVec 32) (st : Store σ) : FRes.isTrap (.exit c st) = false := rfl
@[w2l_obs] theorem FRes.isTrap_oof : FRes.isTrap (.oof : FRes σ) = false := rfl
@[w2l_obs] theorem FRes.isTrap_invalid : FRes.isTrap (.invalid : FRes σ) = false := rfl
@[w2l_obs] theorem FRes.isTrap_unsupported : FRes.isTrap (.unsupported : FRes σ) = false := rfl
@[w2l_obs] theorem FRes.isTrap_cond (c : Bool) (a b : FRes σ) :
    FRes.isTrap (bif c then a else b) = bif c then FRes.isTrap a else FRes.isTrap b := by cases c <;> rfl
@[w2l_obs] theorem FRes.isTrap_ite (c : Prop) [Decidable c] (a b : FRes σ) :
    FRes.isTrap (if c then a else b) = if c then FRes.isTrap a else FRes.isTrap b := by by_cases h : c <;> simp [h]
@[w2l_obs] theorem FRes.isTrap_optK (o : Option β) (f : β → FRes σ) (d : FRes σ) :
    FRes.isTrap (optK o f d) = optK o (fun v => FRes.isTrap (f v)) (FRes.isTrap d) := by cases o <;> rfl

@[w2l_obs] theorem FRes.isOof_ok (vs : List Value) (st : Store σ) : FRes.isOof (.ok vs st) = false := rfl
@[w2l_obs] theorem FRes.isOof_trap (st : Store σ) : FRes.isOof (.trap st) = false := rfl
@[w2l_obs] theorem FRes.isOof_exit (c : BitVec 32) (st : Store σ) : FRes.isOof (.exit c st) = false := rfl
@[w2l_obs] theorem FRes.isOof_oof : FRes.isOof (.oof : FRes σ) = true := rfl
@[w2l_obs] theorem FRes.isOof_invalid : FRes.isOof (.invalid : FRes σ) = false := rfl
@[w2l_obs] theorem FRes.isOof_unsupported : FRes.isOof (.unsupported : FRes σ) = false := rfl
@[w2l_obs] theorem FRes.isOof_cond (c : Bool) (a b : FRes σ) :
    FRes.isOof (bif c then a else b) = bif c then FRes.isOof a else FRes.isOof b := by cases c <;> rfl
@[w2l_obs] theorem FRes.isOof_ite (c : Prop) [Decidable c] (a b : FRes σ) :
    FRes.isOof (if c then a else b) = if c then FRes.isOof a else FRes.isOof b := by by_cases h : c <;> simp [h]
@[w2l_obs] theorem FRes.isOof_optK (o : Option β) (f : β → FRes σ) (d : FRes σ) :
    FRes.isOof (optK o f d) = optK o (fun v => FRes.isOof (f v)) (FRes.isOof d) := by cases o <;> rfl

/-! the same on views (after a stack-free summary) -/
@[w2l_obs] theorem FView.obs_ok (vs : List Value) (m : MemView) (gs : List Value) (w : World σ) :
    FView.obs (.ok vs m gs w) = .ok vs w := rfl
@[w2l_obs] theorem FView.obs_trap (w : World σ) : FView.obs (.trap w) = .trap w := rfl
@[w2l_obs] theorem FView.obs_exit (c : BitVec 32) (w : World σ) : FView.obs (.exit c w) = .exit c w := rfl
@[w2l_obs] theorem FView.obs_oof : FView.obs (.oof : FView σ) = .oof := rfl
@[w2l_obs] theorem FView.obs_invalid : FView.obs (.invalid : FView σ) = .invalid := rfl
@[w2l_obs] theorem FView.obs_unsupported : FView.obs (.unsupported : FView σ) = .unsupported := rfl
@[w2l_obs] theorem FView.obs_cond (c : Bool) (a b : FView σ) :
    FView.obs (bif c then a else b) = bif c then FView.obs a else FView.obs b := by cases c <;> rfl
@[w2l_obs] theorem FView.obs_ite (c : Prop) [Decidable c] (a b : FView σ) :
    FView.obs (if c then a else b) = if c then FView.obs a else FView.obs b := by by_cases h : c <;> simp [h]
@[w2l_obs] theorem FView.obs_optK (o : Option β) (f : β → FView σ) (d : FView σ) :
    FView.obs (optK o f d) = optK o (fun v => FView.obs (f v)) (FView.obs d) := by cases o <;> rfl

@[w2l_obs] theorem FView.isTrap_ok (vs : List Value) (m : MemView) (gs : List Value) (w : World σ) :
    FView.isTrap (.ok vs m gs w) = false := rfl
@[w2l_obs] theorem FView.isTrap_trap (w : World σ) : FView.isTrap (.trap w) = true := rfl
@[w2l_obs] theorem FView.isTrap_exit (c : BitVec 32) (w : World σ) : FView.isTrap (.exit c w) = false := rfl
@[w2l_obs] theorem FView.isTrap_oof : FView.isTrap (.oof : FView σ) = false := rfl
@[w2l_obs] theorem FView.isTrap_invalid : FView.isTrap (.invalid : FView σ) = false := rfl
@[w2l_obs] theorem FView.isTrap_unsupported : FView.isTrap (.unsupported : FView σ) = false := rfl
@[w2l_obs] theorem FView.isTrap_cond (c : Bool) (a b : FView σ) :
    FView.isTrap (bif c then a else b) = bif c then FView.isTrap a else FView.isTrap b := by cases c <;> rfl
@[w2l_obs] theorem FView.isTrap_ite (c : Prop) [Decidable c] (a b : FView σ) :
    FView.isTrap (if c then a else b) = if c then FView.isTrap a else FView.isTrap b := by by_cases h : c <;> simp [h]
@[w2l_obs] theorem FView.isTrap_optK (o : Option β) (f : β → FView σ) (d : FView σ) :
    FView.isTrap (optK o f d) = optK o (fun v => FView.isTrap (f v)) (FView.isTrap d) := by cases o <;> rfl

/-! a test whose branches agree is no test -/
@[w2l_obs] theorem cond_same {α : Type} (c : Bool) (a : α) : (bif c then a else a) = a := by cases c <;> rfl
@[w2l_obs] theorem ite_same {α : Type} (c : Prop) [Decidable c] (a : α) : (if c then a else a) = a := by
  by_cases h : c <;> simp [h]
@[w2l_obs] theorem optK_same {α : Type} (o : Option β) (a : α) : optK o (fun _ => a) a = a := by cases o <;> rfl
@[w2l_obs] theorem cond_true_false (c : Bool) : (bif c then true else false) = c := by cases c <;> rfl
@[w2l_obs] theorem cond_false_true (c : Bool) : (bif c then false else true) = !c := by cases c <;> rfl
@[w2l_obs] theorem cond_true_left (c b : Bool) : (bif c then true else b) = (c || b) := by cases c <;> rfl
@[w2l_obs] theorem cond_false_left (c b : Bool) : (bif c then false else b) = (!c && b) := by cases c <;> rfl
@[w2l_obs] theorem cond_true_right (c b : Bool) : (bif c then b else true) = (!c || b) := by cases c <;> rfl
@[w2l_obs] theorem cond_false_right (c b : Bool) : (bif c then b else false) = (c && b) := by cases c <;> rfl
attribute [w2l_obs] Bool.or_false Bool.false_or Bool.or_true Bool.true_or Bool.and_true Bool.true_and
  Bool.and_false Bool.false_and Bool.not_true Bool.not_false Bool.not_not

/-! tests on propositions (bounds of memory accesses) as Boolean tests -/
@[w2l_obs] theorem ite_true_false (c : Prop) [Decidable c] : (if c then true else false) = decide c := by
  by_cases h : c <;> simp [h]
@[w2l_obs] theorem ite_false_true (c : Prop) [Decidable c] : (if c then false else true) = !decide c := by
  by_cases h : c <;> simp [h]
@[w2l_obs] theorem ite_true_left (c : Prop) [Decidable c] (b : Bool) : (if c then true else b) = (decide c || b) := by
  by_cases h : c <;> simp [h]
@[w2l_obs] theorem ite_false_left (c : Prop) [Decidable c] (b : Bool) : (if c then false else b) = (!decide c && b) := by
  by_cases h : c <;> simp [h]
@[w2l_obs] theorem ite_true_right (c : Prop) [Decidable c] (b : Bool) : (if c then b else true) = (!decide c || b) := by
  by_cases h : c <;> simp [h]
@[w2l_obs] theorem ite_false_right (c : Prop) [Decidable c] (b : Bool) : (if c then b else false) = (decide c && b) := by
  by_cases h : c <;> simp [h]
/-- an access whose failure is the only way to trap: the test is "the access is out of bounds" -/
@[w2l_obs] theorem optK_false_true (o : Option β) : optK o (fun _ => false) true = o.isNone := by cases o <;> rfl

end rules

/-! ### pushing the state to the leaves -/

theorem FRes.state_ok (lo hi : Nat) (gsel tsel : List Nat) (vs : List Value) (m : Mem) (gs : List Value) (w : World σ) :
    FRes.state lo hi gsel tsel (.ok vs ⟨m, gs, w⟩) = .ok vs (m.outside lo hi) (Value.pick gsel gs) w := rfl
theorem FRes.state_trap (lo hi : Nat) (gsel tsel : List Nat) (m : Mem) (gs : List Value) (w : World σ) :
    FRes.state lo hi gsel tsel (.trap ⟨m, gs, w⟩) = .trap (m.outside lo hi) (Value.pick tsel gs) w := rfl
theorem FRes.state_exit (lo hi : Nat) (gsel tsel : List Nat) (c : BitVec 32) (m : Mem) (gs : List Value) (w : World σ) :
    FRes.state lo hi gsel tsel (.exit c ⟨m, gs, w⟩) = .exit c (m.outside lo hi) (Value.pick tsel gs) w := rfl
theorem FRes.state_oof (lo hi : Nat) (gsel tsel : List Nat) : FRes.state lo hi gsel tsel (.oof : FRes σ) = .oof := rfl
theorem FRes.state_invalid (lo hi : Nat) (gsel tsel : List Nat) :
    FRes.state lo hi gsel tsel (.invalid : FRes σ) = .invalid := rfl
theorem FRes.state_unsupported (lo hi : Nat) (gsel tsel : List Nat) :
    FRes.state lo hi gsel tsel (.unsupported : FRes σ) = .unsupported := rfl
theorem FRes.state_cond (lo hi : Nat) (gsel tsel : List Nat) (c : Bool) (a b : FRes σ) :
    FRes.state lo hi gsel tsel (bif c then a else b) = bif c then FRes.state lo hi gsel tsel a else FRes.state lo hi gsel tsel b := by
  cases c <;> rfl
theorem FRes.state_ite (lo hi : Nat) (gsel tsel : List Nat) (c : Prop) [Decidable c] (a b : FRes σ) :
    FRes.state lo hi gsel tsel (if c then a else b) = if c then FRes.state lo hi gsel tsel a else FRes.state lo hi gsel tsel b := by
  by_cases h : c <;> simp [h]
theorem FRes.state_optK {β : Type} (lo hi : Nat) (gsel tsel : List Nat) (o : Option β) (f : β → FRes σ) (d : FRes σ) :
    FRes.state lo hi gsel tsel (optK o f d) = optK o (fun v => FRes.state lo hi gsel tsel (f v)) (FRes.state lo hi gsel tsel d) := by
  cases o <;> rfl
theorem Value.pick_nil (gs : List Value) : Value.pick [] gs = [] := rfl
theorem Value.pick_cons (i : Nat) (sel : List Nat) (gs : List Value) :
    Value.pick (i :: sel) gs = gs.getD i (.i32 0) :: Value.pick sel gs := rfl

/-! ### equal views of memory, piece by piece -/

theorem MemView.write8_congr {m m' : MemView} {a a' : Nat} {v v' : BitVec 8}
    (hm : m = m') (ha : a = a') (hv : v = v') : m.write8 a v = m'.write8 a' v' := by subst hm ha hv; rfl
theorem MemView.write16_congr {m m' : MemView} {a a' : Nat} {v v' : BitVec 16}
    (hm : m = m') (ha : a = a') (hv : v = v') : m.write16 a v = m'.write16 a' v' := by subst hm ha hv; rfl
theorem MemView.write32_congr {m m' : MemView} {a a' : Nat} {v v' : BitVec 32}
    (hm : m = m') (ha : a = a') (hv : v = v') : m.write32 a v = m'.write32 a' v' := by subst hm ha hv; rfl
theorem MemView.write64_congr {m m' : MemView} {a a' : Nat} {v v' : BitVec 64}
    (hm : m = m') (ha : a = a') (hv : v = v') : m.write64 a v = m'.write64 a' v' := by subst hm ha hv; rfl
theorem MemView.write128_congr {m m' : MemView} {a a' : Nat} {v v' : BitVec 128}
    (hm : m = m') (ha : a = a') (hv : v = v') : m.write128 a v = m'.write128 a' v' := by subst hm ha hv; rfl
theorem MemView.grown_congr {m m' : MemView} {n n' : Nat} (hm : m = m') (hn : n = n') : m.grown n = m'.grown n' := by
  subst hm hn; rfl

/-! ### calls through a table that is known statically

A `call_indirect` through table 0 of a module whose table is static (`Module.staticTable`) and
whose host does not manage tables (`host.indirect = none`, the case of a module on its own)
calls the function the table holds at the index, when its type is the type of the call, and
traps otherwise.  The commands state, per module and per type of call, a lemma that turns
the call into a test of the index against the entries of that type, each a direct call
(`fN …`), so that the summaries of the callees apply. -/

/-- the function that a call of type `ft` through entry `k` of table 0 reaches (`none`: the
    call traps) -/
def lookupT (m : Module) (ft : FuncType) (k : Nat) : Option Nat :=
  match tableLookupImpl m.elems k with
  | some f => if m.funcType f = some ft then some f else none
  | none => none

theorem callIndirectFn_lookupT (env : Env σ) (hp : env.host.indirect = none)
    (hs : env.module.staticTable = true) (ft : FuncType) (i : BitVec 32) (args : List Value) (st : Store σ) :
    callIndirectFn env 0 ft i args st =
      match lookupT env.module ft i.toNat with
      | some f => callFn env f args st
      | none => .trap st := by
  unfold callIndirectFn lookupT
  rw [hp]
  simp only [ne_eq, not_true_eq_false, hs, Bool.true_eq_false, or_self, ite_false, tableLookup_eq]
  cases tableLookupImpl env.module.elems i.toNat with
  | none => rfl
  | some f => by_cases h : env.module.funcType f = some ft <;> simp [h]

/-- one past the last entry that an active element segment of table 0 at a constant offset fills -/
def tableBoundStep (b : Nat) (e : Elem) : Nat :=
  match e.mode with
  | .active 0 (.cons (.i32Const off) .nil) => max b (off.toNat + e.funcs.length)
  | _ => b

def tableBound (elems : List Elem) : Nat := elems.foldl tableBoundStep 0

theorem tableBound_le_foldl (es : List Elem) (b : Nat) : b ≤ es.foldl tableBoundStep b := by
  induction es generalizing b with
  | nil => exact Nat.le_refl _
  | cons e es ih =>
    simp only [List.foldl]
    refine Nat.le_trans ?_ (ih _)
    unfold tableBoundStep
    split <;> omega

theorem tableLookupImpl_foldl_none (n : Nat) (es : List Elem) (b : Nat) (acc : Option Nat)
    (h : es.foldl tableBoundStep b ≤ n) :
    es.foldl (fun acc e =>
      match e.mode with
      | .active 0 (.cons (.i32Const off) .nil) =>
        if off.toNat ≤ n ∧ n < off.toNat + e.funcs.length then
          (match e.funcs[n - off.toNat]? with | some (some f) => some f | _ => none)
        else acc
      | _ => acc) acc = acc := by
  induction es generalizing b acc with
  | nil => rfl
  | cons e es ih =>
    simp only [List.foldl] at h ⊢
    have hb := Nat.le_trans (tableBound_le_foldl es _) h
    rw [ih _ _ h]
    unfold tableBoundStep at hb
    split
    · next off heq =>
      rw [heq] at hb
      simp only at hb
      rw [ite_eq_right (by omega)]
    · rfl

/-- beyond the bound no entry is filled -/
theorem tableLookupImpl_none (elems : List Elem) (n : Nat) (h : tableBound elems ≤ n) :
    tableLookupImpl elems n = none :=
  tableLookupImpl_foldl_none n elems 0 none h

theorem lookupT_none (m : Module) (ft : FuncType) (n : Nat) (h : tableBound m.elems ≤ n) :
    lookupT m ft n = none := by
  unfold lookupT; rw [tableLookupImpl_none _ _ h]

/-- the entries of table 0 for calls of type `ft` are the list `T` (all of them: beyond `T`,
    none), from a check of the first `T.length` entries by evaluation -/
theorem lookupT_table (m : Module) (ft : FuncType) (T : List (Option Nat))
    (hb : tableBound m.elems ≤ T.length)
    (hc : ∀ k, k < T.length → lookupT m ft k = T.getD k none) (k : Nat) :
    lookupT m ft k = T.getD k none := by
  by_cases hk : k < T.length
  · exact hc k hk
  · rw [lookupT_none m ft k (by omega)]
    simp [List.getD, List.getElem?_eq_none (show T.length ≤ k by omega)]

/-! ### the integer primitives as bit-vector operations (for `bv_decide`) -/

attribute [w2l_bv] I32.isZero_eq I64.isZero_eq I32.divSOvf_eq I64.divSOvf_eq
  I32.shl I32.shrU I32.shrS I32.rotl I32.rotr I32.ext8s I32.ext16s I32.ofBool
  I64.shl I64.shrU I64.shrS I64.rotl I64.rotr I64.ext8s I64.ext16s I64.ext32s
  I32.clz I32.ctz I32.popcnt I64.clz I64.ctz I64.popcnt

/-- a `br_table` test as a bit-vector comparison -/
theorem I32.isIdx_bv (v : BitVec 32) (j : Nat) (h : j < 4294967296) : I32.isIdx v j = (v == BitVec.ofNat 32 j) := by
  rw [I32.isIdx_eq, Bool.eq_iff_iff]
  simp only [beq_iff_eq]
  constructor
  · intro e; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, e]; omega
  · intro e; rw [e, BitVec.toNat_ofNat]; omega

/-- the same without a side condition, for `simp`: a discharger would be run on the side
    conditions of every other rule too, and unifying one of those with `_ < 2^32` can send
    `whnf` into a symbolic `toNat` (it did: `bswap` timed out) -/
theorem I32.isIdx_bv' (v : BitVec 32) (j : Nat) :
    I32.isIdx v j = (decide (j < 4294967296) && v == BitVec.ofNat 32 j) := by
  by_cases h : j < 4294967296
  · rw [I32.isIdx_bv v j h]; simp [h]
  · rw [I32.isIdx_eq]; have := v.isLt
    simp only [h, decide_false, Bool.false_and, beq_eq_false_iff_ne, ne_eq]; omega

/-- the remainder as compilers write it when they have the quotient already (`x - x / y * y`);
    SAT solving does not get through a division on its own in useful time -/
theorem I32.sub_udiv_mul (x y : BitVec 32) : x - x / y * y = x % y := by
  apply BitVec.eq_of_toNat_eq
  have h1 : y.toNat * (x.toNat / y.toNat) + x.toNat % y.toNat = x.toNat := Nat.div_add_mod _ _
  have := x.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_udiv, BitVec.toNat_umod]
  rw [Nat.mul_comm (x.toNat / y.toNat) y.toNat]
  generalize y.toNat * (x.toNat / y.toNat) = d at *
  rw [Nat.mod_eq_of_lt (a := d) (by omega)]
  omega
theorem I32.sub_mul_udiv (x y : BitVec 32) : x - y * (x / y) = x % y := by
  rw [BitVec.mul_comm, I32.sub_udiv_mul]
theorem I64.sub_udiv_mul (x y : BitVec 64) : x - x / y * y = x % y := by
  apply BitVec.eq_of_toNat_eq
  have h1 : y.toNat * (x.toNat / y.toNat) + x.toNat % y.toNat = x.toNat := Nat.div_add_mod _ _
  have := x.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_udiv, BitVec.toNat_umod]
  rw [Nat.mul_comm (x.toNat / y.toNat) y.toNat]
  generalize y.toNat * (x.toNat / y.toNat) = d at *
  rw [Nat.mod_eq_of_lt (a := d) (by omega)]
  omega
theorem I64.sub_mul_udiv (x y : BitVec 64) : x - y * (x / y) = x % y := by
  rw [BitVec.mul_comm, I64.sub_udiv_mul]
attribute [w2l_bv] I32.sub_udiv_mul I32.sub_mul_udiv I64.sub_udiv_mul I64.sub_mul_udiv

/-! ### tactics -/

/-- substitute the node equations `eqs` (and the trees of callees) into each other;
    closes a `w2l_summary` goal -/
syntax "w2l_ix " "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| w2l_ix [$eqs,*]) =>
    `(tactic| (simp (config := { failIfUnchanged := false }) only [$eqs,*, w2l_call, ↓reduceIte]; exact Hold.intro _))

/-- `w2l_sf` with the addresses that are literals computed (`(1024#32).toNat + 8` is `1032`):
    closes a `w2l_summary` goal -/
syntax "w2l_sfx " "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| w2l_sfx [$eqs,*]) =>
    `(tactic| (simp (config := { contextual := true, failIfUnchanged := false }) (disch := w2l_dischc) only
                 [$eqs,*, w2l_sf, w2l_call, ↓reduceIte, BitVec.reduceToNat, Nat.reduceAdd]
               exact Hold.intro _))

/-- push an observation through the tree `eqs`; closes a `w2l_summary` goal.  The side
    conditions of a frame-resolved tree (`f.sx`) are discharged as in `w2l_sf`. -/
syntax "w2l_obsx " "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| w2l_obsx [$eqs,*]) =>
    `(tactic| (simp (config := { contextual := true, failIfUnchanged := false }) (disch := w2l_dischc) only [$eqs,*, w2l_obs, ↓reduceIte]
               exact Hold.intro _))

open Lean Elab Tactic Meta in
/-- close `Hold e ?r` when `e` is literally `false`, `true`, `False` or `True` (no unfolding:
    a test that is not a literal is left alone, however long it would take to evaluate) -/
elab "w2l_hold_lit" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  unless t.isAppOfArity ``Hold 3 do throwError "w2l_hold_lit: not a `Hold` goal"
  let a := t.getArg! 1
  unless a.isConstOf ``Bool.false || a.isConstOf ``Bool.true || a.isConstOf ``True || a.isConstOf ``False do
    throwError "w2l_hold_lit: not a literal"
  let prf ← mkAppM ``Hold.intro #[a]
  unless (← isDefEq (← inferType prf) t) do throwError "w2l_hold_lit: mismatch"
  g.assign prf
  replaceMainGoal []

open Lean Elab Tactic Meta in
/-- close `a = b` when the two sides are the same term (no unfolding) -/
elab "w2l_rfl_syn" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let some (_, a, b) := t.eq? | throwError "w2l_rfl_syn: not an equation"
  unless a == b do throwError "w2l_rfl_syn: the sides differ"
  g.assign (← mkEqRefl a)
  replaceMainGoal []

open Lean Elab Tactic Meta in
/-- fails when the goal talks about the size of a memory: such a test is about numbers, not
    bit vectors, and `bv_decide` is not tried on it -/
elab "w2l_bv_only" : tactic => withMainContext do
  let t ← instantiateMVars (← (← getMainGoal).getType)
  if (t.find? fun e => e.isConstOf ``Mem.size || e.isConstOf ``Mem.pages || e.isConstOf ``Mem.maxPages).isSome then
    throwError "w2l_bv_only: the goal mentions the size of a memory"

namespace PropsImpl
open Lean in
/-- a statement about natural numbers: an order or an equation between numbers, or a
    combination of such -/
partial def isNatProp (e : Expr) : Bool :=
  match_expr e with
  | Not p => isNatProp p
  | Or p q => isNatProp p && isNatProp q
  | And p q => isNatProp p && isNatProp q
  | LE.le α _ _ _ => α.isConstOf ``Nat
  | LT.lt α _ _ _ => α.isConstOf ``Nat
  | GE.ge α _ _ _ => α.isConstOf ``Nat
  | GT.gt α _ _ _ => α.isConstOf ``Nat
  | Eq α _ _ => α.isConstOf ``Nat
  | _ => false
end PropsImpl

open Lean Elab Tactic Meta in
/-- drop the hypotheses about numbers (stack pointer in range, separation, bounds of memory
    accesses): `bv_decide` has no use for them -/
elab "w2l_clear_nat" : tactic => withMainContext do
  let g ← getMainGoal
  let mut drop : Array FVarId := #[]
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    if PropsImpl.isNatProp (← instantiateMVars d.type) then drop := drop.push d.fvarId
  replaceMainGoal [← g.tryClearMany drop]

/-- Close `Hold e ?r` for a test `e : Bool`: with `false` when the test is `false` or
    `bv_decide` proves it so (a theorem closed that way carries `bv_decide`'s axiom),
    otherwise with the test itself, which is then the residual. -/
macro "w2l_hold_false" : tactic =>
  `(tactic| first
      | w2l_hold_lit
      | (refine Hold.of_eq (b := false) ?_
         w2l_bv_only
         w2l_clear_nat
         simp (config := { failIfUnchanged := false }) only [w2l_bv]
         bv_decide (config := { timeout := 20 }))
      | exact Hold.intro _)

/-- a test of the tree `eqs` (`FRes.isTrap`, `FRes.isOof`), reduced as far as it goes -/
syntax "w2l_testx " "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| w2l_testx [$eqs,*]) =>
    `(tactic| (simp (config := { contextual := true, failIfUnchanged := false }) (disch := w2l_dischc) only [$eqs,*, w2l_obs, ↓reduceIte]
               w2l_hold_false))

open Lean Elab Tactic Meta in
/-- drop the separation hypotheses (`_ ∨ _`): they served to resolve reads over writes, and
    `omega` splits on every disjunction it is given -/
elab "w2l_clear_sep" : tactic => withMainContext do
  let g ← getMainGoal
  let mut drop : Array FVarId := #[]
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    if (← instantiateMVars d.type).isAppOfArity ``Or 2 then drop := drop.push d.fvarId
  replaceMainGoal [← g.tryClearMany drop]

/-! ### data segments

An optimising compiler turns a dense `switch` into a table in a data segment.  Two builds are
then equal only where that table is still what the module put there.  The statement says so
with `Mem.hasData`; reads at a known address are answered from it. -/

/-- the `n` bytes of the number `v` (least significant first) are in the memory from address
    `off` on: a data segment as the module initialises it, not overwritten since -/
def Mem.hasData (m : Mem) (off n v : Nat) : Prop :=
  ∀ i, i < n → (m.byte (off + i)).toNat = v / 256 ^ i % 256

theorem Mem.hasData.readN {m : Mem} {off n v : Nat} (h : m.hasData off n v) (k a : Nat)
    (h1 : off ≤ a) (h2 : a + k ≤ off + n) : m.readN a k = v / 256 ^ (a - off) % 256 ^ k := by
  induction k generalizing a with
  | zero => simp [Mem.readN, Mem.readLE, Nat.mod_one]
  | succ k ih =>
    have e := h (a - off) (by omega)
    rw [show off + (a - off) = a by omega] at e
    have r := ih (a + 1) (by omega) (by omega)
    rw [show a + 1 - off = a - off + 1 by omega] at r
    simp only [Mem.readN, Mem.readLE, Mem.byte] at *
    rw [e, r, Nat.pow_succ, ← Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm (256 ^ k) 256, Nat.mod_mul]

theorem Mem.hasData.read8 {m : Mem} {off n v : Nat} (h : m.hasData off n v) (a : Nat)
    (hs : (decide (off ≤ a) && decide (a + 1 ≤ off + n)) = true) :
    m.read8 a = BitVec.ofNat 8 (v / 256 ^ (a - off) % 256 ^ 1) := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
  simp only [Mem.read8, h.readN 1 a hs.1 hs.2]
theorem Mem.hasData.read16 {m : Mem} {off n v : Nat} (h : m.hasData off n v) (a : Nat)
    (hs : (decide (off ≤ a) && decide (a + 2 ≤ off + n)) = true) :
    m.read16 a = BitVec.ofNat 16 (v / 256 ^ (a - off) % 256 ^ 2) := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
  simp only [Mem.read16, h.readN 2 a hs.1 hs.2]
theorem Mem.hasData.read32 {m : Mem} {off n v : Nat} (h : m.hasData off n v) (a : Nat)
    (hs : (decide (off ≤ a) && decide (a + 4 ≤ off + n)) = true) :
    m.read32 a = BitVec.ofNat 32 (v / 256 ^ (a - off) % 256 ^ 4) := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
  simp only [Mem.read32, h.readN 4 a hs.1 hs.2]
theorem Mem.hasData.read64 {m : Mem} {off n v : Nat} (h : m.hasData off n v) (a : Nat)
    (hs : (decide (off ≤ a) && decide (a + 8 ≤ off + n)) = true) :
    m.read64 a = BitVec.ofNat 64 (v / 256 ^ (a - off) % 256 ^ 8) := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
  simp only [Mem.read64, h.readN 8 a hs.1 hs.2]
theorem Mem.hasData.read128 {m : Mem} {off n v : Nat} (h : m.hasData off n v) (a : Nat)
    (hs : (decide (off ≤ a) && decide (a + 16 ≤ off + n)) = true) :
    m.read128 a = BitVec.ofNat 128 (v / 256 ^ (a - off) % 256 ^ 16) := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
  simp only [Mem.read128, h.readN 16 a hs.1 hs.2]

theorem I32.isIdx_true_iff (v : BitVec 32) (j : Nat) (h : j < 4294967296) :
    (I32.isIdx v j = true) = (v = BitVec.ofNat 32 j) := by
  rw [I32.isIdx_bv v j h]; simp only [beq_iff_eq]

namespace PropsImpl
open Lean Elab Tactic Meta
/-- the hypotheses `Mem.hasData _ _ _` of the goal -/
def dataHyps : TacticM (Array Ident) := withMainContext do
  let mut out := #[]
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    if (← instantiateMVars d.type).isAppOfArity ``Mem.hasData 4 then out := out.push (mkIdent d.userName)
  return out
end PropsImpl

/-- a comparison with a number, taken: the variable is that number -/
theorem I32.isZero_ofBool_beq_false (v c : BitVec 32) :
    (I32.isZero (I32.ofBool (v == c)) = false) = (v = c) := by
  cases h : (v == c) <;> simp_all [I32.isZero_eq, I32.ofBool]
theorem I32.isZero_ofBool_bne_true (v c : BitVec 32) :
    (I32.isZero (I32.ofBool (v != c)) = true) = (v = c) := by
  cases h : (v == c) <;> simp_all [I32.isZero_eq, I32.ofBool, bne]
theorem I32.isZero_ofBool_isZero_false (v : BitVec 32) :
    (I32.isZero (I32.ofBool (I32.isZero v)) = false) = (v = 0#32) := by
  cases h : (v == 0#32) <;> simp_all [I32.isZero_eq, I32.ofBool]

open Lean Elab Tactic Meta in
/-- `decide`, on a goal without variables only (on `off ≤ a` with a symbolic address `decide`
    would start evaluating the address) -/
elab "w2l_closed_decide" : tactic => withMainContext do
  let t ← instantiateMVars (← (← getMainGoal).getType)
  if t.hasFVar || t.hasMVar then throwError "w2l_closed_decide: the goal has variables"
  evalTactic (← `(tactic| decide))

open Lean Elab Tactic Meta in
/-- fails unless the statement has data segments -/
elab "w2l_has_data" : tactic => do
  if (← PropsImpl.dataHyps).isEmpty then throwError "no data segment among the hypotheses"

open Lean Elab Tactic Meta in
/-- Where the statement has data segments (`Mem.hasData`): a variable that a `br_table` case
    pins to an index is replaced by it, bit-vector terms without variables are evaluated, and
    reads at an address that is then a number are answered from the segments.  Does nothing
    without such a hypothesis. -/
elab "w2l_data" : tactic => do
  let hs ← PropsImpl.dataHyps
  if hs.isEmpty then return
  evalTactic (← `(tactic|
    (simp (config := { failIfUnchanged := false }) (disch := w2l_closed_decide) only [I32.isIdx_true_iff,
       I32.isZero_ofBool_beq_false, I32.isZero_ofBool_bne_true, I32.isZero_ofBool_isZero_false] at *
     all_goals (try subst_vars))))
  let mut lemmas : Array (TSyntax ``Lean.Parser.Tactic.simpLemma) := #[]
  for h in hs do
    lemmas := lemmas.push (← `(Lean.Parser.Tactic.simpLemma| Mem.hasData.read8 $h))
    lemmas := lemmas.push (← `(Lean.Parser.Tactic.simpLemma| Mem.hasData.read16 $h))
    lemmas := lemmas.push (← `(Lean.Parser.Tactic.simpLemma| Mem.hasData.read32 $h))
    lemmas := lemmas.push (← `(Lean.Parser.Tactic.simpLemma| Mem.hasData.read64 $h))
    lemmas := lemmas.push (← `(Lean.Parser.Tactic.simpLemma| Mem.hasData.read128 $h))
  evalTactic (← `(tactic|
    all_goals (simp (config := { failIfUnchanged := false }) (disch := w2l_closed_decide) only
      [w2l_bv, $lemmas,*, Nat.reducePow, Nat.reduceDiv,
       BitVec.reduceAdd, BitVec.reduceSub, BitVec.reduceMul, BitVec.reduceAnd, BitVec.reduceOr, BitVec.reduceXOr,
       BitVec.reduceHShiftLeft, BitVec.reduceHShiftLeft', BitVec.reduceHShiftRight, BitVec.reduceHShiftRight',
       BitVec.sshiftRight_eq', BitVec.reduceSShiftRight, BitVec.reduceMod, BitVec.reduceDiv,
       BitVec.reduceToNat, BitVec.reduceOfNat, BitVec.reduceULT, BitVec.reduceULE, BitVec.reduceSLT, BitVec.reduceSLE,
       BitVec.reduceEq, BitVec.reduceNe, BitVec.reduceBEq, BitVec.reduceSetWidth, BitVec.reduceSignExtend,
       Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul, Nat.reduceMod, Nat.reduceLeDiff, Nat.reduceLT,
       Bool.cond_true, Bool.cond_false, ite_true, ite_false, Bool.not_true, Bool.not_false,
       decide_true, decide_false, Bool.true_and, Bool.and_true, reduceCtorEq] at *)))

/-- the hypotheses of the case contradict each other once sums and products are written in one
    order: the two builds computed one address as `1024 + x` and as `x + 1024`, and the case
    analysis took the two bounds tests as different tests -/
macro "w2l_contra_comm" : tactic =>
  `(tactic| (exfalso
             w2l_clear_sep
             simp (config := { failIfUnchanged := false }) only [BitVec.add_comm, BitVec.mul_comm] at *
             first | contradiction | omega))

/-- two leaves of observation trees are equal: the same term, or the hypotheses of the case
    contradict each other (numbers: `omega`; bit vectors: `bv_decide`), or the values are
    equal as bit vectors (`bv_decide`) -/
macro "w2l_equiv_leaf0" : tactic =>
  `(tactic| first
      | w2l_rfl_syn
      | contradiction
      | (exfalso; w2l_clear_sep; omega)
      | w2l_contra_comm
      | (simp (config := { failIfUnchanged := false }) only [FObs.ok.injEq, FObs.trap.injEq, FObs.exit.injEq,
           List.cons.injEq, Value.i32.injEq, Value.i64.injEq, Value.f32.injEq, Value.f64.injEq, Value.v128.injEq,
           and_true, true_and, reduceCtorEq] at *
         w2l_clear_nat
         simp (config := { failIfUnchanged := false }) only [w2l_bv, I32.isIdx_bv', Nat.reduceLT, decide_true, Bool.true_and] at *
         -- `with_reducible`: a plain `rfl` on two different bit-vector terms starts evaluating them
         all_goals (first
           | with_reducible rfl
           | (simp (config := { failIfUnchanged := false }) only [BitVec.mul_comm, BitVec.add_comm, BitVec.xor_comm] at *
              -- the same operations in another order are closed here: no SAT solving, no extra axiom
              all_goals (first | with_reducible rfl | bv_decide (config := { timeout := 20 })))))
      | (exfalso
         w2l_clear_nat
         simp (config := { failIfUnchanged := false }) only [w2l_bv, I32.isIdx_bv', Nat.reduceLT, decide_true, Bool.true_and] at *
         bv_decide (config := { timeout := 20 })))

/-- the same, with the data segments of the statement when it has any (see `w2l_data`) -/
macro "w2l_equiv_leaf" : tactic =>
  `(tactic| first
      | w2l_rfl_syn
      | contradiction
      | (exfalso; w2l_clear_sep; omega)
      | w2l_equiv_leaf0
      | (w2l_has_data
         w2l_data
         all_goals w2l_equiv_leaf0))

/-- an equation between two parts of two states (results, memory, globals, world) -/
syntax "w2l_part_eq" : tactic

namespace PropsImpl
open Lean Elab Tactic Meta
/-- the congruence rule for two views of memory built by the same operation -/
def mvCongr : List (Name × Name) :=
  [(`Wasm2Lean.MemView.write8, ``MemView.write8_congr), (`Wasm2Lean.MemView.write16, ``MemView.write16_congr),
   (`Wasm2Lean.MemView.write32, ``MemView.write32_congr), (`Wasm2Lean.MemView.write64, ``MemView.write64_congr),
   (`Wasm2Lean.MemView.write128, ``MemView.write128_congr),
   (`Wasm2Lean.MemView.grown, ``MemView.grown_congr)]
end PropsImpl

open Lean Elab Tactic Meta in
/-- an equation between two views of memory: the same writes, piece by piece (the same
    address as numbers, the same value as bit vectors), on the same view.  Fails at once when
    the two sides are not built by the same operation (no unfolding). -/
partial def PropsImpl.mvEq (g : MVarId) : TacticM Unit := g.withContext do
  let t ← instantiateMVars (← g.getType)
  let some (_, a, b) := t.eq? | throwError "w2l_mv_eq: not an equation"
  if a == b then
    g.assign (← mkEqRefl a)
    return
  let (some fa, some fb) := (a.getAppFn.constName?, b.getAppFn.constName?) | throwError "w2l_mv_eq: not two operations"
  unless fa == fb do throwError "w2l_mv_eq: different operations {fa}, {fb}"
  let some (_, rule) := PropsImpl.mvCongr.find? (·.1 == fa) | throwError "w2l_mv_eq: not a write: {fa}"
  let subs ← g.apply (← mkConstWithFreshMVarLevels rule)
  match subs with
  | m :: rest =>
    PropsImpl.mvEq m
    for r in rest do
      setGoals [r]
      evalTactic (← `(tactic| w2l_part_eq))
      unless (← getGoals).isEmpty do throwError "w2l_mv_eq: a part is left"
  | [] => pure ()

open Lean Elab Tactic Meta in
elab "w2l_mv_eq" : tactic => do
  PropsImpl.mvEq (← getMainGoal)
  setGoals []

macro_rules
  | `(tactic| w2l_part_eq) =>
    `(tactic| first
      | w2l_rfl_syn
      | w2l_mv_eq
      | omega
      | (w2l_clear_nat
         simp (config := { failIfUnchanged := false }) only [w2l_bv, I32.isIdx_bv', Nat.reduceLT, decide_true, Bool.true_and] at *
         all_goals (first
           | with_reducible rfl
           | (simp (config := { failIfUnchanged := false }) only [BitVec.mul_comm, BitVec.add_comm, BitVec.xor_comm] at *
              all_goals (first | with_reducible rfl | bv_decide (config := { timeout := 20 }))))))

/-- two leaves of state trees are equal: the same term, contradicting hypotheses, or the same
    constructor with equal parts (`w2l_part_eq`) -/
macro "w2l_state_leaf0" : tactic =>
  `(tactic| first
      | w2l_rfl_syn
      | contradiction
      | (exfalso; w2l_clear_sep; omega)
      | w2l_contra_comm
      | (simp (config := { failIfUnchanged := false }) only [FState.ok.injEq, FState.trap.injEq, FState.exit.injEq,
           List.cons.injEq, Value.i32.injEq, Value.i64.injEq, Value.f32.injEq, Value.f64.injEq, Value.v128.injEq,
           and_true, true_and, reduceCtorEq]
         repeat (refine And.intro ?_ ?_)
         all_goals w2l_part_eq)
      | (exfalso
         w2l_clear_nat
         simp (config := { failIfUnchanged := false }) only [w2l_bv, I32.isIdx_bv', Nat.reduceLT, decide_true, Bool.true_and] at *
         bv_decide (config := { timeout := 20 })))

/-- the same, with the data segments of the statement when it has any (see `w2l_data`) -/
macro "w2l_state_leaf" : tactic =>
  `(tactic| first
      | w2l_state_leaf0
      | (w2l_has_data
         w2l_data
         all_goals w2l_state_leaf0))

namespace PropsImpl
open Lean Elab Tactic Meta

/-- the test at the head of a tree: `bif c then _ else _` (true: a Boolean) or
    `if p then _ else _` (false: a proposition) -/
def headTest? (e : Expr) : Option (Expr × Bool) :=
  let e := e.consumeMData
  if e.isAppOfArity ``cond 4 then some (e.getArg! 1, true)
  else if e.isAppOfArity ``ite 5 then some (e.getArg! 1, false)
  else none

/-- Case analysis on the tests of the two trees of a goal `a = b`, outermost first.  In each
    case the test is rewritten on both sides, so a test the two trees share is decided once.
    `budget` bounds the number of leaves. -/
partial def treeCases (g : MVarId) (depth : Nat) (budget : IO.Ref Nat) (leaf : MVarId → TacticM Unit) :
    TacticM Unit := g.withContext do
  let t := (← instantiateMVars (← g.getType)).cleanupAnnotations
  let test := match t.eq? with
    | some (_, a, b) => (headTest? a).orElse fun _ => headTest? b
    | none => none
  match test with
  | none =>
    if (← budget.get) == 0 then throwError "w2l_equiv_cases: too many cases"
    budget.modify (· - 1)
    setGoals [g]
    try
      leaf g
    catch ex =>
      let pp ← ppGoal g
      let heads := match t.eq? with
        | some (_, a, b) => s!" (heads: {a.getAppFn.constName?}/{a.getAppNumArgs}, {b.getAppFn.constName?}/{b.getAppNumArgs})"
        | none => s!" (not an equation: {t.ctorName})"
      SummaryImpl.noteLog.modify (·.push s!"this case was not closed{heads}:\n{pp.pretty 100}")
      throw ex
  | some (c, isBool) =>
    let hn := Name.mkSimple s!"w2l_c{depth}"
    let h := mkIdent hn
    let p ← if isBool then mkEq c (mkConst ``Bool.true) else pure c
    let (pos, neg) ← g.byCases p hn
    for (sub, positive) in [(pos.mvarId, true), (neg.mvarId, false)] do
      setGoals [sub]
      if isBool && !positive then
        evalTactic (← `(tactic| replace $h:ident := Bool.eq_false_of_ne_true $h))
      evalTactic (← `(tactic| simp (config := { failIfUnchanged := false }) only
        [$h:ident, ↓reduceIte, ite_true, ite_false, Bool.cond_true, Bool.cond_false]))
      for g' in (← getGoals) do treeCases g' (depth + 1) budget leaf

/-- the function a term `FRes.isTrap (h …)` is about -/
def trapHead? (e : Expr) : Option Name :=
  let e := e.consumeMData
  if e.isAppOfArity ``FRes.isTrap 2 then e.appArg!.consumeMData.getAppFn.constName? else none

/-- A leaf of a trap test `… = false` in a function with loops:
    `false`: nothing to do;  `true`: the hypotheses of the case must contradict each other;
    `FRes.isTrap (h …)`, `h` a loop header: by the lemma about `h` among `lemmas` (the
    induction hypothesis, or the lemma of a later loop), whose premise, the invariant at the
    new arguments, is shown from the hypotheses of the case by bit-vector reasoning. -/
def loopLeaf (lemmas : Array Term) (defs : Array Ident) (g : MVarId) : TacticM Unit := g.withContext do
  let t := (← instantiateMVars (← g.getType)).cleanupAnnotations
  let some (_, a, _) := t.eq? | throwError "w2l_loop_cases: not an equation"
  setGoals [g]
  if a.isConstOf ``Bool.false then
    evalTactic (← `(tactic| rfl))
  else if a.isConstOf ``Bool.true then
    evalTactic (← `(tactic| first
      | contradiction
      | (exfalso; w2l_clear_sep; omega)
      | (exfalso
         w2l_clear_nat
         simp (config := { failIfUnchanged := false }) only [w2l_bv, I32.isIdx_bv', Nat.reduceLT, decide_true, Bool.true_and] at *
         bv_decide (config := { timeout := 20 }))))
  else
    let some h := trapHead? a | throwError "w2l_loop_cases: a leaf that is neither a literal nor a loop"
    for l in lemmas do
      let ty ← instantiateMVars (← inferType (← Term.elabTerm l none))
      let (_, _, concl) ← forallMetaTelescope ty
      let some (_, lhs, _) := concl.cleanupAnnotations.eq? | continue
      unless trapHead? lhs == some h do continue
      evalTactic (← `(tactic| apply $l))
      for g' in (← getGoals) do
        setGoals [g']
        for d in defs do
          unless (← getGoals).isEmpty do     -- an invariant that is `false` closes its premise here
            evalTactic (← `(tactic| simp (config := { failIfUnchanged := false }) only [$d:ident] at *))
        unless (← getGoals).isEmpty do
          evalTactic (← `(tactic| first
            | rfl
            | assumption
            | (w2l_clear_nat
               simp (config := { failIfUnchanged := false }) only [w2l_bv, I32.isIdx_bv', Nat.reduceLT, decide_true, Bool.true_and] at *
               bv_decide (config := { timeout := 20 }))))
      setGoals []
      return
    throwError "w2l_loop_cases: no lemma about {h}"

end PropsImpl

open Lean Elab Tactic in
/-- Two observation trees are equal: by case analysis on the tests of both (outermost first,
    a shared test once), then at each pair of leaves the same term, contradicting hypotheses, or
    equal bit vectors (`bv_decide`, which adds its own axioms: a theorem closed this way is
    not kernel-only).  A case that is not closed is noted for `w2l_summary`. -/
elab "w2l_equiv_cases" : tactic => do
  let budget ← IO.mkRef 2048
  PropsImpl.treeCases (← getMainGoal) 0 budget fun g => do
    setGoals [g]
    evalTactic (← `(tactic| w2l_equiv_leaf))
  setGoals []

open Lean Elab Tactic in
/-- Two state trees are equal: as `w2l_equiv_cases`, with `w2l_state_leaf` at the leaves -/
elab "w2l_state_cases" : tactic => do
  let budget ← IO.mkRef 2048
  PropsImpl.treeCases (← getMainGoal) 0 budget fun g => do
    setGoals [g]
    evalTactic (← `(tactic| w2l_state_leaf))
  setGoals []

/-- A trap test `tree = false` of a function with loops, the observation already pushed to the
    leaves (`w2l_trap_tree`): case analysis on the tests, then each leaf by
    `PropsImpl.loopLeaf`.  `lemmas`: the facts about loop headers; `defs`: the definitions of
    the invariants, unfolded where a premise has to be shown. -/
syntax "w2l_loop_cases " "[" term,* "]" " [" ident,* "]" : tactic
open Lean Elab Tactic in
elab_rules : tactic
  | `(tactic| w2l_loop_cases [$ls,*] [$ds,*]) => do
    let budget ← IO.mkRef 2048
    PropsImpl.treeCases (← getMainGoal) 0 budget (PropsImpl.loopLeaf ls.getElems ds.getElems)
    setGoals []

/-- inline the node equations `eqs` and push `FRes.isTrap` to the leaves, keeping the tree (no
    Boolean simplification: the cases are needed one by one) -/
syntax "w2l_trap_tree " "[" Lean.Parser.Tactic.simpLemma,* "]" (" at " ident)? : tactic
macro_rules
  | `(tactic| w2l_trap_tree [$eqs,*]) =>
    `(tactic| simp (config := { contextual := true, failIfUnchanged := false }) (disch := w2l_dischc) only
        [$eqs,*, w2l_sf, w2l_call, ↓reduceIte, BitVec.reduceToNat, Nat.reduceAdd,
         FRes.isTrap_ok, FRes.isTrap_trap, FRes.isTrap_exit, FRes.isTrap_oof, FRes.isTrap_invalid,
         FRes.isTrap_unsupported, FRes.isTrap_cond, FRes.isTrap_ite, FRes.isTrap_optK])

/-- the trap test of one iteration of a loop, reduced as far as it goes: `eqs` are the step
    equation of the header, the equations of the nodes without loops, and the assumptions that
    no call of a loop header traps -/
syntax "w2l_looptest " "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| w2l_looptest [$eqs,*]) =>
    `(tactic| (simp (config := { contextual := true, failIfUnchanged := false }) (disch := w2l_dischc) only
                 [$eqs,*, w2l_sf, w2l_call, w2l_obs, ↓reduceIte, BitVec.reduceToNat, Nat.reduceAdd]
               w2l_hold_false))

/-- Close `Hold (a = b) ?r` for two observation trees: with `True` when they are the same
    tree or `w2l_equiv_cases` proves them equal, otherwise with what is left (the residual). -/
macro "w2l_hold_true" : tactic =>
  `(tactic| first
      | w2l_hold_lit
      | (refine Hold.of_eq (b := True) (eq_true ?_)
         first | w2l_rfl_syn | w2l_equiv_cases)
      | exact Hold.intro _)

/-- equality of two observations, each rewritten by its tree in `eqs` -/
syntax "w2l_eqx " "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| w2l_eqx [$eqs,*]) =>
    `(tactic| (simp (config := { contextual := true, failIfUnchanged := false }) (disch := w2l_dischc) only [$eqs,*, ↓reduceIte]
               w2l_hold_true))

/-- Close `Hold (a = b) ?r` for two state trees, as `w2l_hold_true` -/
macro "w2l_hold_state" : tactic =>
  `(tactic| first
      | w2l_hold_lit
      | (refine Hold.of_eq (b := True) (eq_true ?_)
         first | w2l_rfl_syn | w2l_state_cases)
      | exact Hold.intro _)

open Lean Meta Elab Command in
/-- Project a checked whole-state equality to an observation equality. The
    generated theorem quantifies exactly the source theorem's binders, including
    all retained assumptions. A residual state proof produces no projection. -/
elab "w2l_project_obs " source:ident " as " target:ident : command => do
  let ns ← getCurrNamespace
  let holds := ns ++ source.getId ++ `holds
  let name := ns ++ target.getId
  if !(← getEnv).contains holds then return
  runTermElabM fun _ => do
    let prf := mkConst holds
    forallTelescope (← inferType prf) fun args _ => do
      let obsPrf ← instantiateMVars (← mkAppM ``FRes.obs_eq_of_state #[mkAppN prf args])
      let ty ← instantiateMVars (← mkForallFVars args (← inferType obsPrf))
      let val ← instantiateMVars (← mkLambdaFVars args obsPrf)
      addDecl (.thmDecl {name := name, levelParams := [], type := ty, value := val})
  elabCommand (← `(command| #print axioms $(mkIdent name)))

/-- equality of two states (`FRes.state lo hi gsel tsel`), each function rewritten by its tree in `eqs`
    (the frame-resolved trees `f.sx`); the view drops the writes into the dead range -/
syntax "w2l_eqs " "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| w2l_eqs [$eqs,*]) =>
    `(tactic| (simp (config := { contextual := true, failIfUnchanged := false, maxSteps := w2l_steps }) (disch := w2l_dischc) only
                 [$eqs,*, w2l_view, FRes.state_ok, FRes.state_trap, FRes.state_exit, FRes.state_oof,
                  FRes.state_invalid, FRes.state_unsupported, FRes.state_cond, FRes.state_ite, FRes.state_optK,
                  Value.pick_nil, Value.pick_cons, List.getD_cons_zero, List.getD_cons_succ, ↓reduceIte]
               w2l_hold_state))

end Wasm2Lean
