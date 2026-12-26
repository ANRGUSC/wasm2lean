/-
  Wasm2Lean.Sim.Machine — a small-step machine for the reference semantics.

  `invoke` is structured and carries fuel. To compare two builds whose loops have a different
  shape it is easier to run both one step at a time. The state of the machine is the code that
  is left, the enclosing blocks, the locals and the callers. There is no fuel in it.

  `invoke_run`: when an invocation finishes (its result is not `oof`), the machine reaches the
  same result. Nothing here is trusted.
-/
import Wasm2Lean.Direct
import Wasm2Lean.Summary
set_option linter.deprecated false
namespace Wasm2Lean
namespace Sim

variable {σ : Type}

/-- An enclosing block: what is below its operands and what follows it. -/
inductive Ctl
  | blk (n : Nat) (below : List Value) (rest : Instrs)
  | lp (np nr : Nat) (below : List Value) (body rest : Instrs)

structure Fr where
  code : Instrs
  stack : List Value
  ctls : List Ctl
  locals : List Value
  /-- result types -/
  rts : List ValType

structure St (σ : Type) where
  fr : Fr
  /-- the frames that wait for this one -/
  up : List Fr
  store : Store σ

inductive Out (σ : Type)
  | next (s : St σ)
  | done (r : FRes σ)

/-- Hand the result of the running function to the frame that waits for it. -/
def resume (gts : List ValType) (r : FRes σ) (rts : List ValType) : List Fr → Out σ
  | [] => .done r
  | c :: up =>
    match r with
    | .ok vs st =>
      match decodeTuple rts vs, decodeTuple gts st.globals with
      | some a, some b =>
        .next ⟨{ c with stack := (encodeTuple rts a).reverse ++ c.stack }, up,
               ⟨st.mem, encodeTuple gts b, st.world⟩⟩
      | _, _ => .done .invalid
    | r => .done r

/-- `br l` with operands `stk` -/
def branch (gts : List ValType) (stk locals : List Value) (st : Store σ) (rts : List ValType) (up : List Fr) :
    Nat → List Ctl → Out σ
  | 0, [] => resume gts (.ok ((stk.take rts.length).reverse) st) rts up
  | _+1, [] => .done .invalid
  | 0, .blk n below rest :: cs => .next ⟨⟨rest, stk.take n ++ below, cs, locals, rts⟩, up, st⟩
  | 0, .lp np nr below body rest :: cs =>
    .next ⟨⟨body, stk.take np, .lp np nr below body rest :: cs, locals, rts⟩, up, st⟩
  | l+1, _ :: cs => branch gts stk locals st rts up l cs

/-- What the machine does after a piece of code ended with `r`, before code `is`. -/
def after (gts : List ValType) (is : Instrs) (cs : List Ctl) (rts : List ValType) (up : List Fr) : Res σ → Out σ
  | .ok c => .next ⟨⟨is, c.stack, cs, c.locals, rts⟩, up, c.store⟩
  | .br l c => branch gts c.stack c.locals c.store rts up l cs
  | .ret c => resume gts (.ok ((c.stack.take rts.length).reverse) c.store) rts up
  | .trap st => .done (.trap st)
  | .exit x st => .done (.exit x st)
  | .oof => .done .oof
  | .invalid => .done .invalid
  | .unsupported => .done .unsupported

/-- The end of a sequence: leave the innermost block, or return. -/
def fall (gts : List ValType) (stk locals : List Value) (st : Store σ) (rts : List ValType) (up : List Fr) :
    List Ctl → Out σ
  | [] => resume gts (.ok ((stk.take rts.length).reverse) st) rts up
  | .blk n below rest :: cs => .next ⟨⟨rest, stk.take n ++ below, cs, locals, rts⟩, up, st⟩
  | .lp _ nr below _ rest :: cs => .next ⟨⟨rest, stk.take nr ++ below, cs, locals, rts⟩, up, st⟩

/-- Enter function `f` of the module on the arguments on top of `stk`. -/
def enter (m : Module) (f : Nat) (is : Instrs) (stk : List Value) (cs : List Ctl) (locals : List Value)
    (rts : List ValType) (up : List Fr) (st : Store σ) : Out σ :=
  match m.funcs[f - m.nImportedFuncs]?, m.funcType f with
  | some fn, some ft =>
    .next ⟨⟨fn.body, [], [], (stk.take ft.params.length).reverse ++ fn.locals.map ValType.zero, ft.results⟩,
           ⟨is, stk.drop ft.params.length, cs, locals, rts⟩ :: up, st⟩
  | _, _ => .done .invalid

/-- the environment for instructions that call nothing in the module -/
def idle (m : Module) (host : Host σ) : Env σ := ⟨m, fun _ _ _ => .oof, host, 0⟩

/-- One step. -/
def mstep (m : Module) (host : Host σ) (s : St σ) : Out σ :=
  match s with
  | ⟨⟨.nil, stk, cs, ls, rts⟩, up, st⟩ => fall m.globalTypes stk ls st rts up cs
  | ⟨⟨.cons i is, stk, cs, ls, rts⟩, up, st⟩ =>
    match i with
    | .block bt b =>
      .next ⟨⟨b, stk.take (m.blockParams bt), .blk (m.blockResults bt) (stk.drop (m.blockParams bt)) is :: cs,
              ls, rts⟩, up, st⟩
    | .loop bt b =>
      .next ⟨⟨b, stk.take (m.blockParams bt),
              .lp (m.blockParams bt) (m.blockResults bt) (stk.drop (m.blockParams bt)) b is :: cs, ls, rts⟩, up, st⟩
    | .ite bt t e =>
      match stk with
      | .i32 v :: stk =>
        .next ⟨⟨bif I32.isZero v then e else t, stk.take (m.blockParams bt),
                .blk (m.blockResults bt) (stk.drop (m.blockParams bt)) is :: cs, ls, rts⟩, up, st⟩
      | _ => .done .invalid
    | .call f =>
      if f < m.nImportedFuncs then
        after m.globalTypes is cs rts up (step (.call f) (idle m host) ⟨stk, ls, st⟩)
      else enter m f is stk cs ls rts up st
    | .callIndirect ty tb =>
      match host.indirect with
      | some _ => after m.globalTypes is cs rts up (step (.callIndirect ty tb) (idle m host) ⟨stk, ls, st⟩)
      | none =>
        match m.types[ty]?, stk with
        | some ft, .i32 i :: stk =>
          if tb ≠ 0 ∨ m.staticTable = false then .done .unsupported else
          match tableLookup m.elems i.toNat with
          | none => .done (.trap st)
          | some f =>
            if m.funcType f = some ft then
              if f < m.nImportedFuncs then
                after m.globalTypes is cs rts up (step (.call f) (idle m host) ⟨stk, ls, st⟩)
              else enter m f is stk cs ls rts up st
            else .done (.trap st)
        | _, _ => .done .invalid
    | i => after m.globalTypes is cs rts up (step i (idle m host) ⟨stk, ls, st⟩)

def run (m : Module) (host : Host σ) : Nat → Out σ → Option (FRes σ)
  | _, .done r => some r
  | 0, .next _ => none
  | n+1, .next s => run m host n (mstep m host s)

/-- The machine ends with `r` from `o`. -/
def Ends (m : Module) (host : Host σ) (o : Out σ) (r : FRes σ) : Prop := ∃ n, run m host n o = some r

theorem Ends.step {m : Module} {host : Host σ} {s : St σ} {r : FRes σ}
    (h : Ends m host (mstep m host s) r) : Ends m host (.next s) r := by
  obtain ⟨n, h⟩ := h
  exact ⟨n+1, h⟩

theorem run_mono (m : Module) (host : Host σ) : ∀ n k o r, run m host n o = some r → run m host (n+k) o = some r
  | 0, k, .done _, _, h => by cases k <;> exact h
  | _+1, k, .done _, _, h => by rw [Nat.add_right_comm]; exact h
  | 0, _, .next _, _, h => by simp [run] at h
  | n+1, k, .next s, r, h => by
    rw [Nat.add_right_comm]
    exact run_mono m host n k _ r h

theorem Ends.unique {m : Module} {host : Host σ} {o : Out σ} {r r' : FRes σ}
    (h : Ends m host o r) (h' : Ends m host o r') : r = r' := by
  obtain ⟨n, h⟩ := h
  obtain ⟨k, h'⟩ := h'
  have a := run_mono m host n k o r h
  have b := run_mono m host k n o r' h'
  rw [Nat.add_comm] at b
  rw [a] at b
  exact Option.some.inj b

/-- the state in which an invocation of defined function `f` starts -/
def start (fn : Func) (rts : List ValType) (args : List Value) (st : Store σ) : St σ :=
  ⟨⟨fn.body, [], [], args ++ fn.locals.map ValType.zero, rts⟩, [], st⟩

/-! ### every finished invocation is a run of the machine -/

section
variable (m : Module) (host : Host σ) (fuel : Nat)
local notation "E" => (Env.mk m (invokeD host fuel m) host fuel)
local notation "gts" => (Module.globalTypes m)

theorem fall_eq (stk ls : List Value) (st : Store σ) (rts : List ValType) (up : List Fr) (cs : List Ctl) :
    mstep m host ⟨⟨.nil, stk, cs, ls, rts⟩, up, st⟩ = fall gts stk ls st rts up cs := rfl

/-- calls of the module's own functions, one level of fuel down -/
def CallOK : Prop :=
  ∀ f args st ft fn, ¬ f < m.nImportedFuncs → m.funcType f = some ft → m.funcs[f - m.nImportedFuncs]? = some fn →
    invokeD host fuel m f args st ≠ .oof → ∀ up r,
    Ends m host (resume gts (invokeD host fuel m f args st) ft.results up) r →
    Ends m host (.next ⟨⟨fn.body, [], [], args ++ fn.locals.map ValType.zero, ft.results⟩, up, st⟩) r

/-- `after` a block is `after` its body inside the block -/
theorem after_block (n : Nat) (below : List Value) (is : Instrs) (cs : List Ctl) (rts : List ValType)
    (up : List Fr) (q : Res σ) (r : FRes σ)
    (h : Ends m host (after gts is cs rts up (blockR n below q)) r) :
    Ends m host (after gts .nil (.blk n below is :: cs) rts up q) r := by
  cases q with
  | ok c => exact Ends.step h
  | br l c => cases l <;> exact h
  | _ => exact h

theorem loop_ok (body : Instrs) (np nr : Nat) (below : List Value) (is : Instrs) (cs : List Ctl)
    (rts : List ValType) (up : List Fr)
    (ih : ∀ c cs' r, exec body E c ≠ .oof → Ends m host (after gts .nil cs' rts up (exec body E c)) r →
      Ends m host (.next ⟨⟨body, c.stack, cs', c.locals, rts⟩, up, c.store⟩) r) :
    ∀ f c r, loopD (fun c' => exec body E c') np nr below f c ≠ .oof →
      Ends m host (after gts is cs rts up (loopD (fun c' => exec body E c') np nr below f c)) r →
      Ends m host (.next ⟨⟨body, c.stack, .lp np nr below body is :: cs, c.locals, rts⟩, up, c.store⟩) r := by
  intro f
  induction f with
  | zero => intro c r hn _; exact absurd rfl hn
  | succ f hf =>
    intro c r hn h
    simp only [loopD] at hn h
    apply ih
    · intro he; rw [he] at hn; exact hn rfl
    · cases hb : exec body E c with
      | ok c' => rw [hb] at h; exact Ends.step h
      | br l c' =>
        rw [hb] at h hn
        cases l with
        | zero => exact hf _ r hn h
        | succ l => exact h
      | _ => rw [hb] at h; exact h

theorem call_ok (hc : CallOK m host fuel) (f : Nat) (c : Config σ) (is : Instrs) (cs : List Ctl)
    (rts : List ValType) (up : List Fr) (r : FRes σ) (hf : ¬ f < m.nImportedFuncs) (ft : FuncType)
    (hft : m.funcType f = some ft)
    (hn : callD E ft (callFnD E f) c.stack c.locals c.store ≠ .oof)
    (h : Ends m host (after gts is cs rts up (callD E ft (callFnD E f) c.stack c.locals c.store)) r) :
    Ends m host (enter m f is c.stack cs c.locals rts up c.store) r := by
  simp only [callD_eq, callFnD, hf, ↓reduceIte] at hn h
  unfold enter
  cases hfn : m.funcs[f - m.nImportedFuncs]? with
  | none =>
    exfalso
    have : m.funcType f = none := by
      have hi : m.importedFuncTypes[f]? = none := by
        apply List.getElem?_eq_none
        simpa [Module.nImportedFuncs] using hf
      simp [Module.funcType, hi, hfn]
    rw [this] at hft; contradiction
  | some fn =>
    simp only [hft]
    refine hc f _ c.store ft fn hf hft hfn ?_ _ r ?_
    · intro he; rw [he] at hn; exact hn rfl
    · cases hq : invokeD host fuel m f ((c.stack.take ft.params.length).reverse) c.store with
      | ok vs st =>
        rw [hq] at h
        simp only [resume]
        simp only [callRetK] at h
        cases ha : decodeTuple ft.results vs <;> cases hb : decodeTuple gts st.globals <;>
          simp only [ha, hb] at h ⊢ <;> exact h
      | _ => rw [hq] at h; exact h

/-- instructions that call nothing do not see the environment's fuel or its callees -/
theorem step_idle (i : Instr) (c : Config σ)
    (h1 : ∀ f, i ≠ .call f) (h2 : ∀ a b, i ≠ .callIndirect a b) :
    step i E c = step i (idle m host) c := by
  cases i with
  | call f => exact absurd rfl (h1 f)
  | callIndirect a b => exact absurd rfl (h2 a b)
  | iunop w op => cases w <;> rfl
  | ibinop w op => cases w <;> rfl
  | ieqz w => cases w <;> rfl
  | irelop w op => cases w <;> rfl
  | cvt op => cases op <;> rfl
  | _ => rfl

mutual
  theorem exec_ok (hc : CallOK m host fuel) : ∀ (is : Instrs) (c : Config σ) (cs : List Ctl)
      (rts : List ValType) (up : List Fr) (r : FRes σ), exec is E c ≠ .oof →
      Ends m host (after gts .nil cs rts up (exec is E c)) r →
      Ends m host (.next ⟨⟨is, c.stack, cs, c.locals, rts⟩, up, c.store⟩) r
    | .nil, _, _, _, _, _, _, h => h
    | .cons i is, c, cs, rts, up, r, hn, h => by
      simp only [exec] at hn h
      apply instr_ok hc i c is cs rts up r
      · intro he; rw [he] at hn; exact hn rfl
      · cases hi : execInstr i E c with
        | ok c' =>
          rw [hi] at hn h
          exact exec_ok hc is c' cs rts up r hn h
        | _ => rw [hi] at h; exact h

  theorem instr_ok (hc : CallOK m host fuel) : ∀ (i : Instr) (c : Config σ) (is : Instrs) (cs : List Ctl)
      (rts : List ValType) (up : List Fr) (r : FRes σ), execInstr i E c ≠ .oof →
      Ends m host (after gts is cs rts up (execInstr i E c)) r →
      Ends m host (.next ⟨⟨.cons i is, c.stack, cs, c.locals, rts⟩, up, c.store⟩) r
    | .block bt b, c, is, cs, rts, up, r, hn, h => by
      apply Ends.step
      simp only [execInstr] at hn h
      refine exec_ok hc b ⟨c.stack.take (m.blockParams bt), c.locals, c.store⟩ _ rts up r ?_
        (after_block m host _ _ _ _ _ _ _ _ h)
      intro he; rw [he] at hn; exact hn rfl
    | .loop bt b, c, is, cs, rts, up, r, hn, h => by
      apply Ends.step
      simp only [execInstr] at hn h
      exact loop_ok m host fuel b _ _ _ is cs rts up
        (fun c' cs' r' h1 h2 => exec_ok hc b c' cs' rts up r' h1 h2) fuel
        ⟨c.stack.take (m.blockParams bt), c.locals, c.store⟩ r hn h
    | .ite bt t e, c, is, cs, rts, up, r, hn, h => by
      apply Ends.step
      obtain ⟨stack, locals, store⟩ := c
      simp only [execInstr] at hn h
      simp only [mstep]
      rcases stack with _ | ⟨(v | _ | _ | _ | _ | _ | _), stk⟩ <;> simp only [] at hn h ⊢ <;> try exact h
      cases hz : I32.isZero v with
      | true =>
        simp only [hz, Bool.cond_true] at hn h ⊢
        refine exec_ok hc e ⟨stk.take (m.blockParams bt), locals, store⟩ _ rts up r ?_
          (after_block m host _ _ _ _ _ _ _ _ h)
        intro he; rw [he] at hn; exact hn rfl
      | false =>
        simp only [hz, Bool.cond_false] at hn h ⊢
        refine exec_ok hc t ⟨stk.take (m.blockParams bt), locals, store⟩ _ rts up r ?_
          (after_block m host _ _ _ _ _ _ _ _ h)
        intro he; rw [he] at hn; exact hn rfl
    | .call f, c, is, cs, rts, up, r, hn, h => by
      apply Ends.step
      simp only [execInstr] at hn h
      simp only [mstep]
      split
      · rename_i hf
        have : step (.call f) E c = step (.call f) (idle m host) c := by
          simp only [step, callD_eq, callFnD, idle, hf, ↓reduceIte]
        rw [← this]; exact h
      · rename_i hf
        simp only [step] at hn h
        cases hft : m.funcType f with
        | none =>
          rw [hft] at h
          have : enter m f is c.stack cs c.locals rts up c.store = .done .invalid := by
            unfold enter; rw [hft]; cases m.funcs[f - m.nImportedFuncs]? <;> rfl
          rw [this]; exact h
        | some ft =>
          rw [hft] at hn h
          exact call_ok m host fuel hc f c is cs rts up r hf ft hft hn h
    | .callIndirect ty tb, c, is, cs, rts, up, r, hn, h => by
      apply Ends.step
      obtain ⟨stack, locals, store⟩ := c
      simp only [execInstr] at hn h
      simp only [mstep]
      cases hi : host.indirect with
      | some g =>
        simp only []
        have : step (.callIndirect ty tb) E ⟨stack, locals, store⟩ =
            step (.callIndirect ty tb) (idle m host) ⟨stack, locals, store⟩ := by
          simp only [step, callD_eq, callIndirectFn, idle, hi]
        rw [← this]; exact h
      | none =>
        simp only []
        simp only [step] at hn h
        cases ht : m.types[ty]? with
        | none => rw [ht] at h; exact h
        | some ft =>
          rw [ht] at hn h
          rcases stack with _ | ⟨(v | _ | _ | _ | _ | _ | _), stk⟩ <;> simp only [] at hn h ⊢ <;> try exact h
          simp only [callD_eq, callIndirectFn, hi] at hn h
          split
          · rename_i hs; simp only [hs, ↓reduceIte] at h; exact h
          · rename_i hs
            simp only [hs, ↓reduceIte] at hn h
            cases hl : tableLookup m.elems v.toNat with
            | none => simp only [hl] at h; exact h
            | some f =>
              simp only [hl] at hn h ⊢
              split
              · rename_i hft
                simp only [hft, ↓reduceIte] at hn h
                split
                · rename_i hf
                  have : step (.call f) (idle m host) ⟨stk, locals, store⟩ =
                      callRetK ft.results gts (callFn E f ((stk.take ft.params.length).reverse) store)
                        (fun rs m' gs w => Res.ok ⟨(encodeTuple ft.results rs).reverse ++ stk.drop ft.params.length,
                          locals, ⟨m', encodeTuple gts gs, w⟩⟩)
                        (fun st => Res.trap st) (fun x st => Res.exit x st) .oof .invalid .unsupported := by
                    simp only [step, idle, hft, callD_eq, callFnD_eq, callFn, hf, ↓reduceIte]
                  rw [this]; exact h
                · rename_i hf
                  refine call_ok m host fuel hc f ⟨stk, locals, store⟩ is cs rts up r hf ft hft ?_ ?_
                  · simpa only [callD_eq, callFnD_eq] using hn
                  · simpa only [callD_eq, callFnD_eq] using h
              · rename_i hft
                simp only [hft, ↓reduceIte] at h; exact h
    | .iunop w op, c, is, cs, rts, up, r, _, h => by apply Ends.step; cases w <;> exact h
    | .ibinop w op, c, is, cs, rts, up, r, _, h => by apply Ends.step; cases w <;> exact h
    | .ieqz w, c, is, cs, rts, up, r, _, h => by apply Ends.step; cases w <;> exact h
    | .irelop w op, c, is, cs, rts, up, r, _, h => by apply Ends.step; cases w <;> exact h
    | .cvt op, c, is, cs, rts, up, r, _, h => by apply Ends.step; cases op <;> exact h
    | .unreachable, _, _, _, _, _, _, _, h | .nop, _, _, _, _, _, _, _, h | .br _, _, _, _, _, _, _, _, h
    | .brIf _, _, _, _, _, _, _, _, h | .brTable _ _, _, _, _, _, _, _, _, h | .ret, _, _, _, _, _, _, _, h
    | .drop, _, _, _, _, _, _, _, h | .select _, _, _, _, _, _, _, _, h | .localGet _, _, _, _, _, _, _, _, h
    | .localSet _, _, _, _, _, _, _, _, h | .localTee _, _, _, _, _, _, _, _, h
    | .globalGet _, _, _, _, _, _, _, _, h | .globalSet _, _, _, _, _, _, _, _, h
    | .load _ _ _, _, _, _, _, _, _, _, h | .store _ _ _, _, _, _, _, _, _, _, h
    | .memorySize, _, _, _, _, _, _, _, h | .memoryGrow, _, _, _, _, _, _, _, h
    | .memoryCopy, _, _, _, _, _, _, _, h | .memoryFill, _, _, _, _, _, _, _, h
    | .i32Const _, _, _, _, _, _, _, _, h | .i64Const _, _, _, _, _, _, _, _, h
    | .f32Const _, _, _, _, _, _, _, _, h | .f64Const _, _, _, _, _, _, _, _, h
    | .fnum _, _, _, _, _, _, _, _, h | .other _ _ _, _, _, _, _, _, _, _, h => Ends.step h
end
end

theorem resume_finish (m : Module) (host : Host σ) (rts : List ValType) (up : List Fr) (q : Res σ) (r : FRes σ)
    (h : Ends m host (resume m.globalTypes (finishK rts.length q) rts up) r) :
    Ends m host (after m.globalTypes .nil [] rts up q) r := by
  cases q with
  | ok c => exact Ends.step h
  | br l c => cases l with
    | zero => exact h
    | succ l => cases up <;> exact h
  | ret c => exact h
  | trap st => cases up <;> exact h
  | exit x st => cases up <;> exact h
  | oof => cases up <;> exact h
  | invalid => cases up <;> exact h
  | unsupported => cases up <;> exact h

theorem callOK (m : Module) (host : Host σ) : ∀ fuel, CallOK m host fuel
  | 0 => fun _ _ _ _ _ _ _ _ hn => absurd rfl hn
  | fuel+1 => by
    intro f args st ft fn hf hft hfn hn up r h
    have hres : m.nResults fn.type = ft.results.length := by
      have hi : m.importedFuncTypes[f]? = none := by
        apply List.getElem?_eq_none
        simpa [Module.nImportedFuncs] using hf
      simp only [Module.funcType, hi, hfn] at hft
      simp [Module.nResults, hft]
    simp only [invokeD, hf, ↓reduceIte, hfn, hres] at hn h
    refine exec_ok m host fuel (callOK m host fuel) fn.body ⟨[], args ++ fn.locals.map ValType.zero, st⟩ []
      ft.results up r ?_ (resume_finish m host _ _ _ _ h)
    intro he; rw [he] at hn; exact hn rfl

/-- **Every invocation that finishes is a run of the machine with the same result.** -/
theorem invoke_run (m : Module) (host : Host σ) (fuel f : Nat) (args : List Value) (st : Store σ)
    (ft : FuncType) (fn : Func) (hf : ¬ f < m.nImportedFuncs) (hft : m.funcType f = some ft)
    (hfn : m.funcs[f - m.nImportedFuncs]? = some fn) (hn : invoke host fuel m f args st ≠ .oof) :
    Ends m host (.next (start fn ft.results args st)) (invoke host fuel m f args st) := by
  rw [invoke_eq] at hn ⊢
  refine callOK m host fuel f args st ft fn hf hft hfn hn [] _ ⟨0, rfl⟩

end Sim
end Wasm2Lean
