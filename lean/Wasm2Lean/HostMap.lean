/-
  Wasm2Lean.HostMap — runs do not depend on what a host keeps beside its state.

  Let one host answer every call as another does, its state sitting inside a larger one
  (`φ`).  Then every run under it is the run under the other, with the state mapped: the
  same outcome (return, trap, exit, out of fuel, `invalid`, `unsupported`), results,
  memory, globals and trace (`invoke_map`).

  Used for `Wasm2Lean.WasiFull`: without links and times, a module whose imports are all
  among the 34 functions of `Wasm2Lean.Wasi` runs there exactly as it does under
  `Wasi.host` (`WasiFull.invoke_base`), so that a theorem about the smaller model is a
  theorem about the larger one.

  Nothing here is trusted.
-/
import Wasm2Lean.Direct
import Wasm2Lean.WasiFull

namespace Wasm2Lean.HostMap
open WasiFull (mapH)
variable {σ τ : Type}

def mapWorld (φ : σ → τ) (w : World σ) : World τ := ⟨φ w.hs, w.trace⟩

def mapStore (φ : σ → τ) (s : Store σ) : Store τ := ⟨s.mem, s.globals, mapWorld φ s.world⟩

def mapConfig (φ : σ → τ) (c : Config σ) : Config τ := ⟨c.stack, c.locals, mapStore φ c.store⟩

def mapRes (φ : σ → τ) : Res σ → Res τ
  | .ok c => .ok (mapConfig φ c)
  | .br l c => .br l (mapConfig φ c)
  | .ret c => .ret (mapConfig φ c)
  | .trap s => .trap (mapStore φ s)
  | .exit code s => .exit code (mapStore φ s)
  | .oof => .oof
  | .invalid => .invalid
  | .unsupported => .unsupported

def mapFRes (φ : σ → τ) : FRes σ → FRes τ
  | .ok vals s => .ok vals (mapStore φ s)
  | .trap s => .trap (mapStore φ s)
  | .exit code s => .exit code (mapStore φ s)
  | .oof => .oof
  | .invalid => .invalid
  | .unsupported => .unsupported

theorem block_map (φ : σ → τ) (n : Nat) (below : List Value) (a : Res σ) :
    blockR n below (mapRes φ a) = mapRes φ (blockR n below a) := by
  cases a with
  | br l c => cases l <;> rfl
  | _ => rfl

theorem loop_map (φ : σ → τ) (a : Config σ → Res σ) (b : Config τ → Res τ) (h : ∀ c, b (mapConfig φ c) = mapRes φ (a c))
    (np nr : Nat) (below : List Value) :
    ∀ f c, loopD b np nr below f (mapConfig φ c) = mapRes φ (loopD a np nr below f c)
  | 0, _ => rfl
  | f+1, c => by
    rw [loopD, loopD, h c]
    cases a c with
    | br l c' =>
      cases l with
      | zero => exact loop_map φ a b h np nr below f ⟨c'.stack.take np, c'.locals, c'.store⟩
      | succ _ => rfl
    | _ => rfl

section
variable (φ : σ → τ) (m : Module) (hostA : Host σ) (hostB : Host τ)
    (fuel : Nat) (callA : Nat → List Value → Store σ → FRes σ)
    (callB : Nat → List Value → Store τ → FRes τ)
local notation "EA" => (Env.mk m callA hostA fuel)
local notation "EB" => (Env.mk m callB hostB fuel)

theorem callFn_map
    (hi : ∀ f args st, hostCallD hostB f args (mapStore φ st) = mapFRes φ (hostCallD hostA f args st))
    (hc : ∀ f args st, callB f args (mapStore φ st) = mapFRes φ (callA f args st))
    (f : Nat) (args : List Value) (st : Store σ) :
    callFnD EB f args (mapStore φ st) = mapFRes φ (callFnD EA f args st) := by
  simp only [callFnD]
  split <;> first | exact hi f args st | exact hc f args st

theorem callIndirect_map
    (ha : hostA.indirect = none) (hb : hostB.indirect = none)
    (hi : ∀ f args st, hostCallD hostB f args (mapStore φ st) = mapFRes φ (hostCallD hostA f args st))
    (hc : ∀ f args st, callB f args (mapStore φ st) = mapFRes φ (callA f args st))
    (tb : Nat) (ft : FuncType) (i : BitVec 32) (args : List Value) (st : Store σ) :
    callIndirectFn EB tb ft i args (mapStore φ st) = mapFRes φ (callIndirectFn EA tb ft i args st) := by
  simp only [callIndirectFn, ha, hb]
  split
  · rfl
  · split
    · rfl
    · split
      · rw [← callFnD_eq, ← callFnD_eq]
        exact callFn_map φ m hostA hostB fuel callA callB hi hc _ _ _
      · rfl

theorem callReturn_map (ft : FuncType)
    (a : List Value → Store σ → FRes σ) (b : List Value → Store τ → FRes τ)
    (h : ∀ args st, b args (mapStore φ st) = mapFRes φ (a args st))
    (stack locals : List Value) (st : Store σ) :
    callD EB ft b stack locals (mapStore φ st) = mapRes φ (callD EA ft a stack locals st) := by
  simp only [callD_eq]
  have hh := h ((stack.take ft.params.length).reverse) st
  rw [hh]
  cases a ((stack.take ft.params.length).reverse) st with
  | ok vals out =>
    simp only [mapFRes, callRetK, mapStore]
    split <;> rfl
  | _ => rfl

/-- one instruction that is not a block, a loop or an `if` -/
theorem step_map
    (ha : hostA.indirect = none) (hb : hostB.indirect = none) (hn : hostA.nan = hostB.nan) (hinst : hostA.inst = hostB.inst)
    (hi : ∀ f args st, hostCallD hostB f args (mapStore φ st) = mapFRes φ (hostCallD hostA f args st))
    (hc : ∀ f args st, callB f args (mapStore φ st) = mapFRes φ (callA f args st))
    (i : Instr) (c : Config σ) :
    step i EB (mapConfig φ c) = mapRes φ (step i EA c) := by
  obtain ⟨stack, locals, st⟩ := c
  cases i with
  | call f =>
    simp only [step, mapConfig]
    cases m.funcType f with
    | none => trivial
    | some ft =>
      exact callReturn_map φ m hostA hostB fuel callA callB ft _ _
        (callFn_map φ m hostA hostB fuel callA callB hi hc f) _ _ _
  | callIndirect ty tb =>
    simp only [step, mapConfig]
    cases m.types[ty]? with
    | none => trivial
    | some ft =>
      stk1 stack <;> first | trivial | (exact callReturn_map φ m hostA hostB fuel callA callB ft _ _ (callIndirect_map φ m hostA hostB fuel callA callB ha hb hi hc tb ft _) _ _ _)
  | brIf l =>
    stk1 stack <;> first | trivial | (simp only [step, mapConfig]; cases I32.isZero _ <;> rfl)
  | brTable ls d =>
    stk1 stack <;> first | trivial | (
      simp only [step, mapConfig]
      (refine Eq.trans ?_ (brTableK_comm (mapRes φ) _ _ _ _ _); rfl))
  | select =>
    stk3 stack <;> first | trivial | (simp only [step, mapConfig]; split <;> rfl)
  | localGet i => simp only [step, mapConfig]; split <;> rfl
  | globalGet i => simp only [step, mapConfig, mapStore]; split <;> rfl
  | load op al off =>
    stk1 stack <;> first | trivial | (
      simp only [step, mapConfig, mapStore]
      (refine Eq.trans ?_ (loadK_comm (mapRes φ) _ _ _ _ _); rfl))
  | store op al off =>
    stk2 stack <;> first | trivial | (
      simp only [step, mapConfig, mapStore, storeD_eq]
      (refine Eq.trans ?_ (storeK_comm (mapRes φ) _ _ _ _ _ _ _); rfl))
  | memoryGrow =>
    stk1 stack <;> first | trivial | (
      simp only [step, mapConfig, mapStore, growKD_eq]
      (refine Eq.trans ?_ (growK_comm (mapRes φ) _ _ _); rfl))
  | memoryCopy =>
    stk3 stack <;> first | trivial | (
      simp only [step, mapConfig, mapStore, copyD_eq]
      (refine Eq.trans ?_ (optK_comm (mapRes φ) _ _ _); rfl))
  | memoryFill =>
    stk3 stack <;> first | trivial | (
      simp only [step, mapConfig, mapStore, fillD_eq]
      (refine Eq.trans ?_ (optK_comm (mapRes φ) _ _ _); rfl))
  | ibinop w op =>
    cases w <;> stk2 stack <;> first | trivial | (
      simp only [step, mapConfig]
      first | (refine Eq.trans ?_ (I32.binopK_comm (mapRes φ) _ _ _ _ _); rfl) | (refine Eq.trans ?_ (I64.binopK_comm (mapRes φ) _ _ _ _ _); rfl))
  | fnum op =>
    simp only [step, mapConfig, hn]
    split
    · (refine Eq.trans ?_ (fopK_comm (mapRes φ) _ _ _ _ _ _); rfl)
    · trivial
  | other opc sub imms =>
    simp only [step, mapConfig, hn, hinst]
    split
    · (refine Eq.trans ?_ (fopK_comm (mapRes φ) _ _ _ _ _ _); rfl)
    · split
      · simp only [vopD_eq, mapStore]
        refine Eq.trans ?_ (vopK_comm (mapRes φ) _ _ _ _ _ _ _ _)
        rfl
      · split
        · rename_i o _
          have tableStep :
              (match TOp.sig m o with
               | some ft => callD EB ft (tableFn EB o) stack locals (mapStore φ st)
               | none => Res.invalid) =
              mapRes φ (match TOp.sig m o with
               | some ft => callD EA ft (tableFn EA o) stack locals st
               | none => Res.invalid) := by
            cases TOp.sig m o <;> simp only [mapRes, callD_eq, tableFn, ha, hb, callRetK]
          rw [← refK_comm (mapRes φ)]
          exact congrArg (refK hostB.inst o stack (fun stk => Res.ok ⟨stk, locals, mapStore φ st⟩) .invalid) tableStep
        · trivial
  | iunop w op => cases w <;> stk1 stack <;> rfl
  | ieqz w => cases w <;> stk1 stack <;> rfl
  | irelop w op => cases w <;> stk2 stack <;> rfl
  | cvt op => cases op <;> stk1 stack <;> rfl
  | drop | localSet _ | localTee _ | globalSet _ => stk1 stack <;> rfl
  | _ => rfl

mutual
theorem exec_map
    (ha : hostA.indirect = none) (hb : hostB.indirect = none) (hn : hostA.nan = hostB.nan) (hinst : hostA.inst = hostB.inst)
    (hi : ∀ f args st, hostCallD hostB f args (mapStore φ st) = mapFRes φ (hostCallD hostA f args st))
    (hc : ∀ f args st, callB f args (mapStore φ st) = mapFRes φ (callA f args st)) :
    ∀ is c, exec is EB (mapConfig φ c) = mapRes φ (exec is EA c)
  | .nil, _ => rfl
  | .cons i is, c => by
    have hr := instr_map ha hb hn hinst hi hc i c
    simp only [exec]
    rw [hr]
    cases execInstr i EA c with
    | ok c' => exact exec_map ha hb hn hinst hi hc is c'
    | _ => rfl

theorem instr_map
    (ha : hostA.indirect = none) (hb : hostB.indirect = none) (hn : hostA.nan = hostB.nan) (hinst : hostA.inst = hostB.inst)
    (hi : ∀ f args st, hostCallD hostB f args (mapStore φ st) = mapFRes φ (hostCallD hostA f args st))
    (hc : ∀ f args st, callB f args (mapStore φ st) = mapFRes φ (callA f args st)) :
    ∀ i c, execInstr i EB (mapConfig φ c) = mapRes φ (execInstr i EA c)
  | .block bt body, c => by
    simp only [execInstr]
    exact (congrArg (blockR (m.blockResults bt) (c.stack.drop (m.blockParams bt)))
      (exec_map ha hb hn hinst hi hc body ⟨c.stack.take (m.blockParams bt), c.locals, c.store⟩)).trans (block_map φ _ _ _)
  | .loop bt body, c => by
    simp only [execInstr]
    exact loop_map φ _ _ (exec_map ha hb hn hinst hi hc body) (m.blockParams bt) (m.blockResults bt) (c.stack.drop (m.blockParams bt)) fuel
      ⟨c.stack.take (m.blockParams bt), c.locals, c.store⟩
  | .ite bt thn els, c => by
    cases hs : c.stack with
    | nil => simp only [execInstr, mapConfig, hs]; rfl
    | cons v stk =>
      cases v with
      | i32 n =>
        simp only [execInstr, mapConfig, hs]
        cases I32.isZero n
        · exact (congrArg (blockR (m.blockResults bt) (stk.drop (m.blockParams bt)))
            (exec_map ha hb hn hinst hi hc thn ⟨stk.take (m.blockParams bt), c.locals, c.store⟩)).trans (block_map φ _ _ _)
        · exact (congrArg (blockR (m.blockResults bt) (stk.drop (m.blockParams bt)))
            (exec_map ha hb hn hinst hi hc els ⟨stk.take (m.blockParams bt), c.locals, c.store⟩)).trans (block_map φ _ _ _)
      | _ => simp only [execInstr, mapConfig, hs]; rfl
  | .unreachable, c | .nop, c | .br _, c | .brIf _, c | .brTable _ _, c | .ret, c
  | .drop, c | .select _, c | .localGet _, c | .localSet _, c | .localTee _, c
  | .globalGet _, c | .globalSet _, c | .load _ _ _, c | .store _ _ _, c
  | .memorySize, c | .memoryGrow, c | .memoryCopy, c | .memoryFill, c | .i32Const _, c
  | .i64Const _, c | .f32Const _, c | .f64Const _, c | .fnum _, c | .other _ _ _, c
  | .iunop _ _, c | .ibinop _ _, c | .ieqz _, c | .irelop _ _, c | .cvt _, c
  | .call _, c | .callIndirect _ _, c =>
    step_map φ m hostA hostB fuel callA callB ha hb hn hinst hi hc _ c
end
end

theorem finish_map (φ : σ → τ) (n : Nat) (a : Res σ) : finishK n (mapRes φ a) = mapFRes φ (finishK n a) := by
  cases a with
  | br l c => cases l <;> rfl
  | _ => rfl

theorem hostCall_map (φ : σ → τ) (hostA : Host σ) (hostB : Host τ)
    (h : ∀ f args m g s, hostB.call f args m g (φ s) = mapH φ (hostA.call f args m g s)) (f : Nat) (args : List Value) (st : Store σ) :
    hostCallD hostB f args (mapStore φ st) = mapFRes φ (hostCallD hostA f args st) := by
  rw [hostCallD_eq, hostCallD_eq]
  simp only [hostCall]
  rw [show (mapStore φ st).world.hs = φ st.world.hs from rfl, show (mapStore φ st).mem = st.mem from rfl,
    show (mapStore φ st).globals = st.globals from rfl, h]
  cases hostA.call f args st.mem st.globals st.world.hs <;> rfl

theorem invokeD_map (φ : σ → τ) (m : Module) (hostA : Host σ) (hostB : Host τ)
    (ha : hostA.indirect = none) (hb : hostB.indirect = none) (hn : hostA.nan = hostB.nan) (hinst : hostA.inst = hostB.inst)
    (h : ∀ f args m g s, hostB.call f args m g (φ s) = mapH φ (hostA.call f args m g s)) :
    ∀ fuel f args st, invokeD hostB fuel m f args (mapStore φ st) = mapFRes φ (invokeD hostA fuel m f args st)
  | 0, _, _, _ => rfl
  | fuel+1, f, args, st => by
    simp only [invokeD]
    split
    · exact hostCall_map φ hostA hostB h f args st
    · split
      · rename_i fn _
        exact (congrArg (finishK (m.nResults fn.type)) (exec_map φ m hostA hostB fuel _ _ ha hb hn hinst (hostCall_map φ hostA hostB h)
          (invokeD_map φ m hostA hostB ha hb hn hinst h fuel) fn.body
          ⟨[], args ++ fn.locals.map ValType.zero, st⟩)).trans (finish_map φ _ _)
      · rfl

/-- **A run under the larger host is the run under the smaller one, with the state mapped.** -/
theorem invoke_map (φ : σ → τ) (m : Module) (hostA : Host σ) (hostB : Host τ)
    (ha : hostA.indirect = none) (hb : hostB.indirect = none) (hn : hostA.nan = hostB.nan) (hinst : hostA.inst = hostB.inst)
    (h : ∀ f args m g s, hostB.call f args m g (φ s) = mapH φ (hostA.call f args m g s))
    (fuel f : Nat) (args : List Value) (st : Store σ) :
    invoke hostB fuel m f args (mapStore φ st) = mapFRes φ (invoke hostA fuel m f args st) := by
  rw [invoke_eq, invoke_eq]
  exact invokeD_map φ m hostA hostB ha hb hn hinst h fuel f args st

end Wasm2Lean.HostMap

namespace Wasm2Lean.WasiFull
open Wasi

/-- the module imports nothing that only this model has -/
def baseOnly (m : Module) : Bool :=
  (List.range (funcImports m).length).all fun f => match fnOf m f with | some (.ext _) => false | _ => true

/-- **What is proved about `Wasi.host` holds here.**  A module that imports none of the 12
    further functions runs under this host, without links and times, exactly as it does under
    `Wasi.host`, for every function, argument, store and amount of fuel. -/
theorem invoke_base {m : Module} (hm : baseOnly m = true) (nan : NanChoice) (strict : Bool) (s : State)
    (fuel f : Nat) (args : List Value) (st : Store Wasi.State) :
    invoke (host m nan strict false) fuel m f args (HostMap.mapStore (fun b => { s with base := b }) st) =
      HostMap.mapFRes (fun b => { s with base := b }) (invoke (Wasi.host m nan strict) fuel m f args st) := by
  refine HostMap.invoke_map (fun b => { s with base := b }) m (Wasi.host m nan strict) (host m nan strict false) rfl rfl rfl rfl ?_ fuel f args st
  intro f args mem g b
  simp only [host, Wasi.host]
  have key : fnOf m f = (Wasi.fnOf m f).map Fn.base := by
    by_cases hf : f < (funcImports m).length
    · have h1 := List.all_eq_true.mp hm f (List.mem_range.mpr hf)
      simp only [fnOf, Wasi.fnOf, List.getElem?_eq_getElem hf, Option.bind_some, Fn.ofImport] at h1 ⊢
      cases h2 : Wasi.Fn.ofImport (funcImports m)[f] with
      | some fn => rfl
      | none =>
        rw [h2] at h1
        simp only [] at h1 ⊢
        split
        · rename_i hmod
          rw [ite_eq_left hmod] at h1
          cases h3 : Ext.table.find? (fun p => decide (p.1 = ((funcImports m)[f]).name)) with
          | none => rfl
          | some p => rw [h3] at h1; first | (cases h1; done) | (simp at h1; done)
        · rfl
    · simp only [fnOf, Wasi.fnOf, List.getElem?_eq_none (Nat.le_of_not_lt hf), Option.bind_none, Option.map_none]
  rw [key]
  cases Wasi.fnOf m f with
  | none => rfl
  | some fn => exact hcall_base strict fn args mem g { s with base := b }

end Wasm2Lean.WasiFull
