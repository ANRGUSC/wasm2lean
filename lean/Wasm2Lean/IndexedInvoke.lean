/- Execution-only optimization: retain a dense function index for repeated calls.
   The exported proof relates this entry point to the unchanged CPS semantics. -/
import Wasm2Lean.Direct

namespace Wasm2Lean

/-- Linear construction: import and definition type indices are already in
    the correct combined order. Look up each type through the dense type array. -/
private def callSignatures (m : Module) : Array (Option FuncType) :=
  let types := m.types.toArray
  ((m.importedFuncTypes ++ m.funcs.map Func.type).map (fun t => types[t]?)).toArray

/-- A module's immutable call data, shared by all invocations of that module. -/
structure InvokeIndex (m : Module) where
  private mk ::
  imports : Nat
  defs : Array Func
  results : Array Nat
  signatures : Array (Option FuncType)
  imports_eq : imports = m.nImportedFuncs
  defs_eq : defs = m.funcs.toArray
  results_eq : results = (m.types.map (fun t => t.results.length)).toArray
  signatures_eq : signatures = callSignatures m

def InvokeIndex.build (m : Module) : InvokeIndex m :=
  ⟨m.nImportedFuncs, m.funcs.toArray, (m.types.map (fun t => t.results.length)).toArray,
    callSignatures m, rfl, rfl, rfl, rfl⟩

def InvokeIndex.nResults (idx : InvokeIndex m) (i : Nat) : Nat :=
  idx.results[i]?.getD 0

theorem InvokeIndex.nResults_eq (idx : InvokeIndex m) (i : Nat) :
    idx.nResults i = m.nResults i := by
  simp only [InvokeIndex.nResults, idx.results_eq, Module.nResults,
    List.getElem?_toArray, List.getElem?_map]
  cases h : m.types[i]? <;> rfl


/-- Index direct-call signatures once per module, not once per dispatch. An
    unrepresented index falls back to the original semantics. -/
def InvokeIndex.signature (idx : InvokeIndex m) (f : Nat) : Option FuncType :=
  match idx.signatures[f]? with
  | some sig => sig
  | none => m.funcType f

theorem InvokeIndex.signature_eq (idx : InvokeIndex m) (f : Nat) :
    idx.signature f = m.funcType f := by
  simp only [InvokeIndex.signature, idx.signatures_eq, callSignatures, List.getElem?_toArray,
    List.getElem?_map, List.getElem?_append, Module.funcType, Module.nImportedFuncs]
  by_cases h : f < m.importedFuncTypes.length
  · simp only [ite_eq_left h, List.getElem?_eq_getElem h, Option.map_some]
  · simp only [ite_eq_right h, List.getElem?_eq_none (Nat.le_of_not_gt h)]
    cases h' : m.funcs[f - m.importedFuncTypes.length]? <;> rfl


def indexedCall (env : Env σ) (idx : InvokeIndex env.module) (f : Nat) (c : Config σ) : Res σ :=
  match idx.signature f with
  | none => .invalid
  | some ft =>
    callD env ft (fun a st => if f < idx.imports then hostCallD env.host f a st
                             else env.call f a st)
      c.stack c.locals c.store

theorem indexedCall_eq (env : Env σ) (idx : InvokeIndex env.module) (f : Nat) (c : Config σ) :
    indexedCall env idx f c = step (.call f) env c := by
  simp only [indexedCall, InvokeIndex.signature_eq, idx.imports_eq, step]
  cases env.module.funcType f <;> rfl

mutual
  def execIndexed (env : Env σ) (idx : InvokeIndex env.module) : Instrs → Config σ → Res σ
    | .nil, c => .ok c
    | .cons i is, c =>
      match execInstrIndexed env idx i c with
      | .ok c' => execIndexed env idx is c'
      | r => r

  def execInstrIndexed (env : Env σ) (idx : InvokeIndex env.module) : Instr → Config σ → Res σ
    | .block bt body, c =>
      blockR (env.module.blockResults bt) (c.stack.drop (env.module.blockParams bt))
        (execIndexed env idx body ⟨c.stack.take (env.module.blockParams bt), c.locals, c.store⟩)
    | .loop bt body, c =>
      loopD (execIndexed env idx body) (env.module.blockParams bt) (env.module.blockResults bt)
        (c.stack.drop (env.module.blockParams bt)) env.fuel
        ⟨c.stack.take (env.module.blockParams bt), c.locals, c.store⟩
    | .ite bt thn els, c =>
      match c.stack with
      | .i32 v :: stk =>
        bif I32.isZero v then
          blockR (env.module.blockResults bt) (stk.drop (env.module.blockParams bt))
            (execIndexed env idx els ⟨stk.take (env.module.blockParams bt), c.locals, c.store⟩)
        else
          blockR (env.module.blockResults bt) (stk.drop (env.module.blockParams bt))
            (execIndexed env idx thn ⟨stk.take (env.module.blockParams bt), c.locals, c.store⟩)
      | _ => .invalid
    | .call f, c => indexedCall env idx f c
    | i, c => step i env c
end

mutual
  theorem execIndexed_eq (env : Env σ) (idx : InvokeIndex env.module) :
      ∀ is c, execIndexed env idx is c = exec is env c
    | .nil, _ => rfl
    | .cons i is, c => by
      simp only [execIndexed, exec, execInstrIndexed_eq env idx i c]
      cases hs : execInstr i env c with
      | ok c' => exact execIndexed_eq env idx is c'
      | _ => rfl

  theorem execInstrIndexed_eq (env : Env σ) (idx : InvokeIndex env.module) :
      ∀ i c, execInstrIndexed env idx i c = execInstr i env c
    | .block bt body, c => by simp only [execInstrIndexed, execInstr, execIndexed_eq env idx body]
    | .loop bt body, c => by
      have h := funext (execIndexed_eq env idx body)
      simp only [execInstrIndexed, execInstr, h]
    | .ite bt thn els, c => by
      cases hs : c.stack with
      | nil => simp only [execInstrIndexed, execInstr, hs]
      | cons v stk =>
        cases v <;> simp only [execInstrIndexed, execInstr, hs,
          execIndexed_eq env idx thn, execIndexed_eq env idx els]
    | .call f, c => indexedCall_eq env idx f c
    | .unreachable, _ | .nop, _ | .br _, _ | .brIf _, _ | .brTable _ _, _ | .ret, _
    | .callIndirect _ _, _ | .drop, _ | .select _, _ | .localGet _, _ | .localSet _, _ | .localTee _, _
    | .globalGet _, _ | .globalSet _, _ | .load _ _ _, _ | .store _ _ _, _
    | .memorySize, _ | .memoryGrow, _ | .memoryCopy, _ | .memoryFill, _ | .i32Const _, _
    | .i64Const _, _ | .f32Const _, _ | .f64Const _, _ | .iunop _ _, _ | .ibinop _ _, _
    | .ieqz _, _ | .irelop _ _, _ | .cvt _, _ | .fnum _, _ | .other _ _ _, _ => rfl
end

/-- Run an invocation using precomputed immutable call metadata. Indexed
    execution reuses the existing direct instruction definitions for noncalls. -/
def invokeIndexed (host : Host σ) (m : Module) (idx : InvokeIndex m) :
    Nat → Nat → List Value → Store σ → FRes σ
  | 0, _, _, _ => .oof
  | fuel+1, f, args, st =>
    if f < idx.imports then hostCallD host f args st
    else
      match idx.defs[f - idx.imports]? with
      | some fn =>
        finishK (idx.nResults fn.type)
          (execIndexed ⟨m, invokeIndexed host m idx fuel, host, fuel⟩ idx fn.body
            ⟨[], args ++ fn.locals.map ValType.zero, st⟩)
      | none => .invalid

theorem invokeIndexed_eq (host : Host σ) (m : Module) (idx : InvokeIndex m) :
    ∀ fuel f args st, invokeIndexed host m idx fuel f args st = invokeD host fuel m f args st
  | 0, _, _, _ => rfl
  | fuel+1, f, args, st => by
    have ih : invokeIndexed host m idx fuel = invokeD host fuel m :=
      funext fun f' => funext fun args' => funext fun st' =>
        invokeIndexed_eq host m idx fuel f' args' st'
    simp only [invokeIndexed, invokeD, idx.imports_eq, idx.defs_eq,
      List.getElem?_toArray, InvokeIndex.nResults_eq, execIndexed_eq, ih] <;> rfl

theorem invokeIndexed_cps (host : Host σ) (m : Module) (idx : InvokeIndex m) (fuel f : Nat)
    (args : List Value) (st : Store σ) :
    invokeIndexed host m idx fuel f args st = invoke host fuel m f args st := by
  rw [invokeIndexed_eq, invoke_eq]

end Wasm2Lean
