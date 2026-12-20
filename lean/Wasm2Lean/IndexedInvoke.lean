/- Execution-only optimization: retain a dense function index for repeated calls.
   The exported proof relates this entry point to the unchanged CPS semantics. -/
import Wasm2Lean.Direct

namespace Wasm2Lean

/-- A module's immutable call data, shared by all invocations of that module. -/
structure InvokeIndex (m : Module) where
  private mk ::
  imports : Nat
  defs : Array Func
  results : Array Nat
  imports_eq : imports = m.nImportedFuncs
  defs_eq : defs = m.funcs.toArray
  results_eq : results = (m.types.map (fun t => t.results.length)).toArray

def InvokeIndex.build (m : Module) : InvokeIndex m :=
  ⟨m.nImportedFuncs, m.funcs.toArray, (m.types.map (fun t => t.results.length)).toArray, rfl, rfl, rfl⟩

def InvokeIndex.nResults (idx : InvokeIndex m) (i : Nat) : Nat :=
  idx.results[i]?.getD 0

theorem InvokeIndex.nResults_eq (idx : InvokeIndex m) (i : Nat) :
    idx.nResults i = m.nResults i := by
  simp only [InvokeIndex.nResults, idx.results_eq, Module.nResults,
    List.getElem?_toArray, List.getElem?_map]
  cases h : m.types[i]? <;> rfl

/-- Run an invocation using a precomputed immutable index. Other instruction
    execution goes through the existing direct interpreter. -/
def invokeIndexed (host : Host σ) (m : Module) (idx : InvokeIndex m) :
    Nat → Nat → List Value → Store σ → FRes σ
  | 0, _, _, _ => .oof
  | fuel+1, f, args, st =>
    if f < idx.imports then hostCallD host f args st
    else
      match idx.defs[f - idx.imports]? with
      | some fn =>
        finishK (idx.nResults fn.type)
          (exec fn.body ⟨m, invokeIndexed host m idx fuel, host, fuel⟩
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
      List.getElem?_toArray, InvokeIndex.nResults_eq, ih] <;> rfl

theorem invokeIndexed_cps (host : Host σ) (m : Module) (idx : InvokeIndex m) (fuel f : Nat)
    (args : List Value) (st : Store σ) :
    invokeIndexed host m idx fuel f args st = invoke host fuel m f args st := by
  rw [invokeIndexed_eq, invoke_eq]

end Wasm2Lean
