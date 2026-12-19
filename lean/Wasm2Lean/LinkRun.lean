/-
  Wasm2Lean.LinkRun — linked programs on the direct-style interpreter.

  `Link.host` is defined over `invoke`, the continuation-passing reference semantics.
  The runners execute `Link.hostWith invokeD` instead; because `invoke = invokeD`
  (`invoke_eq`), that is the same host and the same program semantics.  Nothing here
  is trusted.
-/
import Wasm2Lean.Link
import Wasm2Lean.Direct
namespace Wasm2Lean
namespace Link

variable {σ : Type}

theorem invoke_funext : (invoke : Runner σ) = invokeD := by
  funext host fuel m f args st
  exact invoke_eq host fuel m f args st

theorem host_eq_direct (insts : List Inst) (ext : Nat → Host σ) : host insts ext = hostWith invokeD insts ext := by
  unfold host; rw [invoke_funext]

theorem call_eq_direct (insts : List Inst) (ext : Nat → Host σ) (fuel i f : Nat) (args : List Value) (ps : PState σ) :
    call insts ext fuel i f args ps = callWith invokeD insts ext fuel i f args ps := by
  unfold call; rw [invoke_funext]

theorem instantiate_eq_direct (l : Layout) (ext : Nat → Host σ) (fuel : Nat) (hs : σ) :
    instantiate l ext fuel hs = instantiateWith invokeD l ext fuel hs := by
  unfold instantiate; rw [invoke_funext]

end Link
end Wasm2Lean
