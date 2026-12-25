/-
  Why the soundness theorem needs its hypothesis: this body applies `i32.eqz` to an `i64`.  It
  does reach the outcome `invalid`, and the validator does not accept it.
-/
import Wasm2Lean
namespace IllTyped
open Wasm2Lean

def module : Module := { (default : Module) with
  types := [⟨[.i64], [.i32]⟩]
  funcs := [⟨0, [], .cons (.localGet 0) (.cons (.ieqz .w32) .nil)⟩] }

def host : Host Unit := { call := fun _ _ _ _ _ => .unsupported, nan := fun _ _ _ => 0#64 }

theorem goes_wrong : invoke host 5 module 0 [.i64 0#64] (module.initStore ()) = .invalid := by kernel_rfl

/-- by the soundness theorem, without running the validator -/
theorem not_valid : validate module ≠ .ok () := fun h =>
  (validate_sound_fresh h rfl rfl () 5 0 ⟨[.i64], [.i32]⟩ [.i64 0#64] rfl rfl).not_invalid goes_wrong

end IllTyped
