/- Resolve the command entry from the actual bytes. The Wasm start section
   is absent, so instantiation has no additional guest call before _start. -/
import Coreutils
import Wasm2Lean.Run
import Showcase.WasiCatArguments

open Wasm2Lean Wasm2Lean.Wasi
namespace CatExport
set_option maxRecDepth 100000
set_option maxHeartbeats 300000

def command (bytes : List Nat) (strict : Bool) (nan : NanChoice) (fuel : Nat)
    (stdin : List UInt8) : Option (FRes State) := do
  let m ← decode bytes
  guard m.start.isNone
  let entry ← Link.findExport m 0 [95, 115, 116, 97, 114, 116]
  return invoke (Wasi.host m nan strict) fuel m entry [] (m.initStore (catInitial stdin))

theorem entry : Link.findExport Coreutils.module 0 [95, 115, 116, 97, 114, 116] = some 16 := by
  kernel_rfl

theorem no_initializer : Coreutils.module.start = none := by kernel_rfl

theorem initial_globals (stdin : List UInt8) :
    (Coreutils.module.initStore (catInitial stdin)).globals = [.i32 1048576#32, .i32 0#32] := by
  kernel_rfl

theorem command_eq (strict : Bool) (nan : NanChoice) (fuel : Nat) (stdin : List UInt8) :
    command Coreutils.bytes strict nan fuel stdin =
    some (Coreutils.f16 (Wasi.host Coreutils.module nan strict) fuel
      (Coreutils.module.initStore (catInitial stdin)).mem ⟨catInitial stdin, []⟩
      1048576#32 0#32) := by
  unfold command
  rw [Coreutils.decode_eq]
  kernel_rfl

#print axioms command_eq
end CatExport
