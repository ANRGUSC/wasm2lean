/- WASI argument service for the actual argument initializer in the frozen guest. -/
import Coreutils
import Showcase.WasiCatArguments

open Wasm2Lean
namespace CatArgvBridge
open Wasi
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem size_import : Wasi.fnOf Coreutils.module 0 = some .argsSizesGet := by kernel_rfl
theorem bytes_import : Wasi.fnOf Coreutils.module 1 = some .argsGet := by kernel_rfl

theorem imported_sizes (strict : Bool) (nan : NanChoice) (fuel : Nat)
    (input : List UInt8) (m : Mem) (gs : List Value) (trace : List Event)
    (argc bytes : BitVec 32) (fitA : argc.toNat+4 ≤ m.size) (fitB : bytes.toNat+4 ≤ m.size) :
    let args := [.i32 argc, .i32 bytes]
    invoke (Wasi.host Coreutils.module nan strict) (fuel+1) Coreutils.module 0 args
      ⟨m, gs, ⟨catInitial input, trace⟩⟩ =
        .ok [.i32 0#32] ⟨writeBytes (writeBytes m argc.toNat (le 4 1)) bytes.toNat (le 4 4), gs,
          ⟨catInitial input, ⟨.imp 0, args, m.pages, some [.i32 0#32]⟩ :: trace⟩⟩ := by
  have nimports : Coreutils.module.nImportedFuncs = 14 := by kernel_rfl
  have ok := cat_sizes_ok strict input m gs argc bytes fitA fitB
  dsimp only
  simp only [invoke, nimports, show 0 < 14 from by decide, ↓reduceIte,
    hostCall, Wasi.host, size_import, ok]
  rfl

theorem imported_bytes (strict : Bool) (nan : NanChoice) (fuel : Nat)
    (input : List UInt8) (m : Mem) (gs : List Value) (trace : List Event)
    (p bytes : BitVec 32) (fitA : p.toNat+4 ≤ m.size) (fitB : bytes.toNat+4 ≤ m.size) :
    let args := [.i32 p, .i32 bytes]
    invoke (Wasi.host Coreutils.module nan strict) (fuel+1) Coreutils.module 1 args
      ⟨m, gs, ⟨catInitial input, trace⟩⟩ =
        .ok [.i32 0#32] ⟨writeBytes (writeBytes m p.toNat (le 4 bytes.toNat)) bytes.toNat [99,97,116,0], gs,
          ⟨catInitial input, ⟨.imp 1, args, m.pages, some [.i32 0#32]⟩ :: trace⟩⟩ := by
  have nimports : Coreutils.module.nImportedFuncs = 14 := by kernel_rfl
  have ok := cat_argv_ok strict input m gs p bytes fitA fitB
  dsimp only
  simp only [invoke, nimports, show 1 < 14 from by decide, ↓reduceIte,
    hostCall, Wasi.host, bytes_import, ok]
  rfl

#print axioms imported_sizes
#print axioms imported_bytes
end CatArgvBridge
