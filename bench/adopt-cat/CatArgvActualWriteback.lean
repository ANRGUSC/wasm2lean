import CatArgvWarmIntegration
import CatArgvBridge
open Wasm2Lean
namespace CatArgvActualWriteback
open Wasi CatArgvWarmIntegration

/-- Exact WASI writes at both actual allocated pointers. Each chosen address
is in the real heap and has four bytes of allocated payload. -/
theorem write_actual_argv_bytes (strict : Bool) (nan : NanChoice) (fuel : Nat)
    (input : List UInt8) (m : Mem) (g1 : BitVec 32) (trace : List Event)
    (fit : 1638352 ≤ m.size) :
    let prev := initialPair m
    let gs := [.i32 1048352#32, .i32 g1]
    let args := [.i32 1624672#32, .i32 1624688#32]
    invoke (Wasi.host Coreutils.module nan strict) (fuel+1) Coreutils.module 1 args
      ⟨prev, gs, ⟨catInitial input, trace⟩⟩ =
    .ok [.i32 0#32] ⟨withWrittenArgv m, gs,
      ⟨catInitial input, ⟨.imp 1, args, prev.pages, some [.i32 0#32]⟩ :: trace⟩⟩ := by
  have ptrFit : (1624672#32).toNat+4 ≤ (initialPair m).size := by
    rw [initial_pair_size]; change 1624676 ≤ m.size; omega
  have bytesFit : (1624688#32).toNat+4 ≤ (initialPair m).size := by
    rw [initial_pair_size]; change 1624692 ≤ m.size; omega
  exact CatArgvBridge.imported_bytes strict nan fuel input _ _ trace _ _ ptrFit bytesFit

#print axioms write_actual_argv_bytes
end CatArgvActualWriteback
