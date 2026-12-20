import CatArgvColdIntegration
import CatArgvActualWriteback
import CatArgvDirectFirst
open Wasm2Lean CatArgvColdIntegration CatArgvWarmIntegration CatArgvActualWriteback CatArgvDirectFirst
open Wasm2Lean.Wasi CatArgvFirstStep
namespace CatArgvExactInitialCalls
set_option maxHeartbeats 35000
set_option maxRecDepth 100000

def afterArgs (m : Mem) (w : World Wasi.State) : World Wasi.State :=
  ⟨w.hs, ⟨.imp 1, [.i32 1624672#32, .i32 1624688#32],
    (initialPair m).pages, some [.i32 0#32]⟩ :: w.trace⟩

/-- Exact compiled argv thunk through its first two real mallocs and actual
success of args_get at their two distinct allocated addresses. -/
theorem thunk_reads_frozen_argv (strict : Bool) (nan : NanChoice) (fuel : Nat)
    (stdin : List UInt8) (prior : List Event) (g1 : BitVec 32) :
    let m := readyMalloc stdin
    let w := queried (preparedArgv stdin) stdin prior
    let host := Wasi.host Coreutils.module nan strict
    Coreutils.f658 host (fuel+11) (preparedArgv stdin) ⟨catInitial stdin, prior⟩
      1048368#32 g1 1048372#32 =
    Coreutils.f658.n9 host (fuel+10) (withWrittenArgv m) (afterArgs m w) 1048352#32 g1
      1048372#32 1048352#32 1#32 4#32 4#32
      1624672#32 1#32 1624688#32 0#32 0#32 0#32 0#32 0#32 0#32 0#64 := by
  let m := readyMalloc stdin
  let w := queried (preparedArgv stdin) stdin prior
  have fit : 1638352 ≤ m.size := by rw [ready_malloc_size]; decide
  have startupFit : 1048368 ≤ (preparedArgv stdin).size := by
    have s := ready_malloc_size stdin
    unfold readyMalloc lengths at s
    simp only [Wasi.size_writeBytes] at s
    rw [s]; decide
  have alloc := real_arg_allocations strict nan fuel stdin prior g1
  have nimports : Coreutils.module.nImportedFuncs = 14 := by kernel_rfl
  have wrote : hostCall (Wasi.host Coreutils.module nan strict) 1 [.i32 1624672#32, .i32 1624688#32]
      ⟨initialPair m, [.i32 1048352#32, .i32 g1], w⟩ =
      .ok [.i32 0#32] ⟨withWrittenArgv m, [.i32 1048352#32, .i32 g1], afterArgs m w⟩ := by
    simpa only [invoke, nimports, show 1 < 14 from by decide, ↓reduceIte, afterArgs, w, queried]
      using write_actual_argv_bytes strict nan fuel stdin m g1 w.trace fit
  exact (reaches_vector_allocation strict nan (fuel+10) _ stdin prior g1 startupFit).trans
    ((allocator_return_continues _ _ _ _ _ _ alloc.1).trans
      (second_return_and_argument_bytes _ _ _ _ _ _ _ _ alloc.2 wrote))

#print axioms thunk_reads_frozen_argv
end CatArgvExactInitialCalls
