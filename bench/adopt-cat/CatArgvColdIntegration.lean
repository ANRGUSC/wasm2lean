/- One kernel environment links the concrete pre-main stores and actual allocator. -/
import CatThreadBootstrap
import CatMainFirstStep
import CatArgvFirstStep
import CatFirstAllocation

open Wasm2Lean
namespace CatArgvColdIntegration
open Wasi
open CatStartupPrefix
open CatThreadBootstrap
open CatMainFirstStep
open CatArgvFirstStep
open CatFirstAllocation
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

def readyMain (stdin : List UInt8) : Mem :=
  mainThreadMem (initAlloc (initGuarded (Coreutils.module.initStore (catInitial stdin)).mem))

def preparedArgv (stdin : List UInt8) : Mem := oncePrepared (argsCallback (readyMain stdin))

def readyMalloc (stdin : List UInt8) : Mem := lengths (preparedArgv stdin)

theorem ready_malloc_size (stdin : List UInt8) : (readyMalloc stdin).size = 1638400 := by
  simp only [readyMalloc, preparedArgv, readyMain, lengths, oncePrepared, argsCallback,
    mainThreadMem, initAlloc, initGuarded, oneStore, word, size_writeBytes]
  rw [show (Coreutils.module.initStore (catInitial stdin)).mem.size =
      Coreutils.module.memLimits.min * Mem.pageSize from init_memory_size _ _,
      CatInitialMachine.exact_mem_pages]
  rfl

theorem ready_malloc_heap_word (stdin : List UInt8) (a : Nat)
    (lo : 1624084 ≤ a) (hi : a+4 ≤ 1638400) :
    (readyMalloc stdin).load32 a = some 0#32 := by
  unfold readyMalloc preparedArgv
  rw [argument_size_writes_preserve_heap_word _ _ lo,
      arg_preamble_preserves_heap_word _ _ lo]
  exact initialized_allocator_word_before_trampoline stdin a lo hi

/-- The two actual malloc returns taken by the concrete argv branch, starting
    from the actual cold heap state built by initial startup and WASI args-size writes. -/
theorem real_arg_allocations (strict : Bool) (nan : NanChoice) (fuel : Nat)
    (stdin : List UInt8) (prior : List Event) (g1 : BitVec 32) :
    let m := readyMalloc stdin
    let w := queried (preparedArgv stdin) stdin prior
    let afterFirst := splitFirst (topReady (coldBins (prepare m)))
    Coreutils.f813 (Wasi.host Coreutils.module nan strict) (fuel+10) m w 1048352#32 g1 4#32 =
      .ok [.i32 1624672#32] ⟨afterFirst, [.i32 1048352#32, .i32 g1], w⟩ ∧
    Coreutils.f813 (Wasi.host Coreutils.module nan strict) (fuel+10) afterFirst w 1048352#32 g1 4#32 =
      .ok [.i32 1624688#32] ⟨splitSecond afterFirst, [.i32 1048352#32, .i32 g1], w⟩ := by
  have fit : 1638352 ≤ (readyMalloc stdin).size := by rw [ready_malloc_size]; decide
  have z (a : Nat) (lo : 1624084 ≤ a) (hi : a+4 ≤ 1638400) :
      (readyMalloc stdin).load32 a = some 0#32 := ready_malloc_heap_word stdin a lo hi
  refine ⟨first_malloc_returns_actual_pointer _ fuel _ _ g1 fit
      (z _ (by decide) (by decide)) (z _ (by decide) (by decide))
      (z _ (by decide) (by decide)) (z _ (by decide) (by decide)) (z _ (by decide) (by decide)), ?_⟩
  exact second_malloc_returns_actual_pointer _ (fuel+8) _ _ g1 fit
    (z _ (by decide) (by decide)) (z _ (by decide) (by decide)) (z _ (by decide) (by decide))

#print axioms ready_malloc_size
#print axioms ready_malloc_heap_word
#print axioms real_arg_allocations
end CatArgvColdIntegration
