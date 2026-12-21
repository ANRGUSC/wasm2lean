/- Reduce the main continuation to the remaining vector construction,
   name resolution and locale calls. The actual argument queries, initial
   allocations, dispatch of the Once thunk and name allocation are derived. -/
import CatArgvExactInitialCalls
import CatMainArgAllocate
import CatMainArgCopy
import CatEntry

open Wasm2Lean Wasm2Lean.Wasi CatThreadBootstrap CatStartupPrefix
open CatMainFirstStep CatArgvFirstStep CatArgvColdIntegration CatArgvExactInitialCalls
open CatArgvWarmIntegration CatMainArgAllocate
namespace CatDefaultArguments
set_option maxRecDepth 20000
set_option maxHeartbeats 150000
attribute [local irreducible] Coreutils.f99 Coreutils.f99.n64 Coreutils.f99.n1 Coreutils.f99.n3
  Coreutils.f99.n6 Coreutils.f99.n52 Coreutils.f658.n9 Coreutils.module

def argWorld (stdin : List UInt8) : World State :=
  afterArgs (readyMalloc stdin) (queried (preparedArgv stdin) stdin [])

/-- The obligations between the two WASI argument calls and the locale
    sentinel. All the guest function arguments and heap words are fixed.
    Only the lookup segment uses a continuation equality. -/
structure Startup (strict : Bool) (nan : NanChoice) (fuel : Nat) (stdin : List UInt8)
    (mem : Mem) (w : World State) (b c h i j k l p : BitVec 32) (q : BitVec 64) where
  mt : Mem
  m1 : Mem
  m2 : Mem
  argv : Mem
  copied : Mem
  found : Mem
  wf : World State
  pair : BitVec 64
  slot : BitVec 32
  temp : BitVec 32
  vectorTail : Coreutils.f658.n9 (Wasi.host Coreutils.module nan strict) (fuel+10)
      (withWrittenArgv (readyMalloc stdin)) (argWorld stdin) 1048352#32 0#32
      1048372#32 1048352#32 1#32 4#32 4#32
      1624672#32 1#32 1624688#32 0#32 0#32 0#32 0#32 0#32 0#32 0#64 =
      .ok [] ⟨mt, [.i32 1048368#32, .i32 0#32], argWorld stdin⟩
  loadCount : mt.load32 1048380 = some 1#32
  saveCount : mt.store32 1623432 1#32 = some m1
  loadVec : m1.load64 1048372 = some pair
  saveVec : m1.store64 1623424 pair = some m2
  markDone : m2.store8 1623436 3#8 = some argv
  count : argv.load32 1623432 = some 1#32
  ptr : argv.load32 1623428 = some 1624736#32
  len : argv.load32 1624744 = some 3#32
  src : argv.load32 1624740 = some 1624720#32
  top : argv.load32 1624184 = some 1624792#32
  bitmap : argv.load32 1624160 = some 64#32
  dvSize : argv.load32 1624168 = some 0#32
  head : argv.load32 1624256 = some 1624664#32
  link : argv.load32 1624672 = some 1624248#32
  fit : 1624716 ≤ argv.size
  copy : (splitReusedArgv argv).copy 1624672 1624720 3 = some copied
  lookup : Coreutils.f99.n6 (Wasi.host Coreutils.module nan strict) (fuel+12)
      copied (argWorld stdin) 1048384#32 0#32 1048384#32
      1#32 1624736#32 3#32 1624672#32 1624720#32 0#32 0#32 0#32 0#32 0#32 0#32 0#32 0#64 =
    Coreutils.f99.n52 (Wasi.host Coreutils.module nan strict) (fuel+12) found wf
      1048384#32 0#32 1048384#32 b c 3#32 1624672#32 slot temp h i j k l p q
  select : found.load32 slot.toNat = some 96#32
  locale : Coreutils.f105 (Wasi.host Coreutils.module nan strict) (fuel+12) found wf
    1048384#32 0#32 1048432#32 c b = .ok [] ⟨mem, [.i32 1048384#32, .i32 0#32], w⟩
  sentinel : mem.load32 1048432 = some 4294967295#32

theorem main_to_dispatch (strict : Bool) (nan : NanChoice) (fuel : Nat) (stdin : List UInt8)
    (mem : Mem) (w : World State) (b c h i j k l p : BitVec 32) (q : BitVec 64)
    (a : Startup strict nan fuel stdin mem w b c h i j k l p q) :
    Coreutils.f99 (Wasi.host Coreutils.module nan strict) (fuel+13)
      (readyMain stdin) ⟨catInitial stdin, []⟩ 1048560#32 0#32 =
    Coreutils.f99.n64 (Wasi.host Coreutils.module nan strict) (fuel+12)
      mem w 1048384#32 0#32 1048384#32 b c 3#32 1624672#32 4294967295#32 96#32 h i j k l p q := by
  let host := Wasi.host Coreutils.module nan strict
  have fit : 1623440 ≤ (readyMain stdin).size := by
    have sz := ready_malloc_size stdin
    simp only [readyMalloc, lengths, preparedArgv, oncePrepared, argsCallback, size_writeBytes] at sz
    rw [sz]; decide
  have t := thunk_reads_frozen_argv strict nan fuel stdin [] 0#32
  dsimp only at t
  have args := t.trans a.vectorTail
  unfold Coreutils.f658 at args
  unfold preparedArgv at args
  have start := main_after_actual_argv_thunk strict nan (fuel+11) (readyMain stdin)
    a.mt a.m1 a.m2 a.argv ⟨catInitial stdin, []⟩ (argWorld stdin) 0#32 1#32 a.pair fit
    (main_flag_before_trampoline stdin) (ctor_slot_before_trampoline stdin) args
    a.loadCount a.saveCount a.loadVec a.saveVec a.markDone
  have single := main_argv_single_nonempty host (fuel+12) a.argv (argWorld stdin) 0#32
    1624736#32 a.count a.ptr a.len
  have alloc := smallbin_return_to_main host (fuel+10) a.argv (argWorld stdin) 0#32
    a.top a.bitmap a.dvSize a.head a.link a.fit
  have copy := CatMainArgCopy.main_copies_argv0 host (fuel+12) a.argv (splitReusedArgv a.argv)
    a.copied (argWorld stdin) 0#32 1624672#32 (by decide) a.src alloc a.copy
  have dispatch := CatEntry.select_cat_after_locale strict nan (fuel+12) a.found mem a.wf w
    1048384#32 0#32 1048384#32 0#32 1048384#32 b c 3#32 1624672#32 a.slot a.temp
    h i j k l p q a.select a.locale a.sentinel
  exact start.trans (single.trans (copy.trans (a.lookup.trans dispatch)))

#print axioms main_to_dispatch
end CatDefaultArguments
