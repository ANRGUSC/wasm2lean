/- First-thread startup and actual empty root destructor list. -/
import Coreutils
import CatStartupPrefix
import CatMainEntryByte

open Wasm2Lean
namespace CatThreadBootstrap
open Wasi CatStartupPrefix
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option linter.all false

def oneBytes : List UInt8 := [1,0,0,0,0,0,0,0]
def oneStore (m : Mem) (a : Nat) : Mem := writeBytes m a oneBytes

theorem one_store (m : Mem) (a : Nat) (fit : a+8 ≤ m.size) :
    m.store64 a 1#64 = some (oneStore m a) := by
  rw [Mem.store64_eq]
  simp only [Mem.store64Impl, fit, ↓reduceIte, Option.some.injEq]
  rfl

theorem zero64_of_tail (m : Mem) (a : Nat) (fit : a+8 ≤ m.size)
    (zero : ∀ i, a ≤ i → m.bytes.get! i = 0) : m.load64 a = some 0#64 := by
  rw [Mem.load64_eq]
  simp only [Mem.load64Impl, fit, ↓reduceIte, Mem.readLE]
  rw [zero a (by omega), zero (a+1) (by omega), zero (a+1+1) (by omega),
      zero (a+1+1+1) (by omega), zero (a+1+1+1+1) (by omega),
      zero (a+1+1+1+1+1) (by omega), zero (a+1+1+1+1+1+1) (by omega),
      zero (a+1+1+1+1+1+1+1) (by omega)]
  rfl

theorem crt_leaves_thread_bytes (m : Mem) (a : Nat)
    (lower : 1623676 ≤ a) (upper : a+8 ≤ 1624024) :
    (initAlloc (initGuarded m)).load64 a = m.load64 a := by
  have leave (q : Mem) (b : Nat) (v : BitVec 32) (h : a+8 ≤ b ∨ b+4 ≤ a) :
      (word q b v).load64 a = q.load64 a := by
    apply load64_after_away
    simpa [le] using h
  dsimp only [initAlloc, initGuarded]
  rw [leave _ _ _ (by omega), leave _ _ _ (by omega),
      leave _ _ _ (by omega), leave _ _ _ (by omega),
      leave _ _ _ (by omega), leave _ _ _ (by omega),
      leave _ _ _ (by omega), leave _ _ _ (by omega), leave _ _ _ (by omega)]

/-- The actual zero TLS counters cause the first-thread branch to set both
    counters to one and reach the state before calling the main trampoline. -/
theorem first_thread {σ : Type} (host : Host σ) (fuel : Nat) (m : Mem) (w : World σ)
    (cached : m.load64 1623752 = some 0#64)
    (serial : m.load64 1623760 = some 0#64)
    (fit : 1623768 ≤ m.size) :
    Coreutils.f126 host (fuel+2) m w 1048576#32 0#32 =
      Coreutils.f126.n1 host (fuel+1) (oneStore (oneStore m 1623760) 1623752) w
        1048560#32 0#32 1048560#32 1#64 0#64 0#64 1#32 := by
  have hs := one_store m 1623760 fit
  have hc := one_store (oneStore m 1623760) 1623752
    (by simp [oneStore, size_writeBytes]; omega)
  rw [Coreutils.f126.eq_succ, Coreutils.f126.n0.eq]
  simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.zero_add,
    cached, serial, optK, bne_self_eq_false, BitVec.reduceBEq, Bool.cond_false,
    Bool.cond_true, I32.ofBool, I32.isZero_eq, sealv_eq, BitVec.reduceSub,
    Coreutils.f126.n2.eq_succ, Coreutils.f126.n5.eq, Nat.reduceAdd, BitVec.reduceAdd,
    hs, hc]

theorem first_thread_from_initial
    (strict : Bool) (nan : NanChoice) (fuel : Nat) (stdin : List UInt8) :
    let m := initAlloc (initGuarded (Coreutils.module.initStore (catInitial stdin)).mem)
    let w : World State := ⟨catInitial stdin, []⟩
    Coreutils.f126 (Wasi.host Coreutils.module nan strict) (fuel+2) m w 1048576#32 0#32 =
      Coreutils.f126.n1 (Wasi.host Coreutils.module nan strict) (fuel+1)
        (oneStore (oneStore m 1623760) 1623752) w 1048560#32 0#32 1048560#32
        1#64 0#64 0#64 1#32 := by
  let raw := (Coreutils.module.initStore (catInitial stdin)).mem
  have sz : raw.size = 1638400 := by
    rw [show raw.size = _ from init_memory_size _ _, CatInitialMachine.exact_mem_pages]; rfl
  have z (a : Nat) (lo : 1623676 ≤ a) (hi : a+8 ≤ 1624024) :
      (initAlloc (initGuarded raw)).load64 a = some 0#64 := by
    rw [crt_leaves_thread_bytes _ _ lo hi]
    exact zero64_of_tail raw a (by omega)
      (fun i h => CatInitialMachine.zero_byte_after_data stdin i (by omega))
  dsimp only
  exact first_thread _ _ _ _ (z 1623752 (by decide) (by decide))
    (z 1623760 (by decide) (by decide))
    (by change 1623768 ≤ (initAlloc (initGuarded raw)).size
        simp [initAlloc, initGuarded, size_word, sz])

theorem destructors {σ : Type} (host : Host σ) (fuel : Nat) (m : Mem) (w : World σ) (sp g1 : BitVec 32) :
    Coreutils.f799 host (fuel+2) m w sp g1 = .ok [] ⟨m, [.i32 sp, .i32 g1], w⟩ := by
  rw [Coreutils.f799.eq_succ, Coreutils.f799.n0.eq]
  simp only [Coreutils.f798.eq_succ, Coreutils.f798.n0.eq, callRetK, decodeTuple, decodeVal]

def mainThreadMem (m : Mem) : Mem :=
  oneStore (oneStore (oneStore m 1623760) 1623752) 1623736

/-- Real bootstrap stores do not touch the decoded Once-cell flag read by
    coreutils main. No assumption on the stdin bytes is needed. -/
theorem main_flag_before_trampoline (stdin : List UInt8) :
    (mainThreadMem (initAlloc (initGuarded (Coreutils.module.initStore (catInitial stdin)).mem))).load8 1623436 =
      some 0#8 := by
  let m := (Coreutils.module.initStore (catInitial stdin)).mem
  have sz : m.size = 1638400 := by
    rw [show m.size = _ from init_memory_size _ _, CatInitialMachine.exact_mem_pages]; rfl
  have flag : m.load8 1623436 = some 0#8 :=
    CatInitialMachine.zero_load8_of_byte m _ (by omega) (CatMainEntryByte.flag_zero stdin)
  have above (q : Mem) (b : Nat) (xs : List UInt8) (lt : 1623436 < b) :
      (writeBytes q b xs).load8 1623436 = q.load8 1623436 :=
    load8_after_away _ _ _ _ (Or.inl lt)
  change (mainThreadMem (initAlloc (initGuarded m))).load8 1623436 = _
  dsimp only [mainThreadMem, initAlloc, initGuarded, word, oneStore]
  rw [above _ _ _ (by decide),
      above _ _ _ (by decide),
      above _ _ _ (by decide),
      above _ _ _ (by decide),
      above _ _ _ (by decide),
      above _ _ _ (by decide),
      above _ _ _ (by decide),
      above _ _ _ (by decide),
      above _ _ _ (by decide),
      above _ _ _ (by decide),
      above _ _ _ (by decide),
      above _ _ _ (by decide), flag]

/-- The actual argument constructor word is also unchanged by CRT stores. -/
theorem ctor_slot_before_trampoline (stdin : List UInt8) :
    (mainThreadMem (initAlloc (initGuarded (Coreutils.module.initStore (catInitial stdin)).mem))).load32 1623424 =
      some 273#32 := by
  let m := (Coreutils.module.initStore (catInitial stdin)).mem
  have value : m.load32 1623424 = some 273#32 := CatMainEntryByte.ctor_slot_word stdin
  have above (q : Mem) (b : Nat) (xs : List UInt8) (lt : 1623428 ≤ b) :
      (writeBytes q b xs).load32 1623424 = q.load32 1623424 :=
    load32_after_away _ _ _ _ (Or.inl lt)
  change (mainThreadMem (initAlloc (initGuarded m))).load32 1623424 = _
  dsimp only [mainThreadMem, initAlloc, initGuarded, word, oneStore]
  rw [above _ _ _ (by decide),
      above _ _ _ (by decide),
      above _ _ _ (by decide),
      above _ _ _ (by decide),
      above _ _ _ (by decide),
      above _ _ _ (by decide),
      above _ _ _ (by decide),
      above _ _ _ (by decide),
      above _ _ _ (by decide),
      above _ _ _ (by decide),
      above _ _ _ (by decide),
      above _ _ _ (by decide), value]

#print axioms ctor_slot_before_trampoline
#print axioms main_flag_before_trampoline
/-- The exact typed main trampoline is the only call left open on the root's
    successful path. A completed thread-runtime flag carries the normal return. -/
theorem first_thread_main_return (strict : Bool) (nan : NanChoice) (fuel : Nat)
    (m mf : Mem) (w wf : World State)
    (start : Coreutils.f126 (Wasi.host Coreutils.module nan strict) (fuel+2) m w 1048576#32 0#32 =
      Coreutils.f126.n1 (Wasi.host Coreutils.module nan strict) (fuel+1)
        (oneStore (oneStore m 1623760) 1623752) w 1048560#32 0#32 1048560#32
        1#64 0#64 0#64 1#32)
    (fit : 1623768 ≤ m.size)
    (main : Coreutils.f97 (Wasi.host Coreutils.module nan strict) (fuel+1)
      (mainThreadMem m) w 1048560#32 0#32 31#32 =
      .ok [.i32 0#32] ⟨mf, [.i32 1048560#32, .i32 0#32], wf⟩)
    (doneFlag : mf.load8 1623768 = some 3#8) :
    Coreutils.f126 (Wasi.host Coreutils.module nan strict) (fuel+2) m w 1048576#32 0#32 =
      .ok [.i32 0#32] ⟨mf, [.i32 1048576#32, .i32 0#32], wf⟩ := by
  have saved := one_store (oneStore (oneStore m 1623760) 1623752) 1623736
    (by simp [oneStore, size_writeBytes]; omega)
  rw [start, Coreutils.f126.n1.eq]
  simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.reduceAdd, saved, optK]
  change Coreutils.f97 _ _ (mainThreadMem m) _ _ _ _ = _ at main
  dsimp only [mainThreadMem] at main
  rw [main]
  simp only [callRetK, decodeTuple, decodeVal, doneFlag,
    (show BitVec.setWidth 32 3#8 = 3#32 from rfl), BitVec.reduceBEq,
    I32.ofBool, I32.isZero_eq, sealv_eq, Bool.cond_true, Bool.cond_false,
    Coreutils.f126.n3.eq, BitVec.reduceAdd, BitVec.zero_and]

/-- Compose the root on the first-thread path with exact initialization,
    constructor, typed trampoline continuation, and destructor behavior. -/
theorem exact_root_conditional_main (strict : Bool) (nan : NanChoice) (fuel : Nat)
    (stdin : List UInt8) (mf : Mem) (wf : World State)
    (main : let m := initAlloc (initGuarded (Coreutils.module.initStore (catInitial stdin)).mem)
      Coreutils.f97 (Wasi.host Coreutils.module nan strict) (fuel+1)
        (mainThreadMem m) ⟨catInitial stdin, []⟩ 1048560#32 0#32 31#32 =
        .ok [.i32 0#32] ⟨mf, [.i32 1048560#32, .i32 0#32], wf⟩)
    (doneFlag : mf.load8 1623768 = some 3#8) :
    Coreutils.f16 (Wasi.host Coreutils.module nan strict) (fuel+3)
      (Coreutils.module.initStore (catInitial stdin)).mem ⟨catInitial stdin, []⟩ 1048576#32 0#32 =
      .ok [] ⟨mf, [.i32 1048576#32, .i32 0#32], wf⟩ := by
  let raw := (Coreutils.module.initStore (catInitial stdin)).mem
  let m := initAlloc (initGuarded raw)
  have sizeRaw : raw.size = 1638400 := by
    rw [show raw.size = _ from init_memory_size _ _, CatInitialMachine.exact_mem_pages]; rfl
  have sizeInit : m.size = 1638400 := by
    simp only [m, initAlloc, initGuarded, size_word, sizeRaw]
  obtain ⟨guard, mark, init⟩ := from_initial_memory strict nan (fuel+1) stdin
  have start := first_thread_from_initial strict nan fuel stdin
  have app := first_thread_main_return strict nan fuel m mf ⟨catInitial stdin, []⟩ wf
    start (by omega) main doneFlag
  have ctors := constructors (Wasi.host Coreutils.module nan strict) (fuel+1)
    m ⟨catInitial stdin, []⟩ 1048576#32 0#32
  have dtors := destructors (Wasi.host Coreutils.module nan strict) fuel mf wf 1048576#32 0#32
  dsimp only [m, raw] at ctors app
  rw [show fuel+1+1 = fuel+2 from rfl] at ctors init
  rw [Coreutils.f16.eq_succ, Coreutils.f16.n0.eq]
  simp only [BitVec.zero_add, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.reduceAdd,
    guard, mark, init, ctors, app, dtors, optK, I32.isZero_eq, BitVec.reduceBEq,
    Bool.cond_true, callRetK, decodeTuple, decodeVal]

theorem first_thread_default_shutdown (strict : Bool) (nan : NanChoice) (fuel : Nat)
    (m mf mr : Mem) (w wf : World State)
    (start : Coreutils.f126 (Wasi.host Coreutils.module nan strict) (fuel+2) m w 1048576#32 0#32 =
      Coreutils.f126.n1 (Wasi.host Coreutils.module nan strict) (fuel+1)
        (oneStore (oneStore m 1623760) 1623752) w 1048560#32 0#32 1048560#32
        1#64 0#64 0#64 1#32)
    (fit : 1623768 ≤ m.size)
    (main : Coreutils.f97 (Wasi.host Coreutils.module nan strict) (fuel+1)
      (mainThreadMem m) w 1048560#32 0#32 31#32 =
      .ok [.i32 0#32] ⟨mf, [.i32 1048560#32, .i32 0#32], wf⟩)
    (openFlag : mf.load8 1623768 = some 0#8)
    (fits : 1048576 ≤ mf.size)
    (shutdown : Coreutils.f127 (Wasi.host Coreutils.module nan strict) (fuel+1)
      (writeBytes mf 1048575 [1]) wf 1048560#32 0#32 1048575#32 =
      .ok [] ⟨mr, [.i32 1048560#32, .i32 0#32], wf⟩) :
    Coreutils.f126 (Wasi.host Coreutils.module nan strict) (fuel+2) m w 1048576#32 0#32 =
      .ok [.i32 0#32] ⟨mr, [.i32 1048576#32, .i32 0#32], wf⟩ := by
  have saved := one_store (oneStore (oneStore m 1623760) 1623752) 1623736
    (by simp [oneStore, size_writeBytes]; omega)
  rw [start, Coreutils.f126.n1.eq]
  simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.reduceAdd, saved, optK]
  change Coreutils.f97 _ _ (mainThreadMem m) _ _ _ _ = _ at main
  dsimp only [mainThreadMem] at main
  rw [main]
  have mark := byte_store_matches mf 1048575 1#8 fits
  simp only [callRetK, decodeTuple, decodeVal, openFlag,
    (show BitVec.setWidth 32 0#8 = 0#32 from rfl), BitVec.reduceBEq,
    I32.ofBool, I32.isZero_eq, sealv_eq, Bool.cond_true, Bool.cond_false,
    Coreutils.f126.n3.eq, BitVec.reduceAdd, BitVec.zero_and, optK, mark,
    (show BitVec.setWidth 8 1#32 = 1#8 from rfl), BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.reduceAdd]
  rw [show writeBytes mf 1048575 [UInt8.ofNat 1] = writeBytes mf 1048575 [1] from rfl, shutdown]
  rfl

/-- Root normal return with the actually observed f127 shutdown edge. The
    typed applet/trampoline result and precise f127 call result are explicit. -/
theorem exact_root_conditional_default_shutdown (strict : Bool) (nan : NanChoice) (fuel : Nat)
    (stdin : List UInt8) (mf mr : Mem) (wf : World State)
    (main : let m := initAlloc (initGuarded (Coreutils.module.initStore (catInitial stdin)).mem)
      Coreutils.f97 (Wasi.host Coreutils.module nan strict) (fuel+1)
        (mainThreadMem m) ⟨catInitial stdin, []⟩ 1048560#32 0#32 31#32 =
        .ok [.i32 0#32] ⟨mf, [.i32 1048560#32, .i32 0#32], wf⟩)
    (unstartedShutdown : mf.load8 1623768 = some 0#8)
    (shutdownFrame : 1048576 ≤ mf.size)
    (shutdown : Coreutils.f127 (Wasi.host Coreutils.module nan strict) (fuel+1)
      (writeBytes mf 1048575 [1]) wf 1048560#32 0#32 1048575#32 =
      .ok [] ⟨mr, [.i32 1048560#32, .i32 0#32], wf⟩) :
    Coreutils.f16 (Wasi.host Coreutils.module nan strict) (fuel+3)
      (Coreutils.module.initStore (catInitial stdin)).mem ⟨catInitial stdin, []⟩ 1048576#32 0#32 =
      .ok [] ⟨mr, [.i32 1048576#32, .i32 0#32], wf⟩ := by
  let raw := (Coreutils.module.initStore (catInitial stdin)).mem
  let m := initAlloc (initGuarded raw)
  have sizeRaw : raw.size = 1638400 := by
    rw [show raw.size = _ from init_memory_size _ _, CatInitialMachine.exact_mem_pages]; rfl
  have sizeInit : m.size = 1638400 := by
    simp only [m, initAlloc, initGuarded, size_word, sizeRaw]
  obtain ⟨guard, mark, init⟩ := from_initial_memory strict nan (fuel+1) stdin
  have start := first_thread_from_initial strict nan fuel stdin
  have app := first_thread_default_shutdown strict nan fuel m mf mr ⟨catInitial stdin, []⟩ wf
    start (by omega) main unstartedShutdown shutdownFrame shutdown
  have ctors := constructors (Wasi.host Coreutils.module nan strict) (fuel+1)
    m ⟨catInitial stdin, []⟩ 1048576#32 0#32
  have dtors := destructors (Wasi.host Coreutils.module nan strict) fuel mr wf 1048576#32 0#32
  dsimp only [m, raw] at ctors app
  rw [show fuel+1+1 = fuel+2 from rfl] at ctors init
  rw [Coreutils.f16.eq_succ, Coreutils.f16.n0.eq]
  simp only [BitVec.zero_add, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.reduceAdd,
    guard, mark, init, ctors, app, dtors, optK, I32.isZero_eq, BitVec.reduceBEq,
    Bool.cond_true, callRetK, decodeTuple, decodeVal]

#print axioms first_thread_default_shutdown
#print axioms exact_root_conditional_default_shutdown
#print axioms first_thread_main_return
#print axioms exact_root_conditional_main
#print axioms first_thread
#print axioms first_thread_from_initial
#print axioms destructors
/-- Every actual CRT and TLS write below the allocator's header is disjoint
    from the two cold-start allocator words. -/
theorem main_preserves_heap_word (m : Mem) (a : Nat) (above : 1624084 ≤ a) :
    (mainThreadMem (initAlloc (initGuarded m))).load32 a = m.load32 a := by
  have leave (q : Mem) (b : Nat) (xs : List UInt8) (below : b + xs.length ≤ a) :
      (writeBytes q b xs).load32 a = q.load32 a :=
    load32_after_away _ _ _ _ (Or.inr below)
  dsimp only [mainThreadMem, initAlloc, initGuarded, word, oneStore]
  repeat' first | rw [leave _ _ _ (by simp [oneBytes, le]; omega)] | rfl

theorem allocator_first_words_before_trampoline (stdin : List UInt8) :
    let m := Coreutils.module.initStore (catInitial stdin)
    let ready := mainThreadMem (initAlloc (initGuarded m.mem))
    ready.load32 1624184 = some 0#32 ∧ ready.load32 1624632 = some 0#32 := by
  dsimp only
  rw [main_preserves_heap_word _ _ (by decide), main_preserves_heap_word _ _ (by decide)]
  exact CatInitialMachine.allocator_first_words_zero stdin

#print axioms main_preserves_heap_word
#print axioms allocator_first_words_before_trampoline
theorem initialized_allocator_word_before_trampoline (stdin : List UInt8) (a : Nat)
    (low : 1624084 ≤ a) (high : a+4 ≤ 1638400) :
    let m := Coreutils.module.initStore (catInitial stdin)
    (mainThreadMem (initAlloc (initGuarded m.mem))).load32 a = some 0#32 := by
  dsimp only
  rw [main_preserves_heap_word _ _ low]
  let m := (Coreutils.module.initStore (catInitial stdin)).mem
  have size : m.size = 1638400 := by
    rw [show m.size = _ from init_memory_size _ _, CatInitialMachine.exact_mem_pages]
    rfl
  exact CatInitialMachine.zero_load32_of_tail m a (by omega)
    (fun i h => CatInitialMachine.zero_byte_after_data stdin i (by omega))

#print axioms initialized_allocator_word_before_trampoline
end CatThreadBootstrap
