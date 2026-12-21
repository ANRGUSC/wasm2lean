/- Exact compiled coreutils main entry on the initial argument Once-cell path. -/
import Coreutils
import Showcase.AbstractCalls
import Showcase.WasiWordBridge
import Showcase.WasiFrameWrites

open Wasm2Lean
namespace CatMainFirstStep
open Wasi

def argsCallback (m : Mem) : Mem := writeBytes m 1048512 (le 4 1623424)

theorem main_enters_initialized_arguments {σ : Type} (host : Host σ) (fuel : Nat)
    (m mi : Mem) (w wi : World σ) (g1 : BitVec 32)
    (startupFlag : m.load8 1623436 = some 0#8)
    (frame : 1048516 ≤ m.size)
    (initialized : Coreutils.f100 host fuel (argsCallback m) w 1048384#32 g1 1048512#32 =
      .ok [] ⟨mi, [.i32 1048384#32, .i32 g1], wi⟩) :
    Coreutils.f99 host (fuel+1) m w 1048560#32 g1 =
      Coreutils.f99.n1 host fuel mi wi 1048384#32 g1 1048384#32
        0#32 0#32 0#32 0#32 0#32 0#32 0#32 0#32 0#32 0#32 0#32 0#32 0#64 := by
  have cb := stored_word_matches_host m 1048512 1623424#32 frame
  change Coreutils.f100 _ _ (writeBytes m 1048512 (le 4 1623424)) _ _ _ _ = _ at initialized
  -- Keep Nanoda from reducing the recursive f99 continuation during rewriting.
  abstract_calls [@Coreutils.f99.eq_succ, @Coreutils.f99.n0.eq, initialized, cb, startupFlag]
  as_aux_lemma =>
    simp only [*, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.zero_add, Nat.reduceAdd,
      BitVec.reduceSub, BitVec.reduceAdd, optK,
      (show BitVec.setWidth 32 0#8 = 0#32 from rfl), BitVec.reduceBEq,
      I32.ofBool, I32.isZero_eq, Bool.cond_true, Bool.cond_false,
      callRetK, decodeTuple, decodeVal]

def oncePrepared (m : Mem) : Mem :=
  writeBytes (writeBytes m 1623436 [2]) 1048512 (le 4 0)

theorem argument_once_calls_init_node {σ : Type} (host : Host σ) (fuel : Nat)
    (m : Mem) (w : World σ) (g1 : BitVec 32)
    (flag : m.load8 1623436 = some 0#8)
    (callback : m.load32 1048512 = some 1623424#32)
    (fit : 1623440 ≤ m.size) :
    Coreutils.f100 host (fuel+1) m w 1048384#32 g1 1048512#32 =
      Coreutils.f100.n5 host fuel (oncePrepared m) w 1048368#32 g1
        1048512#32 1048368#32 0#32 1623424#32 := by
  let marked := writeBytes m 1623436 [UInt8.ofNat 2]
  have lock := byte_store_matches m 1623436 2#8 (by omega)
  have keep : marked.load32 1048512 = some 1623424#32 := by
    rw [show marked.load32 1048512 = m.load32 1048512 from load32_after_away _ _ _ _ (Or.inl (by decide))]
    exact callback
  have clear := stored_word_matches_host marked 1048512 0#32
    (by dsimp only [marked]; rw [size_writeBytes]; omega)
  rw [Coreutils.f100.eq_succ, Coreutils.f100.n0.eq]
  simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.zero_add, Nat.add_zero,
    flag, optK, BitVec.reduceSub, (show BitVec.setWidth 32 0#8 = 0#32 from rfl),
    (show BitVec.ult 0#32 2#32 = true from by decide), I32.ofBool, I32.isZero_eq, sealv_eq,
    BitVec.reduceBEq, Bool.cond_false, Bool.cond_true, Coreutils.f100.n1.eq,
    (show BitVec.setWidth 8 2#32 = 2#8 from rfl), lock]
  dsimp only [marked] at keep clear
  rw [keep]
  simp only [optK, clear, I32.ofBool, I32.isZero_eq, sealv_eq, BitVec.reduceBEq,
    (show (0#32 != 1#32) = true from by decide), Bool.cond_false, Bool.cond_true]
  rfl

#print axioms argument_once_calls_init_node
#print axioms main_enters_initialized_arguments
/-- The canonical uninitialized Once-cell calls the real typed argument thunk.
The thunk must return the Rust vector fields in the ABI return slot. -/
theorem argument_once_installs_thunk_result (strict : Bool) (nan : NanChoice) (fuel : Nat)
    (m mt m1 m2 m3 : Mem) (w wt : World Wasi.State) (g1 count : BitVec 32)
    (vec : BitVec 64)
    (slot : m.load32 1623424 = some 273#32)
    (thunk : invoke (Wasi.host Coreutils.module nan strict) fuel Coreutils.module 658
        [.i32 1048372#32] ⟨m, [.i32 1048368#32, .i32 g1], w⟩ =
      .ok [] ⟨mt, [.i32 1048368#32, .i32 g1], wt⟩)
    (loadCount : mt.load32 1048380 = some count)
    (saveCount : mt.store32 1623432 count = some m1)
    (loadVec : m1.load64 1048372 = some vec)
    (saveVec : m1.store64 1623424 vec = some m2)
    (markDone : m2.store8 1623436 3#8 = some m3) :
    Coreutils.f100.n5 (Wasi.host Coreutils.module nan strict) fuel m w
      1048368#32 g1 1048512#32 1048368#32 0#32 1623424#32 =
    Coreutils.f100.n3 (Wasi.host Coreutils.module nan strict) fuel m3 wt
      1048368#32 g1 1048512#32 1048368#32 0#32 1623424#32 := by
  have dispatch : callIndirectFn (mkEnv Coreutils.module (Wasi.host Coreutils.module nan strict) fuel)
      0 ⟨[.i32], []⟩ 273#32 [.i32 1048372#32] ⟨m, [.i32 1048368#32, .i32 g1], w⟩ = .ok [] ⟨mt, [.i32 1048368#32, .i32 g1], wt⟩ := by
    have ts : Coreutils.module.staticTable = true := by kernel_rfl
    have idx : tableLookup Coreutils.module.elems 273 = some 658 := by rw [tableLookup_eq]; kernel_rfl
    have sig : Coreutils.module.funcType 658 = some ⟨[.i32], []⟩ := by kernel_rfl
    have imports : Coreutils.module.nImportedFuncs = 14 := by kernel_rfl
    have defined : ¬ 658 < Coreutils.module.nImportedFuncs := by rw [imports]; decide
    simp only [callIndirectFn, mkEnv, Wasi.host, ts, idx, sig, callFn, defined, BitVec.toNat_ofNat,
      Nat.reducePow, Nat.reduceMod, Nat.not_lt_zero, Bool.false_eq_true, not_false_eq_true, false_or,
      ↓reduceIte]
    exact thunk
  rw [Coreutils.f100.n5.eq]
  simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.add_zero, Nat.zero_add,
    Nat.reduceAdd, BitVec.reduceAdd, slot, optK, dispatch, callRetK, decodeTuple, decodeVal,
    loadCount, saveCount, loadVec, saveVec, show BitVec.setWidth 8 3#32 = 3#8 from rfl, markDone]

#print axioms argument_once_installs_thunk_result
/-- The actual no-options vector has one string of length three. The length
   and pointer are representation facts, not assumptions about a second CLI. -/
theorem main_argv_single_nonempty {σ : Type} (host : Host σ) (fuel : Nat)
    (m : Mem) (w : World σ) (g1 vec : BitVec 32)
    (count : m.load32 1623432 = some 1#32)
    (ptr : m.load32 1623428 = some vec)
    (len : m.load32 (vec + 8#32).toNat = some 3#32) :
    Coreutils.f99.n1 host fuel m w 1048384#32 g1 1048384#32
       0#32 0#32 0#32 0#32 0#32 0#32 0#32 0#32 0#32 0#32 0#32 0#32 0#64 =
    Coreutils.f99.n3 host fuel m w 1048384#32 g1 1048384#32
       1#32 vec 3#32 0#32 0#32 0#32 0#32 0#32 0#32 0#32 0#32 0#32 0#64 := by
  rw [Coreutils.f99.n1.eq]
  simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.zero_add, Nat.add_zero,
    optK, count, ptr, len, BitVec.reduceBEq, I32.ofBool, I32.isZero_eq, Bool.cond_true, Bool.cond_false]

#print axioms main_argv_single_nonempty
/-- Compose actual f99 startup, Once-cell capture and f100 return.
Only the real linked f658 computation and its ABI return fields are deferred. -/
theorem main_after_actual_argv_thunk (strict : Bool) (nan : NanChoice) (fuel : Nat)
    (m mt m1 m2 m3 : Mem) (w wt : World Wasi.State) (g1 count : BitVec 32)
    (vec : BitVec 64)
    (fit : 1623440 ≤ m.size)
    (flag : m.load8 1623436 = some 0#8)
    (slot : m.load32 1623424 = some 273#32)
    (thunk : invoke (Wasi.host Coreutils.module nan strict) fuel Coreutils.module 658
        [.i32 1048372#32] ⟨oncePrepared (argsCallback m), [.i32 1048368#32, .i32 g1], w⟩ =
      .ok [] ⟨mt, [.i32 1048368#32, .i32 g1], wt⟩)
    (loadCount : mt.load32 1048380 = some count)
    (saveCount : mt.store32 1623432 count = some m1)
    (loadVec : m1.load64 1048372 = some vec)
    (saveVec : m1.store64 1623424 vec = some m2)
    (markDone : m2.store8 1623436 3#8 = some m3) :
    Coreutils.f99 (Wasi.host Coreutils.module nan strict) (fuel+2) m w 1048560#32 g1 =
    Coreutils.f99.n1 (Wasi.host Coreutils.module nan strict) (fuel+1) m3 wt
      1048384#32 g1 1048384#32
      0#32 0#32 0#32 0#32 0#32 0#32 0#32 0#32 0#32 0#32 0#32 0#32 0#64 := by
  have bitFit : 1048516 ≤ m.size := by omega
  have otherFit : 1623440 ≤ (argsCallback m).size := by simpa [argsCallback] using fit
  have flagKept : (argsCallback m).load8 1623436 = some 0#8 := by
    rw [argsCallback, load8_after_away _ _ _ _ (Or.inr (by decide))]
    exact flag
  have selected : (argsCallback m).load32 1048512 = some 1623424#32 :=
    load_written_word _ _ 1623424#32 bitFit
  have slotKept : (oncePrepared (argsCallback m)).load32 1623424 = some 273#32 := by
    unfold oncePrepared argsCallback
    rw [load32_after_away _ _ _ _ (Or.inr (by decide)),
        load32_after_away _ _ _ _ (Or.inl (by decide)),
        load32_after_away _ _ _ _ (Or.inr (by decide))]
    exact slot
  have finished : Coreutils.f100 (Wasi.host Coreutils.module nan strict) (fuel+1) (argsCallback m)
      w 1048384#32 g1 1048512#32 =
      .ok [] ⟨m3, [.i32 1048384#32, .i32 g1], wt⟩ := by
    rw [argument_once_calls_init_node _ _ _ _ _ flagKept selected otherFit,
        argument_once_installs_thunk_result strict nan fuel (oncePrepared (argsCallback m)) mt m1 m2 m3 w wt g1 count vec slotKept thunk
          loadCount saveCount loadVec saveVec markDone,
        Coreutils.f100.n3.eq]
    all_goals rfl
  exact main_enters_initialized_arguments _ _ _ _ _ _ _ flag bitFit finished

#print axioms main_after_actual_argv_thunk
/-- The real argument capture and Once-cell stores preserve allocator-word loads. -/
theorem arg_preamble_preserves_heap_word (m : Mem) (a : Nat) (above : 1624084 ≤ a) :
    (oncePrepared (argsCallback m)).load32 a = m.load32 a := by
  have leave (q : Mem) (p : Nat) (xs : List UInt8) (apart : p + xs.length ≤ a) :
      (writeBytes q p xs).load32 a = q.load32 a :=
    load32_after_away _ _ _ _ (Or.inr apart)
  unfold argsCallback oncePrepared
  rw [leave _ _ _ (by simp [le]; omega), leave _ _ _ (by simp; omega), leave _ _ _ (by simp [le]; omega)]

#print axioms arg_preamble_preserves_heap_word
end CatMainFirstStep
