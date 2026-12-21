/- Conditional whole-guest composition on the default stdin path.
   Startup.lookup and appletPrefix are unresolved continuation equalities. -/
import CatDefaultArguments
import CatDefaultReturn
import CatStdinDrain

open Wasm2Lean Wasm2Lean.Wasi CatDefaultReturn CatStdinDrain
open CatThreadBootstrap CatStartupPrefix
namespace CatDefaultFlow
set_option maxRecDepth 20000
set_option maxHeartbeats 350000
set_option linter.all false
attribute [local irreducible] Coreutils.module Coreutils.f16 Coreutils.f99 Coreutils.f99.n11
  Coreutils.f99.n64 Coreutils.f17 Coreutils.f17.n143 Coreutils.f816 Coreutils.f72 Coreutils.f813

theorem writer_after_io (m : Mem) (s : State) (cap ptr : BitVec 32) (r : Writer m cap ptr) :
    Writer (dropMem m s) cap ptr := by
  refine ⟨by rw [drop_preserves_size]; exact r.fit, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, r.allocated, ?_⟩
  all_goals
    first
    | rw [drop_preserves_byte _ _ _ (by unfold protectedByte protectedSpan; decide)]
    | rw [drop_preserves_word _ _ _ (by unfold protectedWord protectedSpan; decide)]
    | rw [drop_preserves_long _ _ _ (by unfold protectedLong protectedSpan; decide)]
  all_goals first | exact r.flag | exact r.ready | exact r.tid | exact r.owner | exact r.unlocked
                  | exact r.count | exact r.noTag | exact r.empty | exact r.cap | exact r.buffer

/-- Main releases the three-byte command name at the pointer returned by
    the checked small-bin allocation before restoring its caller's stack. -/
theorem main_tail {σ : Type} (host : Host σ) (fuel : Nat) (m mf : Mem) (w : World σ)
    (b c h i j k l p : BitVec 32) (q : BitVec 64)
    (release : Coreutils.f816 host fuel m w 1048384#32 0#32 1624672#32 =
      .ok [] ⟨mf, [.i32 1048384#32, .i32 0#32], w⟩) :
    Coreutils.f99.n11 host fuel m w 1048384#32 0#32
      1048384#32 b c 3#32 1624672#32 0#32 96#32 h i j k l p q =
      .ok [.i32 0#32] ⟨mf, [.i32 1048560#32, .i32 0#32], w⟩ := by
  rw [Coreutils.f99.n11.eq]
  simp only [I32.ofBool, I32.isZero_eq, BitVec.reduceBEq, Bool.cond_true, Bool.cond_false,
    Coreutils.f99.n20.eq, release, callRetK, decodeTuple, decodeVal,
    Coreutils.f99.n19.eq, BitVec.reduceAdd]

/-- Exact stores in the typed slot-96 caller. -/
def dispatchMemory (m2 : Mem) (vec h i j k : BitVec 32) : Mem :=
  let m5 := word m2 (vec.toNat+8) i
  let m6 := word m5 (vec.toNat+4) h
  let m7 := word m6 vec.toNat i
  let m8 := word m7 1048532 k
  let m9 := word m8 1048528 j
  let m10 := word m9 1048520 1#32
  let m11 := word m10 1048516 vec
  let m12 := word m11 1048512 vec
  word m12 1048524 (vec+12#32)

/-- Entry to exit for the actual guest under explicit remaining contracts.
    The startup record covers the remaining argument, lookup and locale
    obligations. The applet prefix reduces to the plain stdin preheader
    in the stated frame. The allocator, ArgMatches drop and release
    contracts are on the actual call arguments, including the post-I/O heap.
    The complete initial and final stores are stated in terms of the original
    input. No successful read, write, EOF, flush, or runtime return is assumed. -/
theorem conditional_copy (strict : Bool) (nan : NanChoice) (fuel lf0 : Nat)
    (stdin : List UInt8) (prior trace : List Event)
    (mem m2 m md mf : Mem)
    (w : World State) (st : Store State)
    (b c h i j k l p : BitVec 32) (q : BitVec 64)
    (vec cap ptr capacity : BitVec 32)
    (l0 l2 l3 l4 l5 l6 l7 l8 l9 l10 : BitVec 32) (l11 : BitVec 64)
    (l12 l13 l14 l15 : BitVec 32) (l16 : BitVec 64) (l17 l18 l19 : BitVec 32)
    (l20 l21 l22 l23 l24 : BitVec 64) (l25 l26 l27 : BitVec 32) (l28 : BitVec 64)
    (l29 : BitVec 32) (l30 : BitVec 64) (l31 l32 l33 l34 : BitVec 32)
    (l35 : BitVec 64) (l36 : BitVec 32) (l37 : BitVec 64)
    (startup : CatDefaultArguments.Startup strict nan fuel stdin mem w b c h i j k l p q)
    (nonzero : vec ≠ 0#32)
    (alloc : Coreutils.f813 (Wasi.host Coreutils.module nan strict) (fuel+12) mem w 1048384#32 0#32 12#32 =
      .ok [.i32 vec] ⟨m2, [.i32 1048384#32, .i32 0#32], ⟨catInitial stdin, prior⟩⟩)
    (vectorFits : vec.toNat + 12 ≤ m2.size)
    (stackFits : 1048536 ≤ m2.size)
    (appletPrefix :
      Coreutils.f17 (Wasi.host Coreutils.module nan strict) (fuel+12)
        (dispatchMemory m2 vec h i j k) ⟨catInitial stdin, prior⟩ 1048384#32 0#32 1048512#32 =
      Coreutils.f17.n143 (Wasi.host Coreutils.module nan strict) ((fuel+8)+3) (lf0+1)
        m ⟨catInitial stdin, trace⟩ 982368#32 0#32 l0 982368#32 l2 l3 l4 l5 l6 l7 l8 l9 l10
        l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 l24 l25 l26 l27 l28 l29 l30
        l31 l32 l33 l34 l35 l36 l37)
    (ready : Ready m capacity)
    (adequate : (stdin.length + 65535) / 65536 < (fuel+8)+3)
    (pendingDone : l8 = l2) (remainingDone : l3 = l31)
    (quiet : m.load8 982477 = some 0#8) (plain : l19 = 0#32)
    (writer : Writer m cap ptr)
    (noError : m.load32 982492 = some 0#32)
    (noAlloc : m.load32 982484 = some 0#32)
    (exitStatus : m.load32 1623968 = some 0#32)
    (drop : let s := catInitial stdin
      let wf := dropWorld m s trace
      Coreutils.f72 (Wasi.host Coreutils.module nan strict) ((fuel+8)+3)
        (dropMem m s) wf 982368#32 0#32 982396#32 = .ok [] ⟨md, [.i32 982368#32, .i32 0#32], wf⟩)
    (keepsExit : md.load32 1623968 = (dropMem m (catInitial stdin)).load32 1623968)
    (freeName : let wf := dropWorld m (catInitial stdin) trace
      Coreutils.f816 (Wasi.host Coreutils.module nan strict) (fuel+12) md wf 1048384#32 0#32 1624672#32 =
        .ok [] ⟨mf, [.i32 1048384#32, .i32 0#32], wf⟩)
    (keepsWriter : Writer (dropMem m (catInitial stdin)) cap ptr → Writer mf cap ptr)
    (release : Coreutils.f816 (Wasi.host Coreutils.module nan strict) ((fuel+12)+1)
      (beforeFree mf) (dropWorld m (catInitial stdin) trace) 1048544#32 0#32 ptr = .ok [] st)
    (counter : st.mem.load32 1623704 = some 4294967295#32)
    (readers : st.mem.load32 1623696 = some 1#32) :
    Coreutils.f16 (Wasi.host Coreutils.module nan strict) ((fuel+12)+4)
      (Coreutils.module.initStore (catInitial stdin)).mem ⟨catInitial stdin, []⟩ 1048576#32 0#32 =
      .ok [] ⟨finished st.mem, [.i32 1048576#32, .i32 0#32],
        ⟨{catInitial stdin with stdin := [], stdout := stdin}, drainTrace m.pages (chunks (catInitial stdin)) trace⟩⟩ := by
  have mainPrefix := CatDefaultArguments.main_to_dispatch strict nan fuel stdin
    mem w b c h i j k l p q startup
  unfold CatArgvColdIntegration.readyMain at mainPrefix
  let s := catInitial stdin
  let wf := dropWorld m s trace
  have io := preheader_returns_zero_given_drop strict nan (fuel+8) lf0 m s trace 0#32
    l0 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22
    l23 l24 l25 l26 l27 l28 l29 l30 l31 l32 l33 l34 l35 l36 l37
    0 0 false false false false (cat_descriptors stdin).1 (cat_descriptors stdin).2.1 capacity ready
    adequate pendingDone (Or.inr remainingDone) quiet plain writer.ready noError noAlloc exitStatus md drop keepsExit
  have app := appletPrefix.trans io
  unfold Coreutils.f17 at app
  let m5 := word m2 (vec.toNat+8) i
  let m6 := word m5 (vec.toNat+4) h
  let m7 := word m6 vec.toNat i
  let m8 := word m7 1048532 k
  let m9 := word m8 1048528 j
  let m10 := word m9 1048520 1#32
  let m11 := word m10 1048516 vec
  let m12 := word m11 1048512 vec
  let m13 := dispatchMemory m2 vec h i j k
  have s1 := wordStore m2 (vec.toNat+8) i (by omega)
  have s2 := wordStore m5 (vec.toNat+4) h (by simp only [m5,size_word]; omega)
  have s3 := wordStore m6 vec.toNat i (by simp only [m6,m5,size_word]; omega)
  have s4 := wordStore m7 1048532 k (by simp only [m7,m6,m5,size_word]; omega)
  have s5 := wordStore m8 1048528 j (by simp only [m8,m7,m6,m5,size_word]; omega)
  have s6 := wordStore m9 1048520 1#32 (by simp only [m9,m8,m7,m6,m5,size_word]; omega)
  have s7 := wordStore m10 1048516 vec (by simp only [m10,m9,m8,m7,m6,m5,size_word]; omega)
  have s8 := wordStore m11 1048512 vec (by simp only [m11,m10,m9,m8,m7,m6,m5,size_word]; omega)
  have s9 := wordStore m12 1048524 (vec+12#32) (by simp only [m12,m11,m10,m9,m8,m7,m6,m5,size_word]; omega)
  have step := CatEntry.dispatch_cat strict nan (fuel+12) mem m2 m5 m6 m7 m8 m9 m10 m11 m12 m13 md
    w ⟨s,prior⟩ wf 1048384#32 0#32 1048384#32 0#32 1048384#32 0#32
    1048384#32 b c 3#32 1624672#32 4294967295#32 h i j k l p q vec 0#32 nonzero (by decide)
    alloc s1 s2 s3 s4 s5 s6 s7 s8 s9 app
  have tail := main_tail (Wasi.host Coreutils.module nan strict) (fuel+12) md mf wf
    b c h i j k l p q freeName
  exact root_after_main strict nan (fuel+12) stdin mf wf cap ptr st
    (mainPrefix.trans (step.trans tail)) (keepsWriter (writer_after_io m s cap ptr writer))
    release counter readers

#print axioms writer_after_io
#print axioms main_tail
#print axioms conditional_copy
end CatDefaultFlow
