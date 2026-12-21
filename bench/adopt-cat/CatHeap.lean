/- Canonical no-option cat cleanup. The only heap input is a finite
   layout at the preheader. No read/write success, post-EOF layout,
   destructor return, or allocator frame is assumed. -/
import CatHeapDrop
import CatDefaultFlow

open Wasm2Lean Wasm2Lean.Wasi CatDefaultReturn CatStdinDrain
open CatThreadBootstrap CatStartupPrefix CatDefaultFlow CatHeapTrace CatHeapData
namespace CatHeap
set_option maxRecDepth 30000
set_option maxHeartbeats 400000
attribute [local irreducible] Coreutils.module Coreutils.f16 Coreutils.f17 Coreutils.f17.n143
  Coreutils.f72 Coreutils.f816 Coreutils.f813

/-- The finite set of 351 initial words used by the destructor and both
    subsequent frees, plus the largest accessed end offset. -/
abbrev Layout (m : Mem) := Trace.Models m seed

theorem afterIo {m : Mem} (s : State) (h : Layout m) : Layout (dropMem m s) := by
  refine ⟨by rw [drop_preserves_size]; exact h.size, ?_⟩
  intro a v aligned found
  have safe : protectedWord a := by
    apply Classical.byContradiction
    intro bad
    unfold protectedWord protectedSpan at bad
    have absent : ¬ ((982368 ≤ a ∧ a+4 ≤ 982528) ∨
        (1048224 ≤ a ∧ a+4 ≤ 1623772) ∨ 1624160 ≤ a) := by omega
    rw [seed, ite_eq_right absent] at found
    contradiction
  rw [drop_preserves_word _ _ _ safe]
  exact h.load a v aligned found

theorem beforeWriter {m : Mem} (h : Trace.Models m (mainPath.update seed)) :
    Trace.Models (beforeFree m) writerModel := by
  refine ⟨by simpa only [beforeFree, size_word, oneStore, size_writeBytes] using h.size, ?_⟩
  intro a v aligned found
  unfold writerModel at found
  split at found
  · rename_i lower
    have away (n : Mem) (b : Nat) (xs : List UInt8) (endp : b + xs.length ≤ 1624160) :
        (writeBytes n b xs).load32 a = n.load32 a :=
      load32_after_away _ _ _ _ (Or.inr (Nat.le_trans endp lower))
    simp (disch := decide) only [beforeFree, word, oneStore, away]
    exact h.load a v aligned found
  · contradiction

theorem byte_eq {m n : Mem} (frame : Trace.Frame m n) (a : Nat) (below : a+1 ≤ 1624160)
    (fit : 1624160 ≤ m.size) : n.load8 a = m.load8 a := by
  rw [Mem.load8_eq_some (by rw [frame.size]; omega), Mem.load8_eq_some (by omega)]
  exact congrArg some (Mem.read8_congr fun i hi => frame.byte _ (Or.inl (by omega)))

theorem word_eq {m n : Mem} (frame : Trace.Frame m n) (a : Nat) (below : a+4 ≤ 1624160)
    (fit : 1624160 ≤ m.size) : n.load32 a = m.load32 a := by
  rw [Mem.load32_eq_some (by rw [frame.size]; omega), Mem.load32_eq_some (by omega)]
  exact congrArg some (Mem.read32_congr fun i hi => frame.byte _ (Or.inl (by omega)))

theorem long_eq {m n : Mem} (frame : Trace.Frame m n) (a : Nat) (below : a+8 ≤ 1624160)
    (fit : 1624160 ≤ m.size) : n.load64 a = m.load64 a := by
  rw [Mem.load64_eq_some (by rw [frame.size]; omega), Mem.load64_eq_some (by omega)]
  exact congrArg some (Mem.read64_congr fun i hi => frame.byte _ (Or.inl (by omega)))

theorem keepWriter {m n : Mem} (frame : Trace.Frame m n) (fit : 1624160 ≤ m.size)
    {cap ptr : BitVec 32} (r : Writer m cap ptr) : Writer n cap ptr := by
  refine ⟨by rw [frame.size]; exact r.fit, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, r.allocated, ?_⟩
  all_goals first
    | rw [byte_eq frame _ (by decide) fit]
    | rw [word_eq frame _ (by decide) fit]
    | rw [long_eq frame _ (by decide) fit]
  all_goals first | exact r.flag | exact r.ready | exact r.tid | exact r.owner | exact r.unlocked
                  | exact r.count | exact r.noTag | exact r.empty | exact r.cap | exact r.buffer

theorem counters (m : Mem) (fits : 1680928 ≤ m.size) :
    (beforeFree m).load32 1623704 = some 4294967295#32 ∧
    (beforeFree m).load32 1623696 = some 1#32 := by
  constructor
  · unfold beforeFree
    dsimp only
    rw [load32_after_away _ _ _ _ (by decide)]
    exact load_written_word _ _ 4294967295#32
      (by simp only [oneStore, size_word, size_writeBytes]; omega)
  · unfold beforeFree
    dsimp only
    rw [load32_after_away _ _ _ _ (by decide)]
    unfold word
    rw [load32_after_away _ _ _ _ (by decide)]
    exact load_written_word _ _ 1#32 (by simp only [oneStore, size_writeBytes]; omega)

def released (m : Mem) (s : State) : Mem :=
  t816_1668400.effect (beforeFree (mainPath.effect (dropMem m s)))

/-- Conditional on startup, dispatch and the stated preheader layout,
    the exact guest consumes stdin, emits it in order and returns normally.
    All post-I/O calls through final runtime shutdown are proved here. -/
theorem copy (strict : Bool) (nan : NanChoice) (fuel lf0 : Nat)
    (stdin : List UInt8) (prior trace : List Event)
    (mem m2 m : Mem)
    (w : World State)
    (b c h i j k l p : BitVec 32) (q : BitVec 64)
    (vec cap capacity : BitVec 32)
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
    (writer : Writer m cap 1668400#32)
    (noError : m.load32 982492 = some 0#32)
    (noAlloc : m.load32 982484 = some 0#32)
    (exitStatus : m.load32 1623968 = some 0#32)
    (positive : 0 < fuel) (layout : Layout m) :
    Coreutils.f16 (Wasi.host Coreutils.module nan strict) ((fuel+12)+4)
      (Coreutils.module.initStore (catInitial stdin)).mem ⟨catInitial stdin, []⟩ 1048576#32 0#32 =
      .ok [] ⟨finished (released m (catInitial stdin)), [.i32 1048576#32, .i32 0#32],
        ⟨{catInitial stdin with stdin := [], stdout := stdin}, drainTrace m.pages (chunks (catInitial stdin)) trace⟩⟩ := by
  let s := catInitial stdin
  let wf := dropWorld m s trace
  let m0 := dropMem m s
  let md := dropPath.effect m0
  let mf := mainPath.effect m0
  let mw := beforeFree mf
  let st : Store State := ⟨released m s, [.i32 1048544#32, .i32 0#32], wf⟩
  let host := Wasi.host Coreutils.module nan strict
  have initial := afterIo s layout
  have checked := CatHeapData.verified
  obtain ⟨hv, hm, frame⟩ := Trace.sound mainPath m0 seed initial checked.1
  have checksDrop : dropPath.check seed = true := by
    have mainOk := checked.1
    rw [mainPath, Trace.check, Bool.and_eq_true] at mainOk
    exact mainOk.1
  have drops := Trace.sound dropPath m0 seed initial checksDrop
  have valid : dropPath.Valid m0 ∧ t816_1624672.Valid md := hv
  have drop : Coreutils.f72 host ((fuel+8)+3) m0 wf 982368#32 0#32 982396#32 =
      .ok [] ⟨md, [.i32 982368#32, .i32 0#32], wf⟩ := by
    cases fuel with
    | zero => omega
    | succ n => exact CatHeapDrop.drop strict nan n m0 wf 982368#32 0#32 valid.1
  have freeName := CatHeapFree.freeName host (fuel+6) md wf 1048384#32 0#32 valid.2
  have writerModelOk := beforeWriter hm
  obtain ⟨writerValid, _, writerFrame⟩ := Trace.sound t816_1668400 mw writerModel
    writerModelOk checked.2
  have release := CatHeapFree.freeWriter host (fuel+7) mw wf 1048544#32 0#32 writerValid
  have fit : 1624160 ≤ m0.size := Nat.le_trans (by decide) initial.size
  have writerFit : 1624160 ≤ mw.size := Nat.le_trans (by decide) writerModelOk.size
  have live := counters mf hm.size
  exact conditional_copy strict nan fuel lf0 stdin prior trace mem m2 m md mf w st
    b c h i j k l p q vec cap 1668400#32 capacity
    l0 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22
    l23 l24 l25 l26 l27 l28 l29 l30 l31 l32 l33 l34 l35 l36 l37
    startup nonzero alloc vectorFits stackFits appletPrefix ready adequate pendingDone
    remainingDone quiet plain writer noError noAlloc exitStatus drop
    (word_eq drops.2.2 1623968 (by decide) fit) freeName (keepWriter frame fit) release
    ((word_eq writerFrame 1623704 (by decide) writerFit).trans live.1)
    ((word_eq writerFrame 1623696 (by decide) writerFit).trans live.2)

#print axioms copy
end CatHeap
