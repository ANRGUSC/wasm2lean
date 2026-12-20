/- The actual no-options cat read loop, not the alternate POSIX n238 path. -/
import CatStdinConcrete

open Wasm2Lean
namespace CatStdinDrain
open Wasi CatStdinConcrete
set_option maxRecDepth 8000
set_option maxHeartbeats 1000000
set_option linter.all false

structure Ready (m : Mem) (capacity : BitVec 32) : Prop where
  fit : 1623792 ≤ m.size
  unlocked : m.load8 1623772 = some 0#8
  cap : m.load32 1623780 = some capacity
  capBound : capacity.ule 65536#32 = true
  cursor : m.load32 1623784 = some 0#32
  ending : m.load32 1623788 = some 0#32

/-- All writes after the cache reset leave higher state words unchanged. -/
theorem state_words_after_write (m : Mem) (s : State) (a : Nat)
    (high : 1623773 ≤ a) : (writeMem m s).load32 a = (preparedRead m).load32 a := by
  have d : (s.stdin.take 65536).length ≤ 65536 := by
    simpa only [List.length_take] using Nat.min_le_left 65536 s.stdin.length
  dsimp only [writeMem, outputIov, putIov, unlockedMem, recordMem, readMem, copiedIn, readIov,
    BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  have away (q : Mem) (b : Nat) (xs : List UInt8) (h : b + xs.length ≤ a) :=
    load32_after_away q a b xs (Or.inr h)
  rw [away _ _ _ (by try simp only [le, List.length_range, List.length_map, List.length_cons, List.length_nil, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega),
      away _ _ _ (by try simp only [le, List.length_range, List.length_map, List.length_cons, List.length_nil, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega),
      away _ _ _ (by try simp only [le, List.length_range, List.length_map, List.length_cons, List.length_nil, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega),
      away _ _ _ (by try simp only [le, List.length_range, List.length_map, List.length_cons, List.length_nil, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega),
      away _ _ _ (by try simp only [le, List.length_range, List.length_map, List.length_cons, List.length_nil, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega),
      away _ _ _ (by try simp only [le, List.length_range, List.length_map, List.length_cons, List.length_nil, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega),
      away _ _ _ (by try simp only [le, List.length_range, List.length_map, List.length_cons, List.length_nil, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega),
      away _ _ _ (by try simp only [le, List.length_range, List.length_map, List.length_cons, List.length_nil, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega),
      away _ _ _ (by try simp only [le, List.length_range, List.length_map, List.length_cons, List.length_nil, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega),
      away _ _ _ (by try simp only [le, List.length_range, List.length_map, List.length_cons, List.length_nil, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega)]

theorem next_ready (m : Mem) (s : State) {capacity : BitVec 32} (ready : Ready m capacity) : Ready (writeMem m s) capacity := by
  have keep : (writeMem m s).size = m.size := by
    simp [writeMem, outputIov, unlockedMem, recordMem, readMem, copiedIn, readIov, putIov,
      preparedRead, size_writeBytes]
  refine ⟨by rw [keep]; exact ready.fit, ?_, ?_, ready.capBound, ?_, ?_⟩
  · dsimp only [writeMem, outputIov, putIov, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    rw [load8_after_away _ _ _ _ (Or.inr (by simp [le])),
      load8_after_away _ _ _ _ (Or.inr (by simp [le])),
      load8_after_away _ _ _ _ (Or.inr (by simp [le]))]
    exact load8_written _ _ _ (by simp [recordMem, readMem, copiedIn, readIov, putIov,
      preparedRead, size_writeBytes]; exact Nat.le_trans (by decide) ready.fit)
  · rw [state_words_after_write _ _ _ (by decide)]
    dsimp only [preparedRead]
    rw [load32_after_away _ _ _ _ (Or.inl (by decide)),
      load32_after_away _ _ _ _ (Or.inr (by decide)),
      load32_after_away _ _ _ _ (Or.inr (by decide))]
    exact ready.cap
  · rw [state_words_after_write _ _ _ (by decide)]
    exact cache_zero_word _ 1623784 0 (by simp [size_writeBytes]; exact ready.fit) (by decide)
  · rw [state_words_after_write _ _ _ (by decide)]
    exact cache_zero_word _ 1623784 4 (by simp [size_writeBytes]; exact ready.fit) (by decide)

/-- The Rust stdin helper and host read leave the applet's smaller
    stack-frame fields in this range untouched, including the buffered flag. -/
theorem quiet_frame_byte_after_read (m : Mem) (s : State) (a : Nat)
    (lower : 982368 ≤ a) (upper : a < 982528) :
    (unlockedMem m s).load8 a = m.load8 a := by
  have d : (s.stdin.take 65536).length ≤ 65536 := by
    simpa only [List.length_take] using Nat.min_le_left 65536 s.stdin.length
  dsimp only [unlockedMem, recordMem, readMem, copiedIn, readIov, putIov, preparedRead,
    BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  rw [load8_after_away _ _ _ _ (by try simp only [le, List.length_range, List.length_map, List.length_cons, List.length_nil, List.length_replicate, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega),
      load8_after_away _ _ _ _ (by try simp only [le, List.length_range, List.length_map, List.length_cons, List.length_nil, List.length_replicate, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega),
      load8_after_away _ _ _ _ (by try simp only [le, List.length_range, List.length_map, List.length_cons, List.length_nil, List.length_replicate, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega),
      load8_after_away _ _ _ _ (by try simp only [le, List.length_range, List.length_map, List.length_cons, List.length_nil, List.length_replicate, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega),
      load8_after_away _ _ _ _ (by try simp only [le, List.length_range, List.length_map, List.length_cons, List.length_nil, List.length_replicate, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega),
      load8_after_away _ _ _ _ (by try simp only [le, List.length_range, List.length_map, List.length_cons, List.length_nil, List.length_replicate, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega),
      load8_after_away _ _ _ _ (by try simp only [le, List.length_range, List.length_map, List.length_cons, List.length_nil, List.length_replicate, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega),
      load8_after_away _ _ _ _ (by try simp only [le, List.length_range, List.length_map, List.length_cons, List.length_nil, List.length_replicate, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega),
      load8_after_away _ _ _ _ (by try simp only [le, List.length_range, List.length_map, List.length_cons, List.length_nil, List.length_replicate, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega),
      load8_after_away _ _ _ _ (by try simp only [le, List.length_range, List.length_map, List.length_cons, List.length_nil, List.length_replicate, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega)]

theorem quiet_frame_byte_after_write (m : Mem) (s : State) (a : Nat)
    (lower : 982368 ≤ a) (upper : a < 982528) :
    (writeMem m s).load8 a = m.load8 a := by
  dsimp only [writeMem, outputIov, putIov, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  rw [load8_after_away _ _ _ _ (Or.inr (by simp [le]; omega)),
    load8_after_away _ _ _ _ (Or.inr (by simp [le]; omega)),
    load8_after_away _ _ _ _ (Or.inr (by simp [le]; omega))]
  exact quiet_frame_byte_after_read m s a lower upper

#print axioms next_ready
/-- A finite input reaches the actual outer loop with exactly the original
    byte sequence appended to stdout. Proof starts at the explicit checked
    header; startup and cleanup are separate obligations. -/
theorem drains_to_actual_outer_eof
    (strict : Bool) (nan : NanChoice) (fuel lf0 budget : Nat)
    (m : Mem) (s : State) (trace : List Event) (g1 : BitVec 32)
    (l0 : BitVec 32) (l2 : BitVec 32) (l3 : BitVec 32) (l4 : BitVec 32) (l5 : BitVec 32) (l6 : BitVec 32) (l7 : BitVec 32) (l8 : BitVec 32) (l9 : BitVec 32) (l10 : BitVec 32) (l11 : BitVec 64) (l12 : BitVec 32) (l13 : BitVec 32) (l14 : BitVec 32) (l15 : BitVec 32) (l16 : BitVec 64) (l17 : BitVec 32) (l18 : BitVec 32) (l19 : BitVec 32) (l20 : BitVec 64) (l21 : BitVec 64) (l22 : BitVec 64) (l23 : BitVec 64) (l24 : BitVec 64) (l25 : BitVec 32) (l26 : BitVec 32) (l27 : BitVec 32) (l28 : BitVec 64) (l29 : BitVec 32) (l30 : BitVec 64) (l31 : BitVec 32) (l32 : BitVec 32) (l33 : BitVec 32) (l34 : BitVec 32) (l35 : BitVec 64) (l36 : BitVec 32) (l37 : BitVec 64)
    (ip op : Nat) (ia ib oa ob : Bool)
    (input : getFd s 0 = some ⟨.stdin, ip, ia, ib⟩)
    (output : getFd s 1 = some ⟨.stdout, op, oa, ob⟩)
    (capacity : BitVec 32) (ready : Ready m capacity)
    (adequate : (s.stdin.length + 65535) / 65536 < budget) :
    ∃ mf tf finalPtr,
      (Coreutils.f17.n175 (Wasi.host Coreutils.module nan strict) (fuel+3) lf0 budget
        m ⟨s, trace⟩ 982368#32 g1 l0 982368#32 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 l24 l25 l26 l27 l28 l29 l30 l31 l32 l33 l34 l35 l36 l37 =
      Coreutils.f17.n108 (Wasi.host Coreutils.module nan strict) (fuel+3) lf0
        mf ⟨{s with stdin := [], stdout := s.stdout ++ s.stdin}, tf⟩ 982368#32 g1 4294967295#32 982368#32 l2 l3 finalPtr l5 0#32 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 l24 l25 l26 l27 l28 l29 l30 l31 l32 l33 l34 l35 l36 l37) ∧ mf.load8 982477 = m.load8 982477 := by
  induction budget generalizing m s trace l0 l4 l6 with
  | zero => omega
  | succ budget ih =>
    by_cases empty : s.stdin = []
    · have edge := actual_eof strict nan fuel lf0 budget m s trace g1 ip ia ib
        l0 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 l24 l25 l26 l27 l28 l29 l30 l31 l32 l33 l34 l35 l36 l37 ready.fit ready.unlocked capacity ready.cap ready.capBound ready.cursor ready.ending input empty
      refine ⟨unlockedMem m s, readTrace m trace, l4, ?_, quiet_frame_byte_after_read m s 982477 (by decide) (by decide)⟩
      have eq : readState s = {s with stdin := [], stdout := s.stdout ++ s.stdin} := by
        cases s
        simp_all only [readState, List.drop_nil, List.append_nil]
      rwa [eq] at edge
    · have positive : 0 < s.stdin.length := by cases h : s.stdin <;> simp_all
      have edge := actual_iteration strict nan fuel lf0 budget m s trace g1 ip ia ib
        l0 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 l24 l25 l26 l27 l28 l29 l30 l31 l32 l33 l34 l35 l36 l37 ready.fit ready.unlocked capacity ready.cap ready.capBound ready.cursor ready.ending input op oa ob output positive
      rw [edge]
      let sn := afterCopy s
      have smaller : (sn.stdin.length + 65535) / 65536 < budget := by
        simp only [sn, afterCopy, List.length_drop]
        omega
      obtain ⟨mf, tf, finalPtr, end', flag⟩ := ih (writeMem m s) sn (writeTrace m s trace)
        (copyOutputCount s) (982688#32 + copyOutputCount s) 0#32 input output
        (next_ready m s ready) smaller
      refine ⟨mf, tf, finalPtr, ?_, flag.trans (quiet_frame_byte_after_write m s 982477 (by decide) (by decide))⟩
      have same : {sn with stdin := [], stdout := sn.stdout ++ sn.stdin} =
          {s with stdin := [], stdout := s.stdout ++ s.stdin} := by
        simp only [sn, afterCopy, transcript_step]
      rwa [same] at end'

#print axioms quiet_frame_byte_after_read
#print axioms quiet_frame_byte_after_write
#print axioms drains_to_actual_outer_eof

theorem outer_done_to_cleanup {σ : Type} (host : Host σ) (fuel lf0 : Nat)
    (mem : Mem) (w : World σ) (g0 g1 : BitVec 32) (l0 : BitVec 32) (l1 : BitVec 32) (l2 : BitVec 32) (l3 : BitVec 32) (l4 : BitVec 32) (l5 : BitVec 32) (l6 : BitVec 32) (l7 : BitVec 32) (l8 : BitVec 32) (l9 : BitVec 32) (l11 : BitVec 64) (l12 : BitVec 32) (l13 : BitVec 32) (l14 : BitVec 32) (l15 : BitVec 32) (l16 : BitVec 64) (l17 : BitVec 32) (l18 : BitVec 32) (l19 : BitVec 32) (l20 : BitVec 64) (l21 : BitVec 64) (l22 : BitVec 64) (l23 : BitVec 64) (l24 : BitVec 64) (l25 : BitVec 32) (l26 : BitVec 32) (l27 : BitVec 32) (l28 : BitVec 64) (l29 : BitVec 32) (l30 : BitVec 64) (l31 : BitVec 32) (l32 : BitVec 32) (l33 : BitVec 32) (l34 : BitVec 32) (l35 : BitVec 64) (l36 : BitVec 32) (l37 : BitVec 64) (l10 : BitVec 32)
    (noPending : l8 = l2) (finished : l3 = 0#32)
    (noBuffered : mem.load8 (l1.toNat+109) = some 0#8) :
    Coreutils.f17.n108 host (fuel+1) (lf0+1) mem w g0 g1 l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 l24 l25 l26 l27 l28 l29 l30 l31 l32 l33 l34 l35 l36 l37 =
    Coreutils.f17.n130 host (fuel+1) mem w g0 g1 l0 l1 l2 l3 l4 l5 l8 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 l24 l25 l26 l27 l28 l29 l30 l31 l32 l33 l34 l35 l36 l37 := by
  rw [Coreutils.f17.n108.eq_succ, finished, noPending]
  simp only [Coreutils.f17.n111.eq, Coreutils.f17.n114.eq_succ, Coreutils.f17.n119.eq,
    beq_self_eq_true, I32.ofBool, I32.isZero_eq, BitVec.reduceBEq, sealv_eq,
    Bool.cond_false, Bool.cond_true, noBuffered, optK, BitVec.setWidth_zero]
#print axioms outer_done_to_cleanup
theorem drains_to_cleanup
    (strict : Bool) (nan : NanChoice) (fuel lf0 budget : Nat)
    (m : Mem) (s : State) (trace : List Event) (g1 : BitVec 32)
    (l0 : BitVec 32) (l2 : BitVec 32) (l3 : BitVec 32) (l4 : BitVec 32) (l5 : BitVec 32) (l6 : BitVec 32) (l7 : BitVec 32) (l8 : BitVec 32) (l9 : BitVec 32) (l10 : BitVec 32) (l11 : BitVec 64) (l12 : BitVec 32) (l13 : BitVec 32) (l14 : BitVec 32) (l15 : BitVec 32) (l16 : BitVec 64) (l17 : BitVec 32) (l18 : BitVec 32) (l19 : BitVec 32) (l20 : BitVec 64) (l21 : BitVec 64) (l22 : BitVec 64) (l23 : BitVec 64) (l24 : BitVec 64) (l25 : BitVec 32) (l26 : BitVec 32) (l27 : BitVec 32) (l28 : BitVec 64) (l29 : BitVec 32) (l30 : BitVec 64) (l31 : BitVec 32) (l32 : BitVec 32) (l33 : BitVec 32) (l34 : BitVec 32) (l35 : BitVec 64) (l36 : BitVec 32) (l37 : BitVec 64)
    (ip op : Nat) (ia ib oa ob : Bool)
    (input : getFd s 0 = some ⟨.stdin, ip, ia, ib⟩)
    (output : getFd s 1 = some ⟨.stdout, op, oa, ob⟩)
    (capacity : BitVec 32) (ready : Ready m capacity)
    (adequate : (s.stdin.length + 65535) / 65536 < budget)
    (pendingDone : l8 = l2) (remainingZero : l3 = 0#32)
    (quiet : m.load8 982477 = some 0#8) :
    ∃ mf tf finalPtr,
      Coreutils.f17.n175 (Wasi.host Coreutils.module nan strict) (fuel+3) (lf0+1) budget
        m ⟨s, trace⟩ 982368#32 g1 l0 982368#32 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 l24 l25 l26 l27 l28 l29 l30 l31 l32 l33 l34 l35 l36 l37 =
      Coreutils.f17.n130 (Wasi.host Coreutils.module nan strict) (fuel+3)
        mf ⟨{s with stdin := [], stdout := s.stdout ++ s.stdin}, tf⟩ 982368#32 g1 4294967295#32 982368#32 l2 l3 finalPtr l5 l8 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 l24 l25 l26 l27 l28 l29 l30 l31 l32 l33 l34 l35 l36 l37 := by
  obtain ⟨mf, tf, finalPtr, drained, flag⟩ :=
    drains_to_actual_outer_eof strict nan fuel (lf0+1) budget m s trace g1
      l0 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 l24 l25 l26 l27 l28 l29 l30 l31 l32 l33 l34 l35 l36 l37 ip op ia ib oa ob input output capacity ready adequate
  have noBuffered : mf.load8 ((982368#32).toNat+109) = some 0#8 := flag.trans quiet
  refine ⟨mf, tf, finalPtr, drained.trans ?_⟩
  exact outer_done_to_cleanup (Wasi.host Coreutils.module nan strict) (fuel+2) lf0 mf
    ⟨{s with stdin := [], stdout := s.stdout ++ s.stdin}, tf⟩ 982368#32 g1
    4294967295#32 982368#32 l2 l3 finalPtr l5 0#32 l7 l8 l9 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 l24 l25 l26 l27 l28 l29 l30 l31 l32 l33 l34 l35 l36 l37 l10
    pendingDone remainingZero noBuffered

#print axioms drains_to_cleanup
theorem fillBytes_writeBA (bytes : ByteArray) (p : Nat) (v : UInt8) (n : Nat) :
    Mem.fillBytes bytes p v n = writeBA bytes p (List.replicate n v) := by
  induction n generalizing bytes p with
  | zero => rfl
  | succ n ih => exact ih _ _

def clearBuf (m : Mem) : Mem := writeBytes m 982688 (List.replicate 65536 0)

theorem clearBuf_is_guest_fill (m : Mem) {capacity : BitVec 32} (r : Ready m capacity) :
    m.fill 982688 0#32 65536 = some (clearBuf m) := by
  rw [Mem.fill_eq_some (by have h := r.fit; omega)]
  unfold Mem.filled clearBuf writeBytes
  rw [fillBytes_writeBA]
  rfl

theorem clearBuf_ready (m : Mem) {capacity : BitVec 32} (r : Ready m capacity) : Ready (clearBuf m) capacity := by
  refine ⟨by simpa only [clearBuf, size_writeBytes] using r.fit, ?_, ?_, r.capBound, ?_, ?_⟩
  · rw [clearBuf, load8_after_away _ _ _ _ (Or.inr (by simp only [List.length_replicate]; decide))]
    exact r.unlocked
  · rw [clearBuf, load32_after_away _ _ _ _ (Or.inr (by simp only [List.length_replicate]; decide))]
    exact r.cap
  · rw [clearBuf, load32_after_away _ _ _ _ (Or.inr (by simp only [List.length_replicate]; decide))]
    exact r.cursor
  · rw [clearBuf, load32_after_away _ _ _ _ (Or.inr (by simp only [List.length_replicate]; decide))]
    exact r.ending

/-- The compiled buffer-clear node enters the exact successful stdin loop
    without changing the read/outer invariants or the buffered flag. -/
theorem drains_from_buffer_initialization
    (strict : Bool) (nan : NanChoice) (fuel lf0 : Nat)
    (m : Mem) (s : State) (trace : List Event) (g1 : BitVec 32)
    (l0 : BitVec 32) (l2 : BitVec 32) (l3 : BitVec 32) (l4 : BitVec 32) (l5 : BitVec 32) (l6 : BitVec 32) (l7 : BitVec 32) (l8 : BitVec 32) (l9 : BitVec 32) (l10 : BitVec 32) (l11 : BitVec 64) (l12 : BitVec 32) (l13 : BitVec 32) (l14 : BitVec 32) (l15 : BitVec 32) (l16 : BitVec 64) (l17 : BitVec 32) (l18 : BitVec 32) (l19 : BitVec 32) (l20 : BitVec 64) (l21 : BitVec 64) (l22 : BitVec 64) (l23 : BitVec 64) (l24 : BitVec 64) (l25 : BitVec 32) (l26 : BitVec 32) (l27 : BitVec 32) (l28 : BitVec 64) (l29 : BitVec 32) (l30 : BitVec 64) (l31 : BitVec 32) (l32 : BitVec 32) (l33 : BitVec 32) (l34 : BitVec 32) (l35 : BitVec 64) (l36 : BitVec 32) (l37 : BitVec 64)
    (ip op : Nat) (ia ib oa ob : Bool)
    (input : getFd s 0 = some ⟨.stdin, ip, ia, ib⟩)
    (output : getFd s 1 = some ⟨.stdout, op, oa, ob⟩)
    (capacity : BitVec 32) (ready : Ready m capacity)
    (adequate : (s.stdin.length + 65535) / 65536 < fuel+3)
    (pendingDone : l8 = l2) (remainingZero : l3 = 0#32)
    (quiet : m.load8 982477 = some 0#8) :
    ∃ mf tf finalPtr,
      Coreutils.f17.n165 (Wasi.host Coreutils.module nan strict) (fuel+3) (lf0+1)
        m ⟨s, trace⟩ 982368#32 g1 l0 982368#32 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 l24 l25 l26 l27 l28 l29 l30 l31 l32 l33 l34 l35 l36 l37 =
      Coreutils.f17.n130 (Wasi.host Coreutils.module nan strict) (fuel+3)
        mf ⟨{s with stdin := [], stdout := s.stdout ++ s.stdin}, tf⟩ 982368#32 g1 4294967295#32 982368#32 l2 l3 finalPtr l5 l8 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 l24 l25 l26 l27 l28 l29 l30 l31 l32 l33 l34 l35 l36 l37 := by
  rw [Coreutils.f17.n165.eq]
  have fill := clearBuf_is_guest_fill m ready
  have stays : (clearBuf m).load8 982477 = some 0#8 := by
    rw [clearBuf, load8_after_away _ _ _ _ (Or.inl (by decide))]
    exact quiet
  simp only [BitVec.reduceAdd, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, fill, optK]
  exact drains_to_cleanup strict nan fuel lf0 (fuel+3) (clearBuf m) s trace g1
    l0 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 l24 l25 l26 l27 l28 l29 l30 l31 l32 l33 l34 l35 l36 l37 ip op ia ib oa ob input output capacity
    (clearBuf_ready m ready) adequate pendingDone remainingZero stays

#print axioms drains_from_buffer_initialization
/-- Validate the actual successful applet epilogue, leaving only the
    semantic behavior of dropping the parsed arguments as a named call
    obligation, not the entire command's result. -/
theorem cleanup_return_zero_given_drop {σ : Type} (host : Host σ) (fuel : Nat)
    (m md : Mem) (w : World σ) (g1 : BitVec 32)
    (l0 : BitVec 32) (l2 : BitVec 32) (l3 : BitVec 32) (l4 : BitVec 32) (l5 : BitVec 32) (l6 : BitVec 32) (l7 : BitVec 32) (l8 : BitVec 32) (l9 : BitVec 32) (l10 : BitVec 32) (l11 : BitVec 64) (l12 : BitVec 32) (l13 : BitVec 32) (l14 : BitVec 32) (l15 : BitVec 32) (l16 : BitVec 64) (l17 : BitVec 32) (l18 : BitVec 32) (l19 : BitVec 32) (l20 : BitVec 64) (l21 : BitVec 64) (l22 : BitVec 64) (l23 : BitVec 64) (l24 : BitVec 64) (l25 : BitVec 32) (l26 : BitVec 32) (l27 : BitVec 32) (l28 : BitVec 64) (l29 : BitVec 32) (l30 : BitVec 64) (l31 : BitVec 32) (l32 : BitVec 32) (l33 : BitVec 32) (l34 : BitVec 32) (l35 : BitVec 64) (l36 : BitVec 32) (l37 : BitVec 64)
    (noErrorPayload : m.load32 982492 = some 0#32)
    (noOptionalAlloc : m.load32 982484 = some 0#32)
    (drop : Coreutils.f72 host fuel m w 982368#32 g1 982396#32 =
      .ok [] ⟨md, [.i32 982368#32, .i32 g1], w⟩)
    (exitStatus : md.load32 1623968 = some 0#32) :
    Coreutils.f17.n130 host fuel m w 982368#32 g1 l0 982368#32 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 l24 l25 l26 l27 l28 l29 l30 l31 l32 l33 l34 l35 l36 l37 =
      .ok [.i32 0#32] ⟨md, [.i32 1048384#32, .i32 g1], w⟩ := by
  rw [Coreutils.f17.n130.eq]
  simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.reduceAdd,
    noErrorPayload, noOptionalAlloc, optK, I32.isZero_eq, I32.ofBool, BitVec.reduceBEq,
    sealv_eq, Bool.cond_true, Bool.cond_false, Coreutils.f17.n142.eq, BitVec.reduceAdd,
    drop, callRetK, decodeTuple, decodeVal, Coreutils.f17.n57.eq,
    Coreutils.f17.n65.eq, Nat.zero_add, exitStatus, Coreutils.f17.n74.eq]

#print axioms cleanup_return_zero_given_drop
/-- Once input metadata has selected the nonformatted stdin path and stdout
    is ready, the exact applet preheader goes straight to the proved buffer
    initialization node. These two facts still require full startup proof. -/
theorem ready_stdout_preheader {σ : Type} (host : Host σ) (fuel lf0 : Nat)
    (m : Mem) (w : World σ) (g1 : BitVec 32)
    (l0 : BitVec 32) (l2 : BitVec 32) (l3 : BitVec 32) (l4 : BitVec 32) (l5 : BitVec 32) (l6 : BitVec 32) (l7 : BitVec 32) (l8 : BitVec 32) (l9 : BitVec 32) (l10 : BitVec 32) (l11 : BitVec 64) (l12 : BitVec 32) (l13 : BitVec 32) (l14 : BitVec 32) (l15 : BitVec 32) (l16 : BitVec 64) (l17 : BitVec 32) (l18 : BitVec 32) (l19 : BitVec 32) (l20 : BitVec 64) (l21 : BitVec 64) (l22 : BitVec 64) (l23 : BitVec 64) (l24 : BitVec 64) (l25 : BitVec 32) (l26 : BitVec 32) (l27 : BitVec 32) (l28 : BitVec 64) (l29 : BitVec 32) (l30 : BitVec 64) (l31 : BitVec 32) (l32 : BitVec 32) (l33 : BitVec 32) (l34 : BitVec 32) (l35 : BitVec 64) (l36 : BitVec 32) (l37 : BitVec 64)
    (plain : l19 = 0#32) (stdoutReady : m.load8 1623728 = some 3#8) :
    Coreutils.f17.n143 host fuel lf0 m w 982368#32 g1 l0 982368#32 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 l24 l25 l26 l27 l28 l29 l30 l31 l32 l33 l34 l35 l36 l37 =
      Coreutils.f17.n165 host fuel lf0 m w 982368#32 g1 l0 982368#32 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 l24 l25 l26 l27 l28 l29 l30 l31 l32 l33 l34 l35 l36 l37 := by
  rw [Coreutils.f17.n143.eq, plain]
  simp only [I32.ofBool, I32.isZero_eq, sealv_eq, BitVec.reduceBEq, Bool.cond_false, Bool.cond_true,
    Coreutils.f17.n154.eq, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.zero_add,
    stdoutReady, optK, (show BitVec.setWidth 32 3#8 = 3#32 from rfl)]

#print axioms ready_stdout_preheader
end CatStdinDrain
