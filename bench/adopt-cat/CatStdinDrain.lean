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
/-- Number of successful nonempty reads. The compiled loop then performs
    one further read to observe EOF. -/
def chunks (s : State) := (s.stdin.length + 65535) / 65536

/-- Memory passed to outer control, including the EOF result record. -/
def drainMem : Nat → Mem → State → Mem
  | 0, m, s => unlockedMem m s
  | n+1, m, s => drainMem n (writeMem m s) (afterCopy s)

/-- Exact host events (newest first), independent of payload values.
    In particular there is no fd_close on this branch. -/
def readEvent (pages : Nat) : Event :=
  ⟨.imp 9, [.i32 0#32, .i32 982344#32, .i32 1#32, .i32 982340#32],
    pages, some [.i32 0#32]⟩

def writeEvent (pages : Nat) : Event :=
  ⟨.imp 10, [.i32 1#32, .i32 982360#32, .i32 1#32, .i32 982356#32],
    pages, some [.i32 0#32]⟩

def drainTrace (pages : Nat) : Nat → List Event → List Event
  | 0, trace => readEvent pages :: trace
  | n+1, trace => drainTrace pages n (writeEvent pages :: readEvent pages :: trace)

theorem drainTrace_length (p n : Nat) (trace : List Event) :
    (drainTrace p n trace).length = trace.length + 2*n + 1 := by
  induction n generalizing trace with
  | zero => simp [drainTrace]
  | succ n ih => rw [drainTrace, ih, List.length_cons, List.length_cons]; omega

theorem pages_after_write (m : Mem) (a : Nat) (bs : List UInt8) :
    (writeBytes m a bs).pages = m.pages := by
  change (writeBytes m a bs).size / Mem.pageSize = m.size / Mem.pageSize
  rw [size_writeBytes]

theorem read_trace_exact (m : Mem) (trace : List Event) :
    readTrace m trace = readEvent m.pages :: trace := by
  simp only [readTrace, readEvent, readIov, preparedRead, putIov, pages_after_write]

theorem write_trace_exact (m : Mem) (s : State) (trace : List Event) :
    writeTrace m s trace = writeEvent m.pages :: readEvent m.pages :: trace := by
  simp only [writeTrace, writeEvent, read_trace_exact, outputIov, unlockedMem, recordMem,
    readMem, copiedIn, readIov, preparedRead, putIov, pages_after_write]

theorem writeMem_pages (m : Mem) (s : State) : (writeMem m s).pages = m.pages := by
  simp only [writeMem, outputIov, unlockedMem, recordMem, readMem, copiedIn, readIov,
    preparedRead, putIov, pages_after_write]

theorem drain_flag (m : Mem) (s : State) (n : Nat) :
    (drainMem n m s).load8 982477 = m.load8 982477 := by
  induction n generalizing m s with
  | zero => exact quiet_frame_byte_after_read m s 982477 (by decide) (by decide)
  | succ n ih =>
    rw [drainMem, ih]
    exact quiet_frame_byte_after_write m s 982477 (by decide) (by decide)

/-- Covers the arguments and cleanup flags in the applet frame, the
    runtime writer metadata between the buffer and the stdin lock, and
    the exit-status word and heap following the cache. -/
def protectedSpan (a width : Nat) : Prop :=
  (982368 ≤ a ∧ a+width ≤ 982528) ∨
  (1048224 ≤ a ∧ a+width ≤ 1623772) ∨ 1623792 ≤ a

def protectedByte (a : Nat) := protectedSpan a 1
def protectedWord (a : Nat) := protectedSpan a 4
def protectedLong (a : Nat) := protectedSpan a 8

section
variable {α : Type} (load : Mem → Nat → α) (width : Nat)
  (away : ∀ (m : Mem) (a b : Nat) (xs : List UInt8),
    a + width ≤ b ∨ b + xs.length ≤ a → load (writeBytes m b xs) a = load m a)
include away

theorem read_preserves (m : Mem) (s : State) (a : Nat) (h : protectedSpan a width) :
    load (unlockedMem m s) a = load m a := by
  have d : (s.stdin.take 65536).length ≤ 65536 := by
    simpa only [List.length_take] using Nat.min_le_left 65536 s.stdin.length
  unfold protectedSpan at h
  dsimp only [unlockedMem, recordMem, readMem, copiedIn, readIov, putIov, preparedRead,
    BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  repeat
    rw [away _ _ _ _ (by
      first | omega | simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, le,
        List.length_range, List.length_map, List.length_cons, List.length_nil,
        List.length_replicate] <;> omega)]

theorem write_preserves (m : Mem) (s : State) (a : Nat) (h : protectedSpan a width) :
    load (writeMem m s) a = load m a := by
  have lo : 982368 ≤ a := by unfold protectedSpan at h; omega
  dsimp only [writeMem, outputIov, putIov, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  rw [away _ _ _ _ (Or.inr (by simp [le]; omega)),
      away _ _ _ _ (Or.inr (by simp [le]; omega)),
      away _ _ _ _ (Or.inr (by simp [le]; omega))]
  exact read_preserves load width away m s a h

theorem drain_preserves (m : Mem) (s : State) (n a : Nat) (h : protectedSpan a width) :
    load (drainMem n m s) a = load m a := by
  induction n generalizing m s with
  | zero => exact read_preserves load width away m s a h
  | succ n ih =>
    rw [drainMem, ih]
    exact write_preserves load width away m s a h
end

theorem drain_preserves_word (m : Mem) (s : State) (n a : Nat) (h : protectedWord a) :
    (drainMem n m s).load32 a = m.load32 a :=
  drain_preserves Mem.load32 4 load32_after_away m s n a h

/-- At adequate call depth, exactly one more loop step than the number of
    nonempty chunks is required. In particular an exact multiple of the
    buffer length still needs the final read. -/
theorem exhausts_without_eof_budget
    (strict : Bool) (nan : NanChoice) (fuel lf0 budget : Nat)
    (m : Mem) (s : State) (trace : List Event) (g1 : BitVec 32)
    (l0 : BitVec 32) (l2 : BitVec 32) (l3 : BitVec 32) (l4 : BitVec 32) (l5 : BitVec 32) (l6 : BitVec 32) (l7 : BitVec 32) (l8 : BitVec 32) (l9 : BitVec 32) (l10 : BitVec 32) (l11 : BitVec 64) (l12 : BitVec 32) (l13 : BitVec 32) (l14 : BitVec 32) (l15 : BitVec 32) (l16 : BitVec 64) (l17 : BitVec 32) (l18 : BitVec 32) (l19 : BitVec 32) (l20 : BitVec 64) (l21 : BitVec 64) (l22 : BitVec 64) (l23 : BitVec 64) (l24 : BitVec 64) (l25 : BitVec 32) (l26 : BitVec 32) (l27 : BitVec 32) (l28 : BitVec 64) (l29 : BitVec 32) (l30 : BitVec 64) (l31 : BitVec 32) (l32 : BitVec 32) (l33 : BitVec 32) (l34 : BitVec 32) (l35 : BitVec 64) (l36 : BitVec 32) (l37 : BitVec 64)
    (ip op : Nat) (ia ib oa ob : Bool)
    (input : getFd s 0 = some ⟨.stdin, ip, ia, ib⟩)
    (output : getFd s 1 = some ⟨.stdout, op, oa, ob⟩)
    (capacity : BitVec 32) (ready : Ready m capacity)
    (short : budget ≤ (s.stdin.length + 65535) / 65536) :
    Coreutils.f17.n175 (Wasi.host Coreutils.module nan strict) (fuel+3) lf0 budget
      m ⟨s, trace⟩ 982368#32 g1 l0 982368#32 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 l24 l25 l26 l27 l28 l29 l30 l31 l32 l33 l34 l35 l36 l37 =
    .oof := by
  induction budget generalizing m s trace l0 l4 l6 with
  | zero => rw [Coreutils.f17.n175.eq_zero]
  | succ budget ih =>
      have positive : 0 < s.stdin.length := by omega
      have edge := actual_iteration strict nan fuel lf0 budget m s trace g1 ip ia ib
        l0 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 l24 l25 l26 l27 l28 l29 l30 l31 l32 l33 l34 l35 l36 l37 ready.fit ready.unlocked capacity ready.cap ready.capBound ready.cursor ready.ending input op oa ob output positive
      rw [edge]
      have smaller : budget ≤ ((afterCopy s).stdin.length + 65535) / 65536 := by
        simp only [afterCopy, List.length_drop]
        omega
      exact ih (writeMem m s) (afterCopy s) (writeTrace m s trace)
        (copyOutputCount s) (982688#32 + copyOutputCount s) 0#32
        input output (next_ready m s ready) smaller

#print axioms exhausts_without_eof_budget

/-- A finite input reaches the actual outer loop with exactly the original
    byte sequence appended to stdout. Proof starts at the explicit checked
    header; startup and cleanup are separate obligations. -/
theorem drains_with_exact_trace
    (strict : Bool) (nan : NanChoice) (fuel lf0 budget : Nat)
    (m : Mem) (s : State) (trace : List Event) (g1 : BitVec 32)
    (l0 : BitVec 32) (l2 : BitVec 32) (l3 : BitVec 32) (l4 : BitVec 32) (l5 : BitVec 32) (l6 : BitVec 32) (l7 : BitVec 32) (l8 : BitVec 32) (l9 : BitVec 32) (l10 : BitVec 32) (l11 : BitVec 64) (l12 : BitVec 32) (l13 : BitVec 32) (l14 : BitVec 32) (l15 : BitVec 32) (l16 : BitVec 64) (l17 : BitVec 32) (l18 : BitVec 32) (l19 : BitVec 32) (l20 : BitVec 64) (l21 : BitVec 64) (l22 : BitVec 64) (l23 : BitVec 64) (l24 : BitVec 64) (l25 : BitVec 32) (l26 : BitVec 32) (l27 : BitVec 32) (l28 : BitVec 64) (l29 : BitVec 32) (l30 : BitVec 64) (l31 : BitVec 32) (l32 : BitVec 32) (l33 : BitVec 32) (l34 : BitVec 32) (l35 : BitVec 64) (l36 : BitVec 32) (l37 : BitVec 64)
    (ip op : Nat) (ia ib oa ob : Bool)
    (input : getFd s 0 = some ⟨.stdin, ip, ia, ib⟩)
    (output : getFd s 1 = some ⟨.stdout, op, oa, ob⟩)
    (capacity : BitVec 32) (ready : Ready m capacity)
    (adequate : (s.stdin.length + 65535) / 65536 < budget) :
    ∃ finalPtr,
      Coreutils.f17.n175 (Wasi.host Coreutils.module nan strict) (fuel+3) lf0 budget
        m ⟨s, trace⟩ 982368#32 g1 l0 982368#32 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 l24 l25 l26 l27 l28 l29 l30 l31 l32 l33 l34 l35 l36 l37 =
      Coreutils.f17.n108 (Wasi.host Coreutils.module nan strict) (fuel+3) lf0
        (drainMem (chunks s) m s) ⟨{s with stdin := [], stdout := s.stdout ++ s.stdin},
          drainTrace m.pages (chunks s) trace⟩ 982368#32 g1 4294967295#32 982368#32 l2 l3 finalPtr l5 0#32 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 l24 l25 l26 l27 l28 l29 l30 l31 l32 l33 l34 l35 l36 l37 := by
  induction budget generalizing m s trace l0 l4 l6 with
  | zero => omega
  | succ budget ih =>
    by_cases empty : s.stdin = []
    · have edge := actual_eof strict nan fuel lf0 budget m s trace g1 ip ia ib
        l0 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 l24 l25 l26 l27 l28 l29 l30 l31 l32 l33 l34 l35 l36 l37 ready.fit ready.unlocked capacity ready.cap ready.capBound ready.cursor ready.ending input empty
      refine ⟨l4, ?_⟩
      have zero : chunks s = 0 := by simp [chunks, empty]
      rw [zero, drainMem, drainTrace]
      have eq : readState s = {s with stdin := [], stdout := s.stdout ++ s.stdin} := by
        cases s
        simp_all only [readState, List.drop_nil, List.append_nil]
      rwa [eq, read_trace_exact] at edge
    · have positive : 0 < s.stdin.length := by cases h : s.stdin <;> simp_all
      have edge := actual_iteration strict nan fuel lf0 budget m s trace g1 ip ia ib
        l0 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 l24 l25 l26 l27 l28 l29 l30 l31 l32 l33 l34 l35 l36 l37 ready.fit ready.unlocked capacity ready.cap ready.capBound ready.cursor ready.ending input op oa ob output positive
      rw [edge]
      let sn := afterCopy s
      have smaller : (sn.stdin.length + 65535) / 65536 < budget := by
        simp only [sn, afterCopy, List.length_drop]
        omega
      obtain ⟨finalPtr, end'⟩ := ih (writeMem m s) sn (writeTrace m s trace)
        (copyOutputCount s) (982688#32 + copyOutputCount s) 0#32 input output
        (next_ready m s ready) smaller
      refine ⟨finalPtr, ?_⟩
      have count : chunks s = chunks sn + 1 := by
        simp only [chunks, sn, afterCopy, List.length_drop]
        omega
      rw [count, drainMem, drainTrace]
      have same : {sn with stdin := [], stdout := sn.stdout ++ sn.stdin} =
          {s with stdin := [], stdout := s.stdout ++ s.stdin} := by
        simp only [sn, afterCopy, transcript_step]
      rw [same, writeMem_pages, write_trace_exact] at end'
      rw [write_trace_exact]
      exact end'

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
  obtain ⟨p, h⟩ := drains_with_exact_trace strict nan fuel lf0 budget m s trace g1
    l0 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 l24 l25 l26 l27 l28 l29 l30 l31 l32 l33 l34 l35 l36 l37
    ip op ia ib oa ob input output capacity ready adequate
  exact ⟨drainMem (chunks s) m s, drainTrace m.pages (chunks s) trace, p, h, drain_flag _ _ _⟩

#print axioms quiet_frame_byte_after_read
#print axioms quiet_frame_byte_after_write
#print axioms drainTrace_length
#print axioms drain_preserves_word
#print axioms drains_with_exact_trace
#print axioms drains_to_actual_outer_eof

/-- The compiled outer iterator is finished either when absent or when
    its cursor is at the end. The observed default path takes the latter
    branch with a nonzero cursor. -/
theorem outer_exhausted_to_cleanup {σ : Type} (host : Host σ) (fuel lf0 : Nat)
    (mem : Mem) (w : World σ) (g0 g1 : BitVec 32) (l0 : BitVec 32) (l1 : BitVec 32) (l2 : BitVec 32) (l3 : BitVec 32) (l4 : BitVec 32) (l5 : BitVec 32) (l6 : BitVec 32) (l7 : BitVec 32) (l8 : BitVec 32) (l9 : BitVec 32) (l11 : BitVec 64) (l12 : BitVec 32) (l13 : BitVec 32) (l14 : BitVec 32) (l15 : BitVec 32) (l16 : BitVec 64) (l17 : BitVec 32) (l18 : BitVec 32) (l19 : BitVec 32) (l20 : BitVec 64) (l21 : BitVec 64) (l22 : BitVec 64) (l23 : BitVec 64) (l24 : BitVec 64) (l25 : BitVec 32) (l26 : BitVec 32) (l27 : BitVec 32) (l28 : BitVec 64) (l29 : BitVec 32) (l30 : BitVec 64) (l31 : BitVec 32) (l32 : BitVec 32) (l33 : BitVec 32) (l34 : BitVec 32) (l35 : BitVec 64) (l36 : BitVec 32) (l37 : BitVec 64) (l10 : BitVec 32)
    (noPending : l8 = l2) (finished : l3 = 0#32 ∨ l3 = l31)
    (noBuffered : mem.load8 (l1.toNat+109) = some 0#8) :
    Coreutils.f17.n108 host (fuel+1) (lf0+1) mem w g0 g1 l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 l24 l25 l26 l27 l28 l29 l30 l31 l32 l33 l34 l35 l36 l37 =
    Coreutils.f17.n130 host (fuel+1) mem w g0 g1 l0 l1 l2 l3 l4 l5 l8 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 l24 l25 l26 l27 l28 l29 l30 l31 l32 l33 l34 l35 l36 l37 := by
  have exhausted (x y : FRes σ) :
      (bif I32.isZero (I32.ofBool (l3 == 0#32)) then
        (bif I32.isZero (I32.ofBool (l3 != l31)) then x else y) else x) = x := by
    rcases finished with hz | he
    · rw [hz]
      simp only [I32.ofBool, I32.isZero_eq, BitVec.reduceBEq, Bool.cond_false, Bool.cond_true]
    · rw [he, show (l31 != l31) = false from by simp]
      cases (l31 == 0#32) <;>
        simp only [I32.ofBool, I32.isZero_eq, BitVec.reduceBEq, Bool.cond_false, Bool.cond_true]
  rw [Coreutils.f17.n108.eq_succ, exhausted, noPending]
  simp only [Coreutils.f17.n111.eq, Coreutils.f17.n114.eq_succ, Coreutils.f17.n119.eq,
    beq_self_eq_true, I32.ofBool, I32.isZero_eq, BitVec.reduceBEq, sealv_eq,
    Bool.cond_false, Bool.cond_true, noBuffered, optK, BitVec.setWidth_zero]
#print axioms outer_exhausted_to_cleanup

theorem outer_done_to_cleanup {σ : Type} (host : Host σ) (fuel lf0 : Nat)
    (mem : Mem) (w : World σ) (g0 g1 : BitVec 32) (l0 : BitVec 32) (l1 : BitVec 32) (l2 : BitVec 32) (l3 : BitVec 32) (l4 : BitVec 32) (l5 : BitVec 32) (l6 : BitVec 32) (l7 : BitVec 32) (l8 : BitVec 32) (l9 : BitVec 32) (l11 : BitVec 64) (l12 : BitVec 32) (l13 : BitVec 32) (l14 : BitVec 32) (l15 : BitVec 32) (l16 : BitVec 64) (l17 : BitVec 32) (l18 : BitVec 32) (l19 : BitVec 32) (l20 : BitVec 64) (l21 : BitVec 64) (l22 : BitVec 64) (l23 : BitVec 64) (l24 : BitVec 64) (l25 : BitVec 32) (l26 : BitVec 32) (l27 : BitVec 32) (l28 : BitVec 64) (l29 : BitVec 32) (l30 : BitVec 64) (l31 : BitVec 32) (l32 : BitVec 32) (l33 : BitVec 32) (l34 : BitVec 32) (l35 : BitVec 64) (l36 : BitVec 32) (l37 : BitVec 64) (l10 : BitVec 32)
    (noPending : l8 = l2) (finished : l3 = 0#32)
    (noBuffered : mem.load8 (l1.toNat+109) = some 0#8) :
    Coreutils.f17.n108 host (fuel+1) (lf0+1) mem w g0 g1 l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 l24 l25 l26 l27 l28 l29 l30 l31 l32 l33 l34 l35 l36 l37 =
    Coreutils.f17.n130 host (fuel+1) mem w g0 g1 l0 l1 l2 l3 l4 l5 l8 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 l24 l25 l26 l27 l28 l29 l30 l31 l32 l33 l34 l35 l36 l37 := by
  exact outer_exhausted_to_cleanup host fuel lf0 mem w g0 g1 l0 l1 l2 l3 l4 l5 l6 l7 l8 l9
    l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 l24 l25 l26 l27 l28 l29 l30 l31 l32 l33
    l34 l35 l36 l37 l10 noPending (.inl finished) noBuffered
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

/-- The store and world for the exact f72 call as functions of the
    preheader memory and world. No existential post-state is assumed. -/
def dropMem (m : Mem) (s : State) := drainMem (chunks s) (clearBuf m) s

def dropWorld (m : Mem) (s : State) (trace : List Event) : World State :=
  ⟨{s with stdin := [], stdout := s.stdout ++ s.stdin}, drainTrace m.pages (chunks s) trace⟩

theorem drop_preserves {α : Type} (load : Mem → Nat → α) (width : Nat)
    (away : ∀ (m : Mem) (a b : Nat) (xs : List UInt8),
      a + width ≤ b ∨ b + xs.length ≤ a → load (writeBytes m b xs) a = load m a)
    (m : Mem) (s : State) (a : Nat) (h : protectedSpan a width) :
    load (dropMem m s) a = load m a := by
  rw [dropMem, drain_preserves load width away _ _ _ _ h, clearBuf]
  apply away
  rw [List.length_replicate]
  unfold protectedSpan at h
  omega

theorem drop_preserves_byte (m : Mem) (s : State) (a : Nat) (h : protectedByte a) :
    (dropMem m s).load8 a = m.load8 a :=
  drop_preserves Mem.load8 1 load8_after_away m s a h

theorem drop_preserves_word (m : Mem) (s : State) (a : Nat) (h : protectedWord a) :
    (dropMem m s).load32 a = m.load32 a :=
  drop_preserves Mem.load32 4 load32_after_away m s a h

theorem drop_preserves_long (m : Mem) (s : State) (a : Nat) (h : protectedLong a) :
    (dropMem m s).load64 a = m.load64 a :=
  drop_preserves Mem.load64 8 load64_after_away m s a h

theorem drain_size (m : Mem) (s : State) (n : Nat) : (drainMem n m s).size = m.size := by
  induction n generalizing m s with
  | zero => simp only [drainMem, unlockedMem, recordMem, readMem, copiedIn, readIov, putIov,
      preparedRead, size_writeBytes]
  | succ n ih => simp only [drainMem, ih, writeMem, outputIov, unlockedMem, recordMem,
      readMem, copiedIn, readIov, putIov, preparedRead, size_writeBytes]

theorem drop_preserves_size (m : Mem) (s : State) : (dropMem m s).size = m.size := by
  rw [dropMem, drain_size, clearBuf, size_writeBytes]

#print axioms drop_preserves_byte
#print axioms drop_preserves_long
#print axioms drop_preserves_size

/-- From the compiled plain-stdin preheader to the cleanup branch, with
    the exact memory, host state, and read/write trace. -/
theorem preheader_to_cleanup
    (strict : Bool) (nan : NanChoice) (fuel lf0 : Nat)
    (m : Mem) (s : State) (trace : List Event) (g1 : BitVec 32)
    (l0 : BitVec 32) (l2 : BitVec 32) (l3 : BitVec 32) (l4 : BitVec 32) (l5 : BitVec 32) (l6 : BitVec 32) (l7 : BitVec 32) (l8 : BitVec 32) (l9 : BitVec 32) (l10 : BitVec 32) (l11 : BitVec 64) (l12 : BitVec 32) (l13 : BitVec 32) (l14 : BitVec 32) (l15 : BitVec 32) (l16 : BitVec 64) (l17 : BitVec 32) (l18 : BitVec 32) (l19 : BitVec 32) (l20 : BitVec 64) (l21 : BitVec 64) (l22 : BitVec 64) (l23 : BitVec 64) (l24 : BitVec 64) (l25 : BitVec 32) (l26 : BitVec 32) (l27 : BitVec 32) (l28 : BitVec 64) (l29 : BitVec 32) (l30 : BitVec 64) (l31 : BitVec 32) (l32 : BitVec 32) (l33 : BitVec 32) (l34 : BitVec 32) (l35 : BitVec 64) (l36 : BitVec 32) (l37 : BitVec 64)
    (ip op : Nat) (ia ib oa ob : Bool)
    (input : getFd s 0 = some ⟨.stdin, ip, ia, ib⟩)
    (output : getFd s 1 = some ⟨.stdout, op, oa, ob⟩)
    (capacity : BitVec 32) (ready : Ready m capacity)
    (adequate : (s.stdin.length + 65535) / 65536 < fuel+3)
    (pendingDone : l8 = l2) (remainingDone : l3 = 0#32 ∨ l3 = l31)
    (quiet : m.load8 982477 = some 0#8)
    (plain : l19 = 0#32) (stdoutReady : m.load8 1623728 = some 3#8) :
    ∃ finalPtr,
      Coreutils.f17.n143 (Wasi.host Coreutils.module nan strict) (fuel+3) (lf0+1)
      m ⟨s, trace⟩ 982368#32 g1 l0 982368#32 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 l24 l25 l26 l27 l28 l29 l30 l31 l32 l33 l34 l35 l36 l37 =
      Coreutils.f17.n130 (Wasi.host Coreutils.module nan strict) (fuel+3)
        (dropMem m s) (dropWorld m s trace) 982368#32 g1
        4294967295#32 982368#32 l2 l3 finalPtr l5 l8 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 l24 l25 l26 l27 l28 l29 l30 l31 l32 l33 l34 l35 l36 l37 := by
  obtain ⟨ptr, edge⟩ := drains_with_exact_trace strict nan fuel (lf0+1) (fuel+3)
    (clearBuf m) s trace g1 l0 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 l24 l25 l26 l27 l28 l29 l30 l31 l32 l33 l34 l35 l36 l37
    ip op ia ib oa ob input output capacity (clearBuf_ready m ready) adequate
  have flag : (dropMem m s).load8 982477 = some 0#8 := by
    rw [dropMem, drain_flag, clearBuf, load8_after_away _ _ _ _ (Or.inl (by decide))]
    exact quiet
  have pages : (clearBuf m).pages = m.pages := pages_after_write _ _ _
  rw [pages] at edge
  refine ⟨ptr, ?_⟩
  rw [ready_stdout_preheader _ _ _ _ _ _ l0 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 l24 l25 l26 l27 l28 l29 l30 l31 l32 l33 l34 l35 l36 l37
    plain stdoutReady, Coreutils.f17.n165.eq]
  have fill := clearBuf_is_guest_fill m ready
  simp only [BitVec.reduceAdd, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, fill, optK]
  refine edge.trans ?_
  exact outer_exhausted_to_cleanup (Wasi.host Coreutils.module nan strict) (fuel+2) lf0
    (dropMem m s) (dropWorld m s trace) 982368#32 g1
    4294967295#32 982368#32 l2 l3 ptr l5 0#32 l7 l8 l9 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 l24 l25 l26 l27 l28 l29 l30 l31 l32 l33 l34 l35 l36 l37 l10
    pendingDone remainingDone flag

/-- The only remaining call obligation from this preheader is the actual
    f72 ArgMatches drop on the computed post-EOF store. Both cleanup
    flags and the initial exit word are required only at the preheader.
    Startup reachability and f72's heap releases remain separate proofs. -/
theorem preheader_returns_zero_given_drop
    (strict : Bool) (nan : NanChoice) (fuel lf0 : Nat)
    (m : Mem) (s : State) (trace : List Event) (g1 : BitVec 32)
    (l0 : BitVec 32) (l2 : BitVec 32) (l3 : BitVec 32) (l4 : BitVec 32) (l5 : BitVec 32) (l6 : BitVec 32) (l7 : BitVec 32) (l8 : BitVec 32) (l9 : BitVec 32) (l10 : BitVec 32) (l11 : BitVec 64) (l12 : BitVec 32) (l13 : BitVec 32) (l14 : BitVec 32) (l15 : BitVec 32) (l16 : BitVec 64) (l17 : BitVec 32) (l18 : BitVec 32) (l19 : BitVec 32) (l20 : BitVec 64) (l21 : BitVec 64) (l22 : BitVec 64) (l23 : BitVec 64) (l24 : BitVec 64) (l25 : BitVec 32) (l26 : BitVec 32) (l27 : BitVec 32) (l28 : BitVec 64) (l29 : BitVec 32) (l30 : BitVec 64) (l31 : BitVec 32) (l32 : BitVec 32) (l33 : BitVec 32) (l34 : BitVec 32) (l35 : BitVec 64) (l36 : BitVec 32) (l37 : BitVec 64)
    (ip op : Nat) (ia ib oa ob : Bool)
    (input : getFd s 0 = some ⟨.stdin, ip, ia, ib⟩)
    (output : getFd s 1 = some ⟨.stdout, op, oa, ob⟩)
    (capacity : BitVec 32) (ready : Ready m capacity)
    (adequate : (s.stdin.length + 65535) / 65536 < fuel+3)
    (pendingDone : l8 = l2) (remainingDone : l3 = 0#32 ∨ l3 = l31)
    (quiet : m.load8 982477 = some 0#8)
    (plain : l19 = 0#32) (stdoutReady : m.load8 1623728 = some 3#8)
    (noErrorPayload : m.load32 982492 = some 0#32)
    (noOptionalAlloc : m.load32 982484 = some 0#32)
    (exitStatus : m.load32 1623968 = some 0#32)
    (md : Mem)
    (drop : Coreutils.f72 (Wasi.host Coreutils.module nan strict) (fuel+3)
        (dropMem m s) (dropWorld m s trace) 982368#32 g1 982396#32 =
      .ok [] ⟨md, [.i32 982368#32, .i32 g1], dropWorld m s trace⟩)
    (keepsExit : md.load32 1623968 = (dropMem m s).load32 1623968) :
    Coreutils.f17.n143 (Wasi.host Coreutils.module nan strict) (fuel+3) (lf0+1)
      m ⟨s, trace⟩ 982368#32 g1 l0 982368#32 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 l24 l25 l26 l27 l28 l29 l30 l31 l32 l33 l34 l35 l36 l37 =
      .ok [.i32 0#32] ⟨md, [.i32 1048384#32, .i32 g1],
        ⟨{s with stdin := [], stdout := s.stdout ++ s.stdin}, drainTrace m.pages (chunks s) trace⟩⟩ := by
  obtain ⟨ptr, edge⟩ := preheader_to_cleanup strict nan fuel lf0 m s trace g1
    l0 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 l24 l25 l26 l27 l28 l29 l30 l31 l32 l33 l34 l35 l36 l37
    ip op ia ib oa ob input output capacity ready adequate pendingDone remainingDone
    quiet plain stdoutReady
  refine edge.trans ?_
  exact cleanup_return_zero_given_drop (Wasi.host Coreutils.module nan strict) (fuel+3)
    (dropMem m s) md (dropWorld m s trace) g1
    4294967295#32 l2 l3 ptr l5 l8 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 l24 l25 l26 l27 l28 l29 l30 l31 l32 l33 l34 l35 l36 l37
    ((drop_preserves_word m s 982492 (by unfold protectedWord protectedSpan; decide)).trans noErrorPayload)
    ((drop_preserves_word m s 982484 (by unfold protectedWord protectedSpan; decide)).trans noOptionalAlloc)
    drop (keepsExit.trans ((drop_preserves_word m s 1623968 (by unfold protectedWord protectedSpan; decide)).trans exitStatus))

#print axioms drop_preserves_word
#print axioms preheader_to_cleanup
#print axioms preheader_returns_zero_given_drop
end CatStdinDrain
