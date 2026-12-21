/- The actual canonical Rust stdin helper, connected to successful modeled WASI. -/
import CatStdinLoop
import CatWrappers
import Showcase.WasiCopyStep
import Showcase.WasiFrameWrites

open Wasm2Lean
namespace CatStdinConcrete
set_option maxRecDepth 8000
set_option maxHeartbeats 1000000
set_option linter.all false

open Wasi

def preparedRead (m : Mem) : Mem :=
  writeBytes (writeBytes (writeBytes m 1623772 [1]) 982367 [0]) 1623784 (List.replicate 8 0)

def readIov (m : Mem) : Mem := putIov (preparedRead m) 982344 982688#32 65536#32
def readMem (m : Mem) (s : State) : Mem := copiedIn (readIov m) 982340 982688#32 s
def recordMem (m : Mem) (s : State) : Mem :=
  writeBytes (writeBytes (readMem m s) 982528 [255, 0, 0, 0]) 982532 (le 4 (copyOutputCount s).toNat)
def unlockedMem (m : Mem) (s : State) : Mem := writeBytes (recordMem m s) 1623772 [0]
def readState (s : State) : State := {s with stdin := s.stdin.drop 65536}
def readTrace (m : Mem) (trace : List Event) : List Event :=
  ⟨.imp 9, [.i32 0#32, .i32 982344#32, .i32 1#32, .i32 982340#32],
    (readIov m).pages, some [.i32 0#32]⟩ :: trace

theorem stdin_read_from_modeled_fd
    (strict : Bool) (nan : NanChoice) (fuel : Nat)
    (m : Mem) (s : State) (trace : List Event) (g1 : BitVec 32)
    (ip : Nat) (ia ib : Bool)
    (fits : 1623792 ≤ m.size)
    (unlocked : m.load8 1623772 = some 0#8)
    (capacity : BitVec 32)
    (cap : m.load32 1623780 = some capacity)
    (capBound : capacity.ule 65536#32 = true)
    (cursor : m.load32 1623784 = some 0#32)
    (ending : m.load32 1623788 = some 0#32)
    (input : getFd s 0 = some ⟨.stdin, ip, ia, ib⟩) :
    Coreutils.f47 (Wasi.host Coreutils.module nan strict) (fuel+3) m ⟨s, trace⟩
        982368#32 g1 982528#32 982688#32 65536#32 =
      .ok [] ⟨unlockedMem m s, [.i32 982368#32, .i32 g1], ⟨readState s, readTrace m trace⟩⟩ := by
  let m2 := writeBytes m 1623772 [1]
  let m3 := writeBytes m2 982367 [0]
  let p := preparedRead m
  let r1 := writeBytes p 982348 (le 4 65536)
  let n := copyOutputCount s
  have s2 : m2.size = m.size := size_writeBytes _ _ _
  have s3 : m3.size = m.size := (size_writeBytes _ _ _).trans s2
  have ps : p.size = m.size := (size_writeBytes _ _ _).trans s3
  have rs : (readMem m s).size = m.size := by
    simp [readMem, readIov, copiedIn, putIov, p, preparedRead, size_writeBytes]
  have dc : (s.stdin.take 65536).length ≤ 65536 := by simpa only [List.length_take] using Nat.min_le_left 65536 s.stdin.length
  have call : Coreutils.f767 (Wasi.host Coreutils.module nan strict) (fuel+2) p ⟨s, trace⟩
        982352#32 g1 0#32 982688#32 65536#32 =
      .ok [.i32 n] ⟨readMem m s, [.i32 982352#32, .i32 g1], ⟨readState s, readTrace m trace⟩⟩ := by
    apply CatPosix.read_transfer strict nan fuel p r1 (readIov m) (readMem m s)
      s (readState s) trace 982352#32 g1 0#32 982688#32 65536#32 n
    · exact stored_word_matches_host p 982348 65536#32 (by rw [ps]; omega)
    · exact stored_word_matches_host r1 982344 982688#32 (by dsimp [r1]; rw [size_writeBytes, ps]; omega)
    · have iv := single_iovec_after_two_words p 982344 982688#32 65536#32 (by rw [ps]; omega)
      exact single_stdin_hcall strict (readIov m) [.i32 982336#32, .i32 g1] s
        0#32 982344#32 982340#32 982688 65536 ip ia ib
        (by change 982352 ≤ (readIov m).size; simp [readIov, putIov, preparedRead, size_writeBytes]; omega)
        (by change 982344 ≤ (readIov m).size; simp [readIov, putIov, preparedRead, size_writeBytes]; omega)
        (by change 1048224 ≤ (readIov m).size; simp [readIov, putIov, preparedRead, size_writeBytes]; omega)
        input iv
    · change (readMem m s).load32 982340 = some n
      unfold readMem copiedIn
      rw [← copy_output_count_nat s]
      exact load_written_word _ _ _ (by simp [readIov, putIov, preparedRead, size_writeBytes]; omega)
  refine CatStdinLoop.stdin_read_success (Wasi.host Coreutils.module nan strict) (fuel+2)
    m m2 m3 p (readMem m s) (recordMem m s) (unlockedMem m s)
    ⟨s, trace⟩ ⟨readState s, readTrace m trace⟩ 982368#32 g1 982528#32
    982688#32 65536#32 capacity 0#32 n unlocked ?_ ?_ ?_ ?_ ?_ capBound ?_ call ?_ ?_ ?_
  · exact byte_store_matches m 1623772 1#8 (by omega)
  · exact byte_store_matches m2 982367 0#8 (by rw [s2]; omega)
  · rw [show m3.load32 1623780 = m2.load32 1623780 from load32_after_away _ _ _ _ (Or.inr (by decide)),
      show m2.load32 1623780 = m.load32 1623780 from load32_after_away _ _ _ _ (Or.inr (by decide))]
    exact cap
  · rw [show m3.load32 1623784 = m2.load32 1623784 from load32_after_away _ _ _ _ (Or.inr (by decide)),
      show m2.load32 1623784 = m.load32 1623784 from load32_after_away _ _ _ _ (Or.inr (by decide))]
    exact cursor
  · rw [show m3.load32 1623788 = m2.load32 1623788 from load32_after_away _ _ _ _ (Or.inr (by decide)),
      show m2.load32 1623788 = m.load32 1623788 from load32_after_away _ _ _ _ (Or.inr (by decide))]
    exact ending
  · exact cache_zero_matches m3 1623784 (by rw [s3]; omega)
  · intro eq
    have h : n.toNat = (s.stdin.take 65536).length := copy_output_count_nat s
    rw [eq] at h
    simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at h
    omega
  · exact stdin_record_store (readMem m s) 982528 n (by rw [rs]; omega)
  · exact byte_store_matches _ _ _ (by simp [recordMem, size_writeBytes, rs]; omega)

theorem result_fields (m : Mem) (s : State) (fit : 1623792 ≤ m.size) :
    (unlockedMem m s).load8 982528 = some 255#8 ∧
    (unlockedMem m s).load32 982532 = some (copyOutputCount s) := by
  have qm : (readMem m s).size = m.size := by
    simp [readMem, readIov, copiedIn, putIov, preparedRead, size_writeBytes]
  have w : 982528+8 ≤ (readMem m s).size := by omega
  refine ⟨?_, ?_⟩
  · rw [show (unlockedMem m s).load8 982528 = (recordMem m s).load8 982528 from
      load8_after_away _ _ _ _ (Or.inl (by decide))]
    exact stdin_record_load_tag _ _ _ w
  · rw [show (unlockedMem m s).load32 982532 = (recordMem m s).load32 982532 from
      load32_after_away _ _ _ _ (Or.inl (by decide))]
    exact stdin_record_load_count _ _ _ w

def outputIov (m : Mem) (s : State) : Mem :=
  putIov (unlockedMem m s) 982360 982688#32 (copyOutputCount s)
def writeMem (m : Mem) (s : State) : Mem :=
  writeBytes (outputIov m s) 982356 (le 4 (s.stdin.take 65536).length)
def writeTrace (m : Mem) (s : State) (trace : List Event) : List Event :=
  ⟨.imp 10, [.i32 1#32, .i32 982360#32, .i32 1#32, .i32 982356#32],
    (outputIov m s).pages, some [.i32 0#32]⟩ :: readTrace m trace

/-- Guest read data is not overwritten by either scratch record or output iovec. -/
theorem copied_prefix_at_write (m : Mem) (s : State) (fit : 1623792 ≤ m.size) :
    bytesAt (outputIov m s) 982688 (s.stdin.take 65536).length = s.stdin.take 65536 := by
  have d : (s.stdin.take 65536).length ≤ 65536 := by
    simpa only [List.length_take] using Nat.min_le_left 65536 s.stdin.length
  dsimp only [outputIov, putIov, unlockedMem, recordMem, readMem, copiedIn, BitVec.toNat_ofNat,
    Nat.reducePow, Nat.reduceMod]
  rw [read_back_unaffected _ _ _ _ _ (by simp only [le, List.length_map, List.length_range, List.length_cons, List.length_nil]; omega),
      read_back_unaffected _ _ _ _ _ (by simp only [le, List.length_map, List.length_range, List.length_cons, List.length_nil]; omega),
      read_back_unaffected _ _ _ _ _ (by simp only [le, List.length_map, List.length_range, List.length_cons, List.length_nil]; omega),
      read_back_unaffected _ _ _ _ _ (by simp only [le, List.length_map, List.length_range, List.length_cons, List.length_nil]; omega),
      read_back_unaffected _ _ _ _ _ (by simp only [le, List.length_map, List.length_range, List.length_cons, List.length_nil]; omega),
      read_back_unaffected _ _ _ _ _ (by simp only [le, List.length_map, List.length_range, List.length_cons, List.length_nil]; omega)]
  exact read_back_written_bytes _ _ _ (by simp [readIov, putIov, preparedRead, size_writeBytes]; omega)

/-- The exact stdout shim writes the same prefix that the exact Rust stdin
    helper read, for the explicit regular stdout host model. -/
theorem stdout_write_from_modeled_fd
    (strict : Bool) (nan : NanChoice) (fuel : Nat)
    (m : Mem) (s : State) (trace : List Event) (g1 : BitVec 32)
    (op : Nat) (oa ob : Bool) (fit : 1623792 ≤ m.size)
    (output : getFd s 1 = some ⟨.stdout, op, oa, ob⟩) :
    Coreutils.f768 (Wasi.host Coreutils.module nan strict) (fuel+2) (unlockedMem m s)
        ⟨readState s, readTrace m trace⟩ 982368#32 g1 1#32 982688#32 (copyOutputCount s) =
      .ok [.i32 (copyOutputCount s)]
        ⟨writeMem m s, [.i32 982368#32, .i32 g1], ⟨afterCopy s, writeTrace m s trace⟩⟩ := by
  let u := unlockedMem m s
  let n := copyOutputCount s
  let t := writeBytes u 982364 (le 4 n.toNat)
  have su : u.size = m.size := by
    simp [u, unlockedMem, recordMem, readMem, copiedIn, readIov, putIov, preparedRead, size_writeBytes]
  have so : (outputIov m s).size = m.size := by
    simp [outputIov, putIov, ← su, u]
  have nd := copy_output_count_nat s
  have d : (s.stdin.take 65536).length ≤ 65536 := by
    simpa only [List.length_take] using Nat.min_le_left 65536 s.stdin.length
  apply CatPosix.write_transfer strict nan fuel u t (outputIov m s) (writeMem m s)
    (readState s) (afterCopy s) (readTrace m trace) 982368#32 g1 1#32 982688#32 n n
  · exact stored_word_matches_host u 982364 n (by omega)
  · exact stored_word_matches_host t 982360 982688#32 (by dsimp [t]; rw [size_writeBytes, su]; omega)
  · have iv : iovecs (outputIov m s) 982360 1 = [(982688, n.toNat)] :=
      single_iovec_after_two_words u 982360 982688#32 n (by omega)
    have eqCount : n.toNat = (s.stdin.take 65536).length := nd
    rw [eqCount] at iv
    have readOutput : getFd (readState s) 1 = some ⟨.stdout, op, oa, ob⟩ := output
    have out := single_stdout_hcall strict (outputIov m s) [.i32 982352#32, .i32 g1]
      (readState s) 1#32 982360#32 982356#32 982688 (s.stdin.take 65536).length op oa ob
      (by change 982368 ≤ (outputIov m s).size; omega)
      (by change 982360 ≤ (outputIov m s).size; omega)
      (by omega) readOutput iv
    rw [copied_prefix_at_write _ _ fit] at out
    exact out
  · change (writeMem m s).load32 982356 = some n
    unfold writeMem
    rw [← nd]
    exact load_written_word _ _ _ (by omega)

/-- Exact n175 branch with a present input prefix. This is not yet a loop
    induction or a claim that startup reaches the header. -/
theorem actual_iteration
    (strict : Bool) (nan : NanChoice) (fuel lf0 lf1 : Nat)
    (m : Mem) (s : State) (trace : List Event) (g1 : BitVec 32)
    (ip : Nat) (ia ib : Bool)
    (l0 : BitVec 32) (l2 : BitVec 32) (l3 : BitVec 32) (l4 : BitVec 32) (l5 : BitVec 32) (l6 : BitVec 32) (l7 : BitVec 32) (l8 : BitVec 32) (l9 : BitVec 32) (l10 : BitVec 32) (l11 : BitVec 64) (l12 : BitVec 32) (l13 : BitVec 32) (l14 : BitVec 32) (l15 : BitVec 32) (l16 : BitVec 64) (l17 : BitVec 32) (l18 : BitVec 32) (l19 : BitVec 32) (l20 : BitVec 64) (l21 : BitVec 64) (l22 : BitVec 64) (l23 : BitVec 64) (l24 : BitVec 64) (l25 : BitVec 32) (l26 : BitVec 32) (l27 : BitVec 32) (l28 : BitVec 64) (l29 : BitVec 32) (l30 : BitVec 64) (l31 : BitVec 32) (l32 : BitVec 32) (l33 : BitVec 32) (l34 : BitVec 32) (l35 : BitVec 64) (l36 : BitVec 32) (l37 : BitVec 64)
    (fits : 1623792 ≤ m.size)
    (unlocked : m.load8 1623772 = some 0#8)
    (capacity : BitVec 32)
    (cap : m.load32 1623780 = some capacity)
    (capBound : capacity.ule 65536#32 = true)
    (cursor : m.load32 1623784 = some 0#32)
    (ending : m.load32 1623788 = some 0#32)
    (input : getFd s 0 = some ⟨.stdin, ip, ia, ib⟩)
    (op : Nat) (oa ob : Bool)
    (output : getFd s 1 = some ⟨.stdout, op, oa, ob⟩)
    (positive : 0 < s.stdin.length) :
    Coreutils.f17.n175 (Wasi.host Coreutils.module nan strict) (fuel+3) lf0 (lf1+1)
      m ⟨s, trace⟩ 982368#32 g1 l0 982368#32 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 l24 l25 l26 l27 l28 l29 l30 l31 l32 l33 l34 l35 l36 l37 =
    Coreutils.f17.n175 (Wasi.host Coreutils.module nan strict) (fuel+3) lf0 lf1
      (writeMem m s) ⟨afterCopy s, writeTrace m s trace⟩ 982368#32 g1 (copyOutputCount s) 982368#32 l2 l3 (982688#32 + copyOutputCount s) l5 0#32 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 l24 l25 l26 l27 l28 l29 l30 l31 l32 l33 l34 l35 l36 l37 := by
  have rd := stdin_read_from_modeled_fd strict nan fuel m s trace g1 ip ia ib fits unlocked capacity cap capBound cursor ending input
  have wr := stdout_write_from_modeled_fd strict nan (fuel+1) m s trace g1 op oa ob fits output
  obtain ⟨tag, count⟩ := result_fields m s fits
  have bound : (copyOutputCount s).toNat ≤ 65536 := by
    rw [copy_output_count_nat, List.length_take]
    exact Nat.min_le_left _ _
  have pos : 0 < (copyOutputCount s).toNat := by
    rw [copy_output_count_nat, List.length_take]
    omega
  exact CatStdinLoop.stdin_positive_control _ (fuel+3) lf0 lf1 m (unlockedMem m s) (writeMem m s)
    ⟨s, trace⟩ ⟨readState s, readTrace m trace⟩ ⟨afterCopy s, writeTrace m s trace⟩ 982368#32 g1
    l0 982368#32 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 l24 l25 l26 l27 l28 l29 l30 l31 l32 l33 l34 l35 l36 l37 (copyOutputCount s) (by omega) pos bound rd tag count wr

/-- Exact stdin EOF edge reaches the outer loop; no write is invoked. -/
theorem actual_eof
    (strict : Bool) (nan : NanChoice) (fuel lf0 lf1 : Nat)
    (m : Mem) (s : State) (trace : List Event) (g1 : BitVec 32)
    (ip : Nat) (ia ib : Bool)
    (l0 : BitVec 32) (l2 : BitVec 32) (l3 : BitVec 32) (l4 : BitVec 32) (l5 : BitVec 32) (l6 : BitVec 32) (l7 : BitVec 32) (l8 : BitVec 32) (l9 : BitVec 32) (l10 : BitVec 32) (l11 : BitVec 64) (l12 : BitVec 32) (l13 : BitVec 32) (l14 : BitVec 32) (l15 : BitVec 32) (l16 : BitVec 64) (l17 : BitVec 32) (l18 : BitVec 32) (l19 : BitVec 32) (l20 : BitVec 64) (l21 : BitVec 64) (l22 : BitVec 64) (l23 : BitVec 64) (l24 : BitVec 64) (l25 : BitVec 32) (l26 : BitVec 32) (l27 : BitVec 32) (l28 : BitVec 64) (l29 : BitVec 32) (l30 : BitVec 64) (l31 : BitVec 32) (l32 : BitVec 32) (l33 : BitVec 32) (l34 : BitVec 32) (l35 : BitVec 64) (l36 : BitVec 32) (l37 : BitVec 64)
    (fits : 1623792 ≤ m.size)
    (unlocked : m.load8 1623772 = some 0#8)
    (capacity : BitVec 32)
    (cap : m.load32 1623780 = some capacity)
    (capBound : capacity.ule 65536#32 = true)
    (cursor : m.load32 1623784 = some 0#32)
    (ending : m.load32 1623788 = some 0#32)
    (input : getFd s 0 = some ⟨.stdin, ip, ia, ib⟩)
    (empty : s.stdin = []) :
    Coreutils.f17.n175 (Wasi.host Coreutils.module nan strict) (fuel+3) lf0 (lf1+1)
      m ⟨s, trace⟩ 982368#32 g1 l0 982368#32 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 l24 l25 l26 l27 l28 l29 l30 l31 l32 l33 l34 l35 l36 l37 =
    Coreutils.f17.n108 (Wasi.host Coreutils.module nan strict) (fuel+3) lf0
      (unlockedMem m s) ⟨readState s, readTrace m trace⟩ 982368#32 g1 4294967295#32 982368#32 l2 l3 l4 l5 0#32 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 l24 l25 l26 l27 l28 l29 l30 l31 l32 l33 l34 l35 l36 l37 := by
  have rd := stdin_read_from_modeled_fd strict nan fuel m s trace g1 ip ia ib fits unlocked capacity cap capBound cursor ending input
  obtain ⟨tag, count⟩ := result_fields m s fits
  have zero : copyOutputCount s = 0#32 := by simp [copyOutputCount, empty]
  rw [zero] at count
  exact CatStdinLoop.stdin_eof_control _ (fuel+3) lf0 lf1 m (unlockedMem m s)
    ⟨s, trace⟩ ⟨readState s, readTrace m trace⟩ 982368#32 g1 l0 982368#32 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 l24 l25 l26 l27 l28 l29 l30 l31 l32 l33 l34 l35 l36 l37 rd tag count

#print axioms actual_iteration
#print axioms actual_eof
#print axioms stdin_read_from_modeled_fd
#print axioms result_fields
#print axioms copied_prefix_at_write
#print axioms stdout_write_from_modeled_fd
end CatStdinConcrete
