/- Positive byte-for-byte progress in the exact compiled unbuffered loop. -/
import CatWasiLoop
import Showcase.WasiCopyStep

open Wasm2Lean
open Wasm2Lean.Wasi
open CatWasiLoop
namespace CatByteProgress
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option linter.all false

theorem unsigned_desc_addresses (sp : BitVec 32)
    (ok : (frame sp).toNat + 16 ≤ 2^32) :
    (desc sp).toNat = (frame sp).toNat + 8 ∧
    (countp sp).toNat = (frame sp).toNat + 4 := by
  simp only [desc, countp, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at *
  omega

theorem positive_progress (strict : Bool) (nan : NanChoice) (fuel lf0 lf1 : Nat)
    (m : Mem) (s : Wasi.State) (trace : List Event) (sp g1 : BitVec 32)
    (l0 : BitVec 32) (l1 : BitVec 32) (l2 : BitVec 32) (l3 : BitVec 32) (l4 : BitVec 32) (l5 : BitVec 32) (l6 : BitVec 32) (l7 : BitVec 32) (l8 : BitVec 32) (l9 : BitVec 32) (l11 : BitVec 64) (l12 : BitVec 32) (l13 : BitVec 32) (l14 : BitVec 32) (l15 : BitVec 32) (l16 : BitVec 64) (l17 : BitVec 32) (l18 : BitVec 32) (l19 : BitVec 32) (l20 : BitVec 64) (l21 : BitVec 64) (l22 : BitVec 64) (l23 : BitVec 64) (l24 : BitVec 64) (l25 : BitVec 32) (l26 : BitVec 32) (l27 : BitVec 32) (l28 : BitVec 64) (l29 : BitVec 32) (l30 : BitVec 64) (l31 : BitVec 32) (l32 : BitVec 32) (l33 : BitVec 32) (l34 : BitVec 32) (l35 : BitVec 64) (l36 : BitVec 32) (l37 : BitVec 64)
    (ip op : Nat) (ia ib oa ob : Bool)
    (input : Wasi.getFd s 0 = some ⟨.stdin, ip, ia, ib⟩)
    (output : Wasi.getFd s 1 = some ⟨.stdout, op, oa, ob⟩)
    (nonempty : s.stdin ≠ [])
    (noWrap : (frame sp).toNat + 16 ≤ 2^32)
    (stackFit : (frame sp).toNat+16 ≤ m.size)
    (bufFit : (l1+320#32).toNat+65536 ≤ m.size)
    (apart : (l1+320#32).toNat+65536 ≤ (frame sp).toNat+4 ∨
      (frame sp).toNat+16 ≤ (l1+320#32).toNat) :
    let n := copyOutputCount s
    let buf := l1+320#32
    let beforeRead := putIov m (desc sp).toNat buf 65536#32
    let afterRead := copiedIn beforeRead (countp sp).toNat buf s
    let beforeWrite := putIov afterRead (desc sp).toNat buf n
    let afterWrite := writeBytes beforeWrite (countp sp).toNat (le 4 n.toNat)
    Coreutils.f17.n238 (Wasi.host Coreutils.module nan strict) ((fuel+1)+1) lf0 (lf1+1) m ⟨s, trace⟩ sp g1 l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 0#32 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 l24 l25 l26 l27 l28 l29 l30 l31 l32 l33 l34 l35 l36 l37 =
    Coreutils.f17.n238 (Wasi.host Coreutils.module nan strict) ((fuel+1)+1) lf0 lf1 afterWrite ⟨afterCopy s, writeEvent beforeWrite sp :: readEvent beforeRead sp :: trace⟩ sp g1 n l1 l2 l3 (buf+n) l5 0#32 l7 l8 l9 0#32 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 l24 l25 l26 l27 l28 l29 l30 l31 l32 l33 l34 l35 l36 l37 := by
  obtain ⟨descNat, countNat⟩ := unsigned_desc_addresses sp noWrap
  let n := copyOutputCount s
  let bf := l1+320#32
  let r1 := writeBytes m ((frame sp).toNat+12) (le 4 65536)
  let r2 := putIov m (desc sp).toNat bf 65536#32
  let r3 := copiedIn r2 (countp sp).toNat bf s
  let sr := { s with stdin := s.stdin.drop 65536 }
  let t1 := writeBytes r3 ((frame sp).toNat+12) (le 4 n.toNat)
  let t2 := putIov r3 (desc sp).toNat bf n
  let t3 := writeBytes t2 (countp sp).toNat (le 4 n.toNat)
  have r1ok : m.store32 ((frame sp).toNat+12) 65536#32 = some r1 := stored_word_matches_host _ _ _ stackFit
  have r2ok : r1.store32 ((frame sp).toNat+8) bf = some r2 := by
    rw [stored_word_matches_host _ _ _ (by simp only [r1, size_writeBytes]; omega)]
    simp only [r1, r2, putIov, descNat, Nat.add_assoc, Nat.reduceAdd, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  have all := successful_copy_host_pair strict m [.i32 (frame sp), .i32 g1] (desc sp) (countp sp) bf s
    ip op ia ib oa ob input output (by rw [descNat]; omega) (by rw [countNat]; omega) bufFit
    (by rw [countNat]; dsimp only [bf]; omega) (by rw [descNat]; dsimp only [bf]; omega)
  have t1ok : r3.store32 ((frame sp).toNat+12) n = some t1 :=
    stored_word_matches_host _ _ _ (by simp only [r3, r2, copiedIn, putIov, size_writeBytes]; omega)
  have t2ok : t1.store32 ((frame sp).toNat+8) bf = some t2 := by
    rw [stored_word_matches_host _ _ _ (by simp only [t1, r3, r2, copiedIn, putIov, size_writeBytes]; omega)]
    simp only [t1, t2, putIov, descNat, Nat.add_assoc, Nat.reduceAdd]
  have ldRead : r3.load32 ((frame sp).toNat+4) = some n := by
    rw [← countNat]
    simpa only [r3, copiedIn, n, copy_output_count_nat] using
      (load_written_word (writeBytes r2 bf.toNat (s.stdin.take 65536)) (countp sp).toNat n
        (by rw [countNat]; simp only [r2, putIov, size_writeBytes]; omega))
  have ldWrite : t3.load32 ((frame sp).toNat+4) = some n := by
    rw [← countNat]
    exact load_written_word _ _ _ (by rw [countNat]; simp only [t2, r3, r2, putIov, copiedIn, size_writeBytes]; omega)
  have hpos : 0 < n.toNat := by
    rw [show n.toNat = (s.stdin.take 65536).length from copy_output_count_nat s, List.length_take]
    cases hs : s.stdin with
    | nil => contradiction
    | cons x xs => simp [hs]; omega
  have hmax : n.toNat ≤ 65536 := by
    rw [show n.toNat = (s.stdin.take 65536).length from copy_output_count_nat s, List.length_take]
    exact Nat.min_le_left _ _
  exact whole_write_iteration_wasi strict nan fuel lf0 lf1 m r1 r2 r3 t1 t2 t3 s sr (afterCopy s) trace sp g1
    l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 l24 l25 l26 l27 l28 l29 l30 l31 l32 l33 l34 l35 l36 l37 n hpos hmax
    r1ok r2ok all.1 ldRead t1ok t2ok (by simpa only [t3, t2, r3, r2, sr, arguments, CatWrappers.args, n, copy_output_count_nat] using all.2) ldWrite

set_option maxHeartbeats 70000 in
/-- Under the same stack/fd bounds, empty input takes the exact compiled
    EOF continuation with one read event and no write. -/
theorem observed_eof (strict : Bool) (nan : NanChoice) (fuel lf0 lf1 : Nat)
    (m : Mem) (s : Wasi.State) (trace : List Event) (sp g1 : BitVec 32)
    (l0 : BitVec 32) (l1 : BitVec 32) (l2 : BitVec 32) (l3 : BitVec 32) (l4 : BitVec 32) (l5 : BitVec 32) (l6 : BitVec 32) (l7 : BitVec 32) (l8 : BitVec 32) (l9 : BitVec 32) (l11 : BitVec 64) (l12 : BitVec 32) (l13 : BitVec 32) (l14 : BitVec 32) (l15 : BitVec 32) (l16 : BitVec 64) (l17 : BitVec 32) (l18 : BitVec 32) (l19 : BitVec 32) (l20 : BitVec 64) (l21 : BitVec 64) (l22 : BitVec 64) (l23 : BitVec 64) (l24 : BitVec 64) (l25 : BitVec 32) (l26 : BitVec 32) (l27 : BitVec 32) (l28 : BitVec 64) (l29 : BitVec 32) (l30 : BitVec 64) (l31 : BitVec 32) (l32 : BitVec 32) (l33 : BitVec 32) (l34 : BitVec 32) (l35 : BitVec 64) (l36 : BitVec 32) (l37 : BitVec 64)
    (ip : Nat) (ia ib : Bool)
    (input : Wasi.getFd s 0 = some ⟨.stdin, ip, ia, ib⟩)
    (empty : s.stdin = [])
    (noWrap : (frame sp).toNat + 16 ≤ 2^32)
    (stackFit : (frame sp).toNat+16 ≤ m.size)
    (bufFit : (l1+320#32).toNat+65536 ≤ m.size) :
    let beforeRead := putIov m (desc sp).toNat (l1+320#32) 65536#32
    let afterRead := writeBytes beforeRead (countp sp).toNat (le 4 0)
    Coreutils.f17.n238 (Wasi.host Coreutils.module nan strict) ((fuel+1)+1) lf0 (lf1+1) m ⟨s, trace⟩ sp g1 l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 0#32 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 l24 l25 l26 l27 l28 l29 l30 l31 l32 l33 l34 l35 l36 l37 =
    Coreutils.f17.n254 (Wasi.host Coreutils.module nan strict) ((fuel+1)+1) lf0 afterRead ⟨s, readEvent beforeRead sp :: trace⟩ sp g1 4294967295#32 l1 l2 l3 l4 l5 0#32 l7 l8 l9 0#32 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 l24 l25 l26 l27 l28 l29 l30 l31 l32 l33 l34 l35 l36 l37 := by
  obtain ⟨descNat, countNat⟩ := unsigned_desc_addresses sp noWrap
  let bf := l1+320#32
  let r1 := writeBytes m ((frame sp).toNat+12) (le 4 65536)
  let r2 := putIov m (desc sp).toNat bf 65536#32
  let r3 := writeBytes r2 (countp sp).toNat (le 4 0)
  have r1ok : m.store32 ((frame sp).toNat+12) 65536#32 = some r1 := stored_word_matches_host _ _ _ stackFit
  have r2ok : r1.store32 ((frame sp).toNat+8) bf = some r2 := by
    rw [stored_word_matches_host _ _ _ (by simp only [r1, size_writeBytes]; omega)]
    simp only [r1, r2, putIov, descNat, Nat.add_assoc, Nat.reduceAdd, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  have iov := single_iovec_after_two_words m (desc sp).toNat bf 65536#32 (by rw [descNat]; omega)
  have sr0 : { s with stdin := [] } = s := by
    cases s
    cases empty
    rfl
  have rawCall := single_stdin_hcall strict r2 [.i32 (frame sp), .i32 g1] s
    0#32 (desc sp) (countp sp) bf.toNat 65536 ip ia ib
    (by rw [descNat]; simp only [r2, putIov, size_writeBytes]; omega)
    (by rw [countNat]; simp only [r2, putIov, size_writeBytes]; omega)
    (by simpa only [r2, putIov, size_writeBytes] using bufFit)
    (by simpa using input) (by simpa only [r2, putIov, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] using iov)
  have call0 : Wasi.hcall strict .fdRead (arguments sp 0#32) r2 [.i32 (frame sp), .i32 g1] s =
      .ok [.i32 0#32] r3 [.i32 (frame sp), .i32 g1] s := by
    have take0 : s.stdin.take 65536 = [] := by rw [empty]; rfl
    have drop0 : s.stdin.drop 65536 = [] := by rw [empty]; rfl
    have zeroWrite : writeBytes r2 bf.toNat [] = r2 := by cases r2; rfl
    dsimp only at rawCall
    rw [take0, drop0, List.length_nil, zeroWrite, sr0] at rawCall
    exact rawCall
  have ld : r3.load32 ((frame sp).toNat+4) = some 0#32 := by
    rw [← countNat]
    exact load_written_word r2 (countp sp).toNat 0#32 (by rw [countNat]; simp only [r2, putIov, size_writeBytes]; omega)
  have readOK := CatPosix.read_transfer strict nan fuel m r1 r2 r3 s s trace sp g1
    0#32 bf 65536#32 0#32 r1ok r2ok call0 ld
  exact CatLoop.eof_branch (Wasi.host Coreutils.module nan strict) ((fuel+1)+1) lf0 lf1
    m r3 ⟨s, trace⟩ ⟨s, readEvent r2 sp :: trace⟩ sp g1
    l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 0#32 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 l24 l25 l26 l27 l28 l29 l30 l31 l32 l33 l34 l35 l36 l37 readOK

/-- With enough loop fuel and the same explicit fd and memory layout
    invariants, the exact unbuffered loop drains stdin and appends precisely
    that input before entering the EOF continuation. Entry to the loop and
    normal completion after the continuation are not part of this statement. -/
theorem drains_to_exact_eof (strict : Bool) (nan : NanChoice) (fuel lf0 budget : Nat)
    (m : Mem) (s : Wasi.State) (trace : List Event) (sp g1 : BitVec 32)
    (l0 : BitVec 32) (l1 : BitVec 32) (l2 : BitVec 32) (l3 : BitVec 32) (l4 : BitVec 32) (l5 : BitVec 32) (l6 : BitVec 32) (l7 : BitVec 32) (l8 : BitVec 32) (l9 : BitVec 32) (l11 : BitVec 64) (l12 : BitVec 32) (l13 : BitVec 32) (l14 : BitVec 32) (l15 : BitVec 32) (l16 : BitVec 64) (l17 : BitVec 32) (l18 : BitVec 32) (l19 : BitVec 32) (l20 : BitVec 64) (l21 : BitVec 64) (l22 : BitVec 64) (l23 : BitVec 64) (l24 : BitVec 64) (l25 : BitVec 32) (l26 : BitVec 32) (l27 : BitVec 32) (l28 : BitVec 64) (l29 : BitVec 32) (l30 : BitVec 64) (l31 : BitVec 32) (l32 : BitVec 32) (l33 : BitVec 32) (l34 : BitVec 32) (l35 : BitVec 64) (l36 : BitVec 32) (l37 : BitVec 64)
    (ip op : Nat) (ia ib oa ob : Bool)
    (input : Wasi.getFd s 0 = some ⟨.stdin, ip, ia, ib⟩)
    (output : Wasi.getFd s 1 = some ⟨.stdout, op, oa, ob⟩)
    (adequate : (s.stdin.length + 65535) / 65536 < budget)
    (noWrap : (frame sp).toNat + 16 ≤ 2^32)
    (stackFit : (frame sp).toNat+16 ≤ m.size)
    (bufFit : (l1+320#32).toNat+65536 ≤ m.size)
    (apart : (l1+320#32).toNat+65536 ≤ (frame sp).toNat+4 ∨
      (frame sp).toNat+16 ≤ (l1+320#32).toNat) :
    ∃ mf tf lastPtr,
      Coreutils.f17.n238 (Wasi.host Coreutils.module nan strict) ((fuel+1)+1) lf0 budget m ⟨s, trace⟩ sp g1 l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 0#32 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 l24 l25 l26 l27 l28 l29 l30 l31 l32 l33 l34 l35 l36 l37 =
      Coreutils.f17.n254 (Wasi.host Coreutils.module nan strict) ((fuel+1)+1) lf0 mf ⟨{s with stdin := [], stdout := s.stdout ++ s.stdin}, tf⟩ sp g1 4294967295#32 l1 l2 l3 lastPtr l5 0#32 l7 l8 l9 0#32 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 l24 l25 l26 l27 l28 l29 l30 l31 l32 l33 l34 l35 l36 l37 := by
  induction budget generalizing m s trace l0 l4 l6 with
  | zero => omega
  | succ budget ih =>
    by_cases empty : s.stdin = []
    · have obs := observed_eof strict nan fuel lf0 budget m s trace sp g1
        l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 l24 l25 l26 l27 l28 l29 l30 l31 l32 l33 l34 l35 l36 l37 ip ia ib input empty noWrap stackFit bufFit
      have unchanged : {s with stdin := [], stdout := s.stdout ++ s.stdin} = s := by
        cases s
        simp_all only [List.append_nil]
      let br := putIov m (desc sp).toNat (l1+320#32) 65536#32
      refine ⟨writeBytes br (countp sp).toNat (le 4 0), readEvent br sp :: trace, l4, ?_⟩
      rw [unchanged]
      exact obs
    · let sn := afterCopy s
      let bf := l1+320#32
      let br := putIov m (desc sp).toNat bf 65536#32
      let ar := copiedIn br (countp sp).toNat bf s
      let bw := putIov ar (desc sp).toNat bf (copyOutputCount s)
      let aw := writeBytes bw (countp sp).toNat (le 4 (copyOutputCount s).toNat)
      have obs := positive_progress strict nan fuel lf0 budget m s trace sp g1
        l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 l24 l25 l26 l27 l28 l29 l30 l31 l32 l33 l34 l35 l36 l37 ip op ia ib oa ob input output empty noWrap stackFit bufFit apart
      rw [obs]
      have smaller : (sn.stdin.length + 65535) / 65536 < budget := by
        simp only [sn, afterCopy, List.length_drop]
        cases hs : s.stdin with
        | nil => contradiction
        | cons x xs => simp only [hs, List.length_cons] at adequate ⊢; omega
      obtain ⟨mf, tf, p', main⟩ := ih aw sn (writeEvent bw sp :: readEvent br sp :: trace)
        (copyOutputCount s) (bf+copyOutputCount s) 0#32 input output smaller
        (by simpa only [aw, bw, ar, br, putIov, copiedIn, size_writeBytes] using stackFit)
        (by simpa only [aw, bw, ar, br, putIov, copiedIn, size_writeBytes] using bufFit)
      refine ⟨mf, tf, p', ?_⟩
      have same : {sn with stdin := [], stdout := sn.stdout ++ sn.stdin} =
          {s with stdin := [], stdout := s.stdout ++ s.stdin} := by
        simp only [sn, afterCopy, transcript_step]
      rwa [same] at main

#print axioms drains_to_exact_eof


#print axioms observed_eof
#print axioms positive_progress
end CatByteProgress
