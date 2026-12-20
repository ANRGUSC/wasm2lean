/- Actual no-options stdin reader control, distinct from direct-fd n238. -/
import CatLoop

open Wasm2Lean
namespace CatStdinLoop
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option linter.all false

theorem success_tag (i : Nat) (hi : i < 4) :
    I32.isIdx (BitVec.setWidth 32 (255#8)) i = false := by
  rw [I32.isIdx_eq, beq_eq_false_iff_ne]
  change 255 ≠ i
  omega

theorem stdin_positive_control {σ : Type} (host : Host σ) (fuel lf0 lf1 : Nat)
    (m mr mw : Mem) (w wr ww : World σ) (g0 g1 : BitVec 32) (l0 : BitVec 32) (l1 : BitVec 32) (l2 : BitVec 32) (l3 : BitVec 32) (l4 : BitVec 32) (l5 : BitVec 32) (l6 : BitVec 32) (l7 : BitVec 32) (l8 : BitVec 32) (l9 : BitVec 32) (l10 : BitVec 32) (l11 : BitVec 64) (l12 : BitVec 32) (l13 : BitVec 32) (l14 : BitVec 32) (l15 : BitVec 32) (l16 : BitVec 64) (l17 : BitVec 32) (l18 : BitVec 32) (l19 : BitVec 32) (l20 : BitVec 64) (l21 : BitVec 64) (l22 : BitVec 64) (l23 : BitVec 64) (l24 : BitVec 64) (l25 : BitVec 32) (l26 : BitVec 32) (l27 : BitVec 32) (l28 : BitVec 64) (l29 : BitVec 32) (l30 : BitVec 64) (l31 : BitVec 32) (l32 : BitVec 32) (l33 : BitVec 32) (l34 : BitVec 32) (l35 : BitVec 64) (l36 : BitVec 32) (l37 : BitVec 64)
    (n : BitVec 32) (fuelOk : 0 < fuel) (positive : 0 < n.toNat) (bound : n.toNat ≤ 65536)
    (hread : Coreutils.f47 host fuel m w g0 g1 (l1+160#32) (l1+320#32) 65536#32 =
      .ok [] ⟨mr, [.i32 g0, .i32 g1], wr⟩)
    (tag : mr.load8 (l1.toNat+160) = some 255#8)
    (count : mr.load32 (l1.toNat+164) = some n)
    (hwrite : Coreutils.f768 host fuel mr wr g0 g1 1#32 (l1+320#32) n =
      .ok [.i32 n] ⟨mw, [.i32 g0, .i32 g1], ww⟩) :
    Coreutils.f17.n175 host fuel lf0 (lf1+1) m w g0 g1 l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 l24 l25 l26 l27 l28 l29 l30 l31 l32 l33 l34 l35 l36 l37 =
    Coreutils.f17.n175 host fuel lf0 lf1 mw ww g0 g1 n l1 l2 l3 (l1+320#32+n) l5 0#32 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 l24 l25 l26 l27 l28 l29 l30 l31 l32 l33 l34 l35 l36 l37 := by
  obtain ⟨h1,h2⟩ := CatLoop.idx_of_positive_bounded n positive bound
  have nz : (n == 0#32) = false := by
    rw [beq_eq_false_iff_ne]
    intro e
    rw [e] at positive
    contradiction
  have ul : (65536#32).ult n = false := by simp [BitVec.ult_eq_decide, Nat.not_lt.mpr bound]
  have same : n.ult n = false := by simp [BitVec.ult_eq_decide]
  have tag0 := success_tag 0 (by decide)
  have tag1 := success_tag 1 (by decide)
  have tag2 := success_tag 2 (by decide)
  have tag3 := success_tag 3 (by decide)
  cases fuel with
  | zero => omega
  | succ fuel =>
    rw [Coreutils.f17.n175.eq_succ, hread]
    simp only [callRetK, decodeTuple, decodeVal, tag, optK, tag0, tag1, tag2, tag3, Bool.cond_false,
      Coreutils.f17.n192.eq, count, I32.isZero_eq, nz, Coreutils.f17.n207.eq, ul, I32.ofBool,
      sealv_eq, BitVec.reduceBEq, Bool.cond_true]
    rw [Coreutils.f17.n221.eq_succ, hwrite]
    simp only [callRetK, decodeTuple, decodeVal, h1, h2, Bool.cond_false, Coreutils.f17.n233.eq,
      same, I32.ofBool, I32.isZero_eq, sealv_eq, BitVec.reduceBEq, Bool.cond_true, Coreutils.f17.n243.eq,
      BitVec.sub_self, beq_self_eq_true]

theorem stdin_eof_control {σ : Type} (host : Host σ) (fuel lf0 lf1 : Nat)
    (m mr : Mem) (w wr : World σ) (g0 g1 : BitVec 32) (l0 : BitVec 32) (l1 : BitVec 32) (l2 : BitVec 32) (l3 : BitVec 32) (l4 : BitVec 32) (l5 : BitVec 32) (l6 : BitVec 32) (l7 : BitVec 32) (l8 : BitVec 32) (l9 : BitVec 32) (l10 : BitVec 32) (l11 : BitVec 64) (l12 : BitVec 32) (l13 : BitVec 32) (l14 : BitVec 32) (l15 : BitVec 32) (l16 : BitVec 64) (l17 : BitVec 32) (l18 : BitVec 32) (l19 : BitVec 32) (l20 : BitVec 64) (l21 : BitVec 64) (l22 : BitVec 64) (l23 : BitVec 64) (l24 : BitVec 64) (l25 : BitVec 32) (l26 : BitVec 32) (l27 : BitVec 32) (l28 : BitVec 64) (l29 : BitVec 32) (l30 : BitVec 64) (l31 : BitVec 32) (l32 : BitVec 32) (l33 : BitVec 32) (l34 : BitVec 32) (l35 : BitVec 64) (l36 : BitVec 32) (l37 : BitVec 64)
    (hread : Coreutils.f47 host fuel m w g0 g1 (l1+160#32) (l1+320#32) 65536#32 =
      .ok [] ⟨mr, [.i32 g0, .i32 g1], wr⟩)
    (tag : mr.load8 (l1.toNat+160) = some 255#8)
    (count : mr.load32 (l1.toNat+164) = some 0#32) :
    Coreutils.f17.n175 host fuel lf0 (lf1+1) m w g0 g1 l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 l24 l25 l26 l27 l28 l29 l30 l31 l32 l33 l34 l35 l36 l37 =
    Coreutils.f17.n108 host fuel lf0 mr wr g0 g1 4294967295#32 l1 l2 l3 l4 l5 0#32 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 l24 l25 l26 l27 l28 l29 l30 l31 l32 l33 l34 l35 l36 l37 := by
  rw [Coreutils.f17.n175.eq_succ, hread]
  have tag0 := success_tag 0 (by decide)
  have tag1 := success_tag 1 (by decide)
  have tag2 := success_tag 2 (by decide)
  have tag3 := success_tag 3 (by decide)
  simp only [callRetK, decodeTuple, decodeVal, tag, optK, tag0, tag1, tag2, tag3, Bool.cond_false,
    Coreutils.f17.n192.eq, count, I32.isZero_eq, beq_self_eq_true, Bool.cond_true, Coreutils.f17.n208.eq,
    I32.ofBool, sealv_eq, BitVec.reduceBEq]

#print axioms stdin_positive_control
#print axioms stdin_eof_control
/-- Exact f47 empty-buffer, oversized-request success. The confirmed
    runtime route uses this helper. The caller must establish the lock,
    scratch memory, cached cursor and POSIX read premises. -/
theorem stdin_read_success {σ : Type} (host : Host σ) (fuel : Nat)
    (m m2 m3 m4 mr m5 m6 : Mem) (w wr : World σ)
    (sp g1 res buf request internalCap cursor n : BitVec 32)
    (unlock : m.load8 1623772 = some 0#8)
    (lock : m.store8 1623772 1#8 = some m2)
    (stackSave : m2.store8 ((sp-16#32).toNat+15) 0#8 = some m3)
    (cap : m3.load32 1623780 = some internalCap)
    (cur : m3.load32 1623784 = some cursor)
    (ending : m3.load32 1623788 = some cursor)
    (capLe : internalCap.ule request = true)
    (cacheReset : m3.store64 1623784 0#64 = some m4)
    (hread : Coreutils.f767 host fuel m4 w (sp-16#32) g1 0#32 buf request =
      .ok [.i32 n] ⟨mr, [.i32 (sp-16#32), .i32 g1], wr⟩)
    (normal : n ≠ 4294967295#32)
    (resultStore : mr.store64 res.toNat ((I64.shl (BitVec.setWidth 64 n) 32#64) ||| 255#64) = some m5)
    (unlockStore : m5.store8 1623772 0#8 = some m6) :
    Coreutils.f47 host (fuel+1) m w sp g1 res buf request =
      .ok [] ⟨m6, [.i32 sp, .i32 g1], wr⟩ := by
  rw [Coreutils.f47.eq_succ, Coreutils.f47.n0.eq]
  have hn : (n == 4294967295#32) = false := beq_eq_false_iff_ne.mpr normal
  have currentSame : (cursor != cursor) = false := by simp
  have resultNotError : (n != 4294967295#32) = true := by simp [normal]
  have wz : BitVec.setWidth 32 (0#8) = 0#32 := rfl
  have z8 : BitVec.setWidth 8 (0#32) = 0#8 := rfl
  have o8 : BitVec.setWidth 8 (1#32) = 1#8 := rfl
  simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.zero_add, o8, z8, wz,
    unlock, lock, stackSave, optK, cap, cur, ending, capLe, beq_self_eq_true, I32.ofBool,
    I32.isZero_eq, sealv_eq, Bool.cond_false, Bool.cond_true, Bool.not_true, BitVec.reduceBEq, currentSame]
  rw [Coreutils.f47.n3.eq]
  simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.zero_add, cacheReset, optK, hread,
    callRetK, decodeTuple, decodeVal, hn, resultNotError, Bool.not_false, I32.ofBool, I32.isZero_eq, sealv_eq,
    Bool.cond_false, Bool.cond_true, BitVec.reduceBEq, Coreutils.f47.n7.eq, Nat.add_zero, resultStore,
    Coreutils.f47.n6.eq, z8, unlockStore, BitVec.sub_add_cancel]

#print axioms stdin_read_success

end CatStdinLoop

