/- Conditional control-flow lemmas for exact compiled uutils.
   Assumptions concern the explicit POSIX shim results, not a hand-written guest loop. -/
import Coreutils

open Wasm2Lean
namespace CatLoop
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option linter.all false

theorem idx_of_positive_bounded (n : BitVec 32) (lo : 0 < n.toNat) (hi : n.toNat ≤ 65536) :
    I32.isIdx (n + 1#32) 0 = false ∧ I32.isIdx (n + 1#32) 1 = false := by
  constructor <;> rw [I32.isIdx_eq, BitVec.toNat_add] <;>
    simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, beq_eq_false_iff_ne] <;> omega

theorem whole_write_iteration {σ : Type} (host : Host σ) (fuel lf0 lf1 : Nat)
    (mem memRead memWritten : Mem) (w wRead wWritten : World σ)
    (g0 g1 : BitVec 32) (l0 : BitVec 32) (l1 : BitVec 32) (l2 : BitVec 32) (l3 : BitVec 32) (l4 : BitVec 32) (l5 : BitVec 32) (l6 : BitVec 32) (l7 : BitVec 32) (l8 : BitVec 32) (l9 : BitVec 32) (l10 : BitVec 32) (l11 : BitVec 64) (l12 : BitVec 32) (l13 : BitVec 32) (l14 : BitVec 32) (l15 : BitVec 32) (l16 : BitVec 64) (l17 : BitVec 32) (l18 : BitVec 32) (l19 : BitVec 32) (l20 : BitVec 64) (l21 : BitVec 64) (l22 : BitVec 64) (l23 : BitVec 64) (l24 : BitVec 64) (l25 : BitVec 32) (l26 : BitVec 32) (l27 : BitVec 32) (l28 : BitVec 64) (l29 : BitVec 32) (l30 : BitVec 64) (l31 : BitVec 32) (l32 : BitVec 32) (l33 : BitVec 32) (l34 : BitVec 32) (l35 : BitVec 64) (l36 : BitVec 32) (l37 : BitVec 64)
    (n : BitVec 32) (fpos : 0 < fuel) (npos : 0 < n.toNat) (max : n.toNat ≤ 65536)
    (read : Coreutils.f767 host fuel mem w g0 g1 l10 (l1 + 320#32) 65536#32 = .ok [.i32 n] ⟨memRead, [.i32 g0, .i32 g1], wRead⟩)
    (write : Coreutils.f768 host fuel memRead wRead g0 g1 1#32 (l1 + 320#32) n = .ok [.i32 n] ⟨memWritten, [.i32 g0, .i32 g1], wWritten⟩) :
    Coreutils.f17.n238 host fuel lf0 (lf1 + 1) mem w g0 g1 l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 l24 l25 l26 l27 l28 l29 l30 l31 l32 l33 l34 l35 l36 l37 =
    Coreutils.f17.n238 host fuel lf0 lf1 memWritten wWritten g0 g1 n l1 l2 l3 (l1 + 320#32 + n) l5 (0#32) l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 l24 l25 l26 l27 l28 l29 l30 l31 l32 l33 l34 l35 l36 l37 := by
  obtain ⟨h1, h2⟩ := idx_of_positive_bounded n npos max
  have h3 : BitVec.ult 65536#32 n = false := by
    simp [BitVec.ult_eq_decide, Nat.not_lt.mpr max]
  have hsame : n.ult n = false := by simp [BitVec.ult_eq_decide]
  cases fuel with
  | zero => omega
  | succ fuel =>
    rw [Coreutils.f17.n238.eq_succ, read]
    simp only [callRetK, decodeTuple, decodeVal, h1, h2, Bool.cond_false, Coreutils.f17.n255.eq,
      h3, I32.ofBool, I32.isZero, sealv_eq, BitVec.reduceBEq, Bool.cond_true]
    rw [Coreutils.f17.n269.eq_succ, write]
    simp only [callRetK, decodeTuple, decodeVal, h1, h2, Bool.cond_false, Coreutils.f17.n285.eq,
      hsame, I32.ofBool, I32.isZero, sealv_eq, BitVec.reduceBEq, Bool.cond_true, Coreutils.f17.n302.eq,
      BitVec.sub_self]

/-- The successful short-write branch advances the pointer, reduces the
    remaining count, and retries without pulling more input. This is a
    conditional machine-code claim about the compiled guest, not a claim
    the default full-write host generates a short result. -/
theorem short_write_retry {σ : Type} (host : Host σ) (fuel lf0 lf1 retry : Nat)
    (mem memWritten : Mem) (w wWritten : World σ) (g0 g1 : BitVec 32) (l0 : BitVec 32) (l1 : BitVec 32) (l2 : BitVec 32) (l3 : BitVec 32) (l4 : BitVec 32) (l5 : BitVec 32) (l6 : BitVec 32) (l7 : BitVec 32) (l8 : BitVec 32) (l9 : BitVec 32) (l10 : BitVec 32) (l11 : BitVec 64) (l12 : BitVec 32) (l13 : BitVec 32) (l14 : BitVec 32) (l15 : BitVec 32) (l16 : BitVec 64) (l17 : BitVec 32) (l18 : BitVec 32) (l19 : BitVec 32) (l20 : BitVec 64) (l21 : BitVec 64) (l22 : BitVec 64) (l23 : BitVec 64) (l24 : BitVec 64) (l25 : BitVec 32) (l26 : BitVec 32) (l27 : BitVec 32) (l28 : BitVec 64) (l29 : BitVec 32) (l30 : BitVec 64) (l31 : BitVec 32) (l32 : BitVec 32) (l33 : BitVec 32) (l34 : BitVec 32) (l35 : BitVec 64) (l36 : BitVec 32) (l37 : BitVec 64)
    (written : BitVec 32) (positive : 0 < written.toNat)
    (short : written.toNat < l6.toNat) (bound : l6.toNat ≤ 65536)
    (write : Coreutils.f768 host fuel mem w g0 g1 1#32 l4 l6 =
      .ok [.i32 written] ⟨memWritten, [.i32 g0, .i32 g1], wWritten⟩) :
    Coreutils.f17.n269 host fuel lf0 lf1 (retry + 1) mem w g0 g1 l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 l24 l25 l26 l27 l28 l29 l30 l31 l32 l33 l34 l35 l36 l37 =
    Coreutils.f17.n269 host fuel lf0 lf1 retry memWritten wWritten g0 g1 written l1 l2 l3 (l4 + written) l5 (l6 - written) l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 l24 l25 l26 l27 l28 l29 l30 l31 l32 l33 l34 l35 l36 l37 := by
  obtain ⟨h1, h2⟩ := idx_of_positive_bounded written positive (by omega)
  have horder : BitVec.ult l6 written = false := by
    simp [BitVec.ult_eq_decide, show ¬ l6.toNat < written.toNat by omega]
  have hremain : ((l6 - written) == 0#32) = false := by
    rw [beq_eq_false_iff_ne]
    intro hz
    have e := BitVec.sub_add_cancel l6 written
    rw [hz, BitVec.zero_add] at e
    rw [e] at short
    omega
  rw [Coreutils.f17.n269.eq_succ, write]
  simp only [callRetK, decodeTuple, decodeVal, h1, h2, Bool.cond_false, Coreutils.f17.n285.eq,
    horder, I32.ofBool, I32.isZero, sealv_eq, BitVec.reduceBEq, Bool.cond_true,
    Coreutils.f17.n302.eq, hremain]

/-- A zero result takes the EOF branch, not the body or the read-retry branch.
    Closing the input descriptor and the caller epilogue remain separate. -/
theorem eof_branch {σ : Type} (host : Host σ) (fuel lf0 lf1 : Nat)
    (mem memRead : Mem) (w wRead : World σ) (g0 g1 : BitVec 32) (l0 : BitVec 32) (l1 : BitVec 32) (l2 : BitVec 32) (l3 : BitVec 32) (l4 : BitVec 32) (l5 : BitVec 32) (l6 : BitVec 32) (l7 : BitVec 32) (l8 : BitVec 32) (l9 : BitVec 32) (l10 : BitVec 32) (l11 : BitVec 64) (l12 : BitVec 32) (l13 : BitVec 32) (l14 : BitVec 32) (l15 : BitVec 32) (l16 : BitVec 64) (l17 : BitVec 32) (l18 : BitVec 32) (l19 : BitVec 32) (l20 : BitVec 64) (l21 : BitVec 64) (l22 : BitVec 64) (l23 : BitVec 64) (l24 : BitVec 64) (l25 : BitVec 32) (l26 : BitVec 32) (l27 : BitVec 32) (l28 : BitVec 64) (l29 : BitVec 32) (l30 : BitVec 64) (l31 : BitVec 32) (l32 : BitVec 32) (l33 : BitVec 32) (l34 : BitVec 32) (l35 : BitVec 64) (l36 : BitVec 32) (l37 : BitVec 64)
    (read : Coreutils.f767 host fuel mem w g0 g1 l10 (l1 + 320#32) 65536#32 = .ok [.i32 0#32] ⟨memRead, [.i32 g0, .i32 g1], wRead⟩) :
    Coreutils.f17.n238 host fuel lf0 (lf1 + 1) mem w g0 g1 l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 l24 l25 l26 l27 l28 l29 l30 l31 l32 l33 l34 l35 l36 l37 =
    Coreutils.f17.n254 host fuel lf0 memRead wRead g0 g1 4294967295#32 l1 l2 l3 l4 l5 0#32 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 l24 l25 l26 l27 l28 l29 l30 l31 l32 l33 l34 l35 l36 l37 := by
  rw [Coreutils.f17.n238.eq_succ, read]
  simp only [callRetK, decodeTuple, decodeVal, I32.isIdx_eq, BitVec.reduceAdd, BitVec.toNat_ofNat,
    Nat.reducePow, Nat.reduceMod, Nat.reduceBEq, Bool.cond_false, Bool.cond_true]

#print axioms whole_write_iteration
#print axioms eof_branch
#print axioms short_write_retry
end CatLoop

