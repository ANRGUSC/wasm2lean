/- Exact libc memcmp on the applet's flag names. Matching keys share
   the same static pointer. Only two equal-length mismatches occur. -/
import Coreutils.Module
import Wasm2Lean.MemLemmas
open Wasm2Lean Coreutils
namespace CatAppletCompare
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 30000
set_option linter.all false
set_option Elab.async false

variable {σ : Type}

private def afterLoop (host : Host σ) (fuel : Nat) : Res σ → FRes σ :=
  let env := mkEnv Coreutils.module host fuel
  let exit := blockK 0 [] (seqK (fun c => execK (.localGet 3 ;; Instrs.nil) env c (finishK 1)) (finishK 1))
  let diff : Instrs := .localGet 4 ;; .localGet 5 ;; .ibinop .w32 .sub ;; .localSet 3 ;; Instrs.nil
  let stop := blockK 0 [] (seqK (fun c => execK diff env c exit) exit)
  seqK (fun c => execK Instrs.nil env c stop) stop

private def compareLoop (host : Host σ) (fuel left : Nat) (m : Mem) (w : World σ)
    (a b n x y : BitVec 32) : FRes σ :=
  loopK (fun c k => execK f801.c3 (mkEnv Coreutils.module host fuel) c k)
    0 0 [] (afterLoop host fuel) left
    ⟨[], [.i32 a, .i32 b, .i32 n, .i32 0#32, .i32 x, .i32 y],
      ⟨m, [.i32 982288#32, .i32 0#32], w⟩⟩

private theorem entry (host : Host σ) (fuel : Nat) (m : Mem) (w : World σ)
    (a b n : BitVec 32) :
    f801 host (fuel+1) m w 982288#32 0#32 a b n =
    bif I32.isZero (I32.ofBool (n == 0#32)) then
      compareLoop host fuel fuel m w a b n 0#32 0#32
    else .ok [.i32 0#32] ⟨m, [.i32 982288#32, .i32 0#32], w⟩ := by
  kernel_exact (invoke_succ_at host fuel Coreutils.module 801 [.i32 a, .i32 b, .i32 n]
    ⟨m, [.i32 982288#32, .i32 0#32], w⟩ ⟨3, [.i32, .i32, .i32], f801.c0⟩
    781 6 funcs.tl70 (by kernel_rfl) funcs.at70 (by kernel_rfl) (by kernel_rfl))

private theorem step (host : Host σ) (fuel left : Nat) (m : Mem) (w : World σ)
    (a b n x y : BitVec 32) :
    compareLoop host fuel (left+1) m w a b n x y =
    let st := Store.mk m [.i32 982288#32, .i32 0#32] w
    optK (m.load8 (a.toNat+0)) (fun u => optK (m.load8 (b.toNat+0)) (fun v =>
      let l := BitVec.setWidth 32 u
      let r := BitVec.setWidth 32 v
      bif I32.isZero (I32.ofBool (l != r)) then
        bif I32.isZero (n + 4294967295#32) then .ok [.i32 0#32] st
        else compareLoop host fuel left m w (a+1#32) (b+1#32) (n+4294967295#32) l r
      else .ok [.i32 (l-r)] st) (.trap st)) (.trap st) := by
  kernel_rfl

private theorem minus_one (n : BitVec 32) (pos : n.toNat ≠ 0) :
    (n+4294967295#32).toNat = n.toNat - 1 := by
  rw [show 4294967295#32 = -1#32 by decide, ← BitVec.sub_eq_add_neg]
  have h : ¬ BitVec.usubOverflow n 1#32 := by
    simp only [BitVec.usubOverflow, BitVec.reduceToNat, decide_eq_true_eq, Nat.not_lt]
    exact Nat.one_le_iff_ne_zero.mpr pos
  exact BitVec.toNat_sub_of_not_usubOverflow h

private theorem count_left (x n l s : Nat)
    (bound : x+n ≤ s) (nz : n ≠ 0) (enough : n ≤ l+1) :
    x+1 ≤ s ∧ n-1 ≤ l ∧ (x+1)%4294967296 + (n-1) ≤ s := by
  refine ⟨by omega, by omega, Nat.le_trans (Nat.add_le_add_right (Nat.mod_le (x+1) 4294967296) _) ?_⟩
  omega

private theorem self_test (v : BitVec 32) :
    I32.isZero (I32.ofBool (v != v)) = true := by
  rw [bne_self_eq_false]
  simp only [I32.ofBool, Bool.cond_false, I32.isZero_eq, BitVec.reduceBEq]

private theorem read_twice (u : Option (BitVec 8)) (byte : BitVec 8)
    (read : u = some byte) (ok : BitVec 32 → BitVec 32 → FRes σ)
    (bad : BitVec 32 → FRes σ) (trap : FRes σ) :
    optK u (fun x => optK u (fun y =>
      let l := BitVec.setWidth 32 x
      let r := BitVec.setWidth 32 y
      bif I32.isZero (I32.ofBool (l != r)) then ok l r
      else bad (l-r)) trap) trap =
      ok (BitVec.setWidth 32 byte) (BitVec.setWidth 32 byte) := by
  rw [read]
  let v := BitVec.setWidth 32 byte
  change (bif I32.isZero (I32.ofBool (v != v)) then ok v v else bad (v-v)) = ok v v
  rw [self_test, Bool.cond_true]

private theorem self_step (host : Host σ) (fuel left : Nat) (m : Mem) (w : World σ)
    (a n x y : BitVec 32) (fit : a.toNat+1 ≤ m.size) :
    compareLoop host fuel (left+1) m w a a n x y =
      let c := BitVec.setWidth 32 (m.read8 a.toNat)
      bif I32.isZero (n+4294967295#32) then
        .ok [.i32 0#32] ⟨m, [.i32 982288#32, .i32 0#32], w⟩
      else compareLoop host fuel left m w (a+1#32) (a+1#32) (n+4294967295#32) c c := by
  have advance := @step σ
  generalize @compareLoop σ = go at advance ⊢
  as_aux_lemma =>
    have read := Mem.load8_eq_some fit
    rw [advance]
    exact read_twice _ _ read
      (fun l r => bif I32.isZero (n+4294967295#32) then
        .ok [.i32 0#32] ⟨m, [.i32 982288#32, .i32 0#32], w⟩
        else go host fuel left m w (a+1#32) (a+1#32) (n+4294967295#32) l r)
      (fun diff => .ok [.i32 diff] ⟨m, [.i32 982288#32, .i32 0#32], w⟩)
      (.trap ⟨m, [.i32 982288#32, .i32 0#32], w⟩)

private theorem same_loop (host : Host σ) (fuel left : Nat) (m : Mem) (w : World σ)
    (a n x y : BitVec 32) (positive : n ≠ 0#32) (enough : n.toNat ≤ left)
    (bound : a.toNat+n.toNat ≤ m.size) :
    compareLoop host fuel left m w a a n x y =
      .ok [.i32 0#32] ⟨m, [.i32 982288#32, .i32 0#32], w⟩ := by
  have advance := @self_step σ
  generalize @compareLoop σ = go at advance ⊢
  as_aux_lemma =>
    induction left generalizing a n x y with
    | zero => exact False.elim (positive (BitVec.eq_of_toNat_eq (Nat.eq_zero_of_le_zero enough)))
    | succ left ih =>
      have pos : n.toNat ≠ 0 := fun h => positive (BitVec.eq_of_toNat_eq h)
      have bounds := count_left _ _ _ _ bound pos enough
      rw [advance _ _ _ _ _ _ _ _ _ bounds.1]
      simp only [I32.isZero_eq]
      by_cases done : n+4294967295#32 = 0#32
      · simp only [done, BitVec.reduceBEq, Bool.cond_true]
      rw [beq_eq_false_iff_ne.mpr done, Bool.cond_false]
      have pred := minus_one n pos
      apply ih _ _ _ _ done
      · rw [pred]; exact bounds.2.1
      · rw [pred, BitVec.toNat_add]
        simp only [BitVec.reduceToNat, Nat.reducePow]
        exact bounds.2.2

theorem same (host : Host σ) (fuel : Nat) (m : Mem) (w : World σ)
    (a n : BitVec 32) (enough : n.toNat ≤ fuel) (bound : a.toNat+n.toNat ≤ m.size) :
    f801 host (fuel+1) m w 982288#32 0#32 a a n =
      .ok [.i32 0#32] ⟨m, [.i32 982288#32, .i32 0#32], w⟩ := by
  have start := @entry σ
  have loopEq := @same_loop σ
  generalize @f801 σ = cmp, @compareLoop σ = go at start loopEq ⊢
  as_aux_lemma =>
    rw [start]
    by_cases h : n = 0#32
    · simp only [h, BitVec.reduceBEq, I32.ofBool, Bool.cond_true, I32.isZero_eq, Bool.cond_false]
    simp only [beq_eq_false_iff_ne.mpr h, I32.ofBool, Bool.cond_false, I32.isZero_eq,
      BitVec.reduceBEq, Bool.cond_true]
    exact loopEq host fuel fuel m w a n _ _ h enough bound


theorem letter_different (host : Host σ) (fuel : Nat) (m : Mem) (w : World σ)
    (at1111800 : m.load8 1111800 = some 101#8)
    (at1111801 : m.load8 1111801 = some 116#8)
    :
    f801 host (fuel+10) m w 982288#32 0#32 1111800#32 1111801#32 1#32 =
      .ok [.i32 4294967281#32] ⟨m, [.i32 982288#32, .i32 0#32], w⟩ := by
  have start := @entry σ
  have advance := @step σ
  generalize @f801 σ = cmp, @compareLoop σ = go at start advance ⊢
  as_aux_lemma =>
    simp only [start, advance, Nat.add_zero, BitVec.reduceToNat, BitVec.reduceAdd,
      BitVec.reduceSub, BitVec.reduceSetWidth, BitVec.reduceBNe, BitVec.reduceBEq,
      I32.isZero_eq, I32.ofBool, Bool.cond_true, Bool.cond_false, optK,
      at1111800, at1111801]

theorem show_different (host : Host σ) (fuel : Nat) (m : Mem) (w : World σ)
    (at1111829 : m.load8 1111829 = some 115#8)
    (at1111830 : m.load8 1111830 = some 104#8)
    (at1111831 : m.load8 1111831 = some 111#8)
    (at1111832 : m.load8 1111832 = some 119#8)
    (at1111833 : m.load8 1111833 = some 45#8)
    (at1111834 : m.load8 1111834 = some 101#8)
    (at1111838 : m.load8 1111838 = some 115#8)
    (at1111839 : m.load8 1111839 = some 104#8)
    (at1111840 : m.load8 1111840 = some 111#8)
    (at1111841 : m.load8 1111841 = some 119#8)
    (at1111842 : m.load8 1111842 = some 45#8)
    (at1111843 : m.load8 1111843 = some 116#8)
    :
    f801 host (fuel+10) m w 982288#32 0#32 1111829#32 1111838#32 9#32 =
      .ok [.i32 4294967281#32] ⟨m, [.i32 982288#32, .i32 0#32], w⟩ := by
  have start := @entry σ
  have advance := @step σ
  generalize @f801 σ = cmp, @compareLoop σ = go at start advance ⊢
  as_aux_lemma =>
    simp only [start, advance, Nat.add_zero, BitVec.reduceToNat, BitVec.reduceAdd,
      BitVec.reduceSub, BitVec.reduceSetWidth, BitVec.reduceBNe, BitVec.reduceBEq,
      I32.isZero_eq, I32.ofBool, Bool.cond_true, Bool.cond_false, optK,
      at1111829, at1111830, at1111831, at1111832, at1111833, at1111834, at1111838, at1111839, at1111840, at1111841, at1111842, at1111843]

/-- The type-id method copies the literal halves in reverse address order. -/
def boolTyped (m : Mem) : Mem :=
  (m.write64 982312 4037831115624982270#64).write64 982304 1403214430506635041#64

private theorem bool_entry {σ : Type} (host : Host σ) (fuel : Nat)
    (m : Mem) (w : World σ) (ptr : BitVec 32) :
    f236 host (fuel+1) m w 982288#32 0#32 982304#32 ptr =
    optK (m.load64 1060236) (fun hi =>
      optK (m.store64 982312 hi) (fun m' =>
        optK (m'.load64 1060228) (fun lo =>
          optK (m'.store64 982304 lo) (fun m'' =>
            .ok [] ⟨m'', [.i32 982288#32, .i32 0#32], w⟩)
            (.trap ⟨m', [.i32 982288#32, .i32 0#32], w⟩))
          (.trap ⟨m', [.i32 982288#32, .i32 0#32], w⟩))
        (.trap ⟨m, [.i32 982288#32, .i32 0#32], w⟩))
      (.trap ⟨m, [.i32 982288#32, .i32 0#32], w⟩) := by
  kernel_exact (invoke_succ_at host fuel Coreutils.module 236 [.i32 982304#32, .i32 ptr]
    ⟨m, [.i32 982288#32, .i32 0#32], w⟩ ⟨0, [], f236.c0⟩
    213 9 funcs.tl22 (by kernel_rfl) funcs.at22 (by kernel_rfl) (by kernel_rfl))

theorem bool_type (strict : Bool) (nan : NanChoice) (fuel : Nat)
    (m : Mem) (w : World Wasi.State) (ptr : BitVec 32)
    (hi : m.load64 1060236 = some 4037831115624982270#64)
    (lo : m.load64 1060228 = some 1403214430506635041#64) :
    callIndirectFn (mkEnv Coreutils.module (Wasi.host Coreutils.module nan strict) (fuel+1))
      0 ⟨[.i32, .i32], []⟩ 109#32 [.i32 982304#32, .i32 ptr]
      ⟨m, [.i32 982288#32, .i32 0#32], w⟩ =
      .ok [] ⟨boolTyped m, [.i32 982288#32, .i32 0#32], w⟩ := by
  have slot : tableLookup Coreutils.module.elems 109 = some 236 := by
    rw [tableLookup_eq]
    kernel_rfl
  have table : Coreutils.module.staticTable = true := by kernel_rfl
  have ft : Coreutils.module.funcType 236 = some ⟨[.i32, .i32], []⟩ := by kernel_rfl
  have imports : Coreutils.module.nImportedFuncs = 14 := by kernel_rfl
  have defined : ¬ 236 < Coreutils.module.nImportedFuncs := by rw [imports]; decide
  have fit := (Mem.load64_eq_some_iff.mp hi).1
  let u := m.write64 982312 4037831115624982270#64
  have next : u.load64 1060228 = some 1403214430506635041#64 := by
    rw [Mem.load64_eq_some (by simp only [u, Mem.size_write64]; omega)]
    rw [show u.read64 1060228 = m.read64 1060228 from Mem.read64_write64_disjoint (by decide)]
    rw [(Mem.load64_eq_some_iff.mp lo).2]
  have s1 : m.store64 982312 4037831115624982270#64 = some u :=
    Mem.store64_eq_some (by omega)
  have s2 : u.store64 982304 1403214430506635041#64 = some (boolTyped m) :=
    Mem.store64_eq_some (by simp only [u, Mem.size_write64]; omega)
  simp only [callIndirectFn, mkEnv, Wasi.host, table, slot, ft, callFn, defined,
    BitVec.reduceToNat, Nat.not_lt_zero, Bool.false_eq_true, not_false_eq_true,
    false_or, ↓reduceIte]
  change f236 (Wasi.host Coreutils.module nan strict) (fuel+1) m w 982288#32 0#32
    982304#32 ptr = _
  simp only [bool_entry, hi, s1, next, s2, optK]

theorem bool_words (m : Mem) (hi : m.load64 1060236 = some 4037831115624982270#64) :
    (boolTyped m).load64 982304 = some 1403214430506635041#64 ∧
    (boolTyped m).load64 982312 = some 4037831115624982270#64 := by
  have fit := (Mem.load64_eq_some_iff.mp hi).1
  constructor
  · rw [boolTyped, Mem.load64_eq_some (by simp only [Mem.size_write64]; omega),
      Mem.read64_write64_same (by simp only [Mem.size_write64]; omega)]
  · rw [boolTyped, Mem.load64_eq_some (by simp only [Mem.size_write64]; omega),
      Mem.read64_write64_disjoint (by decide), Mem.read64_write64_same (by omega)]

#print axioms bool_type
#print axioms show_different
#print axioms same
end
end CatAppletCompare
