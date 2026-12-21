/- The compiled three-byte utility lookup path, from the copied argv[0] to the
   selector load. The path iterator, allocator and second UTF-8 check remain explicit. -/
import CatDefaultArguments
import CatUtilityName

open Wasm2Lean Coreutils

local macro "followLookup" : tactic =>
  `(tactic| simp only [callRetK, decodeTuple, decodeVal, optK, I32.isZero_eq, I32.ofBool,
    I32.isIdx_eq, I32.shl, I64.shl, I32.shrU, Bool.cond_false, Bool.cond_true,
    Nat.reduceBEq, Nat.reduceAdd, Nat.add_zero, Nat.zero_add, BitVec.reduceToNat,
    BitVec.reduceHShiftLeft', BitVec.reduceHShiftRight', BitVec.reduceSetWidth,
    BitVec.reduceHShiftLeft, BitVec.reduceHShiftRight,
    BitVec.reduceAdd, BitVec.reduceSub, BitVec.reduceMul, BitVec.reduceBEq, BitVec.reduceBNe,
    BitVec.reduceAnd, BitVec.reduceOr, BitVec.reduceXOr, BitVec.reduceULE, BitVec.reduceULT,
    BitVec.reduceSLT, BitVec.reduceSLE, *])

namespace CatLookup
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
set_option Elab.async false

/-- Intermediate memories are indexed in program order. Every store, copy and
    helper call supplies the exact memory used by the next operation. -/
structure Inputs {σ : Type} (host : Host σ) (fuel : Nat) (copied found : Mem) (w : World σ) where
  snap : Nat → Mem
  component : Mem
  path : CatUtilityName.Component host fuel copied component w
  f813_n15_0 : f813 host (fuel+12) (CatUtilityName.result component) w 1048384#32 0#32 3#32 =
    .ok [.i32 1624688#32] ⟨snap 2, [.i32 1048384#32, .i32 0#32], w⟩
  load8_n15_1 : Mem.load8 (snap 2) 1111443 = some 116#8
  store8_n15_2 : Mem.store8 (snap 2) 1624690 116#8 = some (snap 3)
  load16_n15_3 : Mem.load16 (snap 3) 1111441 = some 24931#16
  store16_n15_4 : Mem.store16 (snap 3) 1624688 24931#16 = some (snap 4)
  f21_n18_0 : f21 host (fuel+12) (snap 4) w 1048384#32 0#32 1048512#32 1624688#32 3#32 =
    .ok [] ⟨snap 5, [.i32 1048384#32, .i32 0#32], w⟩
  load32_n18_1 : Mem.load32 (snap 5) 1048512 = some 0#32
  load32_n30_0 : Mem.load32 (snap 5) 1048516 = some 1624688#32
  load32_n30_1 : Mem.load32 (snap 5) 1048520 = some 3#32
  load16_n38_0 : Mem.load16 (snap 5) 1624688 = some 24931#16
  load8_n38_1 : Mem.load8 (snap 5) 1624690 = some 116#8
  store32_n38_2 : Mem.store32 (snap 5) 1048512 1059248#32 = some (snap 6)
  store32_n45_0 : Mem.store32 (snap 6) 1048432 1059256#32 = some found

variable {σ : Type} {host : Host σ} {fuel : Nat} {copied found : Mem} {w : World σ}

/-- The last two stores publish the utility and selector slot. The reloaded
    words and the bytes of the utility name follow from disjointness. -/
theorem Inputs.reloaded (h : Inputs host fuel copied found w) :
    found.load32 1048512 = some 1059248#32 ∧ found.load32 1048432 = some 1059256#32 ∧
    found.load16 1624688 = some 24931#16 ∧ found.load8 1624690 = some 116#8 := by
  obtain ⟨fit, first⟩ := Mem.store32_eq_some_iff.mp h.store32_n38_2
  obtain ⟨_, second⟩ := Mem.store32_eq_some_iff.mp h.store32_n45_0
  obtain ⟨_, ca⟩ := Mem.load16_eq_some_iff.mp h.load16_n38_0
  obtain ⟨size, t⟩ := Mem.load8_eq_some_iff.mp h.load8_n38_1
  rw [second, first]
  simp only [Mem.load32_eq_some_iff, Mem.load16_eq_some_iff, Mem.load8_eq_some_iff,
    Mem.size_write32]
  refine ⟨⟨fit, ?_⟩, ⟨by omega, ?_⟩, ⟨by omega, ?_⟩, ⟨size, ?_⟩⟩
  · rw [Mem.read32_write32_disjoint (by decide), Mem.read32_write32_same fit]
  · exact Mem.read32_write32_same (by rw [Mem.size_write32]; omega)
  · rw [Mem.read16_write32_disjoint (by decide), Mem.read16_write32_disjoint (by decide), ca]
  · rw [Mem.read8_write32_disjoint (by decide), Mem.read8_write32_disjoint (by decide), t]

theorem step6 (h : Inputs host fuel copied found w) (name : CatUtilityName.bytes copied) :
    f99.n6 host (fuel+12) copied w 1048384#32 0#32 1048384#32 1#32
      1624736#32 3#32 1624672#32 1624720#32 0#32 0#32 0#32 0#32 0#32 0#32 0#32 0#64 =
    f99.n4 host (fuel+12) (CatUtilityName.result h.component) w 1048384#32 0#32 1048384#32 1#32
      1624736#32 3#32 1624672#32 3#32 1624672#32 0#32 0#32 0#32 0#32 0#32 0#32 0#64 := by
  obtain ⟨len, ptr, _⟩ := CatUtilityName.result_fields h.path.name
  abstract_calls [@f99.n6.eq, CatUtilityName.utility name h.path, len, ptr]
  as_aux_lemma => followLookup

theorem step4 (h : Inputs host fuel copied found w) :
    f99.n4 host (fuel+12) (CatUtilityName.result h.component) w 1048384#32 0#32 1048384#32 1#32
      1624736#32 3#32 1624672#32 3#32 1624672#32 0#32 0#32 0#32 0#32 0#32 0#32 0#64 =
    f99.n8 host (fuel+12) (CatUtilityName.result h.component) w 1048384#32 0#32 1048384#32 1#32
      1624736#32 3#32 1624672#32 3#32 1624672#32 0#32 0#32 0#32 0#32 0#32 0#32 0#64 := by
  abstract_calls [@f99.n4.eq]
  as_aux_lemma => followLookup

theorem step8 (h : Inputs host fuel copied found w) :
    f99.n8 host (fuel+12) (CatUtilityName.result h.component) w 1048384#32 0#32 1048384#32 1#32
      1624736#32 3#32 1624672#32 3#32 1624672#32 0#32 0#32 0#32 0#32 0#32 0#32 0#64 =
    f99.n9 host (fuel+12) (CatUtilityName.result h.component) w 1048384#32 0#32 1048384#32 1#32
      1624736#32 3#32 1624672#32 3#32 1624672#32 0#32 0#32 0#32 0#32 0#32 0#32 0#64 := by
  abstract_calls [@f99.n8.eq]
  as_aux_lemma => followLookup

theorem step9 (h : Inputs host fuel copied found w) :
    f99.n9 host (fuel+12) (CatUtilityName.result h.component) w 1048384#32 0#32 1048384#32 1#32
      1624736#32 3#32 1624672#32 3#32 1624672#32 0#32 0#32 0#32 0#32 0#32 0#32 0#64 =
    f99.n13 host (fuel+12) (CatUtilityName.result h.component) w 1048384#32 0#32 1048384#32 1#32
      1624736#32 3#32 1624672#32 3#32 1624672#32 1624672#32 25441#32 0#32 0#32 0#32 0#32 0#64 := by
  abstract_calls [@f99.n9.eq, (CatUtilityName.result_fields h.path.name).2.2.1]
  as_aux_lemma => followLookup

theorem step13 (h : Inputs host fuel copied found w) :
    f99.n13 host (fuel+12) (CatUtilityName.result h.component) w 1048384#32 0#32 1048384#32 1#32
      1624736#32 3#32 1624672#32 3#32 1624672#32 1624672#32 25441#32 0#32 0#32 0#32 0#32 0#64 =
    f99.n15 host (fuel+12) (CatUtilityName.result h.component) w 1048384#32 0#32 1048384#32 1#32
      1624736#32 3#32 1624672#32 3#32 1624672#32 1624672#32 25441#32 0#32 0#32 0#32 0#32 0#64 := by
  abstract_calls [@f99.n13.eq, (CatUtilityName.result_fields h.path.name).2.2.2]
  as_aux_lemma => followLookup

theorem step15 (h : Inputs host fuel copied found w) :
    f99.n15 host (fuel+12) (CatUtilityName.result h.component) w 1048384#32 0#32 1048384#32 1#32
      1624736#32 3#32 1624672#32 3#32 1624672#32 1624672#32 25441#32 0#32 0#32 0#32 0#32 0#64 =
    f99.n18 host (fuel+12) (h.snap 4) w 1048384#32 0#32 1048384#32 1#32
      1624736#32 3#32 1624672#32 3#32 1624672#32 1624688#32 3#32 1624748#32 0#32 0#32 0#32 0#64 := by
  abstract_calls [@f99.n15.eq, h.f813_n15_0, h.load8_n15_1, h.store8_n15_2,
    h.load16_n15_3, h.store16_n15_4]
  as_aux_lemma => followLookup

theorem step18 (h : Inputs host fuel copied found w) :
    f99.n18 host (fuel+12) (h.snap 4) w 1048384#32 0#32 1048384#32 1#32
      1624736#32 3#32 1624672#32 3#32 1624672#32 1624688#32 3#32 1624748#32 0#32 0#32 0#32 0#64 =
    f99.n30 host (fuel+12) (h.snap 5) w 1048384#32 0#32 1048384#32 1#32
      1624736#32 3#32 1624672#32 3#32 1624672#32 1624688#32 3#32 1624748#32 0#32 0#32 0#32 0#64 := by
  abstract_calls [@f99.n18.eq, h.f21_n18_0, h.load32_n18_1]
  as_aux_lemma => followLookup

theorem step30 (h : Inputs host fuel copied found w) :
    f99.n30 host (fuel+12) (h.snap 5) w 1048384#32 0#32 1048384#32 1#32
      1624736#32 3#32 1624672#32 3#32 1624672#32 1624688#32 3#32 1624748#32 0#32 0#32 0#32 0#64 =
    f99.n38 host (fuel+12) (h.snap 5) w 1048384#32 0#32 1048384#32 3#32
      1624688#32 3#32 1624672#32 3#32 1624672#32 1624688#32 3#32 1624748#32 1624748#32 0#32 0#32 0#64 := by
  abstract_calls [@f99.n30.eq, h.load32_n30_0, h.load32_n30_1]
  as_aux_lemma => followLookup

theorem step38 (h : Inputs host fuel copied found w) :
    f99.n38 host (fuel+12) (h.snap 5) w 1048384#32 0#32 1048384#32 3#32
      1624688#32 3#32 1624672#32 3#32 1624672#32 1624688#32 3#32 1624748#32 1624748#32 0#32 0#32 0#64 =
    f99.n45 host (fuel+12) (h.snap 6) w 1048384#32 0#32 1048384#32 3#32
      1624688#32 3#32 1624672#32 3#32 1624672#32 1624688#32 3#32 1624748#32 1624748#32 1059256#32 1048432#32 0#64 := by
  abstract_calls [@f99.n38.eq, h.load16_n38_0, h.load8_n38_1, h.store32_n38_2]
  as_aux_lemma => followLookup

theorem step45 (h : Inputs host fuel copied found w) :
    f99.n45 host (fuel+12) (h.snap 6) w 1048384#32 0#32 1048384#32 3#32
      1624688#32 3#32 1624672#32 3#32 1624672#32 1624688#32 3#32 1624748#32 1624748#32 1059256#32 1048432#32 0#64 =
    f99.n53 host (fuel+12) found w 1048384#32 0#32 1048384#32 3#32
      1624688#32 3#32 1624672#32 1059256#32 1624672#32 1624688#32 3#32 1624748#32 1624748#32 1059256#32 1048432#32 0#64 := by
  abstract_calls [@f99.n45.eq, h.store32_n45_0, h.reloaded.1, h.reloaded.2.1]
  as_aux_lemma => followLookup

theorem step53 (h : Inputs host fuel copied found w) :
    f99.n53 host (fuel+12) found w 1048384#32 0#32 1048384#32 3#32
      1624688#32 3#32 1624672#32 1059256#32 1624672#32 1624688#32 3#32 1624748#32 1624748#32 1059256#32 1048432#32 0#64 =
    f99.n52 host (fuel+12) found w 1048384#32 0#32 1048384#32 3#32
      1624688#32 3#32 1624672#32 1059256#32 1624672#32 1624688#32 3#32 1624748#32 1624748#32 1059256#32 1048432#32 0#64 := by
  abstract_calls [@f99.n53.eq, h.reloaded.2.2.1, h.reloaded.2.2.2]
  as_aux_lemma => followLookup

/-- The utility name begins with the little-endian word 0x6163 ("ca").
    The compiled comparison reverses it to 0x6361. The final byte 0x74
    completes "cat". This path reaches slot address 1059256 and stops
    just before the slot load and locale initialization. -/
theorem lookup (h : Inputs host fuel copied found w) (name : CatUtilityName.bytes copied) :
    f99.n6 host (fuel+12) copied w 1048384#32 0#32 1048384#32 1#32
      1624736#32 3#32 1624672#32 1624720#32 0#32 0#32 0#32 0#32 0#32 0#32 0#32 0#64 =
    f99.n52 host (fuel+12) found w 1048384#32 0#32 1048384#32 3#32
      1624688#32 3#32 1624672#32 1059256#32 1624672#32 1624688#32 3#32 1624748#32 1624748#32 1059256#32 1048432#32 0#64 := by
  calc
    _ = _ := step6 h name
    _ = _ := step4 h
    _ = _ := step8 h
    _ = _ := step9 h
    _ = _ := step13 h
    _ = _ := step15 h
    _ = _ := step18 h
    _ = _ := step30 h
    _ = _ := step38 h
    _ = _ := step45 h
    _ = f99.n52 host (fuel+12) found w 1048384#32 0#32 1048384#32 3#32
      1624688#32 3#32 1624672#32 1059256#32 1624672#32 1624688#32 3#32 1624748#32 1624748#32 1059256#32 1048432#32 0#64 := step53 h

#print axioms lookup
end CatLookup
