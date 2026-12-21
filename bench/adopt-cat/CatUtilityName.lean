/- The exact "cat" name has no slash, extension or non-ASCII byte. The
   path-component helper is a separate contract, including its memory. -/
import Coreutils
import Showcase.AbstractCalls

open Wasm2Lean Coreutils

local macro "name_step " hs:term,+ : tactic =>
  `(tactic| simp only [callRetK, decodeTuple, decodeVal, optK, I32.isZero_eq, I32.ofBool,
    I32.ext8s, Bool.cond_false, Bool.cond_true, Nat.reduceAdd, Nat.add_zero,
    BitVec.reduceToNat, BitVec.reduceSetWidth, BitVec.reduceSignExtend, BitVec.reduceAdd,
    BitVec.reduceSub, BitVec.reduceBEq, BitVec.reduceBNe, BitVec.reduceAnd,
    BitVec.reduceULE, BitVec.reduceULT, BitVec.reduceSLT, $[$hs:term],*])

namespace CatUtilityName
set_option maxHeartbeats 400000
set_option maxRecDepth 50000
set_option linter.unusedSimpArgs false
set_option Elab.async false

variable {σ : Type} {host : Host σ} {fuel : Nat} {m : Mem} {w : World σ}

def bytes (m : Mem) : Prop :=
  m.load8 1624672 = some 99#8 ∧ m.load8 1624673 = some 97#8 ∧ m.load8 1624674 = some 116#8

def descriptorAt (m : Mem) (dst : Nat) (src : BitVec 32) : Mem :=
  ((m.write32 (dst+8) 3#32).write32 (dst+4) src).write32 dst 0#32

def descriptor (m : Mem) : Mem := descriptorAt m 1048352 1624672#32

/-- Check the aligned three-byte UTF-8 success path and all three stores. -/
theorem ascii_at (host : Host σ) (fuel : Nat) (w : World σ) (g dst src : BitVec 32)
    (fit : dst.toNat + 12 ≤ m.size)
    (aligned : ((src + 3#32) &&& 4294967292#32) - src = 0#32)
    (c : m.load8 (src + 0#32).toNat = some 99#8)
    (a : m.load8 (src + 1#32).toNat = some 97#8)
    (t : m.load8 (src + 2#32).toNat = some 116#8) :
    f21 host (fuel+11) m w g 0#32 dst src 3#32 =
    .ok [] ⟨descriptorAt m dst.toNat src, [.i32 g, .i32 0#32], w⟩ := by
  abstract_calls [@f21.eq_succ, @f21.n0.eq, @f21.n2.eq_succ, @f21.n5.eq,
    @f21.n12.eq_succ, @f21.n1.eq]
  rename_i step step0 step2 step5 step12 step1
  as_aux_lemma =>
    rw [step]
    name_step step0, aligned
    rw [step2]
    name_step c
    name_step step5
    rw [step12]
    name_step c
    rw [step12]
    name_step a
    rw [step12]
    name_step t
    name_step step1
    rw [Mem.store32_eq_some (by omega)]
    simp only [optK]
    rw [Mem.store32_eq_some (by rw [Mem.size_write32]; omega)]
    simp only [optK]
    rw [Mem.store32_eq_some (by simp only [Mem.size_write32]; omega)]
    rfl

theorem ascii (host : Host σ) (fuel : Nat) (w : World σ) (name : bytes m) :
    f21 host (fuel+11) m w 1048320#32 0#32 1048352#32 1624672#32 3#32 =
    .ok [] ⟨descriptor m, [.i32 1048320#32, .i32 0#32], w⟩ := by
  have bound := (Mem.load8_eq_some_iff.mp name.2.2).1
  have fit : 1048352 + 12 ≤ m.size := by omega
  exact ascii_at host fuel w 1048320#32 1048352#32 1624672#32 fit rfl name.1 name.2.1 name.2.2

#print axioms ascii

def frame (m : Mem) : Mem :=
  ((((m.write8 1048382 0#8).write32 1048356 3#32).write32 1048352 1624672#32).write16
    1048380 513#16).write8 1048360 255#8

def result (m : Mem) : Mem :=
  ((descriptor m).write32 1048404 3#32).write32 1048400 1624672#32

/-- A single normal path component and the original bytes, supplied by
    the bounded path iterator call. The iterator itself calls f597. -/
structure Component {σ : Type} (host : Host σ) (fuel : Nat) (copied m : Mem)
    (w : World σ) : Prop where
  run : f20 host (fuel+11) (frame copied) w 1048320#32 0#32 1048324#32 1048352#32 =
    .ok [] ⟨m, [.i32 1048320#32, .i32 0#32], w⟩
  normal : m.load8 1048324 = some 9#8
  start : m.load32 1048328 = some 1624672#32
  count : m.load32 1048332 = some 3#32
  name : bytes m

theorem descriptor_fields (name : bytes m) :
    (descriptor m).load32 1048356 = some 1624672#32 ∧
    (descriptor m).load32 1048352 = some 0#32 ∧
    (descriptor m).load32 1048360 = some 3#32 := by
  have bound := (Mem.load8_eq_some_iff.mp name.2.2).1
  simp only [descriptor, descriptorAt, Nat.reduceAdd, Mem.load32_eq_some_iff, Mem.size_write32]
  refine ⟨⟨by omega, ?_⟩, ⟨by omega, ?_⟩, ⟨by omega, ?_⟩⟩
  · rw [Mem.read32_write32_disjoint (by decide), Mem.read32_write32_same (by simp only [Mem.size_write32]; omega)]
  · exact Mem.read32_write32_same (by simp only [Mem.size_write32]; omega)
  · rw [Mem.read32_write32_disjoint (by decide), Mem.read32_write32_disjoint (by decide),
      Mem.read32_write32_same (by omega)]

/-- The reverse extension scan inspects t, a and c. It exhausts the name
    without finding a dot, then validates it as UTF-8. -/
theorem utility {copied : Mem} (initial : bytes copied)
    (h : Component host fuel copied m w) :
    f101 host (fuel+12) copied w 1048384#32 0#32 1048400#32 1624672#32 3#32 =
    .ok [] ⟨result m, [.i32 1048384#32, .i32 0#32], w⟩ := by
  abstract_calls [@f101.eq_succ, @f101.n0.eq, @f101.n1.eq, @f101.n2.eq,
    @f101.n4.eq, @f101.n5.eq, @f101.n6.eq, @f101.n7.eq_succ,
    @f101.n8.eq, h.run, ascii host fuel w h.name]
  rename_i step step0 step1 step2 step4 step5 step6 step7 step8 run valid
  as_aux_lemma =>
    have bound := (Mem.load8_eq_some_iff.mp initial.2.2).1
    have fit := (Mem.load8_eq_some_iff.mp h.name.2.2).1
    rw [step]
    name_step step0, step1, initial.1
    name_step step2
    rw [Mem.store8_eq_some (by omega)]
    simp only [optK]
    rw [Mem.store32_eq_some (by rw [Mem.size_write8]; omega)]
    simp only [optK]
    rw [Mem.store32_eq_some (by simp only [Mem.size_write8, Mem.size_write32]; omega)]
    simp only [optK]
    rw [Mem.store16_eq_some (by simp only [Mem.size_write8, Mem.size_write32]; omega)]
    simp only [optK]
    rw [Mem.store8_eq_some (by simp only [Mem.size_write8, Mem.size_write32, Mem.size_write16]; omega)]
    unfold frame at run
    name_step run, h.normal, h.start, h.count, step4
    rw [step7]
    name_step step8, h.name.2.2
    rw [step7]
    name_step step8, h.name.2.1
    rw [step7]
    name_step step8, h.name.1
    rw [step7]
    obtain ⟨ptr, ok, len⟩ := descriptor_fields h.name
    name_step step5, valid, ptr, ok, len, step6
    rw [Mem.store32_eq_some (by simp only [descriptor, descriptorAt, Nat.reduceAdd, Mem.size_write32]; omega)]
    simp only [optK]
    rw [Mem.store32_eq_some (by simp only [descriptor, descriptorAt, Nat.reduceAdd, Mem.size_write32]; omega)]
    rfl


theorem first_word (name : bytes m) : m.read16 1624672 = 24931#16 := by
  have c := (Mem.load8_eq_some_iff.mp name.1).2
  have a := (Mem.load8_eq_some_iff.mp name.2.1).2
  have c' := congrArg BitVec.toNat c
  have a' := congrArg BitVec.toNat a
  have bc := m.readN_lt 1624672 1
  have ba := m.readN_lt 1624673 1
  simp only [Mem.read8, BitVec.toNat_ofNat] at c' a'
  have cc : m.readN 1624672 1 = 99 := by omega
  have aa : m.readN 1624673 1 = 97 := by omega
  simp only [Mem.readN, Mem.readLE, Nat.mul_zero, Nat.add_zero] at cc aa
  simp only [Mem.read16, Mem.readN, Mem.readLE, Nat.mul_zero, Nat.add_zero, Nat.reduceAdd, cc, aa]

theorem result_fields (name : bytes m) :
    (result m).load32 1048404 = some 3#32 ∧
    (result m).load32 1048400 = some 1624672#32 ∧
    (result m).load16 1624672 = some 24931#16 ∧
    (result m).load8 1624674 = some 116#8 := by
  obtain ⟨bound, t⟩ := Mem.load8_eq_some_iff.mp name.2.2
  simp only [result, descriptor, descriptorAt, Nat.reduceAdd, Mem.load32_eq_some_iff, Mem.load16_eq_some_iff,
    Mem.load8_eq_some_iff, Mem.size_write32]
  refine ⟨⟨by omega, ?_⟩, ⟨by omega, ?_⟩, ⟨by omega, ?_⟩, ⟨bound, ?_⟩⟩
  · rw [Mem.read32_write32_disjoint (by decide), Mem.read32_write32_same (by simp only [Mem.size_write32]; omega)]
  · exact Mem.read32_write32_same (by simp only [Mem.size_write32]; omega)
  · repeat rw [Mem.read16_write32_disjoint (by decide)]
    exact first_word name
  · repeat rw [Mem.read8_write32_disjoint (by decide)]
    exact t

#print axioms utility
end CatUtilityName
