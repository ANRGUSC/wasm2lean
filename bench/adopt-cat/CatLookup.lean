/- The compiled three-byte utility lookup path, from the copied argv[0] to the
   selector load. The path iterator is the remaining call contract. -/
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

open CatUtilityName

/-- The first argv allocation left a 32-byte designated victim. The second
    allocation takes 16 bytes and publishes the remaining half. -/
structure Layout (m : Mem) : Prop where
  fit : 1624716 ≤ m.size
  top : m.load32 1624184 = some 1624792#32
  bitmap : m.load32 1624160 = some 0#32
  victimSize : m.load32 1624168 = some 32#32
  victim : m.load32 1624180 = some 1624680#32

def reserve (m : Mem) : Mem :=
  ((((m.write32 1624700 17#32).write32 1624712 16#32).write32 1624684 19#32).write32
    1624168 16#32).write32 1624180 1624696#32

theorem allocate {σ : Type} (host : Host σ) (fuel : Nat) (m : Mem) (w : World σ) (h : Layout m) :
    f813 host (fuel+12) m w 1048384#32 0#32 3#32 =
    .ok [.i32 1624688#32] ⟨reserve m, [.i32 1048384#32, .i32 0#32], w⟩ := by
  have fit := h.fit
  have wr (q : Mem) (a : Nat) (v : BitVec 32) (same : q.size = m.size) (le : a+4 ≤ 1624716) :
      q.store32 a v = some (q.write32 a v) := Mem.store32_eq_some (by rw [same]; omega)
  abstract_calls [@f813.eq_succ, @f813.n0.eq, @f814.eq_succ, @f814.n0.eq, @f814.n1.eq,
    @f814.n4.eq, @f814.n9.eq, @f814.n18.eq, @f814.n14.eq]
  rename_i malloc enter alloc body one four nine split finish
  as_aux_lemma =>
    rw [malloc, enter, alloc, body]
    simp (disch := first | rfl | decide | simp only [Mem.size_write32]) only
      [one, four, nine, split, finish, callRetK, decodeTuple, decodeVal, optK,
       h.top, h.bitmap, h.victimSize, h.victim, wr, I32.ofBool, I32.isZero_eq,
       Bool.cond_true, Bool.cond_false, BitVec.reduceBEq, BitVec.reduceAnd, BitVec.reduceOr,
       BitVec.reduceAdd, BitVec.reduceSub, BitVec.reduceToNat, Nat.zero_add, Nat.add_zero,
       Nat.reduceAdd, BitVec.reduceULT, BitVec.reduceULE,
       show I32.shrU 16#32 3#32 = 2#32 from by decide,
       show I32.shrU 0#32 2#32 = 0#32 from by decide]
    all_goals rfl

def withTail (m : Mem) : Mem := m.write8 1624690 116#8

def withName (m : Mem) : Mem := (withTail m).write16 1624688 24931#16

def validated (m : Mem) : Mem := descriptorAt (withName m) 1048512 1624688#32

def withUtility (m : Mem) : Mem := (validated m).write32 1048512 1059248#32

def selected (m : Mem) : Mem := (withUtility m).write32 1048432 1059256#32

/-- The iterator, four heap words and two static literal reads determine
    the remaining path. Both validations, allocation and stores are derived. -/
structure Inputs {σ : Type} (host : Host σ) (fuel : Nat) (copied found : Mem) (w : World σ) where
  component : Mem
  path : Component host fuel copied component w
  layout : Layout (result component)
  suffix : (reserve (result component)).load8 1111443 = some 116#8
  prefixBytes : (reserve (result component)).load16 1111441 = some 24931#16
  final : found = selected (reserve (result component))

variable {σ : Type} {host : Host σ} {fuel : Nat} {copied found : Mem} {w : World σ}

def Inputs.allocated (h : Inputs host fuel copied found w) : Mem := reserve (result h.component)

theorem Inputs.fit (h : Inputs host fuel copied found w) : 1624691 ≤ h.allocated.size := by
  have bound := h.layout.fit
  simp only [allocated, reserve, Mem.size_write32]
  omega

theorem Inputs.copy_literal (h : Inputs host fuel copied found w) :
    h.allocated.store8 1624690 116#8 = some (withTail h.allocated) ∧
    (withTail h.allocated).load16 1111441 = some 24931#16 ∧
    (withTail h.allocated).store16 1624688 24931#16 = some (withName h.allocated) := by
  have fit := h.fit
  obtain ⟨_, ca⟩ := Mem.load16_eq_some_iff.mp h.prefixBytes
  change h.allocated.read16 1111441 = 24931#16 at ca
  refine ⟨Mem.store8_eq_some fit, ?_, Mem.store16_eq_some (by simp only [withTail, Mem.size_write8]; omega)⟩
  rw [withTail, Mem.load16_eq_some (by rw [Mem.size_write8]; omega),
    Mem.read16_write8_disjoint (by decide), ca]

theorem literal_bytes (m : Mem) (fit : 1624691 ≤ m.size) :
    (withName m).load8 1624688 = some 99#8 ∧
    (withName m).load8 1624689 = some 97#8 ∧
    (withName m).load8 1624690 = some 116#8 := by
  have ca : (withName m).read16 1624688 = 24931#16 :=
    Mem.read16_write16_same (by simp only [withTail, Mem.size_write8]; omega)
  have numeric := congrArg BitVec.toNat ca
  have bound := (withName m).readN_lt 1624688 2
  simp only [Mem.read16, BitVec.toNat_ofNat] at numeric
  have word : (withName m).readN 1624688 2 = 24931 := by omega
  have c := (withName m).readN_lt 1624688 1
  simp only [Mem.readN, Mem.readLE, Nat.mul_zero, Nat.add_zero, Nat.reduceAdd] at word c
  have size : (withName m).size = m.size := by simp only [withName, withTail, Mem.size_write16, Mem.size_write8]
  simp only [Mem.load8_eq_some_iff, size]
  refine ⟨⟨by omega, ?_⟩, ⟨by omega, ?_⟩, ⟨fit, ?_⟩⟩
  · apply BitVec.eq_of_toNat_eq
    simp only [Mem.read8, BitVec.toNat_ofNat, Mem.readN, Mem.readLE, Nat.mul_zero, Nat.add_zero]
    omega
  · apply BitVec.eq_of_toNat_eq
    simp only [Mem.read8, BitVec.toNat_ofNat, Mem.readN, Mem.readLE, Nat.mul_zero, Nat.add_zero]
    omega
  · rw [withName, Mem.read8_write16_disjoint (by decide), withTail, Mem.read8_write8_same fit]

theorem validate_literal (host : Host σ) (fuel : Nat) (w : World σ) (m : Mem)
    (fit : 1624691 ≤ m.size) :
    f21 host (fuel+12) (withName m) w 1048384#32 0#32 1048512#32 1624688#32 3#32 =
    .ok [] ⟨validated m, [.i32 1048384#32, .i32 0#32], w⟩ := by
  obtain ⟨c, a, t⟩ := literal_bytes m fit
  have bound : 1048512 + 12 ≤ (withName m).size := by
    simp only [withName, withTail, Mem.size_write16, Mem.size_write8]
    omega
  exact ascii_at host (fuel+1) w 1048384#32 1048512#32 1624688#32 bound rfl c a t

theorem Inputs.fields (h : Inputs host fuel copied found w) :
    (validated h.allocated).load32 1048512 = some 0#32 ∧
    (validated h.allocated).load32 1048516 = some 1624688#32 ∧
    (validated h.allocated).load32 1048520 = some 3#32 ∧
    (validated h.allocated).load16 1624688 = some 24931#16 ∧
    (validated h.allocated).load8 1624690 = some 116#8 := by
  have fit := h.fit
  simp only [validated, descriptorAt, Nat.reduceAdd, withName, withTail, Mem.load32_eq_some_iff,
    Mem.load16_eq_some_iff, Mem.load8_eq_some_iff, Mem.size_write32, Mem.size_write16, Mem.size_write8]
  refine ⟨⟨by omega, ?_⟩, ⟨by omega, ?_⟩, ⟨by omega, ?_⟩, ⟨by omega, ?_⟩, ⟨fit, ?_⟩⟩
  · exact Mem.read32_write32_same (by simp only [Mem.size_write32, Mem.size_write16, Mem.size_write8]; omega)
  · rw [Mem.read32_write32_disjoint (by decide),
      Mem.read32_write32_same (by simp only [Mem.size_write32, Mem.size_write16, Mem.size_write8]; omega)]
  · rw [Mem.read32_write32_disjoint (by decide), Mem.read32_write32_disjoint (by decide),
      Mem.read32_write32_same (by simp only [Mem.size_write16, Mem.size_write8]; omega)]
  · repeat rw [Mem.read16_write32_disjoint (by decide)]
    exact Mem.read16_write16_same (by rw [Mem.size_write8]; omega)
  · repeat rw [Mem.read8_write32_disjoint (by decide)]
    rw [Mem.read8_write16_disjoint (by decide), Mem.read8_write8_same fit]

theorem Inputs.publish (h : Inputs host fuel copied found w) :
    (validated h.allocated).store32 1048512 1059248#32 = some (withUtility h.allocated) ∧
    (withUtility h.allocated).store32 1048432 1059256#32 = some found := by
  have fit := (Mem.load32_eq_some_iff.mp h.fields.1).1
  exact ⟨Mem.store32_eq_some fit, Mem.store32_eq_some_iff.mpr
    ⟨by rw [withUtility, Mem.size_write32]; omega, h.final⟩⟩

/-- The last two stores publish the utility and selector slot. The reloaded
    words and the bytes of the utility name follow from disjointness. -/
theorem Inputs.reloaded (h : Inputs host fuel copied found w) :
    found.load32 1048512 = some 1059248#32 ∧ found.load32 1048432 = some 1059256#32 ∧
    found.load16 1624688 = some 24931#16 ∧ found.load8 1624690 = some 116#8 := by
  obtain ⟨fit, first⟩ := Mem.store32_eq_some_iff.mp h.publish.1
  obtain ⟨_, second⟩ := Mem.store32_eq_some_iff.mp h.publish.2
  obtain ⟨_, ca⟩ := Mem.load16_eq_some_iff.mp h.fields.2.2.2.1
  obtain ⟨size, t⟩ := Mem.load8_eq_some_iff.mp h.fields.2.2.2.2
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
    f99.n18 host (fuel+12) (withName h.allocated) w 1048384#32 0#32 1048384#32 1#32
      1624736#32 3#32 1624672#32 3#32 1624672#32 1624688#32 3#32 1624748#32 0#32 0#32 0#32 0#64 := by
  have alloc : f813 host (fuel+12) (result h.component) w 1048384#32 0#32 3#32 =
      .ok [.i32 1624688#32] ⟨h.allocated, [.i32 1048384#32, .i32 0#32], w⟩ :=
    allocate host fuel _ w h.layout
  have suffix : h.allocated.load8 1111443 = some 116#8 := h.suffix
  abstract_calls [@f99.n15.eq, alloc, suffix, h.copy_literal.1,
    h.copy_literal.2.1, h.copy_literal.2.2]
  as_aux_lemma => followLookup

theorem step18 (h : Inputs host fuel copied found w) :
    f99.n18 host (fuel+12) (withName h.allocated) w 1048384#32 0#32 1048384#32 1#32
      1624736#32 3#32 1624672#32 3#32 1624672#32 1624688#32 3#32 1624748#32 0#32 0#32 0#32 0#64 =
    f99.n30 host (fuel+12) (validated h.allocated) w 1048384#32 0#32 1048384#32 1#32
      1624736#32 3#32 1624672#32 3#32 1624672#32 1624688#32 3#32 1624748#32 0#32 0#32 0#32 0#64 := by
  abstract_calls [@f99.n18.eq, validate_literal host fuel w h.allocated h.fit, h.fields.1]
  as_aux_lemma => followLookup

theorem step30 (h : Inputs host fuel copied found w) :
    f99.n30 host (fuel+12) (validated h.allocated) w 1048384#32 0#32 1048384#32 1#32
      1624736#32 3#32 1624672#32 3#32 1624672#32 1624688#32 3#32 1624748#32 0#32 0#32 0#32 0#64 =
    f99.n38 host (fuel+12) (validated h.allocated) w 1048384#32 0#32 1048384#32 3#32
      1624688#32 3#32 1624672#32 3#32 1624672#32 1624688#32 3#32 1624748#32 1624748#32 0#32 0#32 0#64 := by
  abstract_calls [@f99.n30.eq, h.fields.2.1, h.fields.2.2.1]
  as_aux_lemma => followLookup

theorem step38 (h : Inputs host fuel copied found w) :
    f99.n38 host (fuel+12) (validated h.allocated) w 1048384#32 0#32 1048384#32 3#32
      1624688#32 3#32 1624672#32 3#32 1624672#32 1624688#32 3#32 1624748#32 1624748#32 0#32 0#32 0#64 =
    f99.n45 host (fuel+12) (withUtility h.allocated) w 1048384#32 0#32 1048384#32 3#32
      1624688#32 3#32 1624672#32 3#32 1624672#32 1624688#32 3#32 1624748#32 1624748#32 1059256#32 1048432#32 0#64 := by
  abstract_calls [@f99.n38.eq, h.fields.2.2.2.1, h.fields.2.2.2.2, h.publish.1]
  as_aux_lemma => followLookup

theorem step45 (h : Inputs host fuel copied found w) :
    f99.n45 host (fuel+12) (withUtility h.allocated) w 1048384#32 0#32 1048384#32 3#32
      1624688#32 3#32 1624672#32 3#32 1624672#32 1624688#32 3#32 1624748#32 1624748#32 1059256#32 1048432#32 0#64 =
    f99.n53 host (fuel+12) found w 1048384#32 0#32 1048384#32 3#32
      1624688#32 3#32 1624672#32 1059256#32 1624672#32 1624688#32 3#32 1624748#32 1624748#32 1059256#32 1048432#32 0#64 := by
  abstract_calls [@f99.n45.eq, h.publish.2, h.reloaded.1, h.reloaded.2.1]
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
