/- The applet rechecks the utility name in its own frame before building
   the parser input. The address layout here differs from main's path. -/
import CatPathComponent
import CatWordPairs
open Wasm2Lean
open CatUtilityName (descriptorAt ascii_at)
open Coreutils hiding bytes frame
namespace CatAppletName
set_option maxHeartbeats 500000
set_option maxRecDepth 50000
set_option linter.unusedSimpArgs false
set_option Elab.async false

local macro "path_step " hs:term,+ : tactic =>
  `(tactic| simp only [callRetK, decodeTuple, decodeVal, optK, I32.isZero_eq, I32.ofBool,
    I32.isIdx_eq, Bool.cond_false, Bool.cond_true, Nat.reduceBEq, Nat.reduceAdd,
    Nat.add_zero, BitVec.reduceToNat, BitVec.reduceSetWidth, BitVec.reduceAdd,
    BitVec.reduceSub, BitVec.reduceBEq, BitVec.reduceBNe, BitVec.reduceAnd,
    BitVec.reduceOr, BitVec.reduceULT, $[$hs:term],*])

def bytes (m : Mem) : Prop :=
  m.load8 1624688 = some 99#8 ∧ m.load8 1624689 = some 97#8 ∧ m.load8 1624690 = some 116#8

def frame (m : Mem) : Mem :=
  ((((m.write8 982558 0#8).write8 982536 255#8).write32
    982532 3#32).write32 982528 1624688#32).write16 982556 513#16

def pathOut (m : Mem) : Mem :=
  (((m.write32 982348 3#32).write32 982344 1624688#32).write8 982340 9#8).write32 982336 3#32

theorem run597 {σ : Type} (host : Host σ) (fuel : Nat) (m : Mem) (w : World σ)
    (tag : m.load8 982556 = some 1#8)
    (len : m.load32 982532 = some 3#32)
    (ptr : m.load32 982528 = some 1624688#32)
    (flag : m.load8 982558 = some 0#8)
    (c : m.load8 1624688 = some 99#8)
    (a : m.load8 1624689 = some 97#8)
    (t : m.load8 1624690 = some 116#8) :
    f597 host (fuel+10) m w 982336#32 0#32 982336#32 982528#32 =
      .ok [] ⟨pathOut m, [.i32 982336#32, .i32 0#32], w⟩ := by
  abstract_calls [@CatPathLift.path.eq_succ, @CatPathLift.path.n0.eq, @CatPathLift.path.n1.eq, @CatPathLift.path.n5.eq, @CatPathLift.path.n2.eq,
    @CatPathLift.path.n6.eq_succ, @CatPathLift.path.n9.eq, @CatPathLift.path.n10.eq, @CatPathLift.path.n15.eq, @CatPathLift.path.n12.eq]
  rename_i entry zero one five two six nine ten fifteen twelve
  as_aux_lemma =>
    rw [entry]
    path_step zero, tag, one, len, ptr, flag, five, c, two
    rw [six]
    path_step nine, t
    rw [six]
    path_step nine, a
    rw [six]
    path_step nine, c
    rw [six]
    path_step ten, fifteen, twelve
    have fit := (Mem.load8_eq_some_iff.mp t).1
    rw [Mem.store32_eq_some (by omega)]
    simp only [optK]
    rw [Mem.store32_eq_some (by rw [Mem.size_write32]; omega)]
    simp only [optK]
    rw [Mem.store8_eq_some (by simp only [Mem.size_write32]; omega)]
    simp only [optK]
    rw [Mem.store32_eq_some (by simp only [Mem.size_write32, Mem.size_write8]; omega)]
    rfl
#print axioms run597
private theorem loByte (m : Mem) (a : Nat) :
    (m.read8 a).toNat = (m.read32 a).toNat % 256 := by
  have lo : m.readN a 1 < 2^8 := m.readN_lt _ _
  have all : m.readN a 4 < 2^32 := m.readN_lt _ _
  simp only [Mem.read32, Mem.read8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt lo,
    Nat.mod_eq_of_lt all]
  simp only [Mem.readN, Mem.readLE]
  simp only [Mem.readN, Mem.readLE] at lo
  omega

open CatPathComponent (move)

private theorem transfer (m : Mem) (dst src : Nat) (fit : dst + 8 ≤ m.size) :
    (move m dst src).read8 dst = m.read8 src ∧
    (move m dst src).read32 dst = m.read32 src ∧
    (move m dst src).read32 (dst+4) = m.read32 (src+4) := by
  have h : (move m dst src).load64 dst =
      some (CatWordPairs.pair (m.read32 src) (m.read32 (src + 4))) := by
    rw [← CatWordPairs.read_pair]
    exact CatWordPairs.long_written m dst (m.read64 src) fit
  obtain ⟨a,b⟩ := CatWordPairs.split_pair h
  have one : (move m dst src).read32 dst = m.read32 src := (Mem.load32_eq_some_iff.mp a).2
  refine ⟨BitVec.eq_of_toNat_eq ?_, one, (Mem.load32_eq_some_iff.mp b).2⟩
  rw [loByte, loByte m, one]

private theorem tag16 (m : Mem) (a : Nat) (fit : a + 2 ≤ m.size) :
    (m.write16 a 513#16).read8 a = 1#8 ∧ (m.write16 a 513#16).read8 (a+1) = 2#8 := by
  have one := Mem.byte_writeN_in m a 2 513 0 fit (by decide)
  have two := Mem.byte_writeN_in m a 2 513 1 fit (by decide)
  unfold Mem.byte at one two
  simp only [Nat.add_zero] at one
  simp only [Mem.write16, Mem.read8, Mem.readN, Mem.readLE, BitVec.reduceToNat,
    one, two]
  exact ⟨rfl, rfl⟩

structure FrameFacts (m : Mem) : Prop where
  tag : m.load8 982556 = some 1#8
  last : m.load8 982557 = some 2#8
  len : m.load32 982532 = some 3#32
  ptr : m.load32 982528 = some 1624688#32
  flag : m.load8 982558 = some 0#8
  name : bytes m

theorem frameFacts (m : Mem) (name : bytes m) : FrameFacts (frame m) := by
  have fit := (Mem.load8_eq_some_iff.mp name.2.2).1
  have pair := tag16 ((((m.write8 982558 0#8).write8 982536 255#8).write32 982532 3#32).write32 982528 1624688#32)
    982556 (by simp only [Mem.size_write32, Mem.size_write8]; omega)
  simp only [Nat.reduceAdd] at pair
  constructor
  all_goals simp (disch := decide) only [bytes, frame, Mem.load8_eq_some_iff,
    Mem.load32_eq_some_iff, Mem.size_write8, Mem.size_write16, Mem.size_write32,
    Mem.read8_write8_disjoint, Mem.read8_write16_disjoint, Mem.read8_write32_disjoint,
    Mem.read32_write8_disjoint, Mem.read32_write16_disjoint, Mem.read32_write32_disjoint]
  · exact ⟨by omega, pair.1⟩
  · exact ⟨by omega, pair.2⟩
  · exact ⟨by omega, Mem.read32_write32_same (by simp only [Mem.size_write8]; omega)⟩
  · exact ⟨by omega, Mem.read32_write32_same (by simp only [Mem.size_write32, Mem.size_write8]; omega)⟩
  · exact ⟨by omega, Mem.read8_write8_same (by omega)⟩
  · simpa only [bytes, Mem.load8_eq_some_iff] using name

def first (m : Mem) := move (pathOut m) 1048232 982340
def second (m : Mem) := move (first m) 1048240 982348
def third (m : Mem) := move (second m) 1048248 982356
def fourth (m : Mem) := (third m).write32 1048256 ((third m).read32 982364)
def transferred (m : Mem) := (fourth m).write32 982532 0#32
def componentMemory (m : Mem) := transferred (frame m)

def validated (m : Mem) := descriptorAt (componentMemory m) 982528 1624688#32

local macro "path_size" : tactic =>
  `(tactic| simp only [componentMemory, transferred, fourth, third, second, first, move, pathOut,
    frame, Mem.size_write64, Mem.size_write32, Mem.size_write16, Mem.size_write8])

theorem preserved (m : Mem) : Mem.EqAbove 1048260 m (componentMemory m) := by
  refine ⟨by path_size, ?_, ?_⟩
  · simp only [componentMemory, transferred, fourth, third, second, first, move, pathOut,
      frame, Mem.maxPages_write64, Mem.maxPages_write32, Mem.maxPages_write16, Mem.maxPages_write8]
  intro a ha
  simp (disch := omega) only [componentMemory, transferred, fourth, third, second, first,
    move, pathOut, frame, Mem.byte_write64_of_disjoint, Mem.byte_write32_of_disjoint,
    Mem.byte_write16_of_disjoint, Mem.byte_write8_of_disjoint]

structure Output (m : Mem) : Prop where
  consumed : (fourth m).load32 982336 = some 3#32
  normal : (transferred m).load8 1048232 = some 9#8
  start : (transferred m).load32 1048236 = some 1624688#32
  count : (transferred m).load32 1048240 = some 3#32

theorem output (m : Mem) (fit : 1048260 ≤ m.size) : Output m := by
  have f := transfer (pathOut m) 1048232 982340 (by path_size; omega)
  have s := transfer (first m) 1048240 982348 (by path_size; omega)
  simp only [Nat.reduceAdd] at f
  constructor
  all_goals simp only [Mem.load8_eq_some_iff, Mem.load32_eq_some_iff]
  all_goals refine ⟨by path_size; omega, ?_⟩
  · simp (disch := decide) only [fourth, third, second, first, move, pathOut,
      Mem.read32_write32_disjoint, Mem.read32_write64_disjoint]
    exact Mem.read32_write32_same (by path_size; omega)
  · simp (disch := decide) only [transferred, fourth, third, second, move,
      Mem.read8_write32_disjoint, Mem.read8_write64_disjoint]
    rw [first, f.1, pathOut, Mem.read8_write32_disjoint (by decide)]
    exact Mem.read8_write8_same (by path_size; omega)
  · simp (disch := decide) only [transferred, fourth, third, second, move,
      Mem.read32_write32_disjoint, Mem.read32_write64_disjoint]
    rw [first, f.2.2, pathOut, Mem.read32_write32_disjoint (by decide),
      Mem.read32_write8_disjoint (by decide)]
    exact Mem.read32_write32_same (by path_size; omega)
  · simp (disch := decide) only [transferred, fourth, third, move,
      Mem.read32_write32_disjoint, Mem.read32_write64_disjoint]
    rw [second, s.2.1]
    simp (disch := decide) only [first, move, pathOut, Mem.read32_write32_disjoint,
      Mem.read32_write64_disjoint, Mem.read32_write8_disjoint]
    exact Mem.read32_write32_same (by omega)


theorem run {σ : Type} (host : Host σ) (fuel : Nat) (w : World σ) (m : Mem) (h : FrameFacts m) :
    f20 host (fuel+11) m w 982368#32 0#32 1048232#32 982528#32 =
      .ok [] ⟨transferred m, [.i32 982368#32, .i32 0#32], w⟩ := by
  have fit := (Mem.load8_eq_some_iff.mp h.name.2.2).1
  have out := output m (by omega)
  abstract_calls [@f20.eq_succ, @f20.n0.eq, @f20.n3.eq, @f20.n9.eq_succ,
    @f20.n16.eq, @f20.n25.eq, @f20.n23.eq, @f20.n31.eq, @f20.n5.eq,
    run597 host fuel m w h.tag h.len h.ptr h.flag h.name.1 h.name.2.1 h.name.2.2]
  rename_i entry zero three nine sixteen twentyFive twentyThree moveBlock done call
  as_aux_lemma =>
    rw [entry]
    path_step zero, h.tag, h.len, h.last, h.flag, three, h.ptr
    rw [nine]
    path_step sixteen, twentyFive, h.name.1, twentyThree, moveBlock, call
    rw [Mem.load64_eq_some (by path_size; omega)]
    simp only [optK]
    rw [Mem.store64_eq_some (by path_size; omega)]
    simp only [optK]
    rw [Mem.load64_eq_some (by path_size; omega)]
    simp only [optK]
    rw [Mem.store64_eq_some (by path_size; omega)]
    simp only [optK]
    rw [Mem.load64_eq_some (by path_size; omega)]
    simp only [optK]
    rw [Mem.store64_eq_some (by path_size; omega)]
    simp only [optK]
    rw [Mem.load32_eq_some (by path_size; omega)]
    simp only [optK]
    rw [Mem.store32_eq_some (by path_size; omega)]
    simp only [optK]
    have consumed := out.consumed
    unfold fourth third second first move at consumed
    path_step consumed
    rw [Mem.store32_eq_some (by path_size; omega)]
    simp only [optK]
    have normal := out.normal
    unfold transferred fourth third second first move at normal
    path_step normal, done
    all_goals rfl


theorem component {σ : Type} (host : Host σ) (fuel : Nat) (w : World σ)
    (m : Mem) (name : bytes m) :
    f20 host (fuel+11) (frame m) w 982368#32 0#32 1048232#32 982528#32 =
      .ok [] ⟨componentMemory m, [.i32 982368#32, .i32 0#32], w⟩ :=
  run host fuel w _ (frameFacts m name)

theorem validate {σ : Type} (host : Host σ) (fuel : Nat) (w : World σ)
    (m : Mem) (name : bytes m) :
    f21 host (fuel+11) (componentMemory m) w 982368#32 0#32 982528#32 1624688#32 3#32 =
      .ok [] ⟨validated m, [.i32 982368#32, .i32 0#32], w⟩ := by
  have eq := preserved m
  have saved : bytes (componentMemory m) := by
    simp (disch := decide) only [bytes, Mem.load8_eq_some_iff, eq.size, Mem.EqAbove.read8 eq]
    simpa only [bytes, Mem.load8_eq_some_iff] using name
  have fit := (Mem.load8_eq_some_iff.mp saved.2.2).1
  have bound : 982528 + 12 ≤ (componentMemory m).size := by omega
  exact ascii_at host fuel w 982368#32 982528#32 1624688#32 bound rfl
    saved.1 saved.2.1 saved.2.2

theorem fields (m : Mem) (name : bytes m) (sentinel : m.load32 982840 = some 4294967295#32) :
    (componentMemory m).load8 1048232 = some 9#8 ∧
    (componentMemory m).load32 1048236 = some 1624688#32 ∧
    (componentMemory m).load32 1048240 = some 3#32 ∧
    (validated m).load32 982528 = some 0#32 ∧
    (validated m).load32 982840 = some 4294967295#32 ∧
    (validated m).load32 982536 = some 3#32 ∧
    (validated m).load32 982532 = some 1624688#32 := by
  have fit := (Mem.load8_eq_some_iff.mp name.2.2).1
  have out := output (frame m) (by path_size; omega)
  refine ⟨out.normal, out.start, out.count, ?_, ?_, ?_, ?_⟩
  all_goals simp (disch := decide) only [validated, descriptorAt, Nat.reduceAdd, Mem.load32_eq_some_iff,
    Mem.size_write32, Mem.read32_write32_disjoint]
  all_goals refine ⟨by path_size; omega, ?_⟩
  · exact Mem.read32_write32_same (by path_size; omega)
  · simp (disch := decide) only [componentMemory, transferred, fourth, third, second, first, move, pathOut,
      frame, Mem.read32_write32_disjoint, Mem.read32_write64_disjoint, Mem.read32_write8_disjoint,
      Mem.read32_write16_disjoint]
    exact (Mem.load32_eq_some_iff.mp sentinel).2
  · exact Mem.read32_write32_same (by path_size; omega)
  · exact Mem.read32_write32_same (by path_size; omega)

/-- For a three-byte, byte-aligned name the allocator takes the ordinary malloc branch. -/
theorem allocate {σ : Type} (host : Host σ) (fuel : Nat)
    (m mf : Mem) (w : World σ)
    (real : f813 host fuel m w 982352#32 0#32 3#32 =
      .ok [.i32 1658992#32] ⟨mf, [.i32 982352#32, .i32 0#32], w⟩) :
    f22 host (fuel+1) m w 982368#32 0#32 3#32 1#32 =
      .ok [.i32 1658992#32] ⟨mf, [.i32 982368#32, .i32 0#32], w⟩ := by
  rw [f22.eq_succ, f22.n0.eq]
  simp only [I32.ofBool, I32.isZero_eq, BitVec.reduceBEq, BitVec.reduceAdd, BitVec.reduceSub,
    Bool.cond_false, Bool.cond_true, show BitVec.ule 1#32 3#32 = true from by decide, f22.n1.eq]
  rw [real]
  simp only [f22.n2.eq, callRetK, decodeTuple, decodeVal, BitVec.reduceAdd]

#print axioms component
#print axioms validate
#print axioms fields
#print axioms allocate
end CatAppletName
