import CatPathLift
import CatUtilityName
open Wasm2Lean CatUtilityName
open Coreutils hiding bytes frame
namespace CatPathComponent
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

def pathOut (m : Mem) : Mem :=
  (((m.write32 1048300 3#32).write32 1048296 1624672#32).write8 1048292 9#8).write32 1048288 3#32

theorem run597 {σ : Type} (host : Host σ) (fuel : Nat) (m : Mem) (w : World σ)
    (tag : m.load8 1048380 = some 1#8)
    (len : m.load32 1048356 = some 3#32)
    (ptr : m.load32 1048352 = some 1624672#32)
    (flag : m.load8 1048382 = some 0#8)
    (c : m.load8 1624672 = some 99#8)
    (a : m.load8 1624673 = some 97#8)
    (t : m.load8 1624674 = some 116#8) :
    f597 host (fuel+10) m w 1048288#32 0#32 1048288#32 1048352#32 =
      .ok [] ⟨pathOut m, [.i32 1048288#32, .i32 0#32], w⟩ := by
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
private theorem halves (m : Mem) (a : Nat) :
    (m.read64 a).toNat = (m.read32 a).toNat + 4294967296 * (m.read32 (a+4)).toNat := by
  have lo : m.readN a 4 < 2^32 := m.readN_lt a 4
  have hi : m.readN (a+4) 4 < 2^32 := m.readN_lt _ _
  have all : m.readN a 8 < 2^64 := m.readN_lt _ _
  simp only [Mem.read64, Mem.read32, BitVec.toNat_ofNat, Nat.mod_eq_of_lt lo, Nat.mod_eq_of_lt hi,
    Nat.mod_eq_of_lt all]
  simp only [Mem.readN, Mem.readLE, Nat.add_assoc, Nat.reduceAdd]
  omega

private theorem loByte (m : Mem) (a : Nat) :
    (m.read8 a).toNat = (m.read32 a).toNat % 256 := by
  have lo : m.readN a 1 < 2^8 := m.readN_lt _ _
  have all : m.readN a 4 < 2^32 := m.readN_lt _ _
  simp only [Mem.read32, Mem.read8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt lo,
    Nat.mod_eq_of_lt all]
  simp only [Mem.readN, Mem.readLE]
  simp only [Mem.readN, Mem.readLE] at lo
  omega

def move (m : Mem) (dst src : Nat) := m.write64 dst (m.read64 src)

private theorem transfer (m : Mem) (dst src : Nat) (fit : dst + 8 ≤ m.size) :
    (move m dst src).read8 dst = m.read8 src ∧
    (move m dst src).read32 dst = m.read32 src ∧
    (move m dst src).read32 (dst+4) = m.read32 (src+4) := by
  have eq := halves (move m dst src) dst
  rw [show (move m dst src).read64 dst = m.read64 src from Mem.read64_write64_same fit,
    halves m src] at eq
  refine ⟨BitVec.eq_of_toNat_eq ?_, BitVec.eq_of_toNat_eq ?_, BitVec.eq_of_toNat_eq ?_⟩
  · rw [loByte, loByte m]
    omega
  · omega
  · omega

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
  tag : m.load8 1048380 = some 1#8
  last : m.load8 1048381 = some 2#8
  len : m.load32 1048356 = some 3#32
  ptr : m.load32 1048352 = some 1624672#32
  flag : m.load8 1048382 = some 0#8
  name : bytes m

theorem frameFacts (m : Mem) (name : bytes m) : FrameFacts (frame m) := by
  have fit := (Mem.load8_eq_some_iff.mp name.2.2).1
  have pair := tag16 (((m.write8 1048382 0#8).write32 1048356 3#32).write32 1048352 1624672#32)
    1048380 (by simp only [Mem.size_write32, Mem.size_write8]; omega)
  simp only [Nat.reduceAdd] at pair
  constructor
  all_goals simp (disch := decide) only [bytes, frame, Mem.load8_eq_some_iff,
    Mem.load32_eq_some_iff, Mem.size_write8, Mem.size_write16, Mem.size_write32,
    Mem.read8_write8_disjoint, Mem.read8_write16_disjoint, Mem.read8_write32_disjoint,
    Mem.read32_write8_disjoint, Mem.read32_write16_disjoint, Mem.read32_write32_disjoint]
  · exact ⟨by omega, pair.1⟩
  · exact ⟨by omega, pair.2⟩
  · exact ⟨by omega, Mem.read32_write32_same (by rw [Mem.size_write8]; omega)⟩
  · exact ⟨by omega, Mem.read32_write32_same (by simp only [Mem.size_write32, Mem.size_write8]; omega)⟩
  · exact ⟨by omega, Mem.read8_write8_same (by omega)⟩
  · simpa only [bytes, Mem.load8_eq_some_iff] using name

def first (m : Mem) := move (pathOut m) 1048324 1048292
def second (m : Mem) := move (first m) 1048332 1048300
def third (m : Mem) := move (second m) 1048340 1048308
def fourth (m : Mem) := (third m).write32 1048348 ((third m).read32 1048316)
def transferred (m : Mem) := (fourth m).write32 1048356 0#32
def componentMemory (m : Mem) := transferred (frame m)

local macro "path_size" : tactic =>
  `(tactic| simp only [componentMemory, transferred, fourth, third, second, first, move, pathOut,
    frame, Mem.size_write64, Mem.size_write32, Mem.size_write16, Mem.size_write8])

theorem preserved (m : Mem) : Mem.EqAbove 1048384 m (componentMemory m) := by
  refine ⟨by path_size, ?_, ?_⟩
  · simp only [componentMemory, transferred, fourth, third, second, first, move, pathOut,
      frame, Mem.maxPages_write64, Mem.maxPages_write32, Mem.maxPages_write16, Mem.maxPages_write8]
  intro a ha
  simp (disch := omega) only [componentMemory, transferred, fourth, third, second, first,
    move, pathOut, frame, Mem.byte_write64_of_disjoint, Mem.byte_write32_of_disjoint,
    Mem.byte_write16_of_disjoint, Mem.byte_write8_of_disjoint]

structure Output (m : Mem) : Prop where
  consumed : (fourth m).load32 1048288 = some 3#32
  normal : (transferred m).load8 1048324 = some 9#8
  start : (transferred m).load32 1048328 = some 1624672#32
  count : (transferred m).load32 1048332 = some 3#32

theorem output (m : Mem) (fit : 1048360 ≤ m.size) : Output m := by
  have f := transfer (pathOut m) 1048324 1048292 (by path_size; omega)
  have s := transfer (first m) 1048332 1048300 (by path_size; omega)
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
    f20 host (fuel+11) m w 1048320#32 0#32 1048324#32 1048352#32 =
      .ok [] ⟨transferred m, [.i32 1048320#32, .i32 0#32], w⟩ := by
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
    (m : Mem) (name : bytes m) : Component host fuel m (componentMemory m) w := by
  have fit := (Mem.load8_eq_some_iff.mp name.2.2).1
  have out := output (frame m) (by path_size; omega)
  refine ⟨run host fuel w _ (frameFacts m name), out.normal, out.start, out.count, ?_⟩
  have eq := preserved m
  simp (disch := decide) only [bytes, Mem.load8_eq_some_iff, eq.size, Mem.EqAbove.read8 eq]
  simpa only [bytes, Mem.load8_eq_some_iff] using name

#print axioms component
end CatPathComponent
