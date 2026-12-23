/- Memory evolution between the environment lookup and the two locale parser
   calls. All states here are computed; no parser-result memory is supplied. -/
import CatParse
import CatLocaleAlloc
import CatLocaleFree
import CatLocaleSearch

open Wasm2Lean Coreutils

namespace CatParseMemory

set_option maxHeartbeats 1000000
set_option maxRecDepth 100000
set_option Elab.async false
set_option linter.unusedSimpArgs false
attribute [local irreducible] Mem.writeN Mem.readN Mem.copied Mem.byte

/-- Snapshots coincide with CatLocale.Frames.timeline after the environment
    lookup. The argument is the actual memory returned by f147 (frame 11). -/
def m12 (m : Mem) : Mem := CatLocaleAlloc.after13 m
def m13 (m : Mem) : Mem := (m12 m).write8 1624708 83#8
def m24 (m : Mem) : Mem := CatLocaleSearch.prepared (m12 m)
def m25 (m : Mem) : Mem := CatLocaleSearch.after (m24 m)
def m26 (m : Mem) : Mem := CatLocaleAlloc.after26 (m25 m)
def m27 (m : Mem) : Mem := (m26 m).copied 1624928 1624704 5
def m30 (m : Mem) : Mem :=
  (((m27 m).write32 1048056 5#32).write32 1048052 1624928#32).write32 1048048 5#32
def m31 (m : Mem) : Mem := CatLocaleFree.first (m30 m)
def m32 (m : Mem) : Mem := CatParse.after (m31 m)
def m36 (m : Mem) : Mem :=
  ((((m32 m).write64 1047900 91624537325568#64).write64 1047892 91624537325823#64).write64
    1047884 28261#64).write32 1047880 4294967295#32
def m37 (m : Mem) : Mem := CatLocaleFree.second (m36 m)
def m40 (m : Mem) : Mem :=
  (((m37 m).write64 1047872 91624537325568#64).write64 1047864 91624537325823#64).write64
    1047856 28261#64
def m41 (m : Mem) : Mem := CatParse.after (m40 m)
def m44 (m : Mem) : Mem :=
  (((m41 m).write64 1047944 91624537325568#64).write64 1047936 91624537325823#64).write64
    1047928 28261#64

theorem size12 (m : Mem) : (m12 m).size = m.size := CatLocaleAlloc.size13 m
theorem size24 (m : Mem) : (m24 m).size = m.size := by
  simp only [m24, CatLocaleSearch.prepared, size12, Mem.size_write8,
    Mem.size_write16, Mem.size_write32]
theorem size25 (m : Mem) : (m25 m).size = m.size := by rw [m25, CatLocaleSearch.size, size24]
theorem size26 (m : Mem) : (m26 m).size = m.size := by rw [m26, CatLocaleAlloc.size26, size25]
theorem size27 (m : Mem) (fit : 1638400 ≤ m.size) : (m27 m).size = m.size := by
  have h := size26 m
  rw [m27, Mem.size_copied _ _ _ _ (by omega) (by omega), h]
theorem size30 (m : Mem) (fit : 1638400 ≤ m.size) : (m30 m).size = m.size := by
  simp only [m30, Mem.size_write32, size27 m fit]
theorem size31 (m : Mem) (fit : 1638400 ≤ m.size) : (m31 m).size = m.size := by
  rw [m31, CatLocaleFree.first_size, size30 m fit]
theorem size32 (m : Mem) (fit : 1638400 ≤ m.size) : (m32 m).size = m.size := by
  rw [m32, CatParse.size, size31 m fit]
theorem size36 (m : Mem) (fit : 1638400 ≤ m.size) : (m36 m).size = m.size := by
  simp only [m36, Mem.size_write64, Mem.size_write32, size32 m fit]
theorem size37 (m : Mem) (fit : 1638400 ≤ m.size) : (m37 m).size = m.size := by
  rw [m37, CatLocaleFree.second_size, size36 m fit]
theorem size40 (m : Mem) (fit : 1638400 ≤ m.size) : (m40 m).size = m.size := by
  simp only [m40, Mem.size_write64, size37 m fit]
theorem size41 (m : Mem) (fit : 1638400 ≤ m.size) : (m41 m).size = m.size := by
  rw [m41, CatParse.size, size40 m fit]

theorem size44 (m : Mem) (fit : 1638400 ≤ m.size) : (m44 m).size = m.size := by
  simp only [m44, Mem.size_write64, size41 m fit]

/-- The freshly prepared searcher and the freshly copied en-US allocation. -/
theorem searchLayout (m : Mem) (fit : 1638400 ≤ m.size) : CatLocaleSearch.Layout (m24 m) :=
  CatLocaleSearch.prepared_layout (m12 m) (by rw [size12]; exact fit)

theorem allocLayout (m : Mem) (fit : 1638400 ≤ m.size) (h : CatLocaleAlloc.Layout13 m)
    (tree : m.load32 1624164 = some 0#32)
    (cap : m.load32 1624172 = some 13424#32) : CatLocaleAlloc.Layout26 (m25 m) := by
  refine ⟨by rw [size25]; omega, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp (disch := decide) only [m25, m24, m12, CatLocaleSearch.after, CatLocaleSearch.prepared,
    CatLocaleAlloc.after13, Mem.load32_eq_some_iff, Mem.size_write32, Mem.size_write16, Mem.size_write8,
    Mem.read32_write32_disjoint, Mem.read32_write16_disjoint, Mem.read32_write8_disjoint]
  all_goals refine ⟨by omega, ?_⟩
  · exact (Mem.load32_eq_some_iff.mp h.top).2
  · exact (Mem.load32_eq_some_iff.mp h.bitmap).2
  · exact (Mem.load32_eq_some_iff.mp tree).2
  · rw [Mem.read32_write32_same (by simp only [Mem.size_write32]; omega)]
  · exact (Mem.load32_eq_some_iff.mp cap).2

private theorem read32_copy_away (m : Mem) (fit : 1638400 ≤ m.size) (a : Nat)
    (away : a+4 ≤ 1624928 ∨ 1624933 ≤ a) : (m27 m).read32 a = (m26 m).read32 a := by
  apply Mem.read32_congr
  intro i hi
  have hfit : 1638400 ≤ (m26 m).size := by rw [size26]; exact fit
  rw [m27, Mem.byte_copied (m26 m) 1624928 1624704 5 (a+i) (by omega) (by omega),
    ite_eq_right (by omega)]

private theorem read8_copy_away (m : Mem) (fit : 1638400 ≤ m.size) (a : Nat)
    (away : a < 1624928 ∨ 1624933 ≤ a) : (m27 m).read8 a = (m26 m).read8 a := by
  apply Mem.read8_congr
  intro i hi
  have hfit : 1638400 ≤ (m26 m).size := by rw [size26]; exact fit
  rw [m27, Mem.byte_copied (m26 m) 1624928 1624704 5 (a+i) (by omega) (by omega),
    ite_eq_right (by omega)]

private theorem read8_byte (m : Mem) (a : Nat) :
    m.read8 a = BitVec.ofNat 8 (m.byte a).toNat := by
  simp only [Mem.read8, Mem.readN, Mem.readLE, Mem.byte, Nat.mul_zero, Nat.add_zero]

private theorem read8_copy_in (m : Mem) (fit : 1638400 ≤ m.size) (i : Nat) (hi : i < 5) :
    (m27 m).read8 (1624928+i) = (m26 m).read8 (1624704+i) := by
  have hfit : 1638400 ≤ (m26 m).size := by rw [size26]; exact fit
  have b : (m27 m).byte (1624928+i) = (m26 m).byte (1624704+i) := by
    rw [m27, Mem.byte_copied (m26 m) 1624928 1624704 5 (1624928+i) (by omega) (by omega),
      ite_eq_left (by omega)]
    rw [show 1624704 + (1624928 + i - 1624928) = 1624704+i by omega]
  rw [read8_byte, read8_byte, b]

/-- Both headers and the empty bitmap before freeing the original string. -/
theorem freeFirstLayout (m : Mem) (fit : 1638400 ≤ m.size) (h : CatLocaleAlloc.Layout13 m) :
    CatLocaleFree.First (m30 m) := by
  have last : 1638400 ≤ (m30 m).size := by rw [size30 m fit]; exact fit
  constructor
  all_goals rw [Mem.load32_eq_some (by omega)]
  all_goals simp (disch := decide) only [m30, read32_copy_away m fit, m26, CatLocaleAlloc.after26,
    m25, m24, m12, CatLocaleSearch.after, CatLocaleSearch.prepared, CatLocaleAlloc.after13,
    Mem.read32_write32_disjoint, Mem.read32_write16_disjoint, Mem.read32_write8_disjoint]
  · rw [Mem.read32_write32_same (by omega)]
  · rw [Mem.read32_write32_same (by simp only [Mem.size_write32]; omega)]
  · exact congrArg some (Mem.load32_eq_some_iff.mp h.bitmap).2

private theorem firstRead8 (m : Mem) (a : Nat) (away : a < 1624160 ∨ 1624720 ≤ a) :
    (CatLocaleFree.first m).read8 a = m.read8 a :=
  (CatLocaleFree.first_frame m).read8 a (by intro i hi; omega)

private theorem secondRead8 (m : Mem) (a : Nat) (away : a < 1624172 ∨ 1624928 ≤ a) :
    (CatLocaleFree.second m).read8 a = m.read8 a :=
  (CatLocaleFree.second_frame m).read8 a (by intro i hi; omega)

private theorem parseRead8 (m : Mem) (a : Nat)
    (away : (a < 1047768 ∨ 1047788 ≤ a) ∧ (a < 1048192 ∨ 1048216 ≤ a)) :
    (CatParse.after m).read8 a = m.read8 a :=
  (CatParse.frame m).read8 a (by intro i hi; rcases away with ⟨h1,h2⟩; constructor <;> omega)

private theorem parseRead32 (m : Mem) (a : Nat)
    (away : (a+4 ≤ 1047768 ∨ 1047788 ≤ a) ∧ (a+4 ≤ 1048192 ∨ 1048216 ≤ a)) :
    (CatParse.after m).read32 a = m.read32 a :=
  (CatParse.frame m).read32 a (fun i hi => by rcases away with ⟨h1,h2⟩; constructor <;> omega)

/-- The bytes of the first parser are provided entirely by f105's own writes,
    the second allocation, five-byte copy and free. -/
theorem heapLayout (m : Mem) (fit : 1638400 ≤ m.size) :
    CatParse.Layout (m31 m) 1624928 := by
  have h := searchLayout m fit
  refine ⟨by rw [size31 m fit]; exact fit, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    simp (disch := decide) only [m31, firstRead8, m30, Mem.read8_write32_disjoint]
  -- Reindex each destination byte into the original source using memory.copy.
  · rw [show 1624928 = 1624928+0 by decide, read8_copy_in m fit 0 (by decide)]
    simp (disch := decide) only [m26, CatLocaleAlloc.after26, m25, CatLocaleSearch.after,
      Mem.read8_write32_disjoint]
    exact (Mem.load8_eq_some_iff.mp h.b0).2
  · rw [read8_copy_in m fit 1 (by decide)]
    simp (disch := decide) only [m26, CatLocaleAlloc.after26, m25, CatLocaleSearch.after,
      Mem.read8_write32_disjoint]
    exact (Mem.load8_eq_some_iff.mp h.b1).2
  · rw [read8_copy_in m fit 2 (by decide)]
    simp (disch := decide) only [m26, CatLocaleAlloc.after26, m25, CatLocaleSearch.after,
      Mem.read8_write32_disjoint]
    exact (Mem.load8_eq_some_iff.mp h.b2).2
  · rw [read8_copy_in m fit 3 (by decide)]
    simp (disch := decide) only [m26, CatLocaleAlloc.after26, m25, CatLocaleSearch.after,
      Mem.read8_write32_disjoint]
    exact (Mem.load8_eq_some_iff.mp h.b3).2
  · rw [read8_copy_in m fit 4 (by decide)]
    simp (disch := decide) only [m26, CatLocaleAlloc.after26, m25, CatLocaleSearch.after,
      Mem.read8_write32_disjoint]
    exact (Mem.load8_eq_some_iff.mp h.b4).2

/-- The first parser does not touch heap metadata; freeing the initial
    buffer did not change the copy's head, top, size, or victim. -/
theorem freeSecondLayout (m : Mem) (fit : 1638400 ≤ m.size) :
    CatLocaleFree.Second (m36 m) := by
  have last : 1638400 ≤ (m36 m).size := by rw [size36 m fit]; exact fit
  constructor
  all_goals rw [Mem.load32_eq_some (by omega)]
  all_goals
    simp (disch := decide) only [m36, Mem.read32_write64_disjoint, Mem.read32_write32_disjoint,
      m32, parseRead32, m31, CatLocaleFree.first, CatLocaleFree.t816_1624704,
      CatHeapTrace.Trace.effect, m30, read32_copy_away m fit, m26, CatLocaleAlloc.after26,
      m25, m24, m12, CatLocaleSearch.after, CatLocaleSearch.prepared, CatLocaleAlloc.after13,
      Mem.read32_write16_disjoint, Mem.read32_write8_disjoint]
  all_goals rw [Mem.read32_write32_same (by
    simp only [Mem.size_write8, Mem.size_write16, Mem.size_write32]; omega)]

private theorem staticRead8 (m : Mem) (fit : 1638400 ≤ m.size) (a : Nat)
    (lo : 1112780 ≤ a) (hi : a < 1112785) : (m40 m).read8 a = m.read8 a := by
  simp (disch := omega) only [m40, Mem.read8_write64_disjoint, m37, secondRead8, m36,
    Mem.read8_write32_disjoint, m32, parseRead8, m31, firstRead8, m30,
    read8_copy_away m fit, m26, CatLocaleAlloc.after26, m25, m24, m12,
    CatLocaleSearch.after, CatLocaleSearch.prepared, CatLocaleAlloc.after13,
    Mem.read8_write8_disjoint, Mem.read8_write16_disjoint]

/-- The second parse reads the original static locale string. -/
theorem staticLayout (m : Mem) (h : CatParse.Layout m 1112780) :
    CatParse.Layout (m40 m) 1112780 := by
  refine ⟨by rw [size40 m h.fit]; exact h.fit, ?_, ?_, ?_, ?_, ?_⟩
  all_goals rw [staticRead8 m h.fit _ (by decide) (by decide)]
  · exact h.b0
  · exact h.b1
  · exact h.b2
  · exact h.b3
  · exact h.b4

/-- The saved copy pointer immediately before its release. -/
theorem savedPointer (m : Mem) (fit : 1638400 ≤ m.size) :
    (m36 m).load32 1048052 = some 1624928#32 := by
  rw [Mem.load32_eq_some (by rw [size36 m fit]; omega)]
  have frame : (CatLocaleFree.first (m30 m)).read32 1048052 = (m30 m).read32 1048052 :=
    (CatLocaleFree.first_frame _).read32 _ (fun i hi => Or.inl (by omega))
  simp (disch := decide) only [m36, m32, m31, parseRead32, frame,
    Mem.read32_write64_disjoint, Mem.read32_write32_disjoint]
  simp (disch := decide) only [m30, Mem.read32_write32_disjoint]
  rw [Mem.read32_write32_same (by simp only [Mem.size_write32, size27 m fit]; omega)]

private theorem byteNat {m : Mem} {a : Nat} {v : BitVec 8}
    (h : m.read8 a = v) : (m.byte a).toNat = v.toNat := by
  rw [read8_byte] at h
  have t := congrArg BitVec.toNat h
  simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (UInt8.toNat_lt _)] using t

/-- The static string's fifth byte and first word used for the heap copy. -/
theorem staticSource (m : Mem) (h : CatParse.Layout m 1112780) :
    (m12 m).load8 1112784 = some 83#8 ∧
    (m13 m).load32 1112780 = some 1429040741#32 := by
  have b0 := byteNat h.b0
  have b1 := byteNat h.b1
  have b2 := byteNat h.b2
  have b3 := byteNat h.b3
  unfold Mem.byte at b0 b1 b2 b3
  simp only [Nat.reduceAdd, BitVec.reduceToNat] at b0 b1 b2 b3
  have word : m.read32 1112780 = 1429040741#32 := by
    simp only [Mem.read32, Mem.readN, Mem.readLE, Nat.reduceAdd, b0, b1, b2, b3]
  refine ⟨?_, ?_⟩
  · rw [Mem.load8_eq_some (by rw [size12]; have := h.fit; omega)]
    simp (disch := decide) only [m12, CatLocaleAlloc.after13, Mem.read8_write32_disjoint]
    exact congrArg some h.b4
  · rw [Mem.load32_eq_some (by rw [m13, Mem.size_write8, size12]; have := h.fit; omega)]
    simp (disch := decide) only [m13, m12, CatLocaleAlloc.after13, Mem.read32_write8_disjoint,
      Mem.read32_write32_disjoint, word]

private theorem firstRead32 (m : Mem) (a : Nat) (away : a+4 ≤ 1624160 ∨ 1624720 ≤ a) :
    (CatLocaleFree.first m).read32 a = m.read32 a :=
  (CatLocaleFree.first_frame m).read32 a (fun i hi => by omega)

private theorem secondRead32 (m : Mem) (a : Nat) (away : a+4 ≤ 1624172 ∨ 1624928 ≤ a) :
    (CatLocaleFree.second m).read32 a = m.read32 a :=
  (CatLocaleFree.second_frame m).read32 a (fun i hi => by omega)

private theorem argsRead32 (m : Mem) (fit : 1638400 ≤ m.size) (a : Nat)
    (lo : 1047800 ≤ a) (hi : a+4 ≤ 1047808) : (m44 m).read32 a = m.read32 a := by
  simp (disch := omega) only [m44, Mem.read32_write64_disjoint, m41, parseRead32, m40, m37,
    secondRead32, m36, Mem.read32_write32_disjoint, m32, m31, firstRead32, m30,
    read32_copy_away m fit, m26, CatLocaleAlloc.after26, m25, m24, m12,
    CatLocaleSearch.after, CatLocaleSearch.prepared, CatLocaleAlloc.after13,
    Mem.read32_write8_disjoint, Mem.read32_write16_disjoint]

/-- Both input argument fields survive the two parses and subsequent result
    copies to the caller stack. -/
theorem savedArgs (m : Mem) (fit : 1638400 ≤ m.size)
    (ptr : m.load32 1047800 = some 1624688#32)
    (len : m.load32 1047804 = some 3#32) :
    (m44 m).load32 1047800 = some 1624688#32 ∧
    (m44 m).load32 1047804 = some 3#32 := by
  constructor
  all_goals
    rw [Mem.load32_eq_some (by rw [size44 m fit]; omega),
      argsRead32 m fit _ (by decide) (by decide)]
  · exact congrArg some (Mem.load32_eq_some_iff.mp ptr).2
  · exact congrArg some (Mem.load32_eq_some_iff.mp len).2

#print axioms heapLayout
#print axioms staticLayout
#print axioms freeFirstLayout
#print axioms freeSecondLayout
#print axioms savedPointer
#print axioms staticSource
#print axioms savedArgs

end CatParseMemory
