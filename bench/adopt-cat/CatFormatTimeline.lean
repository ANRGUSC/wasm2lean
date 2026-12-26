/- Canonical locale timeline through the formatted error allocation and
   the subsequent empty-environment lookup.  Memory facts are derived
   from the kernel-checked trace of actual writes, not observed frames. -/
import CatFormatSeed
import CatEnvironmentMemory
import CatEnvironmentResult
import CatLocaleAlloc

open Wasm2Lean Wasi CatByteTrace CatFormatData
open CatArgvColdIntegration CatArgvStartup CatArgvHeapState CatMainArgAllocate
open CatLookup CatUtilityName CatPathComponent
open CatArgvReturnDrop
namespace CatFormatTimeline
set_option maxRecDepth 50000
set_option maxHeartbeats 1000000
set_option Elab.async false
set_option linter.unusedSimpArgs false

def m6 (stdin : List UInt8) := CatFormatSeed.before stdin
def m7 (stdin : List UInt8) := t0.effect (m6 stdin)
def m8 (stdin : List UInt8) := (m7 stdin).write32 1047808 7#32
def m9 (stdin : List UInt8) := (m8 stdin).write64 1047812 6978462862540924#64
def m10 (stdin : List UInt8) := (m9 stdin).write32 1047820 71#32
def m11 (stdin : List UInt8) := CatEnvironment.after (m10 stdin)

theorem size6 (stdin : List UInt8) : (m6 stdin).size = 1638400 :=
  CatFormatSeed.size stdin
theorem size7 (stdin : List UInt8) : (m7 stdin).size = 1638400 := by rw [m7, Path.size, size6]
theorem size8 (stdin : List UInt8) : (m8 stdin).size = 1638400 := by rw [m8, Mem.size_write32, size7]
theorem size9 (stdin : List UInt8) : (m9 stdin).size = 1638400 := by rw [m9, Mem.size_write64, size8]
theorem size10 (stdin : List UInt8) : (m10 stdin).size = 1638400 := by rw [m10, Mem.size_write32, size9]
theorem size11 (stdin : List UInt8) : (m11 stdin).size = 1638400 := by
  rw [m11, CatEnvironment.sizeAfter _ (by rw [size10]; exact Nat.le_refl _), size10]

/-- All cells required by the following locale steps that are outside
    every formatting write. -/
def preservedRegion (i : Nat) : Prop :=
    CatEnvironmentMemory.region i ∨ (1623652 ≤ i ∧ i < 1623656) ∨
    (1623952 ≤ i ∧ i < 1623956) ∨ (1624180 ≤ i ∧ i < 1624184) ∨
    (1624716 ≤ i ∧ i < 1624720) ∨ (1112780 ≤ i ∧ i < 1112785) ∨ (1047800 ≤ i ∧ i < 1047808)

private theorem untouched (i : Nat) (h : preservedRegion i) : t0.untouched i := by
  unfold preservedRegion CatEnvironmentMemory.region at h
  simp only [true_and, and_true, Nat.reduceAdd, Path.untouched, Width.bytes, t10s0, t10s1, t10s2, t10s3, t10s4, t10g0_2, t10g3_5, t10g2_5, t10g0_5, t10, t9s0, t9s1, t9s2, t9s3, t9s4, t9s5, t9g1_3, t9g0_3, t9g4_6, t9g3_6, t9g0_6, t9, t8s0, t8s1, t8s2, t8g1_3, t8g0_3, t8, t7s0, t7s1, t7s2, t7g1_3, t7g0_3, t7, t6s0, t6s1, t6s2, t6g1_3, t6g0_3, t6, t5s0, t5s1, t5s2, t5g1_3, t5g0_3, t5, t4s0, t4s1, t4s2, t4s3, t4g0_2, t4g2_4, t4g0_4, t4, t3s0, t3s1, t3s2, t3s3, t3s4, t3s5, t3s6, t3s7, t3s8, t3s9, t3g0_2, t3g3_5, t3g2_5, t3g0_5, t3g5_7, t3g8_10, t3g7_10, t3g5_10, t3g0_10, t3, t2s0, t2s1, t2s2, t2s3, t2s4, t2s5, t2s6, t2g1_3, t2g0_3, t2g3_5, t2g5_7, t2g3_7, t2g0_7, t2, t1s0, t1, t0s0, t0s1, t0s2, t0s3, t0s4, t0s5, t0s6, t0s7, t0s8, t0s9, t0s10, t0s11, t0s12, t0g1_3, t0g0_3, t0g4_6, t0g3_6, t0g0_6, t0g7_9, t0g6_9, t0g9_11, t0g11_13, t0g9_13, t0g6_13, t0g0_13, t0]
  repeat' apply And.intro
  all_goals omega

private theorem maxPages (p : CatByteTrace.Path) (m : Mem) : (p.effect m).maxPages = m.maxPages := by
  induction p generalizing m with
  | skip | read => rfl
  | write w a v => rw [CatByteTrace.Path.effect, CatByteTrace.Width.write_eq, Mem.maxPages_writeN]
  | seq x y hx hy => exact (hy _).trans (hx _)

theorem formatFrame (stdin : List UInt8) : Mem.EqOn preservedRegion (m6 stdin) (m7 stdin) :=
  ⟨Path.size _ _, maxPages _ _, fun i hi => Path.preserve _ _ _ (untouched i hi)⟩

theorem models7 (stdin : List UInt8) : Models (m7 stdin) finalSnapshot.get :=
  (Snapshot.sound t0 (m6 stdin) 1638400 snapshot0 finalSnapshot (by rw [size6]; exact Nat.le_refl _)
    (CatFormatSeed.models stdin) verified).2

private theorem read7 (stdin : List UInt8) (w : CatByteTrace.Width) (a v : Nat)
    (fit : a+w.bytes ≤ 1638400) (checked : CatByteTrace.readLE finalSnapshot.get a w.bytes = some v) :
    w.read (m7 stdin) a v :=
  Width.read_ok _ _ _ _ (by rw [size7]; exact fit)
    (readLE_ok (models7 stdin) _ _ _ checked)

theorem tag7 (stdin : List UInt8) : (m7 stdin).load8 1047928 = some 2#8 :=
  read7 stdin .b8 1047928 2 (by decide) (by kernel_rfl)

theorem record8 (stdin : List UInt8) : (m8 stdin).load64 1048192 = some 6978462862540924#64 := by
  have h : (m7 stdin).load64 1048192 = some 6978462862540924#64 :=
    read7 stdin .b64 1048192 6978462862540924 (by decide) (by kernel_rfl)
  refine Mem.load64_eq_some_iff.mpr ⟨by rw [size8]; decide, ?_⟩
  rw [m8, Mem.read64_write32_disjoint (by decide)]
  exact (Mem.load64_eq_some_iff.mp h).2

theorem length9 (stdin : List UInt8) : (m9 stdin).load32 1048200 = some 71#32 := by
  have h : (m7 stdin).load32 1048200 = some 71#32 :=
    read7 stdin .b32 1048200 71 (by decide) (by kernel_rfl)
  refine Mem.load32_eq_some_iff.mpr ⟨by rw [size9]; decide, ?_⟩
  rw [m9, m8, Mem.read32_write64_disjoint (by decide), Mem.read32_write32_disjoint (by decide)]
  exact (Mem.load32_eq_some_iff.mp h).2

private theorem read32_10 (stdin : List UInt8) (a : Nat) (h1 : a+4 ≤ 1047808 ∨ 1047824 ≤ a) :
    (m10 stdin).read32 a = (m7 stdin).read32 a := by
  simp (disch := omega) only [m10,m9,m8, Mem.read32_write32_disjoint, Mem.read32_write64_disjoint]

theorem flag10 (stdin : List UInt8) : (m10 stdin).load32 1623952 = some 0#32 := by
  refine Mem.load32_eq_some_iff.mpr ⟨by rw [size10]; decide, ?_⟩
  rw [read32_10 _ _ (by decide), (formatFrame stdin).read32 1623952
    (by intro i hi; unfold preservedRegion; omega)]
  unfold m6 CatFormatSeed.before
  simp (disch := decide) only [Mem.read32_write64_disjoint]
  rw [Mem.read32_write32_same (by simp only [Mem.size_write32, CatFound.size]; decide)]

theorem sentinel10 (stdin : List UInt8) : (m10 stdin).load32 1623652 = some 4294967295#32 := by
  refine Mem.load32_eq_some_iff.mpr ⟨by rw [size10]; decide, ?_⟩
  rw [read32_10 _ _ (by decide), (formatFrame stdin).read32 1623652
    (by intro i hi; unfold preservedRegion; omega)]
  simp (disch := decide) only [m6, CatFormatSeed.before, Mem.read32_write32_disjoint, Mem.read32_write64_disjoint]
  exact ((CatFound.readOnly stdin).read32 _ (by intro i hi; unfold CatReadOnly.region; omega)).trans
    (CatImage.localeSentinel _)

/-- Formatting neither changes the lazy environment pointer nor the
    independent empty-vector storage or static LANG literal. -/
theorem layout10 (stdin : List UInt8) : CatEnvironment.Layout (m10 stdin) := by
  have h6 : CatEnvironment.Layout (m6 stdin) :=
    CatEnvironmentMemory.beforeFormatting _ (CatEnvironmentMemory.source stdin)
  have eq : Mem.EqOn CatEnvironmentMemory.region (m6 stdin) (m7 stdin) :=
    (formatFrame stdin).mono (by intro i hi; exact Or.inl hi)
  exact CatEnvironmentMemory.beforeLookup _ (CatEnvironmentMemory.preserveLayout h6 eq)

/-- The actual empty-environment lookup at the next point in f105.  The
    incoming event history is arbitrary; the WASI state is canonical. -/
theorem lookup (strict : Bool) (nan : NanChoice) (fuel : Nat) (stdin : List UInt8) (es : List Event) :
    Coreutils.f147 (Wasi.host Coreutils.module nan strict) (fuel+11) (m10 stdin)
      ⟨catInitial stdin,es⟩ 1047792#32 0#32 1047928#32 1613996#32 4#32 =
      .ok [] ⟨m11 stdin,[.i32 1047792#32,.i32 0#32],
        ⟨catInitial stdin,⟨.imp 4,[.i32 1047404#32,.i32 1047400#32],25,some [.i32 0#32]⟩::es⟩⟩ := by
  have h := CatEnvironment.emptyEnvironment strict nan fuel stdin es _ (layout10 stdin)
  rw [CatEnvironmentMemory.canonicalTrace _ (layout10 stdin) es] at h
  exact h

theorem tag11 (stdin : List UInt8) : (m11 stdin).load32 1047928 = some 4294967295#32 :=
  CatEnvironment.resultTag _ (by rw [size10]; exact Nat.le_refl _)

theorem read32_11 (stdin : List UInt8) (a : Nat) (ge : 1623664 ≤ a) :
    (m11 stdin).read32 a = (m7 stdin).read32 a :=
  ((CatEnvironmentResult.frame (m10 stdin) (by rw [size10]; exact Nat.le_refl _)).read32 a
    (by intro i hi; unfold CatEnvironmentResult.region; omega)).trans (read32_10 _ _ (by omega))

private theorem read11_from_model (stdin : List UInt8) (a v : Nat) (lo : 1623664 ≤ a)
    (fit : a+4 ≤ 1638400) (checked : CatByteTrace.readLE finalSnapshot.get a 4 = some v) :
    (m11 stdin).load32 a = some (BitVec.ofNat 32 v) := by
  refine Mem.load32_eq_some_iff.mpr ⟨by rw [size11]; exact fit, ?_⟩
  rw [read32_11 _ _ lo]
  exact (Mem.load32_eq_some_iff.mp (read7 stdin .b32 a v fit checked)).2

theorem tree11 (stdin : List UInt8) : (m11 stdin).load32 1624164 = some 0#32 :=
  read11_from_model stdin 1624164 0 (by decide) (by decide) (by kernel_rfl)

theorem capacity11 (stdin : List UInt8) : (m11 stdin).load32 1624172 = some 13424#32 :=
  read11_from_model stdin 1624172 13424 (by decide) (by decide) (by kernel_rfl)

attribute [local irreducible] Mem.write32 Mem.write64 Mem.write16 Mem.write8 Mem.copied

private theorem extraHeap6 (stdin : List UInt8) :
    (m6 stdin).read32 1624180 = 1624696#32 ∧
    (m6 stdin).read32 1624716 = 18#32 := by
  let m := readyMalloc stdin
  have z := fresh stdin
  have fit : 1638352 ≤ m.size := z.fit
  have rawFit := z.fit
  have copy := CatReadOnly.copyFrame m z
  have saved := CatPathComponent.preserved (copiedName m)
  have readAbove (a : Nat) (lo : 1624675 ≤ a) :
      (componentMemory (copiedName m)).read32 a = (splitReusedArgv (published m)).read32 a :=
    (Mem.EqAbove.read32 saved (by omega)).trans (copy.read32 a (by intro i hi; omega))
  have base := CatFound.layout m z
  have baseFit := base.fit
  have baseFitActual := (CatFound.layout (readyMalloc stdin) z).fit
  refine ⟨?_,?_⟩
  all_goals
    simp (disch := decide) only [m6, CatFormatSeed.before, CatFound.found, CatFound.allocatedName,
      selected, withUtility, validated, descriptorAt, withName, withTail, reserve,
      Mem.read32_write32_disjoint, Mem.read32_write64_disjoint, Mem.read32_write16_disjoint,
      Mem.read32_write8_disjoint, Nat.reduceAdd]
  · exact Mem.read32_write32_same (by simp only [Mem.size_write32]; omega)
  · simp (disch := decide) only [result, descriptor, descriptorAt, Mem.read32_write32_disjoint, Nat.reduceAdd]
    rw [readAbove _ (by decide)]
    simp (disch := decide) only [splitReusedArgv, published, savePair, saveCount, returned, counted, dropped,
      releasedOldVector, Mem.read32_write32_disjoint, Mem.read32_write64_disjoint, Mem.read32_write8_disjoint]
    have ff : 1624716+4 ≤ (filled m).size := by rw [filled_size m z]; omega
    exact Mem.read32_write32_same (by simp only [Mem.size_write32]; exact ff)

theorem allocation11 (stdin : List UInt8) : CatLocaleAlloc.Layout13 (m11 stdin) := by
  refine ⟨read11_from_model stdin 1624184 1624920 (by decide) (by decide) (by kernel_rfl),
    read11_from_model stdin 1624160 0 (by decide) (by decide) (by kernel_rfl),
    read11_from_model stdin 1624168 16 (by decide) (by decide) (by kernel_rfl), ?_, ?_⟩
  · refine Mem.load32_eq_some_iff.mpr ⟨by rw [size11]; decide, ?_⟩
    rw [read32_11 _ _ (by decide), (formatFrame stdin).read32 _
      (by intro i hi; unfold preservedRegion; omega)]
    exact (extraHeap6 stdin).1
  · refine Mem.load32_eq_some_iff.mpr ⟨by rw [size11]; decide, ?_⟩
    rw [read32_11 _ _ (by decide), (formatFrame stdin).read32 _
      (by intro i hi; unfold preservedRegion; omega)]
    exact (extraHeap6 stdin).2

/-- The address and length installed before formatting are outside both
    actual helper write footprints, and outside the three caller stores. -/
theorem args11 (stdin : List UInt8) :
    (m11 stdin).load32 1047800 = some 1624688#32 ∧
    (m11 stdin).load32 1047804 = some 3#32 := by
  have eq : Mem.EqOn CatEnvironmentResult.region (m10 stdin) (m11 stdin) := CatEnvironmentResult.frame (m10 stdin) (by rw [size10]; exact Nat.le_refl _)
  have f := formatFrame stdin
  refine ⟨?_,?_⟩
  all_goals
    refine Mem.load32_eq_some_iff.mpr ⟨by rw [size11]; decide, ?_⟩
    rw [eq.read32 _ (by intro i hi; unfold CatEnvironmentResult.region; omega),
      read32_10 _ _ (by decide), f.read32 _ (by intro i hi; unfold preservedRegion; omega)]
    simp (disch := decide) only [m6, CatFormatSeed.before, Mem.read32_write32_disjoint, Mem.read32_write64_disjoint]
    exact Mem.read32_write32_same (by simp only [Mem.size_write32, CatFound.size]; decide)

private theorem imageByte11 (stdin : List UInt8) (a v : Nat) (range : 1112780 ≤ a ∧ a < 1112785)
    (raw : Coreutils.file.slx (551134+(a-1048576)) (551134+(a-1048576)+1) [] = [v]) :
    (m11 stdin).load8 a = some (BitVec.ofNat 8 v) := by
  have eq : Mem.EqOn CatEnvironmentResult.region (m10 stdin) (m11 stdin) := CatEnvironmentResult.frame (m10 stdin) (by rw [size10]; exact Nat.le_refl _)
  have f := formatFrame stdin
  have read : (m11 stdin).byte a = UInt8.ofNat v := by
    rw [eq.byte a (by unfold CatEnvironmentResult.region; omega)]
    simp (disch := omega) only [m10, m9, m8, Mem.byte_write32_of_disjoint, Mem.byte_write64_of_disjoint]
    rw [f.byte a (by unfold preservedRegion; omega)]
    simp (disch := omega) only [m6, CatFormatSeed.before, Mem.byte_write32_of_disjoint, Mem.byte_write64_of_disjoint]
    rw [(CatFound.readOnly stdin).byte a (by unfold CatReadOnly.region; omega)]
    exact CatImage.byte _ _ _ (by omega) (by omega) raw
  rw [Mem.load8_eq_some (by rw [size11]; omega)]
  unfold Mem.byte at read
  simp only [Mem.read8, Mem.readN, Mem.readLE, Nat.mul_zero, Nat.add_zero, read,
    UInt8.toNat_ofNat', Nat.reducePow]
  exact congrArg some (show BitVec.ofNat 8 (v % 256) = BitVec.ofNat 8 v from
    BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.mod_mod]))

theorem enUS11 (stdin : List UInt8) :
    (m11 stdin).load8 1112780 = some 101#8 ∧
    (m11 stdin).load8 1112781 = some 110#8 ∧
    (m11 stdin).load8 1112782 = some 45#8 ∧
    (m11 stdin).load8 1112783 = some 85#8 ∧
    (m11 stdin).load8 1112784 = some 83#8 :=
  ⟨imageByte11 stdin 1112780 101 (by decide) (by kernel_rfl),
    imageByte11 stdin 1112781 110 (by decide) (by kernel_rfl),
    imageByte11 stdin 1112782 45 (by decide) (by kernel_rfl),
    imageByte11 stdin 1112783 85 (by decide) (by kernel_rfl),
    imageByte11 stdin 1112784 83 (by decide) (by kernel_rfl)⟩

#print axioms models7
#print axioms layout10
#print axioms lookup
#print axioms allocation11
#print axioms enUS11
#print axioms args11
end CatFormatTimeline
