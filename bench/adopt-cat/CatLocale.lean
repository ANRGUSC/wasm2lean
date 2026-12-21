/- The compiled setup_localization success path for the selected utility.
   Helper-call results and memory observations are explicit premises. -/
import CatDefaultArguments
import CatFound
import CatLanguageLift
import CatLocaleDrop
import CatDispatchAllocation
import CatLocaleAlloc
import CatLocaleFree
import CatLocaleSearch
import Showcase.AbstractCalls

open Wasm2Lean Coreutils

local macro "followLocale " hs:term,+ : tactic =>
  `(tactic| (abstract_calls [$[$hs:term],*]; as_aux_lemma => simp only [*, callRetK, decodeTuple, decodeVal, optK, I32.isZero_eq, I32.ofBool,
    I32.isIdx_eq, I32.shl, I64.shl, I32.shrU, Bool.cond_false, Bool.cond_true,
    Nat.reduceBEq, Nat.reduceAdd, Nat.add_zero, Nat.zero_add, BitVec.reduceToNat,
    BitVec.reduceHShiftLeft', BitVec.reduceHShiftRight', BitVec.reduceSetWidth,
    BitVec.reduceHShiftLeft, BitVec.reduceHShiftRight,
    BitVec.reduceAdd, BitVec.reduceSub, BitVec.reduceMul, BitVec.reduceBEq, BitVec.reduceBNe,
    BitVec.reduceAnd, BitVec.reduceOr, BitVec.reduceXOr, BitVec.reduceULE, BitVec.reduceULT,
    BitVec.reduceSLT, BitVec.reduceSLE]))

namespace CatLocale
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
set_option Elab.async false


/-- The binary starts with 25 pages. Only the memories returned by helper
    calls are supplied. Every in-function store and copy is computed. -/
structure Room where
  mem : Mem
  fit : 1638400 ≤ mem.size

def Room.put8 (r : Room) (a : Nat) (v : BitVec 8) : Room :=
  ⟨r.mem.write8 a v, by rw [Mem.size_write8]; exact r.fit⟩

def Room.put16 (r : Room) (a : Nat) (v : BitVec 16) : Room :=
  ⟨r.mem.write16 a v, by rw [Mem.size_write16]; exact r.fit⟩

def Room.put32 (r : Room) (a : Nat) (v : BitVec 32) : Room :=
  ⟨r.mem.write32 a v, by rw [Mem.size_write32]; exact r.fit⟩

def Room.put64 (r : Room) (a : Nat) (v : BitVec 64) : Room :=
  ⟨r.mem.write64 a v, by rw [Mem.size_write64]; exact r.fit⟩

def Room.move (r : Room) (d s n : Nat) (hs : s+n ≤ 1638400) (hd : d+n ≤ 1638400) : Room :=
  ⟨r.mem.copied d s n, by
    rw [Mem.size_copied _ _ _ _ (Nat.le_trans hs r.fit) (Nat.le_trans hd r.fit)]
    exact r.fit⟩

structure Frames (found : Mem) where
  fit : 1638400 ≤ found.size
  after7 : Room
  after11 : Room
  after32 : Room
  after41 : Room
  after45 : Room

/-- State after each memory-changing instruction or helper, in execution order.
    Indices outside the 101 transitions select the entry memory. -/
def Frames.timeline {found : Mem} (h : Frames found) : Nat → Room :=
  let m0 : Room := ⟨found, h.fit⟩
  let m1 := m0.put32 1047804 3#32
  let m2 := m1.put32 1047800 1624688#32
  let m3 := m2.put32 1623952 1#32
  let m4 := m3.put32 1623952 0#32
  let m5 := m4.put64 1047928 4777962138238978#64
  let m6 := m5.put64 1048048 17180917112#64
  let m7 := h.after7
  let m8 := m7.put32 1047808 7#32
  let m9 := m8.put64 1047812 6978462862540924#64
  let m10 := m9.put32 1047820 71#32
  let m11 := h.after11
  let m12 : Room := ⟨CatLocaleAlloc.after13 m11.mem, by rw [CatLocaleAlloc.size13]; exact m11.fit⟩
  let m13 := m12.put8 1624708 83#8
  let m14 := m13.put32 1624704 1429040741#32
  let m15 := m14.put16 1048228 1#16
  let m16 := m15.put32 1048224 5#32
  let m17 := m16.put32 1048220 0#32
  let m18 := m17.put8 1048216 1#8
  let m19 := m18.put32 1048212 46#32
  let m20 := m19.put32 1048208 5#32
  let m21 := m20.put32 1048204 0#32
  let m22 := m21.put32 1048200 5#32
  let m23 := m22.put32 1048196 1624704#32
  let m24 := m23.put32 1048192 46#32
  let m25 : Room := ⟨CatLocaleSearch.after m24.mem, by rw [CatLocaleSearch.size]; exact m24.fit⟩
  let m26 : Room := ⟨CatLocaleAlloc.after26 m25.mem, by rw [CatLocaleAlloc.size26]; exact m25.fit⟩
  let m27 := m26.move 1624928 1624704 5 (by decide) (by decide)
  let m28 := m27.put32 1048056 5#32
  let m29 := m28.put32 1048052 1624928#32
  let m30 := m29.put32 1048048 5#32
  let m31 : Room := ⟨CatLocaleFree.first m30.mem, by rw [CatLocaleFree.first_size]; exact m30.fit⟩
  let m32 := h.after32
  let m33 := m32.put64 1047900 91624537325568#64
  let m34 := m33.put64 1047892 91624537325823#64
  let m35 := m34.put64 1047884 28261#64
  let m36 := m35.put32 1047880 4294967295#32
  let m37 : Room := ⟨CatLocaleFree.second m36.mem, by rw [CatLocaleFree.second_size]; exact m36.fit⟩
  let m38 := m37.put64 1047872 91624537325568#64
  let m39 := m38.put64 1047864 91624537325823#64
  let m40 := m39.put64 1047856 28261#64
  let m41 := h.after41
  let m42 := m41.put64 1047944 91624537325568#64
  let m43 := m42.put64 1047936 91624537325823#64
  let m44 := m43.put64 1047928 28261#64
  let m45 := h.after45
  let m46 := m45.put64 1048048 4296592224#64
  let m47 := m46.put64 1048056 7120849618337796#64
  let m48 := m47.put64 1048064 121380070752258#64
  let m49 := m48.put64 1048072 1095216660480#64
  let m50 := m49.put64 1048080 21333#64
  let m51 := m50.put64 1048088 1047928#64
  let m52 := m51.put32 1048136 0#32
  let m53 := m52.put64 1048128 0#64
  let m54 := m53.put64 1048120 382252089367#64
  let m55 := m54.put64 1048112 545462508896#64
  let m56 := m55.put64 1048104 0#64
  let m57 := m56.put64 1048096 0#64
  let m58 := m57.put64 1048144 4296592224#64
  let m59 := m58.put64 1048152 7120849618337796#64
  let m60 := m59.put64 1048160 121380070752258#64
  let m61 := m60.put64 1048168 1095216660480#64
  let m62 := m61.put64 1048176 21333#64
  let m63 := m62.put64 1048184 1047928#64
  let m64 := m63
  let m65 := m64.put64 1048040 1047928#64
  let m66 := m65.put64 1048032 21333#64
  let m67 := m66.put64 1048024 1095216660480#64
  let m68 := m67.put64 1048016 121380070752258#64
  let m69 := m68.put64 1048008 7120849618337796#64
  let m70 := m69.put64 1048000 4296592224#64
  let m71 := m70.put64 1047952 0#64
  let m72 := m71.put64 1047960 0#64
  let m73 := m72.put64 1047968 545462508896#64
  let m74 := m73.put64 1047976 382252089367#64
  let m75 := m74.put64 1047984 0#64
  let m76 := m75.put32 1047992 0#32
  let m77 := m76.put32 1623456 4294967295#32
  let m78 := m77.put32 1623460 1#32
  let m79 := m78.put64 1623464 4296592224#64
  let m80 := m79.put64 1623472 7120849618337796#64
  let m81 := m80.put64 1623480 121380070752258#64
  let m82 := m81.put64 1623488 1095216660480#64
  let m83 := m82.put64 1623496 21333#64
  let m84 := m83.put64 1623504 1047928#64
  let m85 := m84.put64 1623512 0#64
  let m86 := m85.put64 1623520 0#64
  let m87 := m86.put64 1623528 545462508896#64
  let m88 := m87.put64 1623536 382252089367#64
  let m89 := m88.put64 1623544 0#64
  let m90 := m89.put32 1623552 0#32
  let m91 := m90.put32 1623556 4294967295#32
  let m92 := m91.move 1623560 1048288 92 (by decide) (by decide)
  let m93 := m92.put32 1623456 0#32
  let m94 := m93.put32 1623952 4294967295#32
  let m95 : Room := ⟨CatLocaleAlloc.after49 m94.mem, by rw [CatLocaleAlloc.size49]; exact m94.fit⟩
  let m96 := m95.move 1624704 1624688 3 (by decide) (by decide)
  let m97 := m96.put32 1623956 1624704#32
  let m98 := m97.put32 1623652 3#32
  let m99 := m98.put32 1623960 3#32
  let m100 := m99.put32 1048432 4294967295#32
  let m101 := m100.put32 1623952 0#32
  fun i => match i with
    | 1 => m1
    | 2 => m2
    | 3 => m3
    | 4 => m4
    | 5 => m5
    | 6 => m6
    | 7 => m7
    | 8 => m8
    | 9 => m9
    | 10 => m10
    | 11 => m11
    | 12 => m12
    | 13 => m13
    | 14 => m14
    | 15 => m15
    | 16 => m16
    | 17 => m17
    | 18 => m18
    | 19 => m19
    | 20 => m20
    | 21 => m21
    | 22 => m22
    | 23 => m23
    | 24 => m24
    | 25 => m25
    | 26 => m26
    | 27 => m27
    | 28 => m28
    | 29 => m29
    | 30 => m30
    | 31 => m31
    | 32 => m32
    | 33 => m33
    | 34 => m34
    | 35 => m35
    | 36 => m36
    | 37 => m37
    | 38 => m38
    | 39 => m39
    | 40 => m40
    | 41 => m41
    | 42 => m42
    | 43 => m43
    | 44 => m44
    | 45 => m45
    | 46 => m46
    | 47 => m47
    | 48 => m48
    | 49 => m49
    | 50 => m50
    | 51 => m51
    | 52 => m52
    | 53 => m53
    | 54 => m54
    | 55 => m55
    | 56 => m56
    | 57 => m57
    | 58 => m58
    | 59 => m59
    | 60 => m60
    | 61 => m61
    | 62 => m62
    | 63 => m63
    | 64 => m64
    | 65 => m65
    | 66 => m66
    | 67 => m67
    | 68 => m68
    | 69 => m69
    | 70 => m70
    | 71 => m71
    | 72 => m72
    | 73 => m73
    | 74 => m74
    | 75 => m75
    | 76 => m76
    | 77 => m77
    | 78 => m78
    | 79 => m79
    | 80 => m80
    | 81 => m81
    | 82 => m82
    | 83 => m83
    | 84 => m84
    | 85 => m85
    | 86 => m86
    | 87 => m87
    | 88 => m88
    | 89 => m89
    | 90 => m90
    | 91 => m91
    | 92 => m92
    | 93 => m93
    | 94 => m94
    | 95 => m95
    | 96 => m96
    | 97 => m97
    | 98 => m98
    | 99 => m99
    | 100 => m100
    | 101 => m101
    | _ => m0

def Frames.snap {found : Mem} (h : Frames found) (i : Nat) := (h.timeline i).mem

/-- Values at the point where f105 acquires the locale flag. -/
structure Initial (found : Mem) : Prop where
  unlocked : found.read32 1623952 = 0#32
  sentinel : found.read32 1623652 = 4294967295#32
  message : found.read64 1112472 = 4777962138238978#64

theorem initial (stdin : List UInt8) : Initial (CatFound.found stdin) := by
  have eq := CatFound.readOnly stdin
  have tail := CatInitialMachine.zero_load32_of_tail
    (Coreutils.module.initStore (Wasi.catInitial stdin)).mem 1623952
    (by rw [init_memory_size, CatInitialMachine.exact_mem_pages]; decide)
    (fun i hi => CatInitialMachine.zero_byte_after_data stdin i (by omega))
  constructor
  · exact (eq.read32 _ (by intro i hi; unfold CatReadOnly.region; omega)).trans
      (Mem.load32_eq_some_iff.mp tail).2
  · exact (eq.read32 _ (by intro i hi; unfold CatReadOnly.region; omega)).trans
      (CatImage.localeSentinel _)
  · exact (eq.read64 _ (by intro i hi; unfold CatReadOnly.region; omega)).trans
      (CatImage.localeRecord _)

theorem exitStatus (stdin : List UInt8) : (CatFound.found stdin).load32 1623968 = some 0#32 := by
  have tail := CatInitialMachine.zero_load32_of_tail
    (Coreutils.module.initStore (Wasi.catInitial stdin)).mem 1623968
    (by rw [init_memory_size, CatInitialMachine.exact_mem_pages]; decide)
    (fun i hi => CatInitialMachine.zero_byte_after_data stdin i (by omega))
  exact Mem.load32_eq_some_iff.mpr ⟨by rw [CatFound.size]; decide,
    ((CatFound.readOnly stdin).read32 1623968 (by intro i hi; unfold CatReadOnly.region; omega)).trans
      (Mem.load32_eq_some_iff.mp tail).2⟩

/-- The first three reads are consequences of the initial memory and
    the compiled writes. The V8 layout check also reads these field types. -/
structure FirstReads {found : Mem} (frames : Frames found) : Prop where
  load32_n0_2 : Mem.load32 (frames.snap 2) 1623952 = some 0#32
  load32_n0_4 : Mem.load32 (frames.snap 3) 1623652 = some 4294967295#32
  load64_n4_0 : Mem.load64 (frames.snap 4) 1112472 = some 4777962138238978#64

theorem Initial.firstReads {found : Mem} (start : Initial found) (frames : Frames found) :
    FirstReads frames := by
  let m := (found.write32 1047804 3#32).write32 1047800 1624688#32
  have two : frames.snap 2 = m := by kernel_rfl
  have three : frames.snap 3 = m.write32 1623952 1#32 := by kernel_rfl
  have four : frames.snap 4 = (m.write32 1623952 1#32).write32 1623952 0#32 := by kernel_rfl
  have fit := frames.fit
  constructor
  all_goals simp (disch := decide) only [two, three, four, m, Mem.load32_eq_some_iff, Mem.load64_eq_some_iff,
    Mem.size_write32, Mem.read32_write32_disjoint, Mem.read64_write32_disjoint,
    start.unlocked, start.sentinel, start.message]
  all_goals exact ⟨by omega, True.intro⟩

#print axioms initial
#print axioms exitStatus

/-- The twelve words installed in the global locale record by block 43
    come from the temporary record just populated by block 39. Its
    sentinel is preserved through the final copy from the stack. -/
structure SavedReads {found : Mem} (frames : Frames found) : Prop where
  load64_n43_1 : Mem.load64 (frames.snap 78) 1048000 = some 4296592224#64
  load64_n43_3 : Mem.load64 (frames.snap 79) 1048008 = some 7120849618337796#64
  load64_n43_5 : Mem.load64 (frames.snap 80) 1048016 = some 121380070752258#64
  load64_n43_7 : Mem.load64 (frames.snap 81) 1048024 = some 1095216660480#64
  load64_n43_9 : Mem.load64 (frames.snap 82) 1048032 = some 21333#64
  load64_n43_11 : Mem.load64 (frames.snap 83) 1048040 = some 1047928#64
  load64_n43_13 : Mem.load64 (frames.snap 84) 1047952 = some 0#64
  load64_n43_15 : Mem.load64 (frames.snap 85) 1047960 = some 0#64
  load64_n43_17 : Mem.load64 (frames.snap 86) 1047968 = some 545462508896#64
  load64_n43_19 : Mem.load64 (frames.snap 87) 1047976 = some 382252089367#64
  load64_n43_21 : Mem.load64 (frames.snap 88) 1047984 = some 0#64
  load32_n43_23 : Mem.load32 (frames.snap 89) 1047992 = some 0#32
  load32_n43_27 : Mem.load32 (frames.snap 92) 1623456 = some 4294967295#32

theorem savedReads {found : Mem} (frames : Frames found) : SavedReads frames := by
  have fit (i : Nat) : 1638400 ≤ (frames.snap i).size := (frames.timeline i).fit
  have s65 : frames.snap 65 = (frames.snap 64).write64 1048040 1047928#64 := by kernel_rfl
  have s66 : frames.snap 66 = (frames.snap 65).write64 1048032 21333#64 := by kernel_rfl
  have s67 : frames.snap 67 = (frames.snap 66).write64 1048024 1095216660480#64 := by kernel_rfl
  have s68 : frames.snap 68 = (frames.snap 67).write64 1048016 121380070752258#64 := by kernel_rfl
  have s69 : frames.snap 69 = (frames.snap 68).write64 1048008 7120849618337796#64 := by kernel_rfl
  have s70 : frames.snap 70 = (frames.snap 69).write64 1048000 4296592224#64 := by kernel_rfl
  have s71 : frames.snap 71 = (frames.snap 70).write64 1047952 0#64 := by kernel_rfl
  have s72 : frames.snap 72 = (frames.snap 71).write64 1047960 0#64 := by kernel_rfl
  have s73 : frames.snap 73 = (frames.snap 72).write64 1047968 545462508896#64 := by kernel_rfl
  have s74 : frames.snap 74 = (frames.snap 73).write64 1047976 382252089367#64 := by kernel_rfl
  have s75 : frames.snap 75 = (frames.snap 74).write64 1047984 0#64 := by kernel_rfl
  have s76 : frames.snap 76 = (frames.snap 75).write32 1047992 0#32 := by kernel_rfl
  have s77 : frames.snap 77 = (frames.snap 76).write32 1623456 4294967295#32 := by kernel_rfl
  have s78 : frames.snap 78 = (frames.snap 77).write32 1623460 1#32 := by kernel_rfl
  have s79 : frames.snap 79 = (frames.snap 78).write64 1623464 4296592224#64 := by kernel_rfl
  have s80 : frames.snap 80 = (frames.snap 79).write64 1623472 7120849618337796#64 := by kernel_rfl
  have s81 : frames.snap 81 = (frames.snap 80).write64 1623480 121380070752258#64 := by kernel_rfl
  have s82 : frames.snap 82 = (frames.snap 81).write64 1623488 1095216660480#64 := by kernel_rfl
  have s83 : frames.snap 83 = (frames.snap 82).write64 1623496 21333#64 := by kernel_rfl
  have s84 : frames.snap 84 = (frames.snap 83).write64 1623504 1047928#64 := by kernel_rfl
  have s85 : frames.snap 85 = (frames.snap 84).write64 1623512 0#64 := by kernel_rfl
  have s86 : frames.snap 86 = (frames.snap 85).write64 1623520 0#64 := by kernel_rfl
  have s87 : frames.snap 87 = (frames.snap 86).write64 1623528 545462508896#64 := by kernel_rfl
  have s88 : frames.snap 88 = (frames.snap 87).write64 1623536 382252089367#64 := by kernel_rfl
  have s89 : frames.snap 89 = (frames.snap 88).write64 1623544 0#64 := by kernel_rfl
  constructor
  · rw [Mem.load64_eq_some (Nat.le_trans (by decide : 1048000+8 ≤ 1638400)
        (fit 78))]
    simp (disch := decide) only [s78, s77, s76, s75, s74, s73, s72, s71, s70,
      Mem.read64_write32_disjoint, Mem.read64_write64_disjoint]
    rw [Mem.read64_write64_same (Nat.le_trans (by decide : 1048000+8 ≤ 1638400)
      (fit 69))]
  · rw [Mem.load64_eq_some (Nat.le_trans (by decide : 1048008+8 ≤ 1638400)
        (fit 79))]
    simp (disch := decide) only [s79, s78, s77, s76, s75, s74, s73, s72, s71, s70, s69,
      Mem.read64_write32_disjoint, Mem.read64_write64_disjoint]
    rw [Mem.read64_write64_same (Nat.le_trans (by decide : 1048008+8 ≤ 1638400)
      (fit 68))]
  · rw [Mem.load64_eq_some (Nat.le_trans (by decide : 1048016+8 ≤ 1638400)
        (fit 80))]
    simp (disch := decide) only [s80, s79, s78, s77, s76, s75, s74, s73, s72, s71, s70, s69, s68,
      Mem.read64_write32_disjoint, Mem.read64_write64_disjoint]
    rw [Mem.read64_write64_same (Nat.le_trans (by decide : 1048016+8 ≤ 1638400)
      (fit 67))]
  · rw [Mem.load64_eq_some (Nat.le_trans (by decide : 1048024+8 ≤ 1638400)
        (fit 81))]
    simp (disch := decide) only [s81, s80, s79, s78, s77, s76, s75, s74, s73, s72, s71, s70, s69, s68, s67,
      Mem.read64_write32_disjoint, Mem.read64_write64_disjoint]
    rw [Mem.read64_write64_same (Nat.le_trans (by decide : 1048024+8 ≤ 1638400)
      (fit 66))]
  · rw [Mem.load64_eq_some (Nat.le_trans (by decide : 1048032+8 ≤ 1638400)
        (fit 82))]
    simp (disch := decide) only [s82, s81, s80, s79, s78, s77, s76, s75, s74, s73, s72, s71, s70, s69, s68, s67, s66,
      Mem.read64_write32_disjoint, Mem.read64_write64_disjoint]
    rw [Mem.read64_write64_same (Nat.le_trans (by decide : 1048032+8 ≤ 1638400)
      (fit 65))]
  · rw [Mem.load64_eq_some (Nat.le_trans (by decide : 1048040+8 ≤ 1638400)
        (fit 83))]
    simp (disch := decide) only [s83, s82, s81, s80, s79, s78, s77, s76, s75, s74, s73, s72, s71, s70, s69, s68, s67, s66, s65,
      Mem.read64_write32_disjoint, Mem.read64_write64_disjoint]
    rw [Mem.read64_write64_same (Nat.le_trans (by decide : 1048040+8 ≤ 1638400)
      (fit 64))]
  · rw [Mem.load64_eq_some (Nat.le_trans (by decide : 1047952+8 ≤ 1638400)
        (fit 84))]
    simp (disch := decide) only [s84, s83, s82, s81, s80, s79, s78, s77, s76, s75, s74, s73, s72, s71,
      Mem.read64_write32_disjoint, Mem.read64_write64_disjoint]
    rw [Mem.read64_write64_same (Nat.le_trans (by decide : 1047952+8 ≤ 1638400)
      (fit 70))]
  · rw [Mem.load64_eq_some (Nat.le_trans (by decide : 1047960+8 ≤ 1638400)
        (fit 85))]
    simp (disch := decide) only [s85, s84, s83, s82, s81, s80, s79, s78, s77, s76, s75, s74, s73, s72,
      Mem.read64_write32_disjoint, Mem.read64_write64_disjoint]
    rw [Mem.read64_write64_same (Nat.le_trans (by decide : 1047960+8 ≤ 1638400)
      (fit 71))]
  · rw [Mem.load64_eq_some (Nat.le_trans (by decide : 1047968+8 ≤ 1638400)
        (fit 86))]
    simp (disch := decide) only [s86, s85, s84, s83, s82, s81, s80, s79, s78, s77, s76, s75, s74, s73,
      Mem.read64_write32_disjoint, Mem.read64_write64_disjoint]
    rw [Mem.read64_write64_same (Nat.le_trans (by decide : 1047968+8 ≤ 1638400)
      (fit 72))]
  · rw [Mem.load64_eq_some (Nat.le_trans (by decide : 1047976+8 ≤ 1638400)
        (fit 87))]
    simp (disch := decide) only [s87, s86, s85, s84, s83, s82, s81, s80, s79, s78, s77, s76, s75, s74,
      Mem.read64_write32_disjoint, Mem.read64_write64_disjoint]
    rw [Mem.read64_write64_same (Nat.le_trans (by decide : 1047976+8 ≤ 1638400)
      (fit 73))]
  · rw [Mem.load64_eq_some (Nat.le_trans (by decide : 1047984+8 ≤ 1638400)
        (fit 88))]
    simp (disch := decide) only [s88, s87, s86, s85, s84, s83, s82, s81, s80, s79, s78, s77, s76, s75,
      Mem.read64_write32_disjoint, Mem.read64_write64_disjoint]
    rw [Mem.read64_write64_same (Nat.le_trans (by decide : 1047984+8 ≤ 1638400)
      (fit 74))]
  · rw [Mem.load32_eq_some (Nat.le_trans (by decide : 1047992+4 ≤ 1638400)
        (fit 89))]
    simp (disch := decide) only [s89, s88, s87, s86, s85, s84, s83, s82, s81, s80, s79, s78, s77, s76,
      Mem.read32_write32_disjoint, Mem.read32_write64_disjoint]
    rw [Mem.read32_write32_same (Nat.le_trans (by decide : 1047992+4 ≤ 1638400)
      (fit 75))]

  · have s90 : frames.snap 90 = (frames.snap 89).write32 1623552 0#32 := by kernel_rfl
    have s91 : frames.snap 91 = (frames.snap 90).write32 1623556 4294967295#32 := by kernel_rfl
    have s92 : frames.snap 92 = (frames.snap 91).copied 1623560 1048288 92 := by kernel_rfl
    have keep : (frames.snap 92).read32 1623456 = (frames.snap 91).read32 1623456 := by
      apply Mem.read32_congr
      intro i hi
      have bound := fit 91
      rw [s92, Mem.byte_copied _ _ _ _ _ (by omega) (by omega), ite_eq_right (by omega)]
    rw [Mem.load32_eq_some (Nat.le_trans (by decide : 1623456+4 ≤ 1638400) (fit 92)), keep]
    simp (disch := decide) only [s91, s90, s89, s88, s87, s86, s85, s84, s83, s82, s81, s80,
      s79, s78, s77, Mem.read32_write32_disjoint, Mem.read32_write64_disjoint]
    rw [Mem.read32_write32_same (Nat.le_trans (by decide : 1623456+4 ≤ 1638400) (fit 76))]

#print axioms savedReads

/-- The two preceding transfers only read the temporary words written by
    the current invocation. Function 661 does not touch either record. -/
structure TemporaryReads {found : Mem} (frames : Frames found) : Prop where
  load64_n37_12 : Mem.load64 (frames.snap 57) 1048048 = some 4296592224#64
  load64_n37_14 : Mem.load64 (frames.snap 58) 1048056 = some 7120849618337796#64
  load64_n37_16 : Mem.load64 (frames.snap 59) 1048064 = some 121380070752258#64
  load64_n37_18 : Mem.load64 (frames.snap 60) 1048072 = some 1095216660480#64
  load64_n37_20 : Mem.load64 (frames.snap 61) 1048080 = some 21333#64
  load64_n37_22 : Mem.load64 (frames.snap 62) 1048088 = some 1047928#64
  load64_n39_0 : Mem.load64 (frames.snap 64) 1048184 = some 1047928#64
  load64_n39_2 : Mem.load64 (frames.snap 65) 1048176 = some 21333#64
  load64_n39_4 : Mem.load64 (frames.snap 66) 1048168 = some 1095216660480#64
  load64_n39_6 : Mem.load64 (frames.snap 67) 1048160 = some 121380070752258#64
  load64_n39_8 : Mem.load64 (frames.snap 68) 1048152 = some 7120849618337796#64
  load64_n39_10 : Mem.load64 (frames.snap 69) 1048144 = some 4296592224#64
  load64_n39_12 : Mem.load64 (frames.snap 70) 1048096 = some 0#64
  load64_n39_14 : Mem.load64 (frames.snap 71) 1048104 = some 0#64
  load64_n39_16 : Mem.load64 (frames.snap 72) 1048112 = some 545462508896#64
  load64_n39_18 : Mem.load64 (frames.snap 73) 1048120 = some 382252089367#64
  load64_n39_20 : Mem.load64 (frames.snap 74) 1048128 = some 0#64
  load32_n39_22 : Mem.load32 (frames.snap 75) 1048136 = some 0#32

theorem temporaryReads {found : Mem} (frames : Frames found) : TemporaryReads frames := by
  have fit (i : Nat) : 1638400 ≤ (frames.snap i).size := (frames.timeline i).fit
  have s46 : frames.snap 46 = (frames.snap 45).write64 1048048 4296592224#64 := by kernel_rfl
  have s47 : frames.snap 47 = (frames.snap 46).write64 1048056 7120849618337796#64 := by kernel_rfl
  have s48 : frames.snap 48 = (frames.snap 47).write64 1048064 121380070752258#64 := by kernel_rfl
  have s49 : frames.snap 49 = (frames.snap 48).write64 1048072 1095216660480#64 := by kernel_rfl
  have s50 : frames.snap 50 = (frames.snap 49).write64 1048080 21333#64 := by kernel_rfl
  have s51 : frames.snap 51 = (frames.snap 50).write64 1048088 1047928#64 := by kernel_rfl
  have s52 : frames.snap 52 = (frames.snap 51).write32 1048136 0#32 := by kernel_rfl
  have s53 : frames.snap 53 = (frames.snap 52).write64 1048128 0#64 := by kernel_rfl
  have s54 : frames.snap 54 = (frames.snap 53).write64 1048120 382252089367#64 := by kernel_rfl
  have s55 : frames.snap 55 = (frames.snap 54).write64 1048112 545462508896#64 := by kernel_rfl
  have s56 : frames.snap 56 = (frames.snap 55).write64 1048104 0#64 := by kernel_rfl
  have s57 : frames.snap 57 = (frames.snap 56).write64 1048096 0#64 := by kernel_rfl
  have s58 : frames.snap 58 = (frames.snap 57).write64 1048144 4296592224#64 := by kernel_rfl
  have s59 : frames.snap 59 = (frames.snap 58).write64 1048152 7120849618337796#64 := by kernel_rfl
  have s60 : frames.snap 60 = (frames.snap 59).write64 1048160 121380070752258#64 := by kernel_rfl
  have s61 : frames.snap 61 = (frames.snap 60).write64 1048168 1095216660480#64 := by kernel_rfl
  have s62 : frames.snap 62 = (frames.snap 61).write64 1048176 21333#64 := by kernel_rfl
  have s63 : frames.snap 63 = (frames.snap 62).write64 1048184 1047928#64 := by kernel_rfl
  have s64 : frames.snap 64 = frames.snap 63 := by kernel_rfl
  have s65 : frames.snap 65 = (frames.snap 64).write64 1048040 1047928#64 := by kernel_rfl
  have s66 : frames.snap 66 = (frames.snap 65).write64 1048032 21333#64 := by kernel_rfl
  have s67 : frames.snap 67 = (frames.snap 66).write64 1048024 1095216660480#64 := by kernel_rfl
  have s68 : frames.snap 68 = (frames.snap 67).write64 1048016 121380070752258#64 := by kernel_rfl
  have s69 : frames.snap 69 = (frames.snap 68).write64 1048008 7120849618337796#64 := by kernel_rfl
  have s70 : frames.snap 70 = (frames.snap 69).write64 1048000 4296592224#64 := by kernel_rfl
  have s71 : frames.snap 71 = (frames.snap 70).write64 1047952 0#64 := by kernel_rfl
  have s72 : frames.snap 72 = (frames.snap 71).write64 1047960 0#64 := by kernel_rfl
  have s73 : frames.snap 73 = (frames.snap 72).write64 1047968 545462508896#64 := by kernel_rfl
  have s74 : frames.snap 74 = (frames.snap 73).write64 1047976 382252089367#64 := by kernel_rfl
  have s75 : frames.snap 75 = (frames.snap 74).write64 1047984 0#64 := by kernel_rfl
  constructor
  · rw [Mem.load64_eq_some (Nat.le_trans (by decide : 1048048+8 ≤ 1638400) (fit 57))]
    simp (disch := decide) only [s57, s56, s55, s54, s53, s52, s51, s50, s49, s48, s47, s46,
      Mem.read64_write32_disjoint, Mem.read64_write64_disjoint]
    rw [Mem.read64_write64_same (Nat.le_trans (by decide : 1048048+8 ≤ 1638400) (fit 45))]
  · rw [Mem.load64_eq_some (Nat.le_trans (by decide : 1048056+8 ≤ 1638400) (fit 58))]
    simp (disch := decide) only [s58, s57, s56, s55, s54, s53, s52, s51, s50, s49, s48, s47,
      Mem.read64_write32_disjoint, Mem.read64_write64_disjoint]
    rw [Mem.read64_write64_same (Nat.le_trans (by decide : 1048056+8 ≤ 1638400) (fit 46))]
  · rw [Mem.load64_eq_some (Nat.le_trans (by decide : 1048064+8 ≤ 1638400) (fit 59))]
    simp (disch := decide) only [s59, s58, s57, s56, s55, s54, s53, s52, s51, s50, s49, s48,
      Mem.read64_write32_disjoint, Mem.read64_write64_disjoint]
    rw [Mem.read64_write64_same (Nat.le_trans (by decide : 1048064+8 ≤ 1638400) (fit 47))]
  · rw [Mem.load64_eq_some (Nat.le_trans (by decide : 1048072+8 ≤ 1638400) (fit 60))]
    simp (disch := decide) only [s60, s59, s58, s57, s56, s55, s54, s53, s52, s51, s50, s49,
      Mem.read64_write32_disjoint, Mem.read64_write64_disjoint]
    rw [Mem.read64_write64_same (Nat.le_trans (by decide : 1048072+8 ≤ 1638400) (fit 48))]
  · rw [Mem.load64_eq_some (Nat.le_trans (by decide : 1048080+8 ≤ 1638400) (fit 61))]
    simp (disch := decide) only [s61, s60, s59, s58, s57, s56, s55, s54, s53, s52, s51, s50,
      Mem.read64_write32_disjoint, Mem.read64_write64_disjoint]
    rw [Mem.read64_write64_same (Nat.le_trans (by decide : 1048080+8 ≤ 1638400) (fit 49))]
  · rw [Mem.load64_eq_some (Nat.le_trans (by decide : 1048088+8 ≤ 1638400) (fit 62))]
    simp (disch := decide) only [s62, s61, s60, s59, s58, s57, s56, s55, s54, s53, s52, s51,
      Mem.read64_write32_disjoint, Mem.read64_write64_disjoint]
    rw [Mem.read64_write64_same (Nat.le_trans (by decide : 1048088+8 ≤ 1638400) (fit 50))]
  · rw [Mem.load64_eq_some (Nat.le_trans (by decide : 1048184+8 ≤ 1638400) (fit 64))]
    simp (disch := decide) only [s64, s63,
      Mem.read64_write32_disjoint, Mem.read64_write64_disjoint]
    rw [Mem.read64_write64_same (Nat.le_trans (by decide : 1048184+8 ≤ 1638400) (fit 62))]
  · rw [Mem.load64_eq_some (Nat.le_trans (by decide : 1048176+8 ≤ 1638400) (fit 65))]
    simp (disch := decide) only [s65, s64, s63, s62,
      Mem.read64_write32_disjoint, Mem.read64_write64_disjoint]
    rw [Mem.read64_write64_same (Nat.le_trans (by decide : 1048176+8 ≤ 1638400) (fit 61))]
  · rw [Mem.load64_eq_some (Nat.le_trans (by decide : 1048168+8 ≤ 1638400) (fit 66))]
    simp (disch := decide) only [s66, s65, s64, s63, s62, s61,
      Mem.read64_write32_disjoint, Mem.read64_write64_disjoint]
    rw [Mem.read64_write64_same (Nat.le_trans (by decide : 1048168+8 ≤ 1638400) (fit 60))]
  · rw [Mem.load64_eq_some (Nat.le_trans (by decide : 1048160+8 ≤ 1638400) (fit 67))]
    simp (disch := decide) only [s67, s66, s65, s64, s63, s62, s61, s60,
      Mem.read64_write32_disjoint, Mem.read64_write64_disjoint]
    rw [Mem.read64_write64_same (Nat.le_trans (by decide : 1048160+8 ≤ 1638400) (fit 59))]
  · rw [Mem.load64_eq_some (Nat.le_trans (by decide : 1048152+8 ≤ 1638400) (fit 68))]
    simp (disch := decide) only [s68, s67, s66, s65, s64, s63, s62, s61, s60, s59,
      Mem.read64_write32_disjoint, Mem.read64_write64_disjoint]
    rw [Mem.read64_write64_same (Nat.le_trans (by decide : 1048152+8 ≤ 1638400) (fit 58))]
  · rw [Mem.load64_eq_some (Nat.le_trans (by decide : 1048144+8 ≤ 1638400) (fit 69))]
    simp (disch := decide) only [s69, s68, s67, s66, s65, s64, s63, s62, s61, s60, s59, s58,
      Mem.read64_write32_disjoint, Mem.read64_write64_disjoint]
    rw [Mem.read64_write64_same (Nat.le_trans (by decide : 1048144+8 ≤ 1638400) (fit 57))]
  · rw [Mem.load64_eq_some (Nat.le_trans (by decide : 1048096+8 ≤ 1638400) (fit 70))]
    simp (disch := decide) only [s70, s69, s68, s67, s66, s65, s64, s63, s62, s61, s60, s59, s58, s57,
      Mem.read64_write32_disjoint, Mem.read64_write64_disjoint]
    rw [Mem.read64_write64_same (Nat.le_trans (by decide : 1048096+8 ≤ 1638400) (fit 56))]
  · rw [Mem.load64_eq_some (Nat.le_trans (by decide : 1048104+8 ≤ 1638400) (fit 71))]
    simp (disch := decide) only [s71, s70, s69, s68, s67, s66, s65, s64, s63, s62, s61, s60, s59, s58, s57, s56,
      Mem.read64_write32_disjoint, Mem.read64_write64_disjoint]
    rw [Mem.read64_write64_same (Nat.le_trans (by decide : 1048104+8 ≤ 1638400) (fit 55))]
  · rw [Mem.load64_eq_some (Nat.le_trans (by decide : 1048112+8 ≤ 1638400) (fit 72))]
    simp (disch := decide) only [s72, s71, s70, s69, s68, s67, s66, s65, s64, s63, s62, s61, s60, s59, s58, s57, s56, s55,
      Mem.read64_write32_disjoint, Mem.read64_write64_disjoint]
    rw [Mem.read64_write64_same (Nat.le_trans (by decide : 1048112+8 ≤ 1638400) (fit 54))]
  · rw [Mem.load64_eq_some (Nat.le_trans (by decide : 1048120+8 ≤ 1638400) (fit 73))]
    simp (disch := decide) only [s73, s72, s71, s70, s69, s68, s67, s66, s65, s64, s63, s62, s61, s60, s59, s58, s57, s56, s55, s54,
      Mem.read64_write32_disjoint, Mem.read64_write64_disjoint]
    rw [Mem.read64_write64_same (Nat.le_trans (by decide : 1048120+8 ≤ 1638400) (fit 53))]
  · rw [Mem.load64_eq_some (Nat.le_trans (by decide : 1048128+8 ≤ 1638400) (fit 74))]
    simp (disch := decide) only [s74, s73, s72, s71, s70, s69, s68, s67, s66, s65, s64, s63, s62, s61, s60, s59, s58, s57, s56, s55, s54, s53,
      Mem.read64_write32_disjoint, Mem.read64_write64_disjoint]
    rw [Mem.read64_write64_same (Nat.le_trans (by decide : 1048128+8 ≤ 1638400) (fit 52))]
  · rw [Mem.load32_eq_some (Nat.le_trans (by decide : 1048136+4 ≤ 1638400) (fit 75))]
    simp (disch := decide) only [s75, s74, s73, s72, s71, s70, s69, s68, s67, s66, s65, s64, s63, s62, s61, s60, s59, s58, s57, s56, s55, s54, s53, s52,
      Mem.read32_write32_disjoint, Mem.read32_write64_disjoint]
    rw [Mem.read32_write32_same (Nat.le_trans (by decide : 1048136+4 ≤ 1638400) (fit 51))]

#print axioms temporaryReads

structure Inputs {σ : Type} (host : Host σ) (fuel : Nat) (found mem : Mem) (w w' : World σ) where
  frames : Frames found
  f43_n4_3 : f43 host (fuel+11) (frames.snap 6) w 1047792#32 0#32 1048192#32 1049237#32 1048048#32 =
    .ok [] ⟨frames.snap 7, [.i32 1047792#32, .i32 0#32], w⟩
  load8_n4_4 : Mem.load8 (frames.snap 7) 1047928 = some 2#8
  load64_n6_1 : Mem.load64 (frames.snap 8) 1048192 = some 6978462862540924#64
  load32_n6_3 : Mem.load32 (frames.snap 9) 1048200 = some 71#32
  load32_n6_5 : Mem.load32 (frames.snap 10) 1623952 = some 0#32
  load32_n6_6 : Mem.load32 (frames.snap 10) 1623652 = some 4294967295#32
  f147_n9_0 : f147 host (fuel+11) (frames.snap 10) w 1047792#32 0#32 1047928#32 1613996#32 4#32 =
    .ok [] ⟨frames.snap 11, [.i32 1047792#32, .i32 0#32], w'⟩
  load32_n9_1 : Mem.load32 (frames.snap 11) 1047928 = some 4294967295#32
  layout11 : CatLocaleAlloc.Layout13 (frames.snap 11)
  load8_n13_1 : Mem.load8 (frames.snap 12) 1112784 = some 83#8
  load32_n13_3 : Mem.load32 (frames.snap 13) 1112780 = some 1429040741#32
  loadTree : Mem.load32 (frames.snap 11) 1624164 = some 0#32
  loadCapacity : Mem.load32 (frames.snap 11) 1624172 = some 13424#32
  f455_n29_0 : f455 host (fuel+11) (frames.snap 31) w' 1047792#32 0#32 1048192#32 1624928#32 5#32 =
    .ok [] ⟨frames.snap 32, [.i32 1047792#32, .i32 0#32], w'⟩
  load8_n29_1 : Mem.load8 (frames.snap 32) 1048192 = some 101#8
  load64_n30_0 : Mem.load64 (frames.snap 32) 1048208 = some 91624537325568#64
  load64_n30_2 : Mem.load64 (frames.snap 33) 1048200 = some 91624537325823#64
  load64_n30_4 : Mem.load64 (frames.snap 34) 1048192 = some 28261#64
  load32_n31_1 : Mem.load32 (frames.snap 36) 1048052 = some 1624928#32
  layout36 : CatLocaleFree.Second (frames.snap 36)
  f455_n35_0 : f455 host (fuel+11) (frames.snap 40) w' 1047792#32 0#32 1048192#32 1112780#32 5#32 =
    .ok [] ⟨frames.snap 41, [.i32 1047792#32, .i32 0#32], w'⟩
  load8_n35_1 : Mem.load8 (frames.snap 41) 1048192 = some 101#8
  load64_n36_0 : Mem.load64 (frames.snap 41) 1048208 = some 91624537325568#64
  load64_n36_2 : Mem.load64 (frames.snap 42) 1048200 = some 91624537325823#64
  load64_n36_4 : Mem.load64 (frames.snap 43) 1048192 = some 28261#64
  load32_n36_6 : Mem.load32 (frames.snap 44) 1047800 = some 1624688#32
  load32_n36_7 : Mem.load32 (frames.snap 44) 1047804 = some 3#32
  f660_n36_8 : f660 host (fuel+11) (frames.snap 44) w' 1047792#32 0#32 1048192#32 1047928#32 1624688#32 3#32 =
    .ok [] ⟨frames.snap 45, [.i32 1047792#32, .i32 0#32], w'⟩
  load64_n36_9 : Mem.load64 (frames.snap 45) 1048196 = some 4296592224#64
  load64_n36_11 : Mem.load64 (frames.snap 46) 1048204 = some 7120849618337796#64
  load64_n36_13 : Mem.load64 (frames.snap 47) 1048212 = some 121380070752258#64
  load64_n36_15 : Mem.load64 (frames.snap 48) 1048220 = some 1095216660480#64
  load64_n36_17 : Mem.load64 (frames.snap 49) 1048228 = some 21333#64
  load64_n36_19 : Mem.load64 (frames.snap 50) 1048236 = some 1047928#64
  load32_n36_21 : Mem.load32 (frames.snap 51) 1048192 = some 1#32
  load32_n37_0 : Mem.load32 (frames.snap 51) 1048284 = some 0#32
  load64_n37_2 : Mem.load64 (frames.snap 52) 1048276 = some 0#64
  load64_n37_4 : Mem.load64 (frames.snap 53) 1048268 = some 382252089367#64
  load64_n37_6 : Mem.load64 (frames.snap 54) 1048260 = some 545462508896#64
  load64_n37_8 : Mem.load64 (frames.snap 55) 1048252 = some 0#64
  load64_n37_10 : Mem.load64 (frames.snap 56) 1048244 = some 0#64
  load8_lang_1047856 : Mem.load8 (frames.snap 63) 1047856 = some 101#8
  load8_lang_1047857 : Mem.load8 (frames.snap 63) 1047857 = some 110#8
  load8_lang_1047858 : Mem.load8 (frames.snap 63) 1047858 = some 0#8
  load8_lang_1047859 : Mem.load8 (frames.snap 63) 1047859 = some 0#8
  load8_lang_1047860 : Mem.load8 (frames.snap 63) 1047860 = some 0#8
  load8_lang_1047861 : Mem.load8 (frames.snap 63) 1047861 = some 0#8
  load8_lang_1047862 : Mem.load8 (frames.snap 63) 1047862 = some 0#8
  load8_lang_1047863 : Mem.load8 (frames.snap 63) 1047863 = some 0#8
  load8_lang_1047864 : Mem.load8 (frames.snap 63) 1047864 = some 255#8
  load8_lang_1047868 : Mem.load8 (frames.snap 63) 1047868 = some 85#8
  load8_lang_1047869 : Mem.load8 (frames.snap 63) 1047869 = some 83#8
  load8_lang_1047870 : Mem.load8 (frames.snap 63) 1047870 = some 0#8
  load8_lang_1047871 : Mem.load8 (frames.snap 63) 1047871 = some 0#8
  load32_lang_1047872 : Mem.load32 (frames.snap 63) 1047872 = some 0#32
  load8_lang_1047928 : Mem.load8 (frames.snap 63) 1047928 = some 101#8
  load8_lang_1047929 : Mem.load8 (frames.snap 63) 1047929 = some 110#8
  load8_lang_1047930 : Mem.load8 (frames.snap 63) 1047930 = some 0#8
  load8_lang_1047931 : Mem.load8 (frames.snap 63) 1047931 = some 0#8
  load8_lang_1047932 : Mem.load8 (frames.snap 63) 1047932 = some 0#8
  load8_lang_1047933 : Mem.load8 (frames.snap 63) 1047933 = some 0#8
  load8_lang_1047934 : Mem.load8 (frames.snap 63) 1047934 = some 0#8
  load8_lang_1047935 : Mem.load8 (frames.snap 63) 1047935 = some 0#8
  load8_lang_1047936 : Mem.load8 (frames.snap 63) 1047936 = some 255#8
  load8_lang_1047940 : Mem.load8 (frames.snap 63) 1047940 = some 85#8
  load8_lang_1047941 : Mem.load8 (frames.snap 63) 1047941 = some 83#8
  load8_lang_1047942 : Mem.load8 (frames.snap 63) 1047942 = some 0#8
  load8_lang_1047943 : Mem.load8 (frames.snap 63) 1047943 = some 0#8
  load32_lang_1047944 : Mem.load32 (frames.snap 63) 1047944 = some 0#32
  load32_n41_0 : Mem.load32 (frames.snap 76) 1623456 = some 0#32
  load32_n41_2 : Mem.load32 (frames.snap 77) 1623460 = some 4294967295#32
  load32_n43_29 : Mem.load32 (frames.snap 93) 1047944 = some 0#32
  load32_n46_0 : Mem.load32 (frames.snap 93) 1623952 = some 0#32
  load32_n49_0 : Mem.load32 (frames.snap 93) 1047804 = some 3#32
  load32_n49_1 : Mem.load32 (frames.snap 93) 1047800 = some 1624688#32
  layout94 : CatLocaleAlloc.Layout49 (frames.snap 94)
  loadVictimSize : Mem.load32 (frames.snap 94) 1624168 = some 16#32
  loadVictim : Mem.load32 (frames.snap 94) 1624180 = some 1658984#32
  loadNext : Mem.load32 (frames.snap 94) 1659004 = some 50#32
  load32_n52_0 : Mem.load32 (frames.snap 96) 1623652 = some 4294967295#32
  load32_n56_5 : Mem.load32 (frames.snap 101) 1047872 = some 0#32
  layout101 : CatLocaleDrop.Layout (frames.snap 101)
  post : CatLocaleDrop.result (frames.snap 101) = mem

variable {σ : Type} {host : Host σ} {fuel : Nat} {found mem : Mem} {w w' : World σ}


abbrev Inputs.snap (h : Inputs host fuel found mem w w') := h.frames.snap

private theorem enough (h : Inputs host fuel found mem w w') (i a : Nat) (small : a ≤ 1638400) :
    a ≤ (h.snap i).size := Nat.le_trans small (h.frames.timeline i).fit

private theorem Inputs.store32_n0_0 (h : Inputs host fuel found mem w w') :
    Mem.store32 found 1047804 3#32 = some (h.snap 1) :=
  Mem.store32_eq_some (Nat.le_trans (by decide : 1047804+4 ≤ 1638400) h.frames.fit)

private theorem Inputs.store32_n0_1 (h : Inputs host fuel found mem w w') :
    Mem.store32 (h.snap 1) 1047800 1624688#32 = some (h.snap 2) :=
  Mem.store32_eq_some (enough h 1 (1047800+4) (by decide))

private theorem Inputs.store32_n0_3 (h : Inputs host fuel found mem w w') :
    Mem.store32 (h.snap 2) 1623952 1#32 = some (h.snap 3) :=
  Mem.store32_eq_some (enough h 2 (1623952+4) (by decide))

private theorem Inputs.store32_n2_0 (h : Inputs host fuel found mem w w') :
    Mem.store32 (h.snap 3) 1623952 0#32 = some (h.snap 4) :=
  Mem.store32_eq_some (enough h 3 (1623952+4) (by decide))

private theorem Inputs.store64_n4_1 (h : Inputs host fuel found mem w w') :
    Mem.store64 (h.snap 4) 1047928 4777962138238978#64 = some (h.snap 5) :=
  Mem.store64_eq_some (enough h 4 (1047928+8) (by decide))

private theorem Inputs.store64_n4_2 (h : Inputs host fuel found mem w w') :
    Mem.store64 (h.snap 5) 1048048 17180917112#64 = some (h.snap 6) :=
  Mem.store64_eq_some (enough h 5 (1048048+8) (by decide))

private theorem Inputs.store32_n6_0 (h : Inputs host fuel found mem w w') :
    Mem.store32 (h.snap 7) 1047808 7#32 = some (h.snap 8) :=
  Mem.store32_eq_some (enough h 7 (1047808+4) (by decide))

private theorem Inputs.store64_n6_2 (h : Inputs host fuel found mem w w') :
    Mem.store64 (h.snap 8) 1047812 6978462862540924#64 = some (h.snap 9) :=
  Mem.store64_eq_some (enough h 8 (1047812+8) (by decide))

private theorem Inputs.store32_n6_4 (h : Inputs host fuel found mem w w') :
    Mem.store32 (h.snap 9) 1047820 71#32 = some (h.snap 10) :=
  Mem.store32_eq_some (enough h 9 (1047820+4) (by decide))

private theorem Inputs.store8_n13_2 (h : Inputs host fuel found mem w w') :
    Mem.store8 (h.snap 12) 1624708 83#8 = some (h.snap 13) :=
  Mem.store8_eq_some (enough h 12 (1624708+1) (by decide))

private theorem Inputs.store32_n13_4 (h : Inputs host fuel found mem w w') :
    Mem.store32 (h.snap 13) 1624704 1429040741#32 = some (h.snap 14) :=
  Mem.store32_eq_some (enough h 13 (1624704+4) (by decide))

private theorem Inputs.store16_n17_0 (h : Inputs host fuel found mem w w') :
    Mem.store16 (h.snap 14) 1048228 1#16 = some (h.snap 15) :=
  Mem.store16_eq_some (enough h 14 (1048228+2) (by decide))

private theorem Inputs.store32_n17_1 (h : Inputs host fuel found mem w w') :
    Mem.store32 (h.snap 15) 1048224 5#32 = some (h.snap 16) :=
  Mem.store32_eq_some (enough h 15 (1048224+4) (by decide))

private theorem Inputs.store32_n17_2 (h : Inputs host fuel found mem w w') :
    Mem.store32 (h.snap 16) 1048220 0#32 = some (h.snap 17) :=
  Mem.store32_eq_some (enough h 16 (1048220+4) (by decide))

private theorem Inputs.store8_n17_3 (h : Inputs host fuel found mem w w') :
    Mem.store8 (h.snap 17) 1048216 1#8 = some (h.snap 18) :=
  Mem.store8_eq_some (enough h 17 (1048216+1) (by decide))

private theorem Inputs.store32_n17_4 (h : Inputs host fuel found mem w w') :
    Mem.store32 (h.snap 18) 1048212 46#32 = some (h.snap 19) :=
  Mem.store32_eq_some (enough h 18 (1048212+4) (by decide))

private theorem Inputs.store32_n17_5 (h : Inputs host fuel found mem w w') :
    Mem.store32 (h.snap 19) 1048208 5#32 = some (h.snap 20) :=
  Mem.store32_eq_some (enough h 19 (1048208+4) (by decide))

private theorem Inputs.store32_n17_6 (h : Inputs host fuel found mem w w') :
    Mem.store32 (h.snap 20) 1048204 0#32 = some (h.snap 21) :=
  Mem.store32_eq_some (enough h 20 (1048204+4) (by decide))

private theorem Inputs.store32_n17_7 (h : Inputs host fuel found mem w w') :
    Mem.store32 (h.snap 21) 1048200 5#32 = some (h.snap 22) :=
  Mem.store32_eq_some (enough h 21 (1048200+4) (by decide))

private theorem Inputs.store32_n17_8 (h : Inputs host fuel found mem w w') :
    Mem.store32 (h.snap 22) 1048196 1624704#32 = some (h.snap 23) :=
  Mem.store32_eq_some (enough h 22 (1048196+4) (by decide))

private theorem Inputs.store32_n17_9 (h : Inputs host fuel found mem w w') :
    Mem.store32 (h.snap 23) 1048192 46#32 = some (h.snap 24) :=
  Mem.store32_eq_some (enough h 23 (1048192+4) (by decide))

private theorem Inputs.copy_n28_0 (h : Inputs host fuel found mem w w') :
    Mem.copy (h.snap 26) 1624928 1624704 5 = some (h.snap 27) :=
  Mem.copy_eq_some (enough h 26 (1624704+5) (by decide)) (enough h 26 (1624928+5) (by decide))

private theorem Inputs.store32_n27_0 (h : Inputs host fuel found mem w w') :
    Mem.store32 (h.snap 27) 1048056 5#32 = some (h.snap 28) :=
  Mem.store32_eq_some (enough h 27 (1048056+4) (by decide))

private theorem Inputs.store32_n27_1 (h : Inputs host fuel found mem w w') :
    Mem.store32 (h.snap 28) 1048052 1624928#32 = some (h.snap 29) :=
  Mem.store32_eq_some (enough h 28 (1048052+4) (by decide))

private theorem Inputs.store32_n27_2 (h : Inputs host fuel found mem w w') :
    Mem.store32 (h.snap 29) 1048048 5#32 = some (h.snap 30) :=
  Mem.store32_eq_some (enough h 29 (1048048+4) (by decide))

private theorem Inputs.store64_n30_1 (h : Inputs host fuel found mem w w') :
    Mem.store64 (h.snap 32) 1047900 91624537325568#64 = some (h.snap 33) :=
  Mem.store64_eq_some (enough h 32 (1047900+8) (by decide))

private theorem Inputs.store64_n30_3 (h : Inputs host fuel found mem w w') :
    Mem.store64 (h.snap 33) 1047892 91624537325823#64 = some (h.snap 34) :=
  Mem.store64_eq_some (enough h 33 (1047892+8) (by decide))

private theorem Inputs.store64_n30_5 (h : Inputs host fuel found mem w w') :
    Mem.store64 (h.snap 34) 1047884 28261#64 = some (h.snap 35) :=
  Mem.store64_eq_some (enough h 34 (1047884+8) (by decide))

private theorem Inputs.store32_n31_0 (h : Inputs host fuel found mem w w') :
    Mem.store32 (h.snap 35) 1047880 4294967295#32 = some (h.snap 36) :=
  Mem.store32_eq_some (enough h 35 (1047880+4) (by decide))

private theorem Inputs.store64_n33_1 (h : Inputs host fuel found mem w w') :
    Mem.store64 (h.snap 37) 1047872 91624537325568#64 = some (h.snap 38) :=
  Mem.store64_eq_some (enough h 37 (1047872+8) (by decide))

private theorem Inputs.store64_n33_3 (h : Inputs host fuel found mem w w') :
    Mem.store64 (h.snap 38) 1047864 91624537325823#64 = some (h.snap 39) :=
  Mem.store64_eq_some (enough h 38 (1047864+8) (by decide))

private theorem Inputs.store64_n33_5 (h : Inputs host fuel found mem w w') :
    Mem.store64 (h.snap 39) 1047856 28261#64 = some (h.snap 40) :=
  Mem.store64_eq_some (enough h 39 (1047856+8) (by decide))

private theorem Inputs.store64_n36_1 (h : Inputs host fuel found mem w w') :
    Mem.store64 (h.snap 41) 1047944 91624537325568#64 = some (h.snap 42) :=
  Mem.store64_eq_some (enough h 41 (1047944+8) (by decide))

private theorem Inputs.store64_n36_3 (h : Inputs host fuel found mem w w') :
    Mem.store64 (h.snap 42) 1047936 91624537325823#64 = some (h.snap 43) :=
  Mem.store64_eq_some (enough h 42 (1047936+8) (by decide))

private theorem Inputs.store64_n36_5 (h : Inputs host fuel found mem w w') :
    Mem.store64 (h.snap 43) 1047928 28261#64 = some (h.snap 44) :=
  Mem.store64_eq_some (enough h 43 (1047928+8) (by decide))

private theorem Inputs.store64_n36_10 (h : Inputs host fuel found mem w w') :
    Mem.store64 (h.snap 45) 1048048 4296592224#64 = some (h.snap 46) :=
  Mem.store64_eq_some (enough h 45 (1048048+8) (by decide))

private theorem Inputs.store64_n36_12 (h : Inputs host fuel found mem w w') :
    Mem.store64 (h.snap 46) 1048056 7120849618337796#64 = some (h.snap 47) :=
  Mem.store64_eq_some (enough h 46 (1048056+8) (by decide))

private theorem Inputs.store64_n36_14 (h : Inputs host fuel found mem w w') :
    Mem.store64 (h.snap 47) 1048064 121380070752258#64 = some (h.snap 48) :=
  Mem.store64_eq_some (enough h 47 (1048064+8) (by decide))

private theorem Inputs.store64_n36_16 (h : Inputs host fuel found mem w w') :
    Mem.store64 (h.snap 48) 1048072 1095216660480#64 = some (h.snap 49) :=
  Mem.store64_eq_some (enough h 48 (1048072+8) (by decide))

private theorem Inputs.store64_n36_18 (h : Inputs host fuel found mem w w') :
    Mem.store64 (h.snap 49) 1048080 21333#64 = some (h.snap 50) :=
  Mem.store64_eq_some (enough h 49 (1048080+8) (by decide))

private theorem Inputs.store64_n36_20 (h : Inputs host fuel found mem w w') :
    Mem.store64 (h.snap 50) 1048088 1047928#64 = some (h.snap 51) :=
  Mem.store64_eq_some (enough h 50 (1048088+8) (by decide))

private theorem Inputs.store32_n37_1 (h : Inputs host fuel found mem w w') :
    Mem.store32 (h.snap 51) 1048136 0#32 = some (h.snap 52) :=
  Mem.store32_eq_some (enough h 51 (1048136+4) (by decide))

private theorem Inputs.store64_n37_3 (h : Inputs host fuel found mem w w') :
    Mem.store64 (h.snap 52) 1048128 0#64 = some (h.snap 53) :=
  Mem.store64_eq_some (enough h 52 (1048128+8) (by decide))

private theorem Inputs.store64_n37_5 (h : Inputs host fuel found mem w w') :
    Mem.store64 (h.snap 53) 1048120 382252089367#64 = some (h.snap 54) :=
  Mem.store64_eq_some (enough h 53 (1048120+8) (by decide))

private theorem Inputs.store64_n37_7 (h : Inputs host fuel found mem w w') :
    Mem.store64 (h.snap 54) 1048112 545462508896#64 = some (h.snap 55) :=
  Mem.store64_eq_some (enough h 54 (1048112+8) (by decide))

private theorem Inputs.store64_n37_9 (h : Inputs host fuel found mem w w') :
    Mem.store64 (h.snap 55) 1048104 0#64 = some (h.snap 56) :=
  Mem.store64_eq_some (enough h 55 (1048104+8) (by decide))

private theorem Inputs.store64_n37_11 (h : Inputs host fuel found mem w w') :
    Mem.store64 (h.snap 56) 1048096 0#64 = some (h.snap 57) :=
  Mem.store64_eq_some (enough h 56 (1048096+8) (by decide))

private theorem Inputs.store64_n37_13 (h : Inputs host fuel found mem w w') :
    Mem.store64 (h.snap 57) 1048144 4296592224#64 = some (h.snap 58) :=
  Mem.store64_eq_some (enough h 57 (1048144+8) (by decide))

private theorem Inputs.store64_n37_15 (h : Inputs host fuel found mem w w') :
    Mem.store64 (h.snap 58) 1048152 7120849618337796#64 = some (h.snap 59) :=
  Mem.store64_eq_some (enough h 58 (1048152+8) (by decide))

private theorem Inputs.store64_n37_17 (h : Inputs host fuel found mem w w') :
    Mem.store64 (h.snap 59) 1048160 121380070752258#64 = some (h.snap 60) :=
  Mem.store64_eq_some (enough h 59 (1048160+8) (by decide))

private theorem Inputs.store64_n37_19 (h : Inputs host fuel found mem w w') :
    Mem.store64 (h.snap 60) 1048168 1095216660480#64 = some (h.snap 61) :=
  Mem.store64_eq_some (enough h 60 (1048168+8) (by decide))

private theorem Inputs.store64_n37_21 (h : Inputs host fuel found mem w w') :
    Mem.store64 (h.snap 61) 1048176 21333#64 = some (h.snap 62) :=
  Mem.store64_eq_some (enough h 61 (1048176+8) (by decide))

private theorem Inputs.store64_n37_23 (h : Inputs host fuel found mem w w') :
    Mem.store64 (h.snap 62) 1048184 1047928#64 = some (h.snap 63) :=
  Mem.store64_eq_some (enough h 62 (1048184+8) (by decide))

private theorem Inputs.store64_n39_1 (h : Inputs host fuel found mem w w') :
    Mem.store64 (h.snap 64) 1048040 1047928#64 = some (h.snap 65) :=
  Mem.store64_eq_some (enough h 64 (1048040+8) (by decide))

private theorem Inputs.store64_n39_3 (h : Inputs host fuel found mem w w') :
    Mem.store64 (h.snap 65) 1048032 21333#64 = some (h.snap 66) :=
  Mem.store64_eq_some (enough h 65 (1048032+8) (by decide))

private theorem Inputs.store64_n39_5 (h : Inputs host fuel found mem w w') :
    Mem.store64 (h.snap 66) 1048024 1095216660480#64 = some (h.snap 67) :=
  Mem.store64_eq_some (enough h 66 (1048024+8) (by decide))

private theorem Inputs.store64_n39_7 (h : Inputs host fuel found mem w w') :
    Mem.store64 (h.snap 67) 1048016 121380070752258#64 = some (h.snap 68) :=
  Mem.store64_eq_some (enough h 67 (1048016+8) (by decide))

private theorem Inputs.store64_n39_9 (h : Inputs host fuel found mem w w') :
    Mem.store64 (h.snap 68) 1048008 7120849618337796#64 = some (h.snap 69) :=
  Mem.store64_eq_some (enough h 68 (1048008+8) (by decide))

private theorem Inputs.store64_n39_11 (h : Inputs host fuel found mem w w') :
    Mem.store64 (h.snap 69) 1048000 4296592224#64 = some (h.snap 70) :=
  Mem.store64_eq_some (enough h 69 (1048000+8) (by decide))

private theorem Inputs.store64_n39_13 (h : Inputs host fuel found mem w w') :
    Mem.store64 (h.snap 70) 1047952 0#64 = some (h.snap 71) :=
  Mem.store64_eq_some (enough h 70 (1047952+8) (by decide))

private theorem Inputs.store64_n39_15 (h : Inputs host fuel found mem w w') :
    Mem.store64 (h.snap 71) 1047960 0#64 = some (h.snap 72) :=
  Mem.store64_eq_some (enough h 71 (1047960+8) (by decide))

private theorem Inputs.store64_n39_17 (h : Inputs host fuel found mem w w') :
    Mem.store64 (h.snap 72) 1047968 545462508896#64 = some (h.snap 73) :=
  Mem.store64_eq_some (enough h 72 (1047968+8) (by decide))

private theorem Inputs.store64_n39_19 (h : Inputs host fuel found mem w w') :
    Mem.store64 (h.snap 73) 1047976 382252089367#64 = some (h.snap 74) :=
  Mem.store64_eq_some (enough h 73 (1047976+8) (by decide))

private theorem Inputs.store64_n39_21 (h : Inputs host fuel found mem w w') :
    Mem.store64 (h.snap 74) 1047984 0#64 = some (h.snap 75) :=
  Mem.store64_eq_some (enough h 74 (1047984+8) (by decide))

private theorem Inputs.store32_n39_23 (h : Inputs host fuel found mem w w') :
    Mem.store32 (h.snap 75) 1047992 0#32 = some (h.snap 76) :=
  Mem.store32_eq_some (enough h 75 (1047992+4) (by decide))

private theorem Inputs.store32_n41_1 (h : Inputs host fuel found mem w w') :
    Mem.store32 (h.snap 76) 1623456 4294967295#32 = some (h.snap 77) :=
  Mem.store32_eq_some (enough h 76 (1623456+4) (by decide))

private theorem Inputs.store32_n43_0 (h : Inputs host fuel found mem w w') :
    Mem.store32 (h.snap 77) 1623460 1#32 = some (h.snap 78) :=
  Mem.store32_eq_some (enough h 77 (1623460+4) (by decide))

private theorem Inputs.store64_n43_2 (h : Inputs host fuel found mem w w') :
    Mem.store64 (h.snap 78) 1623464 4296592224#64 = some (h.snap 79) :=
  Mem.store64_eq_some (enough h 78 (1623464+8) (by decide))

private theorem Inputs.store64_n43_4 (h : Inputs host fuel found mem w w') :
    Mem.store64 (h.snap 79) 1623472 7120849618337796#64 = some (h.snap 80) :=
  Mem.store64_eq_some (enough h 79 (1623472+8) (by decide))

private theorem Inputs.store64_n43_6 (h : Inputs host fuel found mem w w') :
    Mem.store64 (h.snap 80) 1623480 121380070752258#64 = some (h.snap 81) :=
  Mem.store64_eq_some (enough h 80 (1623480+8) (by decide))

private theorem Inputs.store64_n43_8 (h : Inputs host fuel found mem w w') :
    Mem.store64 (h.snap 81) 1623488 1095216660480#64 = some (h.snap 82) :=
  Mem.store64_eq_some (enough h 81 (1623488+8) (by decide))

private theorem Inputs.store64_n43_10 (h : Inputs host fuel found mem w w') :
    Mem.store64 (h.snap 82) 1623496 21333#64 = some (h.snap 83) :=
  Mem.store64_eq_some (enough h 82 (1623496+8) (by decide))

private theorem Inputs.store64_n43_12 (h : Inputs host fuel found mem w w') :
    Mem.store64 (h.snap 83) 1623504 1047928#64 = some (h.snap 84) :=
  Mem.store64_eq_some (enough h 83 (1623504+8) (by decide))

private theorem Inputs.store64_n43_14 (h : Inputs host fuel found mem w w') :
    Mem.store64 (h.snap 84) 1623512 0#64 = some (h.snap 85) :=
  Mem.store64_eq_some (enough h 84 (1623512+8) (by decide))

private theorem Inputs.store64_n43_16 (h : Inputs host fuel found mem w w') :
    Mem.store64 (h.snap 85) 1623520 0#64 = some (h.snap 86) :=
  Mem.store64_eq_some (enough h 85 (1623520+8) (by decide))

private theorem Inputs.store64_n43_18 (h : Inputs host fuel found mem w w') :
    Mem.store64 (h.snap 86) 1623528 545462508896#64 = some (h.snap 87) :=
  Mem.store64_eq_some (enough h 86 (1623528+8) (by decide))

private theorem Inputs.store64_n43_20 (h : Inputs host fuel found mem w w') :
    Mem.store64 (h.snap 87) 1623536 382252089367#64 = some (h.snap 88) :=
  Mem.store64_eq_some (enough h 87 (1623536+8) (by decide))

private theorem Inputs.store64_n43_22 (h : Inputs host fuel found mem w w') :
    Mem.store64 (h.snap 88) 1623544 0#64 = some (h.snap 89) :=
  Mem.store64_eq_some (enough h 88 (1623544+8) (by decide))

private theorem Inputs.store32_n43_24 (h : Inputs host fuel found mem w w') :
    Mem.store32 (h.snap 89) 1623552 0#32 = some (h.snap 90) :=
  Mem.store32_eq_some (enough h 89 (1623552+4) (by decide))

private theorem Inputs.store32_n43_25 (h : Inputs host fuel found mem w w') :
    Mem.store32 (h.snap 90) 1623556 4294967295#32 = some (h.snap 91) :=
  Mem.store32_eq_some (enough h 90 (1623556+4) (by decide))

private theorem Inputs.copy_n43_26 (h : Inputs host fuel found mem w w') :
    Mem.copy (h.snap 91) 1623560 1048288 92 = some (h.snap 92) :=
  Mem.copy_eq_some (enough h 91 (1048288+92) (by decide)) (enough h 91 (1623560+92) (by decide))

private theorem Inputs.store32_n43_28 (h : Inputs host fuel found mem w w') :
    Mem.store32 (h.snap 92) 1623456 0#32 = some (h.snap 93) :=
  Mem.store32_eq_some (enough h 92 (1623456+4) (by decide))

private theorem Inputs.store32_n49_2 (h : Inputs host fuel found mem w w') :
    Mem.store32 (h.snap 93) 1623952 4294967295#32 = some (h.snap 94) :=
  Mem.store32_eq_some (enough h 93 (1623952+4) (by decide))

private theorem Inputs.copy_n53_0 (h : Inputs host fuel found mem w w') :
    Mem.copy (h.snap 95) 1624704 1624688 3 = some (h.snap 96) :=
  Mem.copy_eq_some (enough h 95 (1624688+3) (by decide)) (enough h 95 (1624704+3) (by decide))

private theorem Inputs.store32_n56_0 (h : Inputs host fuel found mem w w') :
    Mem.store32 (h.snap 96) 1623956 1624704#32 = some (h.snap 97) :=
  Mem.store32_eq_some (enough h 96 (1623956+4) (by decide))

private theorem Inputs.store32_n56_1 (h : Inputs host fuel found mem w w') :
    Mem.store32 (h.snap 97) 1623652 3#32 = some (h.snap 98) :=
  Mem.store32_eq_some (enough h 97 (1623652+4) (by decide))

private theorem Inputs.store32_n56_2 (h : Inputs host fuel found mem w w') :
    Mem.store32 (h.snap 98) 1623960 3#32 = some (h.snap 99) :=
  Mem.store32_eq_some (enough h 98 (1623960+4) (by decide))

private theorem Inputs.store32_n56_3 (h : Inputs host fuel found mem w w') :
    Mem.store32 (h.snap 99) 1048432 4294967295#32 = some (h.snap 100) :=
  Mem.store32_eq_some (enough h 99 (1048432+4) (by decide))

private theorem Inputs.store32_n56_4 (h : Inputs host fuel found mem w w') :
    Mem.store32 (h.snap 100) 1623952 0#32 = some (h.snap 101) :=
  Mem.store32_eq_some (enough h 100 (1623952+4) (by decide))

private theorem Inputs.f813_n13_0 (h : Inputs host fuel found mem w w') :
    f813 host (fuel+11) (h.snap 11) w' 1047792#32 0#32 5#32 =
    .ok [.i32 1624704#32] ⟨h.snap 12, [.i32 1047792#32, .i32 0#32], w'⟩ := by
  exact CatLocaleAlloc.alloc13 host fuel (h.snap 11) w' h.layout11

private theorem Inputs.f86_n17_10 (h : Inputs host fuel found mem w w') :
    f86 host (fuel+11) (h.snap 24) w' 1047792#32 0#32 1048048#32 1048192#32 =
    .ok [] ⟨h.snap 25, [.i32 1047792#32, .i32 0#32], w'⟩ := by
  exact CatLocaleSearch.search_eq host fuel (h.snap 24) w' (CatLocaleSearch.prepared_layout (h.snap 12) (h.frames.timeline 12).fit)

/-- The short search accesses the string and stack. It leaves the heap
    headers of the first allocation untouched until the second allocation. -/
private theorem Inputs.layout25 (h : Inputs host fuel found mem w w') :
    CatLocaleAlloc.Layout26 (h.snap 25) := by
  have state : h.snap 25 = CatLocaleSearch.after
      (CatLocaleSearch.prepared (CatLocaleAlloc.after13 (h.snap 11))) := by kernel_rfl
  have fit := enough h 11 1638400 (by decide)
  refine ⟨enough h 25 1624944 (by decide), ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp (disch := decide) only [state, CatLocaleSearch.after, CatLocaleSearch.prepared,
    CatLocaleAlloc.after13, Mem.load32_eq_some_iff, Mem.size_write32, Mem.size_write16, Mem.size_write8,
    Mem.read32_write32_disjoint, Mem.read32_write16_disjoint, Mem.read32_write8_disjoint]
  all_goals refine ⟨by omega, ?_⟩
  · exact (Mem.load32_eq_some_iff.mp h.layout11.top).2
  · exact (Mem.load32_eq_some_iff.mp h.layout11.bitmap).2
  · exact (Mem.load32_eq_some_iff.mp h.loadTree).2
  · rw [Mem.read32_write32_same (by simp only [Mem.size_write32]; omega)]
  · exact (Mem.load32_eq_some_iff.mp h.loadCapacity).2

/-- The first allocation supplies both 16-byte chunk headers. The second
    allocation, string copy and descriptor stores leave those words alone. -/
private theorem Inputs.layout30 (h : Inputs host fuel found mem w w') :
    CatLocaleFree.First (h.snap 30) := by
  have s25 : h.snap 25 = CatLocaleSearch.after
      (CatLocaleSearch.prepared (CatLocaleAlloc.after13 (h.snap 11))) := by kernel_rfl
  have s26 : h.snap 26 = CatLocaleAlloc.after26 (h.snap 25) := by kernel_rfl
  have s27 : h.snap 27 = (h.snap 26).copied 1624928 1624704 5 := by kernel_rfl
  have s30 : h.snap 30 =
      (((h.snap 27).write32 1048056 5#32).write32 1048052 1624928#32).write32 1048048 5#32 :=
    by kernel_rfl
  have preserved (a : Nat) (small : a+4 ≤ 1624928) :
      (h.snap 27).read32 a = (h.snap 26).read32 a := by
    apply Mem.read32_congr
    intro i hi
    have fit := enough h 26 1638400 (by decide)
    rw [s27, Mem.byte_copied _ _ _ _ _ (by omega) (by omega), ite_eq_right (by omega)]
  have fit := enough h 11 1638400 (by decide)
  have last := enough h 30 1638400 (by decide)
  constructor
  all_goals rw [Mem.load32_eq_some (by omega)]
  all_goals simp (disch := decide) only [s30, preserved, s26, CatLocaleAlloc.after26,
    s25, CatLocaleSearch.after, CatLocaleSearch.prepared, CatLocaleAlloc.after13,
    Mem.read32_write32_disjoint, Mem.read32_write16_disjoint, Mem.read32_write8_disjoint]
  · rw [Mem.read32_write32_same (by omega)]
  · rw [Mem.read32_write32_same (by simp only [Mem.size_write32]; omega)]
  · exact congrArg some (Mem.load32_eq_some_iff.mp h.layout11.bitmap).2

private theorem Inputs.f813_n26_0 (h : Inputs host fuel found mem w w') :
    f813 host (fuel+11) (h.snap 25) w' 1047792#32 0#32 5#32 =
    .ok [.i32 1624928#32] ⟨h.snap 26, [.i32 1047792#32, .i32 0#32], w'⟩ := by
  exact CatLocaleAlloc.alloc26 host fuel (h.snap 25) w' h.layout25

private theorem Inputs.f816_n27_3 (h : Inputs host fuel found mem w w') :
    f816 host (fuel+11) (h.snap 30) w' 1047792#32 0#32 1624704#32 =
    .ok [] ⟨h.snap 31, [.i32 1047792#32, .i32 0#32], w'⟩ := by
  exact CatLocaleFree.callFirst host fuel (h.snap 30) w' h.layout30

private theorem Inputs.f816_n31_2 (h : Inputs host fuel found mem w w') :
    f816 host (fuel+11) (h.snap 36) w' 1047792#32 0#32 1624928#32 =
    .ok [] ⟨h.snap 37, [.i32 1047792#32, .i32 0#32], w'⟩ := by
  exact CatLocaleFree.callSecond host fuel (h.snap 36) w' h.layout36

private theorem Inputs.f813_n49_3 (h : Inputs host fuel found mem w w') :
    f813 host (fuel+11) (h.snap 94) w' 1047792#32 0#32 3#32 =
    .ok [.i32 1624704#32] ⟨h.snap 95, [.i32 1047792#32, .i32 0#32], w'⟩ := by
  exact CatLocaleAlloc.alloc49 host fuel (h.snap 94) w' h.layout94

private theorem Inputs.f637_n59_0 (h : Inputs host fuel found mem w w') :
    f637 host (fuel+11) (h.snap 101) w' 1047792#32 0#32 1047808#32 =
    .ok [] ⟨mem, [.i32 1047792#32, .i32 0#32], w'⟩ := by
  have call := CatLocaleDrop.drop host fuel (h.frames.snap 101) w' h.layout101
  rw [h.post] at call
  exact call

private theorem Inputs.load32_n17_11 (h : Inputs host fuel found mem w w') :
    Mem.load32 (h.snap 25) 1048048 = some 0#32 :=
  (CatLocaleSearch.post (h.snap 12) (h.frames.timeline 12).fit).1

private theorem Inputs.load8_n19_0 (h : Inputs host fuel found mem w w') :
    Mem.load8 (h.snap 25) 1048229 = some 0#8 :=
  (CatLocaleSearch.post (h.snap 12) (h.frames.timeline 12).fit).2.1

private theorem Inputs.load8_n19_1 (h : Inputs host fuel found mem w w') :
    Mem.load8 (h.snap 25) 1048228 = some 1#8 :=
  (CatLocaleSearch.post (h.snap 12) (h.frames.timeline 12).fit).2.2.1

private theorem Inputs.load32_n19_2 (h : Inputs host fuel found mem w w') :
    Mem.load32 (h.snap 25) 1048224 = some 5#32 :=
  (CatLocaleSearch.post (h.snap 12) (h.frames.timeline 12).fit).2.2.2.1

private theorem Inputs.load32_n19_3 (h : Inputs host fuel found mem w w') :
    Mem.load32 (h.snap 25) 1048220 = some 0#32 :=
  (CatLocaleSearch.post (h.snap 12) (h.frames.timeline 12).fit).2.2.2.2.1

private theorem Inputs.load32_n23_0 (h : Inputs host fuel found mem w w') :
    Mem.load32 (h.snap 25) 1048196 = some 1624704#32 :=
  (CatLocaleSearch.post (h.snap 12) (h.frames.timeline 12).fit).2.2.2.2.2

private theorem Inputs.load64_n33_0 (h : Inputs host fuel found mem w w') :
    Mem.load64 (h.snap 37) 1047900 = some 91624537325568#64 :=
  (CatLocaleFree.parsedLanguage (h.snap 32) (h.frames.timeline 32).fit).1

private theorem Inputs.load64_n33_2 (h : Inputs host fuel found mem w w') :
    Mem.load64 (h.snap 38) 1047892 = some 91624537325823#64 :=
  (CatLocaleFree.parsedLanguage (h.snap 32) (h.frames.timeline 32).fit).2.1

private theorem Inputs.load64_n33_4 (h : Inputs host fuel found mem w w') :
    Mem.load64 (h.snap 39) 1047884 = some 28261#64 :=
  (CatLocaleFree.parsedLanguage (h.snap 32) (h.frames.timeline 32).fit).2.2

/-- The final status store is preserved by the actual error-string deallocation. -/
theorem sentinel (h : Inputs host fuel found mem w w') :
    mem.load32 1048432 = some 4294967295#32 := by
  rw [← h.post]
  apply CatLocaleDrop.sentinel
  have earlier : h.frames.snap 101 =
      ((h.frames.snap 99).write32 1048432 4294967295#32).write32 1623952 0#32 := by kernel_rfl
  have fit : 1638400 ≤ (h.frames.snap 99).size := (h.frames.timeline 99).fit
  rw [earlier, Mem.load32_eq_some (by simp only [Mem.size_write32]; omega),
    Mem.read32_write32_disjoint (by decide), Mem.read32_write32_same (by omega)]

#print axioms sentinel

/-- Only three additional heap words are needed before the last allocation.
    The top was read by the allocator and the destructor sets the bitmap. -/
theorem dispatchLayout (h : Inputs host fuel found mem w w') :
    CatDispatchAllocation.Layout mem := by
  have last : h.snap 101 =
      (((((h.snap 96).write32 1623956 1624704#32).write32 1623652 3#32).write32
        1623960 3#32).write32 1048432 4294967295#32).write32 1623952 0#32 := by kernel_rfl
  have copy : h.snap 96 = (h.snap 95).copied 1624704 1624688 3 := by kernel_rfl
  have before : h.snap 95 = CatLocaleAlloc.after49 (h.snap 94) := by kernel_rfl
  have bound : 1659004 + 4 ≤ (h.snap 94).size := (Mem.load32_eq_some_iff.mp h.loadNext).1
  have fit : 1659008 ≤ (h.snap 95).size := by rw [before, CatLocaleAlloc.size49]; exact bound
  have copiedSize : (h.snap 96).size = (h.snap 95).size := by
    rw [copy, Mem.size_copied _ _ _ _ (by omega) (by omega)]
  have preserved (a : Nat) (disj : a+4 ≤ 1624704 ∨ 1624707 ≤ a) :
      (h.snap 96).read32 a = (h.snap 95).read32 a := by
    apply Mem.read32_congr
    intro i hi
    rw [copy, Mem.byte_copied _ _ _ _ _ (by omega) (by omega), ite_eq_right (by omega)]
  have out : mem = CatLocaleDrop.result (h.snap 101) := h.post.symm
  have enoughMem : 1659008 ≤ (h.snap 101).size := by
    rw [last]
    simp only [Mem.size_write32, copiedSize]
    exact fit
  have large : 1659008 ≤ mem.size := by
    simp only [out, CatLocaleDrop.result, CatLocaleDrop.release, CatHeapTrace.Trace.effect, Mem.size_write32]
    exact enoughMem
  refine ⟨large, ?_, ?_, ?_, ?_, ?_⟩
  all_goals rw [Mem.load32_eq_some (by omega), out]
  all_goals simp (disch := decide) only [CatLocaleDrop.result, CatLocaleDrop.release,
    CatHeapTrace.Trace.effect, Mem.read32_write32_disjoint]
  · simp (disch := decide) only [last, Mem.read32_write32_disjoint, preserved, before,
      CatLocaleAlloc.after49, (Mem.load32_eq_some_iff.mp h.layout94.top).2]
  · rw [Mem.read32_write32_same (by simp only [Mem.size_write32]; omega)]
  all_goals simp (disch := decide) only [last, Mem.read32_write32_disjoint, preserved, before,
    CatLocaleAlloc.after49, (Mem.load32_eq_some_iff.mp h.loadVictimSize).2,
    (Mem.load32_eq_some_iff.mp h.loadVictim).2, (Mem.load32_eq_some_iff.mp h.loadNext).2]

#print axioms dispatchLayout

theorem step0 (h : Inputs host fuel found mem w w') (start : Initial found) :
    f105.n0 host (fuel+11) found w 1048384#32 0#32 1048432#32 1624688#32
      3#32 0#32 0#32 0#32 0#64 0#64 0#32 0#32 0#32 =
    f105.n2 host (fuel+11) (h.snap 3) w 1047792#32 0#32 1048432#32 1624688#32
      3#32 1047792#32 0#32 0#32 0#64 0#64 0#32 0#32 0#32 := by
  followLocale @f105.n0.eq, h.store32_n0_0, h.store32_n0_1, (start.firstReads h.frames).load32_n0_2,
    h.store32_n0_3, (start.firstReads h.frames).load32_n0_4

theorem step2 (h : Inputs host fuel found mem w w') :
    f105.n2 host (fuel+11) (h.snap 3) w 1047792#32 0#32 1048432#32 1624688#32
      3#32 1047792#32 0#32 0#32 0#64 0#64 0#32 0#32 0#32 =
    f105.n4 host (fuel+11) (h.snap 4) w 1047792#32 0#32 1048432#32 1624688#32
      3#32 1047792#32 0#32 0#32 0#64 0#64 0#32 0#32 0#32 := by
  followLocale @f105.n2.eq, h.store32_n2_0

theorem step4 (h : Inputs host fuel found mem w w') (start : Initial found) :
    f105.n4 host (fuel+11) (h.snap 4) w 1047792#32 0#32 1048432#32 1624688#32
      3#32 1047792#32 0#32 0#32 0#64 0#64 0#32 0#32 0#32 =
    f105.n6 host (fuel+11) (h.snap 7) w 1047792#32 0#32 1048432#32 1624688#32
      3#32 1047792#32 0#32 0#32 0#64 0#64 0#32 0#32 0#32 := by
  followLocale @f105.n4.eq, (start.firstReads h.frames).load64_n4_0, h.store64_n4_1, h.store64_n4_2,
    h.f43_n4_3, h.load8_n4_4

theorem step6 (h : Inputs host fuel found mem w w') :
    f105.n6 host (fuel+11) (h.snap 7) w 1047792#32 0#32 1048432#32 1624688#32
      3#32 1047792#32 0#32 0#32 0#64 0#64 0#32 0#32 0#32 =
    f105.n9 host (fuel+11) (h.snap 10) w 1047792#32 0#32 1048432#32 1624688#32
      3#32 1047792#32 0#32 0#32 0#64 0#64 0#32 0#32 0#32 := by
  followLocale @f105.n6.eq, h.store32_n6_0, h.load64_n6_1, h.store64_n6_2,
    h.load32_n6_3, h.store32_n6_4, h.load32_n6_5, h.load32_n6_6

theorem step9 (h : Inputs host fuel found mem w w') :
    f105.n9 host (fuel+11) (h.snap 10) w 1047792#32 0#32 1048432#32 1624688#32
      3#32 1047792#32 0#32 0#32 0#64 0#64 0#32 0#32 0#32 =
    f105.n13 host (fuel+11) (h.snap 11) w' 1047792#32 0#32 1048432#32 4294967295#32
      3#32 1047792#32 0#32 0#32 0#64 0#64 0#32 0#32 0#32 := by
  followLocale @f105.n9.eq, h.f147_n9_0, h.load32_n9_1

theorem step13 (h : Inputs host fuel found mem w w') :
    f105.n13 host (fuel+11) (h.snap 11) w' 1047792#32 0#32 1048432#32 4294967295#32
      3#32 1047792#32 0#32 0#32 0#64 0#64 0#32 0#32 0#32 =
    f105.n17 host (fuel+11) (h.snap 14) w' 1047792#32 0#32 1048432#32 4294967295#32
      5#32 1047792#32 1624704#32 0#32 0#64 0#64 0#32 0#32 0#32 := by
  followLocale @f105.n13.eq, h.f813_n13_0, h.load8_n13_1, h.store8_n13_2,
    h.load32_n13_3, h.store32_n13_4

theorem step17 (h : Inputs host fuel found mem w w') :
    f105.n17 host (fuel+11) (h.snap 14) w' 1047792#32 0#32 1048432#32 4294967295#32
      5#32 1047792#32 1624704#32 0#32 0#64 0#64 0#32 0#32 0#32 =
    f105.n19 host (fuel+11) (h.snap 25) w' 1047792#32 0#32 1048432#32 4294967295#32
      5#32 1047792#32 1624704#32 0#32 0#64 0#64 0#32 0#32 0#32 := by
  followLocale @f105.n17.eq, h.store16_n17_0, h.store32_n17_1, h.store32_n17_2,
    h.store8_n17_3, h.store32_n17_4, h.store32_n17_5, h.store32_n17_6,
    h.store32_n17_7, h.store32_n17_8, h.store32_n17_9, h.f86_n17_10,
    h.load32_n17_11

theorem step19 (h : Inputs host fuel found mem w w') :
    f105.n19 host (fuel+11) (h.snap 25) w' 1047792#32 0#32 1048432#32 4294967295#32
      5#32 1047792#32 1624704#32 0#32 0#64 0#64 0#32 0#32 0#32 =
    f105.n23 host (fuel+11) (h.snap 25) w' 1047792#32 0#32 1048432#32 4294967295#32
      0#32 1047792#32 1624704#32 0#32 0#64 0#64 5#32 0#32 0#32 := by
  followLocale @f105.n19.eq, h.load8_n19_0, h.load8_n19_1, h.load32_n19_2,
    h.load32_n19_3

theorem step23 (h : Inputs host fuel found mem w w') :
    f105.n23 host (fuel+11) (h.snap 25) w' 1047792#32 0#32 1048432#32 4294967295#32
      0#32 1047792#32 1624704#32 0#32 0#64 0#64 5#32 0#32 0#32 =
    f105.n20 host (fuel+11) (h.snap 25) w' 1047792#32 0#32 1048432#32 1624704#32
      5#32 1047792#32 1624704#32 0#32 0#64 0#64 5#32 0#32 0#32 := by
  followLocale @f105.n23.eq, h.load32_n23_0

theorem step20 (h : Inputs host fuel found mem w w') :
    f105.n20 host (fuel+11) (h.snap 25) w' 1047792#32 0#32 1048432#32 1624704#32
      5#32 1047792#32 1624704#32 0#32 0#64 0#64 5#32 0#32 0#32 =
    f105.n26 host (fuel+11) (h.snap 25) w' 1047792#32 0#32 1048432#32 1624704#32
      5#32 1047792#32 1624704#32 0#32 0#64 0#64 1624704#32 0#32 0#32 := by
  followLocale @f105.n20.eq

theorem step26 (h : Inputs host fuel found mem w w') :
    f105.n26 host (fuel+11) (h.snap 25) w' 1047792#32 0#32 1048432#32 1624704#32
      5#32 1047792#32 1624704#32 0#32 0#64 0#64 1624704#32 0#32 0#32 =
    f105.n28 host (fuel+11) (h.snap 26) w' 1047792#32 0#32 1048432#32 1624928#32
      5#32 1047792#32 1624704#32 0#32 0#64 0#64 1624704#32 0#32 0#32 := by
  followLocale @f105.n26.eq, h.f813_n26_0

theorem step28 (h : Inputs host fuel found mem w w') :
    f105.n28 host (fuel+11) (h.snap 26) w' 1047792#32 0#32 1048432#32 1624928#32
      5#32 1047792#32 1624704#32 0#32 0#64 0#64 1624704#32 0#32 0#32 =
    f105.n27 host (fuel+11) (h.snap 27) w' 1047792#32 0#32 1048432#32 1624928#32
      5#32 1047792#32 1624704#32 0#32 0#64 0#64 1624704#32 0#32 0#32 := by
  followLocale @f105.n28.eq, h.copy_n28_0

theorem step27 (h : Inputs host fuel found mem w w') :
    f105.n27 host (fuel+11) (h.snap 27) w' 1047792#32 0#32 1048432#32 1624928#32
      5#32 1047792#32 1624704#32 0#32 0#64 0#64 1624704#32 0#32 0#32 =
    f105.n29 host (fuel+11) (h.snap 31) w' 1047792#32 0#32 1048432#32 1624928#32
      5#32 1047792#32 1624704#32 0#32 0#64 0#64 1624704#32 0#32 0#32 := by
  followLocale @f105.n27.eq, h.store32_n27_0, h.store32_n27_1, h.store32_n27_2,
    h.f816_n27_3

theorem step29 (h : Inputs host fuel found mem w w') :
    f105.n29 host (fuel+11) (h.snap 31) w' 1047792#32 0#32 1048432#32 1624928#32
      5#32 1047792#32 1624704#32 0#32 0#64 0#64 1624704#32 0#32 0#32 =
    f105.n30 host (fuel+11) (h.snap 32) w' 1047792#32 0#32 1048432#32 1624928#32
      5#32 1047792#32 101#32 0#32 0#64 0#64 1624704#32 0#32 0#32 := by
  followLocale @f105.n29.eq, h.f455_n29_0, h.load8_n29_1

theorem step30 (h : Inputs host fuel found mem w w') :
    f105.n30 host (fuel+11) (h.snap 32) w' 1047792#32 0#32 1048432#32 1624928#32
      5#32 1047792#32 101#32 0#32 0#64 0#64 1624704#32 0#32 0#32 =
    f105.n31 host (fuel+11) (h.snap 35) w' 1047792#32 0#32 1048432#32 4294967295#32
      5#32 1047792#32 101#32 0#32 0#64 0#64 1624704#32 0#32 0#32 := by
  followLocale @f105.n30.eq, h.load64_n30_0, h.store64_n30_1, h.load64_n30_2,
    h.store64_n30_3, h.load64_n30_4, h.store64_n30_5

theorem step31 (h : Inputs host fuel found mem w w') :
    f105.n31 host (fuel+11) (h.snap 35) w' 1047792#32 0#32 1048432#32 4294967295#32
      5#32 1047792#32 101#32 0#32 0#64 0#64 1624704#32 0#32 0#32 =
    f105.n32 host (fuel+11) (h.snap 37) w' 1047792#32 0#32 1048432#32 4294967295#32
      5#32 1047792#32 101#32 0#32 0#64 0#64 1624704#32 0#32 0#32 := by
  followLocale @f105.n31.eq, h.store32_n31_0, h.load32_n31_1, h.f816_n31_2

theorem step32 (h : Inputs host fuel found mem w w') :
    f105.n32 host (fuel+11) (h.snap 37) w' 1047792#32 0#32 1048432#32 4294967295#32
      5#32 1047792#32 101#32 0#32 0#64 0#64 1624704#32 0#32 0#32 =
    f105.n33 host (fuel+11) (h.snap 37) w' 1047792#32 0#32 1048432#32 4294967295#32
      5#32 1047792#32 101#32 0#32 0#64 0#64 1624704#32 0#32 0#32 := by
  followLocale @f105.n32.eq

theorem step33 (h : Inputs host fuel found mem w w') :
    f105.n33 host (fuel+11) (h.snap 37) w' 1047792#32 0#32 1048432#32 4294967295#32
      5#32 1047792#32 101#32 0#32 0#64 0#64 1624704#32 0#32 0#32 =
    f105.n35 host (fuel+11) (h.snap 40) w' 1047792#32 0#32 1048432#32 4294967295#32
      5#32 1047792#32 101#32 0#32 0#64 0#64 1624704#32 0#32 0#32 := by
  followLocale @f105.n33.eq, h.load64_n33_0, h.store64_n33_1, h.load64_n33_2,
    h.store64_n33_3, h.load64_n33_4, h.store64_n33_5

theorem step35 (h : Inputs host fuel found mem w w') :
    f105.n35 host (fuel+11) (h.snap 40) w' 1047792#32 0#32 1048432#32 4294967295#32
      5#32 1047792#32 101#32 0#32 0#64 0#64 1624704#32 0#32 0#32 =
    f105.n36 host (fuel+11) (h.snap 41) w' 1047792#32 0#32 1048432#32 4294967295#32
      5#32 1047792#32 101#32 0#32 0#64 0#64 1624704#32 0#32 0#32 := by
  followLocale @f105.n35.eq, h.f455_n35_0, h.load8_n35_1

theorem step36 (h : Inputs host fuel found mem w w') :
    f105.n36 host (fuel+11) (h.snap 41) w' 1047792#32 0#32 1048432#32 4294967295#32
      5#32 1047792#32 101#32 0#32 0#64 0#64 1624704#32 0#32 0#32 =
    f105.n37 host (fuel+11) (h.snap 51) w' 1047792#32 0#32 1048432#32 4294967295#32
      5#32 1047792#32 101#32 1#32 0#64 0#64 1624704#32 0#32 0#32 := by
  followLocale @f105.n36.eq, h.load64_n36_0, h.store64_n36_1, h.load64_n36_2,
    h.store64_n36_3, h.load64_n36_4, h.store64_n36_5, h.load32_n36_6,
    h.load32_n36_7, h.f660_n36_8, h.load64_n36_9, h.store64_n36_10,
    h.load64_n36_11, h.store64_n36_12, h.load64_n36_13, h.store64_n36_14,
    h.load64_n36_15, h.store64_n36_16, h.load64_n36_17, h.store64_n36_18,
    h.load64_n36_19, h.store64_n36_20, h.load32_n36_21

/-- The two language identifiers have the same language and region,
    no explicit script and no variants. The comparison returns true
    without writing memory, so snapshot 64 is exactly snapshot 63. -/
theorem language_equal (h : Inputs host fuel found mem w w') :
    f661 host (fuel+11) (h.snap 63) w' 1047792#32 0#32 1047856#32 1047928#32 =
    .ok [.i32 1#32] ⟨h.snap 64, [.i32 1047792#32, .i32 0#32], w'⟩ := by
  have same : h.snap 64 = h.snap 63 := by kernel_rfl
  rw [same]
  followLocale @CatLanguageLift.language.eq_succ,
    @CatLanguageLift.language.n0.eq,
    @CatLanguageLift.language.n1.eq,
    @CatLanguageLift.language.n2.eq,
    @CatLanguageLift.language.n3.eq,
    @CatLanguageLift.language.n5.eq,
    @CatLanguageLift.language.n6.eq,
    @CatLanguageLift.language.n7.eq,
    @CatLanguageLift.language.n8.eq,
    h.load8_lang_1047856,
    h.load8_lang_1047857,
    h.load8_lang_1047858,
    h.load8_lang_1047859,
    h.load8_lang_1047860,
    h.load8_lang_1047861,
    h.load8_lang_1047862,
    h.load8_lang_1047863,
    h.load8_lang_1047864,
    h.load8_lang_1047868,
    h.load8_lang_1047869,
    h.load8_lang_1047870,
    h.load8_lang_1047871,
    h.load32_lang_1047872,
    h.load8_lang_1047928,
    h.load8_lang_1047929,
    h.load8_lang_1047930,
    h.load8_lang_1047931,
    h.load8_lang_1047932,
    h.load8_lang_1047933,
    h.load8_lang_1047934,
    h.load8_lang_1047935,
    h.load8_lang_1047936,
    h.load8_lang_1047940,
    h.load8_lang_1047941,
    h.load8_lang_1047942,
    h.load8_lang_1047943,
    h.load32_lang_1047944

#print axioms language_equal

theorem step37 (h : Inputs host fuel found mem w w') :
    f105.n37 host (fuel+11) (h.snap 51) w' 1047792#32 0#32 1048432#32 4294967295#32
      5#32 1047792#32 101#32 1#32 0#64 0#64 1624704#32 0#32 0#32 =
    f105.n39 host (fuel+11) (h.snap 64) w' 1047792#32 0#32 1048432#32 4294967295#32
      5#32 1047792#32 101#32 1#32 0#64 0#64 1624704#32 0#32 0#32 := by
  have tmp := temporaryReads h.frames
  followLocale @f105.n37.eq, h.load32_n37_0, h.store32_n37_1, h.load64_n37_2,
    h.store64_n37_3, h.load64_n37_4, h.store64_n37_5, h.load64_n37_6,
    h.store64_n37_7, h.load64_n37_8, h.store64_n37_9, h.load64_n37_10,
    h.store64_n37_11, tmp.load64_n37_12, h.store64_n37_13, tmp.load64_n37_14,
    h.store64_n37_15, tmp.load64_n37_16, h.store64_n37_17, tmp.load64_n37_18,
    h.store64_n37_19, tmp.load64_n37_20, h.store64_n37_21, tmp.load64_n37_22,
    h.store64_n37_23, language_equal h

theorem step39 (h : Inputs host fuel found mem w w') :
    f105.n39 host (fuel+11) (h.snap 64) w' 1047792#32 0#32 1048432#32 4294967295#32
      5#32 1047792#32 101#32 1#32 0#64 0#64 1624704#32 0#32 0#32 =
    f105.n41 host (fuel+11) (h.snap 76) w' 1047792#32 0#32 1048432#32 4294967295#32
      5#32 1047792#32 101#32 1#32 0#64 0#64 4294967295#32 0#32 0#32 := by
  have tmp := temporaryReads h.frames
  followLocale @f105.n39.eq, tmp.load64_n39_0, h.store64_n39_1, tmp.load64_n39_2,
    h.store64_n39_3, tmp.load64_n39_4, h.store64_n39_5, tmp.load64_n39_6,
    h.store64_n39_7, tmp.load64_n39_8, h.store64_n39_9, tmp.load64_n39_10,
    h.store64_n39_11, tmp.load64_n39_12, h.store64_n39_13, tmp.load64_n39_14,
    h.store64_n39_15, tmp.load64_n39_16, h.store64_n39_17, tmp.load64_n39_18,
    h.store64_n39_19, tmp.load64_n39_20, h.store64_n39_21, tmp.load32_n39_22,
    h.store32_n39_23

theorem step41 (h : Inputs host fuel found mem w w') :
    f105.n41 host (fuel+11) (h.snap 76) w' 1047792#32 0#32 1048432#32 4294967295#32
      5#32 1047792#32 101#32 1#32 0#64 0#64 4294967295#32 0#32 0#32 =
    f105.n43 host (fuel+11) (h.snap 77) w' 1047792#32 0#32 1048432#32 4294967295#32
      4294967295#32 1047792#32 101#32 1#32 0#64 0#64 4294967295#32 0#32 0#32 := by
  followLocale @f105.n41.eq, h.load32_n41_0, h.store32_n41_1, h.load32_n41_2

theorem step43 (h : Inputs host fuel found mem w w') :
    f105.n43 host (fuel+11) (h.snap 77) w' 1047792#32 0#32 1048432#32 4294967295#32
      4294967295#32 1047792#32 101#32 1#32 0#64 0#64 4294967295#32 0#32 0#32 =
    f105.n46 host (fuel+11) (h.snap 93) w' 1047792#32 0#32 1048432#32 4294967295#32
      0#32 1047792#32 101#32 1#32 0#64 0#64 4294967295#32 0#32 0#32 := by
  have saved := savedReads h.frames
  followLocale @f105.n43.eq, h.store32_n43_0, saved.load64_n43_1, h.store64_n43_2,
    saved.load64_n43_3, h.store64_n43_4, saved.load64_n43_5, h.store64_n43_6,
    saved.load64_n43_7, h.store64_n43_8, saved.load64_n43_9, h.store64_n43_10,
    saved.load64_n43_11, h.store64_n43_12, saved.load64_n43_13, h.store64_n43_14,
    saved.load64_n43_15, h.store64_n43_16, saved.load64_n43_17, h.store64_n43_18,
    saved.load64_n43_19, h.store64_n43_20, saved.load64_n43_21, h.store64_n43_22,
    saved.load32_n43_23, h.store32_n43_24, h.store32_n43_25, h.copy_n43_26,
    saved.load32_n43_27, h.store32_n43_28, h.load32_n43_29

theorem step46 (h : Inputs host fuel found mem w w') :
    f105.n46 host (fuel+11) (h.snap 93) w' 1047792#32 0#32 1048432#32 4294967295#32
      0#32 1047792#32 101#32 1#32 0#64 0#64 4294967295#32 0#32 0#32 =
    f105.n49 host (fuel+11) (h.snap 93) w' 1047792#32 0#32 1048432#32 4294967295#32
      0#32 1047792#32 101#32 1#32 0#64 0#64 4294967295#32 0#32 0#32 := by
  followLocale @f105.n46.eq, h.load32_n46_0

theorem step49 (h : Inputs host fuel found mem w w') :
    f105.n49 host (fuel+11) (h.snap 93) w' 1047792#32 0#32 1048432#32 4294967295#32
      0#32 1047792#32 101#32 1#32 0#64 0#64 4294967295#32 0#32 0#32 =
    f105.n53 host (fuel+11) (h.snap 95) w' 1047792#32 0#32 1048432#32 1624688#32
      3#32 1047792#32 1624704#32 1#32 0#64 0#64 4294967295#32 0#32 0#32 := by
  followLocale @f105.n49.eq, h.load32_n49_0, h.load32_n49_1, h.store32_n49_2,
    h.f813_n49_3

theorem step53 (h : Inputs host fuel found mem w w') :
    f105.n53 host (fuel+11) (h.snap 95) w' 1047792#32 0#32 1048432#32 1624688#32
      3#32 1047792#32 1624704#32 1#32 0#64 0#64 4294967295#32 0#32 0#32 =
    f105.n52 host (fuel+11) (h.snap 96) w' 1047792#32 0#32 1048432#32 1624688#32
      3#32 1047792#32 1624704#32 1#32 0#64 0#64 4294967295#32 0#32 0#32 := by
  followLocale @f105.n53.eq, h.copy_n53_0

theorem step52 (h : Inputs host fuel found mem w w') :
    f105.n52 host (fuel+11) (h.snap 96) w' 1047792#32 0#32 1048432#32 1624688#32
      3#32 1047792#32 1624704#32 1#32 0#64 0#64 4294967295#32 0#32 0#32 =
    f105.n56 host (fuel+11) (h.snap 96) w' 1047792#32 0#32 1048432#32 1624688#32
      3#32 1047792#32 1624704#32 1#32 0#64 0#64 4294967295#32 0#32 0#32 := by
  followLocale @f105.n52.eq, h.load32_n52_0

theorem step56 (h : Inputs host fuel found mem w w') :
    f105.n56 host (fuel+11) (h.snap 96) w' 1047792#32 0#32 1048432#32 1624688#32
      3#32 1047792#32 1624704#32 1#32 0#64 0#64 4294967295#32 0#32 0#32 =
    f105.n59 host (fuel+11) (h.snap 101) w' 1047792#32 0#32 1048432#32 1624688#32
      0#32 1047792#32 1624704#32 1#32 0#64 0#64 4294967295#32 0#32 0#32 := by
  followLocale @f105.n56.eq, h.store32_n56_0, h.store32_n56_1, h.store32_n56_2,
    h.store32_n56_3, h.store32_n56_4, h.load32_n56_5

theorem step59 (h : Inputs host fuel found mem w w') :
    f105.n59 host (fuel+11) (h.snap 101) w' 1047792#32 0#32 1048432#32 1624688#32
      0#32 1047792#32 1624704#32 1#32 0#64 0#64 4294967295#32 0#32 0#32 =
    f105.n8 host (fuel+11) mem w' 1047792#32 0#32 1048432#32 1624688#32
      0#32 1047792#32 1624704#32 1#32 0#64 0#64 4294967295#32 0#32 0#32 := by
  followLocale @f105.n59.eq, h.f637_n59_0

theorem step8 (_h : Inputs host fuel found mem w w') :
    f105.n8 host (fuel+11) mem w' 1047792#32 0#32 1048432#32 1624688#32
      0#32 1047792#32 1624704#32 1#32 0#64 0#64 4294967295#32 0#32 0#32 =
    .ok [] ⟨mem, [.i32 1048384#32, .i32 0#32], w'⟩ := by
  followLocale @f105.n8.eq

/-- All calls except f147 preserve the world. This proves the exact
    f105 return and stack restoration, conditional on the individual calls,
    loads and page bounds recorded in Inputs. All 86 writes and three copies are derived. -/
theorem locale (h : Inputs host fuel found mem w w') (start : Initial found) :
    f105 host (fuel+12) found w 1048384#32 0#32 1048432#32 1624688#32 3#32 =
    .ok [] ⟨mem, [.i32 1048384#32, .i32 0#32], w'⟩ := by
  rw [f105.eq_succ]
  calc
    _ = _ := step0 h start
    _ = _ := step2 h
    _ = _ := step4 h start
    _ = _ := step6 h
    _ = _ := step9 h
    _ = _ := step13 h
    _ = _ := step17 h
    _ = _ := step19 h
    _ = _ := step23 h
    _ = _ := step20 h
    _ = _ := step26 h
    _ = _ := step28 h
    _ = _ := step27 h
    _ = _ := step29 h
    _ = _ := step30 h
    _ = _ := step31 h
    _ = _ := step32 h
    _ = _ := step33 h
    _ = _ := step35 h
    _ = _ := step36 h
    _ = _ := step37 h
    _ = _ := step39 h
    _ = _ := step41 h
    _ = _ := step43 h
    _ = _ := step46 h
    _ = _ := step49 h
    _ = _ := step53 h
    _ = _ := step52 h
    _ = _ := step56 h
    _ = _ := step59 h
    _ = .ok [] ⟨mem, [.i32 1048384#32, .i32 0#32], w'⟩ := step8 h

#print axioms locale
end CatLocale
