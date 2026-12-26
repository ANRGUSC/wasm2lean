/- Canonical input-byte facts for the generated f43 trace.  The trace
   checker models only the read footprint; these facts derive every seed
   byte from the decoded initial image and exact earlier guest effects. -/
import CatFormatData
import CatFound

open Wasm2Lean Wasi CatByteTrace
open CatArgvColdIntegration CatArgvStartup CatArgvHeapState CatMainArgAllocate
open CatUtilityName CatLookup CatPathComponent
open CatArgvReturnAllocate CatArgvReturnDrop

namespace CatFormatSeed
set_option maxRecDepth 50000
set_option maxHeartbeats 1000000
set_option Elab.async false
set_option linter.unusedSimpArgs false

def before (stdin : List UInt8) : Mem :=
  ((((((CatFound.found stdin).write32 1047804 3#32).write32 1047800 1624688#32).write32
    1623952 1#32).write32 1623952 0#32).write64 1047928 4777962138238978#64).write64 1048048 17180917112#64

theorem size (stdin : List UInt8) : (before stdin).size = 1638400 := by
  simp only [before, Mem.size_write32, Mem.size_write64, CatFound.size]

private theorem staticByte (stdin : List UInt8) (a x : Nat)
    (lo : 1048576 ≤ a) (hi : a < 1623402)
    (v : Coreutils.file.slx (551134+(a-1048576)) (551134+(a-1048576)+1) [] = [x]) :
    ((before stdin).byte a).toNat = x % 256 := by
  have eq := CatFound.readOnly stdin
  have image := CatImage.byte (catInitial stdin) a x lo hi v
  have frame : (before stdin).byte a = (CatFound.found stdin).byte a := by
    simp (disch := omega) only [before, Mem.byte_write32_of_disjoint, Mem.byte_write64_of_disjoint]
  rw [frame, eq.byte a (by unfold CatReadOnly.region; omega), image]
  exact UInt8.toNat_ofNat'

private theorem stackByte1 (stdin : List UInt8) (i : Nat) (hi : i < 8) :
   ((before stdin).byte (1047928+i)).toNat = 4777962138238978 / 256^i % 256 := by
  let found := CatFound.found stdin
  let m := (((found.write32 1047804 3#32).write32 1047800 1624688#32).write32
    1623952 1#32).write32 1623952 0#32
  have fit : 1047928+8 ≤ m.size := by
    dsimp only [m, found]
    rw [Mem.size_write32, Mem.size_write32, Mem.size_write32, Mem.size_write32, CatFound.size]
    decide
  have h : (before stdin).byte (1047928+i) =
      (m.write64 1047928 4777962138238978#64).byte (1047928+i) :=
    Mem.byte_write64_of_disjoint (by omega)
  rw [h, Mem.write64]
  have b := Mem.byte_writeN_in m 1047928 8 4777962138238978 i fit hi
  rw [show (4777962138238978#64).toNat = 4777962138238978 by rfl, b]
  simp

private theorem stackByte2 (stdin : List UInt8) (i : Nat) (hi : i < 8) :
   ((before stdin).byte (1048048+i)).toNat = 17180917112 / 256^i % 256 := by
  let m := (((((CatFound.found stdin).write32 1047804 3#32).write32 1047800 1624688#32).write32
    1623952 1#32).write32 1623952 0#32).write64 1047928 4777962138238978#64
  have fit : 1048048+8 ≤ m.size := by
    simp only [m, Mem.size_write64, Mem.size_write32, CatFound.size]; decide
  change ((m.writeN 1048048 8 17180917112).byte (1048048+i)).toNat = _
  rw [Mem.byte_writeN_in _ _ _ _ _ fit hi]
  simp

attribute [local irreducible] Mem.write32 Mem.write64 Mem.write16 Mem.write8 Mem.copied

private theorem heapWords (stdin : List UInt8) :
    (before stdin).read32 1624160 = 0#32 ∧
    (before stdin).read32 1624164 = 0#32 ∧
    (before stdin).read32 1624168 = 16#32 ∧
    (before stdin).read32 1624172 = 13552#32 ∧
    (before stdin).read32 1624184 = 1624792#32 := by
  let m := readyMalloc stdin
  have z := fresh stdin
  have fit : 1638352 ≤ m.size := z.fit
  have fitActual := z.fit
  have eq := CatReadOnly.copyFrame m z
  have above := CatPathComponent.preserved (copiedName m)
  have heap (a : Nat) (lo : 1048384 ≤ a) (hi : a+4 ≤ 1624672) :
      (componentMemory (copiedName m)).read32 a =
      (splitReusedArgv (published m)).read32 a :=
    (Mem.EqAbove.read32 above lo).trans (eq.read32 a (by intro i h; omega))
  have tree := (Mem.load32_eq_some_iff.mp (after_second m z).2.2.2.2.1).2
  have pubTop := (Mem.load32_eq_some_iff.mp (publication m z).top).2
  have q := CatFound.layout m z
  have pfit := q.fit
  have componentFit : 1624168 + 4 ≤ (componentMemory (copiedName m)).size := by
    simp only [result, descriptor, descriptorAt, Mem.size_write32] at pfit
    omega
  have secondFit : 1624172+4 ≤ (CatArgvHeapState.second m).size := by
    rw [CatArgvHeapState.second_size m z]
    omega
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals
    simp (disch := decide) only [before, CatFound.found, CatFound.allocatedName,
      selected, withUtility, validated, descriptorAt, withName, withTail,
      reserve, result, descriptor, Mem.read32_write32_disjoint, Mem.read32_write64_disjoint,
      Mem.read32_write16_disjoint, Mem.read32_write8_disjoint, Nat.reduceAdd]
  · change _ = _
    rw [heap _ (by decide) (by decide)]
    simp (disch := decide) only [splitReusedArgv, Mem.read32_write32_disjoint]
    rw [Mem.read32_write32_same (by rw [published_size _ z]; omega)]
  · rw [heap _ (by decide) (by decide)]
    simp (disch := decide) only [splitReusedArgv, published, savePair, saveCount,
      returned, counted, dropped, releasedOldVector, filled, allocated, exactReturnVectorHeap,
      Mem.read32_write32_disjoint, Mem.read32_write64_disjoint, Mem.read32_write8_disjoint, tree]
  · exact Mem.read32_write32_same (by simp only [Mem.size_write32]; exact componentFit)
  · rw [heap _ (by decide) (by decide)]
    simp (disch := decide) only [splitReusedArgv, published, savePair, saveCount,
      returned, counted, dropped, releasedOldVector, filled, allocated, exactReturnVectorHeap,
      Mem.read32_write32_disjoint, Mem.read32_write64_disjoint, Mem.read32_write8_disjoint]
    rw [Mem.read32_write32_same (by simp only [Mem.size_write32]; exact secondFit)]
  · rw [heap _ (by decide) (by decide)]
    simp (disch := decide) only [splitReusedArgv, Mem.read32_write32_disjoint, pubTop]

private theorem byteFromWord (m : Mem) (a : Nat) (word : BitVec 32)
    (h : m.read32 a = word) (i : Nat) (hi : i < 4) :
    (m.byte (a+i)).toNat = word.toNat / 256^i % 256 := by
  have lim := Mem.readN_lt m a 4
  have e := congrArg BitVec.toNat h
  simp only [Mem.read32, BitVec.toNat_ofNat, Nat.reducePow] at e lim
  rw [Nat.mod_eq_of_lt lim] at e
  change (m.byte a).toNat + 256*((m.byte (a+1)).toNat + 256*((m.byte (a+1+1)).toNat +
      256*((m.byte (a+1+1+1)).toNat + 256*0))) = word.toNat at e
  have b0 := (m.byte a).toNat_lt
  have b1 := (m.byte (a+1)).toNat_lt
  have b2 := (m.byte (a+1+1)).toNat_lt
  have b3 := (m.byte (a+1+1+1)).toNat_lt
  have casesI : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
  rcases casesI with rfl|rfl|rfl|rfl
  all_goals simp only [Nat.reducePow, Nat.add_zero, Nat.div_one]
  all_goals first
    | omega
    | rw [show a+2 = a+1+1 by omega]; omega
    | rw [show a+3 = a+1+1+1 by omega]; omega

private theorem consModel (m : Mem) (a v : Nat) (xs : Snapshot)
    (h : (m.byte a).toNat = v % 256) (rest : Models m xs.get) :
    Models m (Snapshot.get ((a,1,v)::xs)) := by
  intro j x e
  by_cases q : j=a
  · subst j
    simp only [Snapshot.get, put, Nat.le_refl, Nat.lt_succ_self, true_and, ↓reduceIte,
      Nat.sub_self, Nat.pow_zero, Nat.div_one, Option.some.injEq] at e
    rw [←e, Nat.mod_mod]
    exact h
  · have away : ¬ (a ≤ j ∧ j < a+1) := by omega
    simp only [Snapshot.get, put, ite_eq_right away] at e
    exact rest _ _ e

theorem models (stdin : List UInt8) : Models (before stdin) CatFormatData.snapshot0.get := by
  unfold CatFormatData.snapshot0
  have hw := heapWords stdin
  apply consModel
  · exact stackByte1 stdin 0 (by decide)
  apply consModel
  · exact stackByte1 stdin 4 (by decide)
  apply consModel
  · exact stackByte1 stdin 5 (by decide)
  apply consModel
  · exact stackByte1 stdin 6 (by decide)
  apply consModel
  · exact stackByte1 stdin 7 (by decide)
  apply consModel
  · exact stackByte2 stdin 0 (by decide)
  apply consModel
  · exact stackByte2 stdin 1 (by decide)
  apply consModel
  · exact stackByte2 stdin 2 (by decide)
  apply consModel
  · exact stackByte2 stdin 3 (by decide)
  apply consModel
  · exact stackByte2 stdin 4 (by decide)
  apply consModel
  · exact stackByte2 stdin 5 (by decide)
  apply consModel
  · exact stackByte2 stdin 6 (by decide)
  apply consModel
  · exact stackByte2 stdin 7 (by decide)
  apply consModel
  · exact staticByte stdin 1049237 31 (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact staticByte stdin 1049238 70 (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact staticByte stdin 1049239 97 (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact staticByte stdin 1049240 105 (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact staticByte stdin 1049241 108 (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact staticByte stdin 1049242 101 (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact staticByte stdin 1049243 100 (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact staticByte stdin 1049244 32 (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact staticByte stdin 1049245 116 (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact staticByte stdin 1049246 111 (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact staticByte stdin 1049247 32 (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact staticByte stdin 1049248 103 (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact staticByte stdin 1049249 101 (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact staticByte stdin 1049250 116 (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact staticByte stdin 1049251 32 (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact staticByte stdin 1049252 101 (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact staticByte stdin 1049253 120 (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact staticByte stdin 1049254 101 (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact staticByte stdin 1049255 99 (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact staticByte stdin 1049256 117 (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact staticByte stdin 1049257 116 (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact staticByte stdin 1049258 97 (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact staticByte stdin 1049259 98 (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact staticByte stdin 1049260 108 (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact staticByte stdin 1049261 101 (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact staticByte stdin 1049262 32 (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact staticByte stdin 1049263 112 (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact staticByte stdin 1049264 97 (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact staticByte stdin 1049265 116 (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact staticByte stdin 1049266 104 (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact staticByte stdin 1049267 58 (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact staticByte stdin 1049268 32 (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact staticByte stdin 1049269 192 (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact staticByte stdin 1049270 0 (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact staticByte stdin 1059404 99 (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact staticByte stdin 1059405 0 (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact staticByte stdin 1059406 0 (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact staticByte stdin 1059407 0 (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact staticByte stdin 1112416 111 (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact staticByte stdin 1112417 112 (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact staticByte stdin 1112418 101 (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact staticByte stdin 1112419 114 (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact staticByte stdin 1112420 97 (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact staticByte stdin 1112421 116 (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact staticByte stdin 1112422 105 (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact staticByte stdin 1112423 111 (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact staticByte stdin 1112424 110 (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact staticByte stdin 1112425 32 (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact staticByte stdin 1112426 110 (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact staticByte stdin 1112427 111 (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact staticByte stdin 1112428 116 (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact staticByte stdin 1112429 32 (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact staticByte stdin 1112430 115 (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact staticByte stdin 1112431 117 (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact staticByte stdin 1112432 112 (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact staticByte stdin 1112433 112 (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact staticByte stdin 1112434 111 (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact staticByte stdin 1112435 114 (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact staticByte stdin 1112436 116 (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact staticByte stdin 1112437 101 (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact staticByte stdin 1112438 100 (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact staticByte stdin 1112439 32 (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact staticByte stdin 1112440 111 (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact staticByte stdin 1112441 110 (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact staticByte stdin 1112442 32 (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact staticByte stdin 1112443 116 (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact staticByte stdin 1112444 104 (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact staticByte stdin 1112445 105 (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact staticByte stdin 1112446 115 (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact staticByte stdin 1112447 32 (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact staticByte stdin 1112448 112 (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact staticByte stdin 1112449 108 (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact staticByte stdin 1112450 97 (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact staticByte stdin 1112451 116 (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact staticByte stdin 1112452 102 (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact staticByte stdin 1112453 111 (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact staticByte stdin 1112454 114 (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact staticByte stdin 1112455 109 (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact staticByte stdin 1112456 96 (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact staticByte stdin 1112457 249 (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact staticByte stdin 1112458 16 (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact staticByte stdin 1112459 0 (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact staticByte stdin 1112460 40 (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact staticByte stdin 1112461 0 (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact staticByte stdin 1112462 0 (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact staticByte stdin 1112463 0 (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact byteFromWord _ 1624160 _ hw.1 0 (by decide)
  apply consModel
  · exact byteFromWord _ 1624160 _ hw.1 1 (by decide)
  apply consModel
  · exact byteFromWord _ 1624160 _ hw.1 2 (by decide)
  apply consModel
  · exact byteFromWord _ 1624160 _ hw.1 3 (by decide)
  apply consModel
  · exact byteFromWord _ 1624164 _ hw.2.1 0 (by decide)
  apply consModel
  · exact byteFromWord _ 1624164 _ hw.2.1 1 (by decide)
  apply consModel
  · exact byteFromWord _ 1624164 _ hw.2.1 2 (by decide)
  apply consModel
  · exact byteFromWord _ 1624164 _ hw.2.1 3 (by decide)
  apply consModel
  · exact byteFromWord _ 1624168 _ hw.2.2.1 0 (by decide)
  apply consModel
  · exact byteFromWord _ 1624168 _ hw.2.2.1 1 (by decide)
  apply consModel
  · exact byteFromWord _ 1624168 _ hw.2.2.1 2 (by decide)
  apply consModel
  · exact byteFromWord _ 1624168 _ hw.2.2.1 3 (by decide)
  apply consModel
  · exact byteFromWord _ 1624172 _ hw.2.2.2.1 0 (by decide)
  apply consModel
  · exact byteFromWord _ 1624172 _ hw.2.2.2.1 1 (by decide)
  apply consModel
  · exact byteFromWord _ 1624172 _ hw.2.2.2.1 2 (by decide)
  apply consModel
  · exact byteFromWord _ 1624172 _ hw.2.2.2.1 3 (by decide)
  apply consModel
  · exact byteFromWord _ 1624184 _ hw.2.2.2.2 0 (by decide)
  apply consModel
  · exact byteFromWord _ 1624184 _ hw.2.2.2.2 1 (by decide)
  apply consModel
  · exact byteFromWord _ 1624184 _ hw.2.2.2.2 2 (by decide)
  apply consModel
  · exact byteFromWord _ 1624184 _ hw.2.2.2.2 3 (by decide)
  intro a v impossible
  cases impossible

#print axioms models
end CatFormatSeed
