/- The no-options cat applet, from dispatch to the first stdin preheader.
   The exact equations fix every local and consume loop fuel. Inputs lists
   only the external calls, size bounds and reads used along this path. -/
import Coreutils
import CatAppletFree
import CatAppletAlloc
import CatAppletInit
import CatAppletFlags
import CatAppletName
import CatWordPairs
import CatStdinDrain

open Wasm2Lean Coreutils CatAppletInit
namespace CatAppletPrefix
set_option maxHeartbeats 900000
set_option maxRecDepth 100000
set_option linter.all false
set_option Elab.async false
noncomputable section
attribute [local irreducible] Coreutils.module Coreutils.f17

def vector (m : Mem) : Mem :=
  let m3 := m.write32 982536 0#32
  let m4 := m3.write32 982532 1669904#32
  m4.write32 982528 1#32

def copiedArg (m : Mem) : Mem :=
  let m6 := (vector m).write32 1669912 3#32
  m6.write64 1669904 6977981826203651#64

def args (m : Mem) : Mem :=
  let m9 := m.write64 982496 7172183067459585#64
  m9.write32 982504 1#32

def path (m : Mem) : Mem :=
  let m11 := (args m).write8 982558 0#8
  let m12 := m11.write8 982536 255#8
  let m13 := m12.write32 982532 3#32
  let m14 := m13.write32 982528 1624688#32
  m14.write16 982556 513#16

def commandName (m : Mem) : Mem :=
  let m19 := m.copied 1658992 1624688 3
  let m20 := m19.write32 982848 3#32
  let m21 := m20.write32 982844 1658992#32
  m21.write32 982840 3#32

def matchA (m : Mem) : Mem :=
  m.write64 982408 7213139875594256#64

def matchB (m : Mem) : Mem :=
  (matchA m).write64 982416 11#64

def argMatches (m : Mem) : Mem :=
  let m29 := (matchB m).write32 982404 11#32
  let m30 := m29.write32 982400 1679296#32
  m30.write32 982396 16#32

def options (m : Mem) : Mem :=
  let m45 := m.write8 982430 0#8
  let m46 := m45.write8 982428 0#8
  let m47 := m46.write8 982427 0#8
  let m48 := m47.write8 982431 0#8
  m48.write8 982429 0#8

def lineHead (m : Mem) : Mem :=
  let m50 := (options m).write32 982713 538976288#32
  m50.write8 982712 48#8

def lineTail (m : Mem) : Mem :=
  let m52 := (lineHead m).write32 982716 154214432#32
  let m53 := m52.write64 982432 3472328296227680304#64
  let m54 := m53.write64 982440 3472328296227680304#64
  let m55 := m54.write64 982448 3472328296227680304#64
  let m56 := m55.write64 982464 128849018905#64
  m56.write32 982472 31#32

def iterator (m : Mem) : Mem :=
  let m58 := (lineTail m).write64 982456 662345942550192176#64
  let m59 := m58.write8 982478 0#8
  let m60 := m59.write16 982476 1#16
  let m61 := m60.write32 982492 0#32
  m61.write64 982484 17179869184#64

/-- Recover both Vec words read back by the path preparation blocks. -/
private theorem argument_words (m : Mem) (fit : 982559 ≤ m.size) :
    (args m).load32 982504 = some 1#32 ∧
    (args m).load32 982500 = some 1669904#32 := by
  let v := m.write64 982496 7172183067459585#64
  have desc : v.load64 982496 = some (CatWordPairs.pair 1#32 1669904#32) :=
    CatWordPairs.long_written m 982496 7172183067459585#64 (by omega)
  constructor
  · rw [args, Mem.load32_eq_some (by simp only [Mem.size_write32, Mem.size_write64]; omega),
      Mem.read32_write32_same (by simp only [Mem.size_write64]; omega)]
  · rw [args, Mem.load32_eq_some (by simp only [Mem.size_write32, Mem.size_write64]; omega),
      Mem.read32_write32_disjoint (by decide)]
    exact (Mem.load32_eq_some (m := v) (a := 982500)
      (by simp only [v, Mem.size_write64]; omega)).symm.trans (CatWordPairs.split_pair desc).2

/-- Two unaligned 32-bit stores overlap by one byte. The first byte
    of the resulting line-number template comes from a store8. -/
private theorem line_word (m : Mem) (fit : 982720 ≤ m.size) :
    (lineTail m).load64 982712 = some 662345942550192176#64 := by
  let head := (options m).write32 982713 538976288#32
  have sized : (options m).size = m.size := by simp only [options, Mem.size_write8]
  have z : (lineHead m).byte 982712 = 48 :=
    Mem.byte_writeN_in head 982712 1 48 0
      (by simp only [head, Mem.size_write32, sized]; omega) (by decide)
  have spaces (i : Nat) (small : i < 3) : (lineHead m).byte (982713+i) = 32 := by
    change (head.write8 982712 48#8).byte _ = _
    rw [Mem.byte_write8_of_disjoint (by omega)]
    have b := Mem.byte_writeN_in (options m) 982713 4 538976288 i
      (by rw [sized]; omega) (by omega)
    change head.byte _ = _
    have cases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases cases with rfl | rfl | rfl <;> exact b
  have low : (lineHead m).read32 982712 = 538976304#32 := by
    change BitVec.ofNat 32 (((lineHead m).byte 982712).toNat +
      256 * (((lineHead m).byte (982713+0)).toNat +
      256 * (((lineHead m).byte (982713+1)).toNat +
      256 * (((lineHead m).byte (982713+2)).toNat + 256 * 0)))) = _
    rw [z, spaces 0 (by decide), spaces 1 (by decide), spaces 2 (by decide)]
    rfl
  have headSize : (lineHead m).size = m.size := by
    simp only [lineHead, Mem.size_write8, Mem.size_write32, sized]
  rw [lineTail, Mem.load64_eq_some (by
    simp only [Mem.size_write32, Mem.size_write64, headSize]; omega)]
  simp (disch := decide) only [Mem.read64_write32_disjoint, Mem.read64_write64_disjoint]
  rw [CatWordPairs.read_pair, Mem.read32_write32_disjoint (by decide), low]
  change some (CatWordPairs.pair 538976304#32
    (((lineHead m).write32 982716 154214432#32).read32 982716)) = _
  rw [Mem.read32_write32_same (by rw [headSize]; omega)]
  rfl

abbrev wasi (strict : Bool) (nan : NanChoice) : Host Wasi.State :=
  Wasi.host Coreutils.module nan strict

abbrev mid (start : Mem) (stdin : List UInt8) (prior : List Event) : World Wasi.State :=
  ⟨Wasi.catInitial stdin, stdoutTrace start prior⟩

def after1 (base : Mem) : Mem := CatAppletFlags.checked base 1111769#32 15#32
def after2 (base : Mem) : Mem := CatAppletFlags.checked (after1 base) 1111806#32 6#32
def after3 (base : Mem) : Mem := CatAppletFlags.checked (after2 base) 1111812#32 8#32
def after4 (base : Mem) : Mem := CatAppletFlags.checked (after3 base) 1111800#32 1#32
def after5 (base : Mem) : Mem := CatAppletFlags.checked (after4 base) 1111801#32 1#32
def after6 (base : Mem) : Mem := CatAppletFlags.checked (after5 base) 1111784#32 16#32
def after7 (base : Mem) : Mem := CatAppletFlags.checked (after6 base) 1111829#32 9#32
def after8 (base : Mem) : Mem := CatAppletFlags.checked (after7 base) 1111812#32 8#32
def after9 (base : Mem) : Mem := CatAppletFlags.checked (after8 base) 1111800#32 1#32
def after10 (base : Mem) : Mem := CatAppletFlags.checked (after9 base) 1111812#32 8#32
def after11 (base : Mem) : Mem := CatAppletFlags.checked (after10 base) 1111838#32 9#32
def after12 (base : Mem) : Mem := CatAppletFlags.checked (after11 base) 1111801#32 1#32
def after13 (base : Mem) : Mem := CatAppletFlags.checked (after12 base) 1111756#32 13#32

def validatedName (command : Mem) : Mem :=
  CatAppletName.validated (args (CatAppletFree.released
    (copiedArg (CatAppletAlloc.reserveVector command))))

def bufferAfter (parsedMatches : Mem) : Mem :=
  CatAppletAlloc.reserveBuffer (initializing (typed (iterator (after13 (argMatches parsedMatches)))))

/-- The remaining guest calls are command construction, argument parsing
    and parser cleanup. The applet's three allocations and three frees
    are derived from literal reads and bounds. The flag-query block uses
    the read facts in CatAppletFlags.Layout. -/
structure Inputs (strict : Bool) (nan : NanChoice) (fuel : Nat) (start m : Mem)
    (stdin : List UInt8) (prior : List Event) where
  command : Mem
  parsed : Mem
  parsedMatches : Mem
  layout : CatAppletFlags.Layout (argMatches parsedMatches)
  compareFuel : 7 ≤ fuel
  commandFits : 1670940 ≤ command.size
  callCommand : f18 (wasi strict nan) (fuel+11) start ⟨Wasi.catInitial stdin, prior⟩ 982368#32 0#32 982688#32 =
    .ok [] ⟨command, [.i32 982368#32, .i32 0#32], (mid start stdin prior)⟩
  load1048532At0 : Mem.load32 command 1048532 = some 1624748#32
  load1048528At0 : Mem.load32 command 1048528 = some 1624748#32
  load1048524At0 : Mem.load32 command 1048524 = some 1659004#32
  load1048520At0 : Mem.load32 command 1048520 = some 1#32
  load1048516At0 : Mem.load32 command 1048516 = some 1658992#32
  load1048512At0 : Mem.load32 command 1048512 = some 1658992#32
  commandTop : Mem.load32 command 1624184 = some 1675960#32
  victimSize : Mem.load32 command 1624168 = some 1040#32
  victim : Mem.load32 command 1624180 = some 1669896#32
  oldString : Mem.load64 command 1658992 = some 6977981826203651#64
  oldLength : Mem.load32 command 1659000 = some 3#32
  oldHeap : CatAppletFree.Copied command
  commandTag : Mem.load32 command 983012 = some 136#32
  nameBytes : CatAppletName.bytes command
  sentinel : Mem.load32 command 982840 = some 4294967295#32
  callParsed : f26 (wasi strict nan) (fuel+11)
      (commandName (CatAppletAlloc.reserveName (validatedName command))) (mid start stdin prior)
      982368#32 0#32 982432#32 982688#32 982496#32 1#32 =
    .ok [] ⟨parsed, [.i32 982368#32, .i32 0#32], (mid start stdin prior)⟩
  load982500At14 : Mem.load32 parsed 982500 = some 1669904#32
  load982504At14 : Mem.load32 parsed 982504 = some 1#32
  load1669904At21 : Mem.load32 parsed 1669904 = some 3#32
  load1669908At21 : Mem.load32 parsed 1669908 = some 1624688#32
  parsedLayout : CatAppletFree.Parsed parsed
  count : parsed.load32 982496 = some 1#32
  callParsedMatches : f28 (wasi strict nan) (fuel+11) (CatAppletFree.releasedArgs parsed)
      (mid start stdin prior) 982368#32 0#32
      982688#32 =
    .ok [] ⟨parsedMatches, [.i32 982368#32, .i32 0#32], (mid start stdin prior)⟩
  load982436At30 : Mem.load32 parsedMatches 982436 = some 1679296#32
  load982432At30 : Mem.load32 parsedMatches 982432 = some 16#32
  load982444At42 : Mem.load64 parsedMatches 982444 = some 7213139875594256#64
  load982452At42 : Mem.load64 (matchA parsedMatches) 982452 = some 11#64
  load982440At42 : Mem.load32 (matchB parsedMatches) 982440 = some 11#32
  load1679300At89 : Mem.load32 (after13 (argMatches parsedMatches)) 1679300 = some 4#32
  load1679296At89 : Mem.load32 (after13 (argMatches parsedMatches)) 1679296 = some 1111802#32
  load1111802At89 : Mem.load32 (after13 (argMatches parsedMatches)) 1111802 = some 1701603686#32
  load982416At97 : Mem.load32 (after13 (argMatches parsedMatches)) 982416 = some 11#32
  load982412At97 : Mem.load32 (after13 (argMatches parsedMatches)) 982412 = some 1679440#32
  load1679440At97 : Mem.load32 (after13 (argMatches parsedMatches)) 1679440 = some 1#32
  load1679444At102 : Mem.load64 (after13 (argMatches parsedMatches)) 1679444 = some 16768734776706384730#64
  load1679452At102 : Mem.load64 (after13 (argMatches parsedMatches)) 1679452 = some 1601765980019928199#64
  load1679476At103 : Mem.load32 (after13 (argMatches parsedMatches)) 1679476 = some 1670768#32
  load1679480At103 : Mem.load32 (after13 (argMatches parsedMatches)) 1679480 = some 1#32
  load1111704At103 : Mem.load32 (options (after13 (argMatches parsedMatches))) 1111704 = some 538976288#32
  load1111707At103 : Mem.load32 (lineHead (after13 (argMatches parsedMatches))) 1111707 = some 154214432#32
  load1112064At103 : Mem.load64 (iterator (after13 (argMatches parsedMatches))) 1112064 = some 4776226971451394#64
  load1109464At103 : Mem.load64 (iterator (after13 (argMatches parsedMatches))) 1109464 = some 4765042876612610#64
  load1670776At114 : Mem.load32 (iterator (after13 (argMatches parsedMatches))) 1670776 = some 1#32
  load1670772At120 : Mem.load32 (iterator (after13 (argMatches parsedMatches))) 1670772 = some 1676224#32
  load1676224At112 : Mem.load32 (iterator (after13 (argMatches parsedMatches))) 1676224 = some 1670912#32
  load1676228At112 : Mem.load32 (iterator (after13 (argMatches parsedMatches))) 1676228 = some 1060356#32
  load1060364At112 : Mem.load32 (iterator (after13 (argMatches parsedMatches))) 1060364 = some 4#32
  load1060368At112 : Mem.load32 (iterator (after13 (argMatches parsedMatches))) 1060368 = some 108#32
  typeHi : Mem.load64 (iterator (after13 (argMatches parsedMatches))) 1060348 = some 1601765980019928199#64
  typeLo : Mem.load64 (iterator (after13 (argMatches parsedMatches))) 1060340 = some 16768734776706384730#64
  load1670924At112 : Mem.load32 (typed (iterator (after13 (argMatches parsedMatches)))) 1670924 = some 1670896#32
  load1670928At112 : Mem.load32 (typed (iterator (after13 (argMatches parsedMatches)))) 1670928 = some 1#32
  load1670896At116 : Mem.load8 (typed (iterator (after13 (argMatches parsedMatches)))) 1670896 = some 45#8
  load1623796At121 : Mem.load8 (typed (iterator (after13 (argMatches parsedMatches)))) 1623796 = some 0#8
  stdinFits : 1689136 ≤ (typed (iterator (after13 (argMatches parsedMatches)))).size
  stdinTop : Mem.load32 (typed (iterator (after13 (argMatches parsedMatches)))) 1624184 = some 1680920#32
  trees : Mem.load32 (typed (iterator (after13 (argMatches parsedMatches)))) 1624164 = some 273#32
  bin : Mem.load32 (typed (iterator (after13 (argMatches parsedMatches)))) 1624504 = some 0#32
  stdinVictim : Mem.load32 (typed (iterator (after13 (argMatches parsedMatches)))) 1624168 = some 0#32
  topSize : Mem.load32 (typed (iterator (after13 (argMatches parsedMatches)))) 1624172 = some 22960#32
  post : preheader (initialized (bufferAfter parsedMatches) 1680928#32) = m

local macro "applet_step " "[" hs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [callRetK, decodeTuple, decodeVal, optK, I32.isZero_eq, I32.ofBool,
      Bool.cond_false, Bool.cond_true, Nat.reduceAdd, Nat.add_zero, Nat.zero_add,
      BitVec.reduceToNat, BitVec.reduceShiftLeft, BitVec.reduceHShiftLeft,
      BitVec.reduceSetWidth, BitVec.reduceAdd, BitVec.reduceSub, BitVec.reduceMul,
      BitVec.reduceDiv, BitVec.reduceUDiv, BitVec.reduceBEq, BitVec.reduceBNe,
      BitVec.reduceAnd, BitVec.reduceOr, BitVec.reduceXOr, BitVec.reduceULE, BitVec.reduceULT,
      BitVec.reduceSLE,
      show I32.shl 11#32 3#32 = 88#32 from by decide,
      show I64.shl 1#64 32#64 = 4294967296#64 from by decide,
      show I64.shl 2#64 32#64 = 8589934592#64 from by decide,
      show I64.shl 3#64 32#64 = 12884901888#64 from by decide, $hs,*])

variable {strict : Bool} {nan : NanChoice} {fuel : Nat} {start m : Mem}
  {stdin : List UInt8} {prior : List Event}

abbrev Inputs.allocated (h : Inputs strict nan fuel start m stdin prior) : Mem :=
  CatAppletAlloc.reserveVector h.command

abbrev Inputs.nameBuf (h : Inputs strict nan fuel start m stdin prior) : Mem :=
  CatAppletAlloc.reserveName (validatedName h.command)

abbrev Inputs.bufferMem (h : Inputs strict nan fuel start m stdin prior) : Mem :=
  bufferAfter h.parsedMatches

private theorem Inputs.allocatedFits (h : Inputs strict nan fuel start m stdin prior) :
    1669916 ≤ h.allocated.size := by
  rw [Inputs.allocated, CatAppletAlloc.vectorSize]
  exact Nat.le_trans (by decide) h.commandFits

private theorem Inputs.bufferFit (h : Inputs strict nan fuel start m stdin prior) :
    1623992 ≤ h.bufferMem.size := by
  rw [Inputs.bufferMem, bufferAfter, CatAppletAlloc.bufferSize, initializing, Mem.size_write8]
  exact Nat.le_trans (by decide) h.stdinFits

abbrev Inputs.released (h : Inputs strict nan fuel start m stdin prior) : Mem :=
  CatAppletFree.released (copiedArg h.allocated)

/-- Splitting the designated victim, setting the stack locals and copying
    the string preserve both the source descriptor and the free metadata. -/
private theorem Inputs.oldVector (h : Inputs strict nan fuel start m stdin prior) :
    (vector h.allocated).load64 1658992 = some 6977981826203651#64 ∧
    (vector h.allocated).load32 1659000 = some 3#32 ∧
    CatAppletFree.Copied (copiedArg h.allocated) := by
  have fit := h.commandFits
  have c := (Mem.load32_eq_some_iff.mp h.oldHeap.chunk).2
  have n := (Mem.load32_eq_some_iff.mp h.oldHeap.next).2
  have b := (Mem.load32_eq_some_iff.mp h.oldHeap.bins).2
  have str := (Mem.load64_eq_some_iff.mp h.oldString).2
  have len := (Mem.load32_eq_some_iff.mp h.oldLength).2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals
    simp (disch := simp only [Mem.size_write32, Mem.size_write64]; omega) only
      [Inputs.allocated, CatAppletAlloc.reserveVector, copiedArg, vector, Mem.load64_eq_some, Mem.load32_eq_some]
    simp (disch := decide) only [Mem.read64_write32_disjoint, Mem.read32_write32_disjoint,
      Mem.read32_write64_disjoint, str, len, c, n, b]

private theorem Inputs.releasedSize (h : Inputs strict nan fuel start m stdin prior) :
    h.released.size = h.allocated.size := by
  simp only [Inputs.released, CatAppletFree.released, CatAppletFree.t816_1658992,
    CatHeapTrace.Trace.effect, copiedArg, vector, Mem.size_write32, Mem.size_write64]

private theorem Inputs.nameSize (h : Inputs strict nan fuel start m stdin prior) :
    (validatedName h.command).size = h.allocated.size := by
  change (CatAppletName.validated (args h.released)).size = _
  rw [CatAppletName.validated, CatUtilityName.descriptorAt]
  simp only [Mem.size_write32, (CatAppletName.preserved (args h.released)).size]
  simp only [args, Mem.size_write32, Mem.size_write64, h.releasedSize]

private theorem Inputs.nameBufFits (h : Inputs strict nan fuel start m stdin prior) :
    1658995 ≤ h.nameBuf.size := by
  rw [Inputs.nameBuf, CatAppletAlloc.nameSize, h.nameSize]
  exact Nat.le_trans (by decide) h.allocatedFits

/-- The path-component search and UTF-8 validation use only the stack.
    Their stores preserve the list built by the earlier vector free. -/
private theorem Inputs.nameWord (h : Inputs strict nan fuel start m stdin prior)
    (a : Nat) (lo : 1624160 ≤ a) (hi : a+4 ≤ 1669916) :
    (validatedName h.command).load32 a = some (h.released.read32 a) := by
  rw [Mem.load32_eq_some (by rw [h.nameSize]; exact Nat.le_trans hi h.allocatedFits)]
  change some ((CatAppletName.validated (args h.released)).read32 a) = _
  simp (disch := omega) only [CatAppletName.validated, CatUtilityName.descriptorAt,
    Mem.read32_write32_disjoint]
  rw [(CatAppletName.preserved (args h.released)).read32 (by omega)]
  simp (disch := omega) only [args, Mem.read32_write32_disjoint, Mem.read32_write64_disjoint]

/-- All five reads made by the second malloc follow from the first malloc,
    the intervening free, and the original pointer to the top chunk. -/
private theorem Inputs.nameAllocation (h : Inputs strict nan fuel start m stdin prior) :
    f813 (wasi strict nan) (fuel+10) (CatAppletName.validated (args h.released))
      (mid start stdin prior) 982352#32 0#32 3#32 =
    .ok [.i32 1658992#32] ⟨h.nameBuf, [.i32 982352#32, .i32 0#32], mid start stdin prior⟩ := by
  have fit := h.commandFits
  apply CatAppletAlloc.name _ _ (validatedName h.command)
  · rw [h.nameSize]
    exact Nat.le_trans (by decide) h.allocatedFits
  all_goals
    rw [h.nameWord _ (by decide) (by decide)]
    simp only [Inputs.released, Inputs.allocated, CatAppletFree.released,
      CatAppletFree.t816_1658992, CatHeapTrace.Trace.effect, copiedArg, vector,
      CatAppletAlloc.reserveVector]
    try simp (disch := decide) only [Mem.read32_write32_disjoint, Mem.read32_write64_disjoint,
      (Mem.load32_eq_some_iff.mp h.commandTop).2]
  all_goals
    rw [Mem.read32_write32_same (by simp only [Mem.size_write32, Mem.size_write64]; omega)]

private theorem Inputs.releasedFits (h : Inputs strict nan fuel start m stdin prior) :
    982559 ≤ h.released.size := by
  rw [h.releasedSize]
  exact Nat.le_trans (by decide) h.allocatedFits

/-- The descriptor and the string pointer and length are read back from
    earlier stores, across all writes made by the first free. -/
private theorem Inputs.newVector (h : Inputs strict nan fuel start m stdin prior) :
    h.released.load64 982528 = some 7172183067459585#64 ∧
    (args h.released).load32 1669908 = some 1624688#32 ∧
    (args h.released).load32 1669912 = some 3#32 := by
  have fit := h.allocatedFits
  have copied : (copiedArg h.allocated).load64 1669904 =
      some (CatWordPairs.pair 3#32 1624688#32) :=
    CatWordPairs.long_written _ _ 6977981826203651#64
      (by simp only [vector, Mem.size_write32]; omega)
  have ptr := (Mem.load32_eq_some_iff.mp (CatWordPairs.split_pair copied).2).2
  change (copiedArg h.allocated).read32 1669908 = 1624688#32 at ptr
  refine ⟨?_, ?_, ?_⟩
  · rw [Mem.load64_eq_some (by rw [h.releasedSize]; omega), CatWordPairs.read_pair]
    simp only [Inputs.released, CatAppletFree.released, CatAppletFree.t816_1658992,
      CatHeapTrace.Trace.effect, copiedArg, vector, Nat.reduceAdd]
    simp (disch := decide) only [Mem.read32_write32_disjoint, Mem.read32_write64_disjoint]
    rw [Mem.read32_write32_same (by simp only [Mem.size_write32]; omega),
      Mem.read32_write32_same (by simp only [Mem.size_write32]; omega)]
    rfl
  · rw [Mem.load32_eq_some (by
      simp only [args, Mem.size_write32, Mem.size_write64, h.releasedSize]
      omega)]
    simp only [args, Inputs.released, CatAppletFree.released, CatAppletFree.t816_1658992,
      CatHeapTrace.Trace.effect]
    simp (disch := decide) only [Mem.read32_write32_disjoint, Mem.read32_write64_disjoint, ptr]
  · rw [Mem.load32_eq_some (by
      simp only [args, Mem.size_write32, Mem.size_write64, h.releasedSize]
      omega)]
    simp only [args, Inputs.released, CatAppletFree.released, CatAppletFree.t816_1658992,
      CatHeapTrace.Trace.effect, copiedArg]
    simp (disch := decide) only [Mem.read32_write32_disjoint, Mem.read32_write64_disjoint]
    rw [Mem.read32_write32_same (by simp only [vector, Mem.size_write32]; omega)]

/-- The parser's sentinel, command tag and name bytes survive the copy
    and the allocator's update to the small-bin list. -/
private theorem Inputs.kept (h : Inputs strict nan fuel start m stdin prior) :
    (args h.released).load32 983012 = some 136#32 ∧
    (args h.released).load32 982840 = some 4294967295#32 ∧
    CatAppletName.bytes (args h.released) := by
  have fit := h.commandFits
  have tag := (Mem.load32_eq_some_iff.mp h.commandTag).2
  have sent := (Mem.load32_eq_some_iff.mp h.sentinel).2
  have c := (Mem.load8_eq_some_iff.mp h.nameBytes.1).2
  have a := (Mem.load8_eq_some_iff.mp h.nameBytes.2.1).2
  have t := (Mem.load8_eq_some_iff.mp h.nameBytes.2.2).2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals
    simp (disch := simp only [Mem.size_write32, Mem.size_write64]; omega) only
      [args, Inputs.released, CatAppletFree.released, CatAppletFree.t816_1658992,
       CatHeapTrace.Trace.effect, Inputs.allocated, CatAppletAlloc.reserveVector,
       copiedArg, vector, Mem.load32_eq_some, Mem.load8_eq_some]
    simp (disch := decide) only [Mem.read8_write32_disjoint, Mem.read8_write64_disjoint,
      Mem.read32_write32_disjoint, Mem.read32_write64_disjoint, tag, sent, c, a, t]

private theorem Inputs.parsedMatchesFits (h : Inputs strict nan fuel start m stdin prior) :
    982424 ≤ h.parsedMatches.size :=
  Nat.le_trans (by decide) (Mem.load64_eq_some_iff.mp h.load982444At42).1

private theorem Inputs.flag13Fits (h : Inputs strict nan fuel start m stdin prior) :
    982720 ≤ (after13 (argMatches h.parsedMatches)).size :=
  Nat.le_trans (by decide) (Mem.load32_eq_some_iff.mp h.load1679300At89).1

theorem ready (h : Inputs strict nan fuel start m stdin prior) :
    CatStdinDrain.Ready m 8192#32 := by
  obtain ⟨fit, unlocked, cap, cursor, ending⟩ := ready_words h.bufferMem 1680928#32 h.bufferFit
  rw [← h.post]
  exact ⟨fit, unlocked, cap, by decide, cursor, ending⟩

private def StatusWords (n : Mem) : Prop :=
  n.load8 982477 = some 0#8 ∧ n.load32 982492 = some 0#32 ∧ n.load32 982484 = some 0#32

private theorem statusWrites (n : Mem) (h : StatusWords n) :
    StatusWords (preheader (initialized n 1680928#32)) := by
  simp (disch := decide) only [StatusWords, preheader, stat, initialized,
    Wasi.load8_after_away, Wasi.load32_after_away] at h ⊢
  exact h

private theorem statusMalloc (n : Mem) (h : StatusWords n) :
    StatusWords (CatAppletAlloc.reserveBuffer (initializing (typed n))) := by
  simp (disch := decide) only [StatusWords, CatAppletAlloc.reserveBuffer, initializing, typed,
    Mem.load8_eq_some_iff, Mem.load32_eq_some_iff, Mem.size_write8, Mem.size_write32,
    Mem.size_write64, Mem.read8_write32_disjoint, Mem.read8_write8_disjoint, Mem.read8_write64_disjoint,
    Mem.read32_write32_disjoint, Mem.read32_write8_disjoint, Mem.read32_write64_disjoint] at h ⊢
  exact h

private theorem statusStores (a : Mem) (fit : 982496 ≤ a.size) :
    StatusWords (((a.write16 982476 1#16).write32 982492 0#32).write64 982484 17179869184#64) := by
  have quiet : (a.write16 982476 1#16).read8 982477 = 0#8 := by
    have one := Mem.byte_writeN_in a 982476 2 1 1 (by omega) (by decide)
    unfold Mem.byte at one
    simp only [Nat.reduceAdd] at one
    simp only [Mem.write16, Mem.read8, Mem.readN, Mem.readLE, BitVec.reduceToNat, one]
    rfl
  let b := (a.write16 982476 1#16).write32 982492 0#32
  have pair : (b.write64 982484 17179869184#64).load64 982484 =
      some (CatWordPairs.pair 0#32 4#32) :=
    CatWordPairs.long_written b 982484 17179869184#64
      (by simp only [b, Mem.size_write32, Mem.size_write16]; omega)
  refine ⟨?_, ?_, (CatWordPairs.split_pair pair).1⟩
  · rw [Mem.load8_eq_some (by simp only [Mem.size_write16, Mem.size_write32, Mem.size_write64]; omega),
      Mem.read8_write64_disjoint (by decide), Mem.read8_write32_disjoint (by decide), quiet]
  · rw [Mem.load32_eq_some (by simp only [Mem.size_write16, Mem.size_write32, Mem.size_write64]; omega),
      Mem.read32_write64_disjoint (by decide), Mem.read32_write32_same (by rw [Mem.size_write16]; omega)]

/-- The iterator stores all three fields tested at EOF. Neither the subsequent
    allocation nor stdin initialization and fdstat overlap those fields. -/
theorem status (h : Inputs strict nan fuel start m stdin prior) :
    m.load8 982477 = some 0#8 ∧ m.load32 982492 = some 0#32 ∧
    m.load32 982484 = some 0#32 := by
  rw [← h.post]
  apply statusWrites
  apply statusMalloc
  unfold iterator
  apply statusStores
  have fit := h.flag13Fits
  simp only [Mem.size_write8, Mem.size_write64, lineTail, lineHead, options, Mem.size_write32]
  omega

#print axioms status

private theorem stores2 (h : Inputs strict nan fuel start m stdin prior) :
    let m3 := h.allocated.write32 982536 0#32
    let m4 := m3.write32 982532 1669904#32
    let m6 := (vector h.allocated).write32 1669912 3#32
    Mem.store32 h.allocated 982536 0#32 = some m3 ∧
    Mem.store32 m3 982532 1669904#32 = some m4 ∧
    Mem.store32 m4 982528 1#32 = some (vector h.allocated) ∧
    Mem.store32 (vector h.allocated) 1669912 3#32 = some m6 ∧
    Mem.store64 m6 1669904 6977981826203651#64 = some (copiedArg h.allocated) := by
  have fit := h.allocatedFits
  simp only [vector, copiedArg]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply Mem.store32_eq_some
    omega
  · apply Mem.store32_eq_some
    simp only [Mem.size_write8, Mem.size_write16, Mem.size_write32, Mem.size_write64] <;> omega
  · apply Mem.store32_eq_some
    simp only [Mem.size_write8, Mem.size_write16, Mem.size_write32, Mem.size_write64] <;> omega
  · apply Mem.store32_eq_some
    simp only [Mem.size_write8, Mem.size_write16, Mem.size_write32, Mem.size_write64] <;> omega
  · apply Mem.store64_eq_some
    simp only [Mem.size_write8, Mem.size_write16, Mem.size_write32, Mem.size_write64] <;> omega

private theorem stores8 (h : Inputs strict nan fuel start m stdin prior) :
    let m9 := h.released.write64 982496 7172183067459585#64
    let m11 := (args h.released).write8 982558 0#8
    let m12 := m11.write8 982536 255#8
    let m13 := m12.write32 982532 3#32
    let m14 := m13.write32 982528 1624688#32
    Mem.store64 h.released 982496 7172183067459585#64 = some m9 ∧
    Mem.store32 m9 982504 1#32 = some (args h.released) ∧
    Mem.store8 (args h.released) 982558 0#8 = some m11 ∧
    Mem.store8 m11 982536 255#8 = some m12 ∧
    Mem.store32 m12 982532 3#32 = some m13 ∧
    Mem.store32 m13 982528 1624688#32 = some m14 ∧
    Mem.store16 m14 982556 513#16 = some (path h.released) := by
  have fit := h.releasedFits
  simp only [args, path]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply Mem.store64_eq_some
    omega
  · apply Mem.store32_eq_some
    simp only [Mem.size_write8, Mem.size_write16, Mem.size_write32, Mem.size_write64] <;> omega
  · apply Mem.store8_eq_some
    simp only [Mem.size_write8, Mem.size_write16, Mem.size_write32, Mem.size_write64] <;> omega
  · apply Mem.store8_eq_some
    simp only [Mem.size_write8, Mem.size_write16, Mem.size_write32, Mem.size_write64] <;> omega
  · apply Mem.store32_eq_some
    simp only [Mem.size_write8, Mem.size_write16, Mem.size_write32, Mem.size_write64] <;> omega
  · apply Mem.store32_eq_some
    simp only [Mem.size_write8, Mem.size_write16, Mem.size_write32, Mem.size_write64] <;> omega
  · apply Mem.store16_eq_some
    simp only [Mem.size_write8, Mem.size_write16, Mem.size_write32, Mem.size_write64] <;> omega

private theorem stores18 (h : Inputs strict nan fuel start m stdin prior) :
    let m19 := h.nameBuf.copied 1658992 1624688 3
    let m20 := m19.write32 982848 3#32
    let m21 := m20.write32 982844 1658992#32
    Mem.copy h.nameBuf 1658992 1624688 3 = some m19 ∧
    Mem.store32 m19 982848 3#32 = some m20 ∧
    Mem.store32 m20 982844 1658992#32 = some m21 ∧
    Mem.store32 m21 982840 3#32 = some (commandName h.nameBuf) := by
  have fit := h.nameBufFits
  have copied : (h.nameBuf.copied 1658992 1624688 3).size = h.nameBuf.size :=
    Mem.size_copied _ _ _ _ (by omega) (by omega)
  simp only [commandName]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Mem.copy_eq_some (by omega) (by omega)
  · apply Mem.store32_eq_some
    simp only [Mem.size_write8, Mem.size_write16, Mem.size_write32, Mem.size_write64, copied] <;> omega
  · apply Mem.store32_eq_some
    simp only [Mem.size_write8, Mem.size_write16, Mem.size_write32, Mem.size_write64, copied] <;> omega
  · apply Mem.store32_eq_some
    simp only [Mem.size_write8, Mem.size_write16, Mem.size_write32, Mem.size_write64, copied] <;> omega

private theorem stores26 (h : Inputs strict nan fuel start m stdin prior) :
    let m29 := (matchB h.parsedMatches).write32 982404 11#32
    let m30 := m29.write32 982400 1679296#32
    Mem.store64 h.parsedMatches 982408 7213139875594256#64 = some (matchA h.parsedMatches) ∧
    Mem.store64 (matchA h.parsedMatches) 982416 11#64 = some (matchB h.parsedMatches) ∧
    Mem.store32 (matchB h.parsedMatches) 982404 11#32 = some m29 ∧
    Mem.store32 m29 982400 1679296#32 = some m30 ∧
    Mem.store32 m30 982396 16#32 = some (argMatches h.parsedMatches) := by
  have fit := h.parsedMatchesFits
  simp only [matchA, matchB, argMatches]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply Mem.store64_eq_some
    omega
  · apply Mem.store64_eq_some
    simp only [Mem.size_write8, Mem.size_write16, Mem.size_write32, Mem.size_write64] <;> omega
  · apply Mem.store32_eq_some
    simp only [Mem.size_write8, Mem.size_write16, Mem.size_write32, Mem.size_write64] <;> omega
  · apply Mem.store32_eq_some
    simp only [Mem.size_write8, Mem.size_write16, Mem.size_write32, Mem.size_write64] <;> omega
  · apply Mem.store32_eq_some
    simp only [Mem.size_write8, Mem.size_write16, Mem.size_write32, Mem.size_write64] <;> omega

private theorem stores44 (h : Inputs strict nan fuel start m stdin prior) :
    let m45 := (after13 (argMatches h.parsedMatches)).write8 982430 0#8
    let m46 := m45.write8 982428 0#8
    let m47 := m46.write8 982427 0#8
    let m48 := m47.write8 982431 0#8
    let m50 := (options (after13 (argMatches h.parsedMatches))).write32 982713 538976288#32
    let m52 := (lineHead (after13 (argMatches h.parsedMatches))).write32 982716 154214432#32
    let m53 := m52.write64 982432 3472328296227680304#64
    let m54 := m53.write64 982440 3472328296227680304#64
    let m55 := m54.write64 982448 3472328296227680304#64
    let m56 := m55.write64 982464 128849018905#64
    let m58 := (lineTail (after13 (argMatches h.parsedMatches))).write64 982456 662345942550192176#64
    let m59 := m58.write8 982478 0#8
    let m60 := m59.write16 982476 1#16
    let m61 := m60.write32 982492 0#32
    Mem.store8 (after13 (argMatches h.parsedMatches)) 982430 0#8 = some m45 ∧
    Mem.store8 m45 982428 0#8 = some m46 ∧
    Mem.store8 m46 982427 0#8 = some m47 ∧
    Mem.store8 m47 982431 0#8 = some m48 ∧
    Mem.store8 m48 982429 0#8 = some (options (after13 (argMatches h.parsedMatches))) ∧
    Mem.store32 (options (after13 (argMatches h.parsedMatches))) 982713 538976288#32 = some m50 ∧
    Mem.store8 m50 982712 48#8 = some (lineHead (after13 (argMatches h.parsedMatches))) ∧
    Mem.store32 (lineHead (after13 (argMatches h.parsedMatches))) 982716 154214432#32 = some m52 ∧
    Mem.store64 m52 982432 3472328296227680304#64 = some m53 ∧
    Mem.store64 m53 982440 3472328296227680304#64 = some m54 ∧
    Mem.store64 m54 982448 3472328296227680304#64 = some m55 ∧
    Mem.store64 m55 982464 128849018905#64 = some m56 ∧
    Mem.store32 m56 982472 31#32 = some (lineTail (after13 (argMatches h.parsedMatches))) ∧
    Mem.store64 (lineTail (after13 (argMatches h.parsedMatches))) 982456 662345942550192176#64 = some m58 ∧
    Mem.store8 m58 982478 0#8 = some m59 ∧
    Mem.store16 m59 982476 1#16 = some m60 ∧
    Mem.store32 m60 982492 0#32 = some m61 ∧
    Mem.store64 m61 982484 17179869184#64 = some (iterator (after13 (argMatches h.parsedMatches))) := by
  have fit := h.flag13Fits
  simp only [options, lineHead, lineTail, iterator]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply Mem.store8_eq_some
    omega
  · apply Mem.store8_eq_some
    simp only [Mem.size_write8, Mem.size_write16, Mem.size_write32, Mem.size_write64] <;> omega
  · apply Mem.store8_eq_some
    simp only [Mem.size_write8, Mem.size_write16, Mem.size_write32, Mem.size_write64] <;> omega
  · apply Mem.store8_eq_some
    simp only [Mem.size_write8, Mem.size_write16, Mem.size_write32, Mem.size_write64] <;> omega
  · apply Mem.store8_eq_some
    simp only [Mem.size_write8, Mem.size_write16, Mem.size_write32, Mem.size_write64] <;> omega
  · apply Mem.store32_eq_some
    simp only [Mem.size_write8, Mem.size_write16, Mem.size_write32, Mem.size_write64] <;> omega
  · apply Mem.store8_eq_some
    simp only [Mem.size_write8, Mem.size_write16, Mem.size_write32, Mem.size_write64] <;> omega
  · apply Mem.store32_eq_some
    simp only [Mem.size_write8, Mem.size_write16, Mem.size_write32, Mem.size_write64] <;> omega
  · apply Mem.store64_eq_some
    simp only [Mem.size_write8, Mem.size_write16, Mem.size_write32, Mem.size_write64] <;> omega
  · apply Mem.store64_eq_some
    simp only [Mem.size_write8, Mem.size_write16, Mem.size_write32, Mem.size_write64] <;> omega
  · apply Mem.store64_eq_some
    simp only [Mem.size_write8, Mem.size_write16, Mem.size_write32, Mem.size_write64] <;> omega
  · apply Mem.store64_eq_some
    simp only [Mem.size_write8, Mem.size_write16, Mem.size_write32, Mem.size_write64] <;> omega
  · apply Mem.store32_eq_some
    simp only [Mem.size_write8, Mem.size_write16, Mem.size_write32, Mem.size_write64] <;> omega
  · apply Mem.store64_eq_some
    simp only [Mem.size_write8, Mem.size_write16, Mem.size_write32, Mem.size_write64] <;> omega
  · apply Mem.store8_eq_some
    simp only [Mem.size_write8, Mem.size_write16, Mem.size_write32, Mem.size_write64] <;> omega
  · apply Mem.store16_eq_some
    simp only [Mem.size_write8, Mem.size_write16, Mem.size_write32, Mem.size_write64] <;> omega
  · apply Mem.store32_eq_some
    simp only [Mem.size_write8, Mem.size_write16, Mem.size_write32, Mem.size_write64] <;> omega
  · apply Mem.store64_eq_some
    simp only [Mem.size_write8, Mem.size_write16, Mem.size_write32, Mem.size_write64] <;> omega

/- Each section abstracts just its successor and callee functions while
   simplifying the equations. The auxiliary lemma keeps Lean from
   expanding untaken continuations during kernel checking. Specialization
   reinstates the exact functions and equations of the canonical lift. -/
private theorem move_argv (h : Inputs strict nan fuel start m stdin prior) :
    f17.n0 (wasi strict nan) (fuel+11) start ⟨Wasi.catInitial stdin, prior⟩ 1048384#32 0#32 1048512#32 0#32
      0#32 0#32 0#32 0#32 0#32 0#32
      0#32 0#32 0#32 0#64 0#32 0#32 0#32 0#32 0#64 0#32 0#32 0#32 0#64 0#64 0#64 0#64 0#64 0#32 0#32
      0#32 0#64 0#32 0#64 0#32 0#32 0#32 0#32 0#64 0#32 0#64 =
    f17.n4 (wasi strict nan) (fuel+11) h.released (mid start stdin prior) 982368#32 0#32 1#32 982368#32
      1624748#32 1624748#32
      1659004#32 1#32 1659004#32 1658992#32 1669916#32 1669904#32 1#32 6977981826203651#64 0#32 0#32
      0#32 0#32 0#64 0#32 0#32 0#32 0#64 0#64 0#64 0#64 0#64 0#32 0#32 0#32 0#64 0#32 0#64 0#32 0#32
      0#32 0#32 0#64 0#32 0#64 := by
  have e0 := @f17.n0.eq Wasi.State
  have e2 := @f17.n2.eq Wasi.State
  have e6 := @f17.n6.eq Wasi.State
  have e7 := @f17.n7.eq Wasi.State
  have e13 := @f17.n13.eq Wasi.State
  have e19 := @f17.n19.eq Wasi.State
  have e29 := @f17.n29.eq_succ Wasi.State
  have e41 := @f17.n41.eq Wasi.State
  have e28 := @f17.n28.eq Wasi.State
  have e27 := @f17.n27.eq Wasi.State
  have callCommand := h.callCommand
  have callAllocated : f813 (wasi strict nan) (fuel+11) h.command (mid start stdin prior)
      982368#32 0#32 12#32 =
      .ok [.i32 1669904#32] ⟨h.allocated, [.i32 982368#32, .i32 0#32], mid start stdin prior⟩ :=
    CatAppletAlloc.vector _ _ _ _ h.commandFits h.commandTop h.oldHeap.bins h.victimSize h.victim
  have callReleased := CatAppletFree.callReleased (wasi strict nan) fuel _
    (mid start stdin prior) 982368#32 0#32 h.oldVector.2.2
  generalize @f17.n0 Wasi.State = n0, @f17.n2 Wasi.State = n2, @f17.n6 Wasi.State = n6,
    @f17.n7 Wasi.State = n7, @f17.n13 Wasi.State = n13, @f17.n19 Wasi.State = n19,
    @f17.n29 Wasi.State = n29, @f17.n41 Wasi.State = n41, @f17.n28 Wasi.State = n28,
    @f17.n27 Wasi.State = n27, @f17.n4 Wasi.State = n4, @f18 Wasi.State = f18,
    @f813 Wasi.State = f813, @f816 Wasi.State = f816
    at e0 e2 e6 e7 e13 e19 e29 e41 e28 e27 callCommand callAllocated callReleased ⊢
  as_aux_lemma =>
    obtain ⟨s3, s4, s5, s6, s7⟩ := stores2 h
    applet_step [e0, callCommand, h.load1048532At0, h.load1048528At0, h.load1048524At0,
      h.load1048520At0, h.load1048516At0, h.load1048512At0]
    applet_step [e2]
    applet_step [e6, callAllocated]
    applet_step [e7, s3, s4, s5]
    applet_step [e13]
    applet_step [e19]
    applet_step [e29, h.oldVector.1, h.oldVector.2.1, s6, s7]
    applet_step [e41]
    applet_step [e28, callReleased]
    applet_step [e27]

private theorem prepare_path (h : Inputs strict nan fuel start m stdin prior) :
    f17.n4 (wasi strict nan) (fuel+11) h.released (mid start stdin prior) 982368#32 0#32 1#32 982368#32
      1624748#32 1624748#32
      1659004#32 1#32 1659004#32 1658992#32 1669916#32 1669904#32 1#32 6977981826203651#64 0#32 0#32
      0#32 0#32 0#64 0#32 0#32 0#32 0#64 0#64 0#64 0#64 0#64 0#32 0#32 0#32 0#64 0#32 0#64 0#32 0#32
      0#32 0#32 0#64 0#32 0#64 =
    f17.n23 (wasi strict nan) (fuel+11) (args h.released) (mid start stdin prior) 982368#32 0#32 1624688#32
      982368#32 1624748#32
      1624748#32 0#32 1#32 0#32 1658992#32 3#32 1669904#32 1#32 6977981826203651#64 0#32 0#32 0#32
      0#32 0#64 0#32 0#32 0#32 0#64 0#64 0#64 0#64 0#64 0#32 0#32 0#32 0#64 0#32 0#64 0#32 0#32 0#32
      0#32 0#64 0#32 0#64 := by
  have e4 := @f17.n4.eq Wasi.State
  have e8 := @f17.n8.eq Wasi.State
  have e15 := @f17.n15.eq Wasi.State
  have e22 := @f17.n22.eq Wasi.State
  generalize @f17.n4 Wasi.State = n4, @f17.n8 Wasi.State = n8, @f17.n15 Wasi.State = n15,
    @f17.n22 Wasi.State = n22, @f17.n23 Wasi.State = n23
    at e4 e8 e15 e22 ⊢
  as_aux_lemma =>
    obtain ⟨s9, s10, s11, s12, s13, s14, s15⟩ := stores8 h
    applet_step [e4, h.newVector.1, h.kept.1, s9, s10]
    have argsLoaded := argument_words _ h.releasedFits
    applet_step [e8, argsLoaded.1]
    applet_step [e15, argsLoaded.2, h.newVector.2.1, h.newVector.2.2]
    applet_step [e22, h.kept.2.2.1]

private theorem split_name (h : Inputs strict nan fuel start m stdin prior) :
    f17.n23 (wasi strict nan) (fuel+11) (args h.released) (mid start stdin prior) 982368#32 0#32 1624688#32
      982368#32 1624748#32
      1624748#32 0#32 1#32 0#32 1658992#32 3#32 1669904#32 1#32 6977981826203651#64 0#32 0#32 0#32
      0#32 0#64 0#32 0#32 0#32 0#64 0#64 0#64 0#64 0#64 0#32 0#32 0#32 0#64 0#32 0#64 0#32 0#32 0#32
      0#32 0#64 0#32 0#64 =
    f17.n14 (wasi strict nan) (fuel+11) (commandName h.nameBuf) (mid start stdin prior) 982368#32 0#32 3#32
      982368#32 1624748#32
      1624748#32 1624688#32 1#32 1#32 1658992#32 1658992#32 1669904#32 1#32 6977981826203651#64 0#32
      0#32 0#32 0#32 0#64 0#32 0#32 0#32 0#64 0#64 0#64 0#64 0#64 0#32 0#32 0#32 0#64 0#32 0#64 0#32
      0#32 0#32 0#32 0#64 0#32 0#64 := by
  have e23 := @f17.n23.eq Wasi.State
  have e33 := @f17.n33.eq Wasi.State
  have e34 := @f17.n34.eq Wasi.State
  have name : CatAppletName.bytes (args h.released) :=
    h.kept.2.2
  have callComponent : f20 (wasi strict nan) (fuel+11) (path h.released) (mid start stdin prior)
      982368#32 0#32 1048232#32 982528#32 =
      .ok [] ⟨CatAppletName.componentMemory (args h.released), [.i32 982368#32, .i32 0#32],
        mid start stdin prior⟩ :=
    CatAppletName.component _ _ _ _ name
  have callValidated := CatAppletName.validate (wasi strict nan) fuel (mid start stdin prior) _ name
  have callNameBuf : f22 (wasi strict nan) (fuel+11) (CatAppletName.validated (args h.released))
      (mid start stdin prior) 982368#32 0#32 3#32 1#32 =
      .ok [.i32 1658992#32] ⟨h.nameBuf, [.i32 982368#32, .i32 0#32], mid start stdin prior⟩ :=
    CatAppletName.allocate _ (fuel+10) _ _ _ h.nameAllocation
  obtain ⟨tag, ptr, len, valid, sentinel, size, src⟩ :=
    CatAppletName.fields _ name h.kept.2.1
  generalize @f17.n23 Wasi.State = n23, @f17.n33 Wasi.State = n33, @f17.n34 Wasi.State = n34,
    @f17.n14 Wasi.State = n14, @f20 Wasi.State = f20, @f21 Wasi.State = f21,
    @f22 Wasi.State = f22
    at e23 e33 e34 callComponent callValidated callNameBuf ⊢
  as_aux_lemma =>
    obtain ⟨s9, s10, s11, s12, s13, s14, s15⟩ := stores8 h
    obtain ⟨s19, s20, s21, s22⟩ := stores18 h
    applet_step [e23, callComponent, tag, ptr, len, callValidated, valid, sentinel,
      size, s11, s12, s13, s14, s15]
    applet_step [e33, src, callNameBuf, s19]
    applet_step [e34, s20, s21, s22]

private theorem parse_args (h : Inputs strict nan fuel start m stdin prior) :
    f17.n14 (wasi strict nan) (fuel+11) (commandName h.nameBuf) (mid start stdin prior) 982368#32 0#32 3#32
      982368#32 1624748#32
      1624748#32 1624688#32 1#32 1#32 1658992#32 1658992#32 1669904#32 1#32 6977981826203651#64 0#32
      0#32 0#32 0#32 0#64 0#32 0#32 0#32 0#64 0#64 0#64 0#64 0#64 0#32 0#32 0#32 0#64 0#32 0#64 0#32
      0#32 0#32 0#32 0#64 0#32 0#64 =
    f17.n42 (wasi strict nan) (fuel+11) h.parsedMatches (mid start stdin prior) 982368#32 0#32 0#32
      982368#32 1624748#32 1624748#32
      1624688#32 1#32 1679296#32 1658992#32 16#32 1669904#32 1#32 6977981826203651#64 0#32 0#32 0#32
      0#32 0#64 0#32 0#32 0#32 0#64 0#64 0#64 0#64 0#64 0#32 0#32 0#32 0#64 0#32 0#64 0#32 0#32 0#32
      0#32 0#64 0#32 0#64 := by
  have e14 := @f17.n14.eq Wasi.State
  have e21 := @f17.n21.eq_succ Wasi.State
  have e32 := @f17.n32.eq Wasi.State
  have e45 := @f17.n45.eq Wasi.State
  have e20 := @f17.n20.eq Wasi.State
  have e31 := @f17.n31.eq Wasi.State
  have e30 := @f17.n30.eq Wasi.State
  have callParsed : f26 (wasi strict nan) (fuel+11) (commandName h.nameBuf) (mid start stdin prior)
      982368#32 0#32 982432#32 982688#32 982496#32 1#32 =
      .ok [] ⟨h.parsed, [.i32 982368#32, .i32 0#32], mid start stdin prior⟩ := h.callParsed
  have callReleasedName := CatAppletFree.callReleasedName (wasi strict nan) fuel _
    (mid start stdin prior) 982368#32 0#32 h.parsedLayout
  have callReleasedArgs := CatAppletFree.callReleasedArgs (wasi strict nan) fuel _
    (mid start stdin prior) 982368#32 0#32 h.parsedLayout
  have callParsedMatches := h.callParsedMatches
  generalize @f17.n14 Wasi.State = n14, @f17.n21 Wasi.State = n21, @f17.n32 Wasi.State = n32,
    @f17.n45 Wasi.State = n45, @f17.n20 Wasi.State = n20, @f17.n31 Wasi.State = n31,
    @f17.n30 Wasi.State = n30, @f17.n42 Wasi.State = n42, @f26 Wasi.State = f26,
    @f816 Wasi.State = f816, @f28 Wasi.State = f28
    at e14 e21 e32 e45 e20 e31 e30 callParsed callReleasedName callReleasedArgs callParsedMatches ⊢
  as_aux_lemma =>
    applet_step [e14, callParsed, h.load982500At14, h.load982504At14]
    applet_step [e21, h.load1669904At21, h.load1669908At21, callReleasedName]
    applet_step [e32]
    applet_step [e45]
    applet_step [e20, CatAppletFree.count _ h.count]
    applet_step [e31, callReleasedArgs]
    applet_step [e30, callParsedMatches, h.load982436At30, h.load982432At30]

private theorem read_options (h : Inputs strict nan fuel start m stdin prior) :
    f17.n42 (wasi strict nan) (fuel+11) h.parsedMatches (mid start stdin prior) 982368#32 0#32 0#32
      982368#32 1624748#32 1624748#32
      1624688#32 1#32 1679296#32 1658992#32 16#32 1669904#32 1#32 6977981826203651#64 0#32 0#32 0#32
      0#32 0#64 0#32 0#32 0#32 0#64 0#64 0#64 0#64 0#64 0#32 0#32 0#32 0#64 0#32 0#64 0#32 0#32 0#32
      0#32 0#64 0#32 0#64 =
    f17.n89 (wasi strict nan) (fuel+11) (fuel+11) (after13 (argMatches h.parsedMatches)) (mid start stdin prior) 982368#32 0#32 0#32
      982368#32 1624748#32 0#32
      1624688#32 1#32 1679296#32 1658992#32 88#32 0#32 1#32 6977981826203651#64 0#32 0#32 0#32 0#32
      0#64 0#32 0#32 0#32 0#64 0#64 0#64 0#64 0#64 0#32 0#32 0#32 0#64 0#32 0#64 0#32 0#32 0#32 0#32
      0#64 0#32 0#64 := by
  have e42 := @f17.n42.eq Wasi.State
  have e55 := @f17.n55.eq Wasi.State
  have e64 := @f17.n64.eq Wasi.State
  have e73 := @f17.n73.eq Wasi.State
  have e81 := @f17.n81.eq Wasi.State
  have high0 : CatAppletFlags.Above (argMatches h.parsedMatches) (argMatches h.parsedMatches) := Mem.EqOn.refl _ _
  have getFlag1 : f29 (wasi strict nan) (fuel+11) (argMatches h.parsedMatches) (mid start stdin prior)
      982368#32 0#32 982396#32 1111769#32 15#32 =
      .ok [.i32 0#32] ⟨after1 (argMatches h.parsedMatches), [.i32 982368#32, .i32 0#32], mid start stdin prior⟩ :=
    CatAppletFlags.number_nonblank strict nan fuel _ h.layout high0 h.compareFuel
  have high1 : CatAppletFlags.Above (argMatches h.parsedMatches) (after1 (argMatches h.parsedMatches)) :=
    (high0.trans (CatAppletFlags.enter _ 1111769#32 15#32)).trans (CatAppletFlags.leave _)
  have getFlag2 : f29 (wasi strict nan) (fuel+11) (after1 (argMatches h.parsedMatches)) (mid start stdin prior)
      982368#32 0#32 982396#32 1111806#32 6#32 =
      .ok [.i32 0#32] ⟨after2 (argMatches h.parsedMatches), [.i32 982368#32, .i32 0#32], mid start stdin prior⟩ :=
    CatAppletFlags.number strict nan fuel _ h.layout high1 h.compareFuel
  have high2 : CatAppletFlags.Above (argMatches h.parsedMatches) (after2 (argMatches h.parsedMatches)) :=
    (high1.trans (CatAppletFlags.enter _ 1111806#32 6#32)).trans (CatAppletFlags.leave _)
  have getFlag3 : f29 (wasi strict nan) (fuel+11) (after2 (argMatches h.parsedMatches)) (mid start stdin prior)
      982368#32 0#32 982396#32 1111812#32 8#32 =
      .ok [.i32 0#32] ⟨after3 (argMatches h.parsedMatches), [.i32 982368#32, .i32 0#32], mid start stdin prior⟩ :=
    CatAppletFlags.show_all strict nan fuel _ h.layout high2 h.compareFuel
  have high3 : CatAppletFlags.Above (argMatches h.parsedMatches) (after3 (argMatches h.parsedMatches)) :=
    (high2.trans (CatAppletFlags.enter _ 1111812#32 8#32)).trans (CatAppletFlags.leave _)
  have getFlag4 : f29 (wasi strict nan) (fuel+11) (after3 (argMatches h.parsedMatches)) (mid start stdin prior)
      982368#32 0#32 982396#32 1111800#32 1#32 =
      .ok [.i32 0#32] ⟨after4 (argMatches h.parsedMatches), [.i32 982368#32, .i32 0#32], mid start stdin prior⟩ :=
    CatAppletFlags.e strict nan fuel _ h.layout high3 h.compareFuel
  have high4 : CatAppletFlags.Above (argMatches h.parsedMatches) (after4 (argMatches h.parsedMatches)) :=
    (high3.trans (CatAppletFlags.enter _ 1111800#32 1#32)).trans (CatAppletFlags.leave _)
  have getFlag5 : f29 (wasi strict nan) (fuel+11) (after4 (argMatches h.parsedMatches)) (mid start stdin prior)
      982368#32 0#32 982396#32 1111801#32 1#32 =
      .ok [.i32 0#32] ⟨after5 (argMatches h.parsedMatches), [.i32 982368#32, .i32 0#32], mid start stdin prior⟩ :=
    CatAppletFlags.t strict nan fuel _ h.layout high4 h.compareFuel
  have high5 : CatAppletFlags.Above (argMatches h.parsedMatches) (after5 (argMatches h.parsedMatches)) :=
    (high4.trans (CatAppletFlags.enter _ 1111801#32 1#32)).trans (CatAppletFlags.leave _)
  have getFlag6 : f29 (wasi strict nan) (fuel+11) (after5 (argMatches h.parsedMatches)) (mid start stdin prior)
      982368#32 0#32 982396#32 1111784#32 16#32 =
      .ok [.i32 0#32] ⟨after6 (argMatches h.parsedMatches), [.i32 982368#32, .i32 0#32], mid start stdin prior⟩ :=
    CatAppletFlags.show_nonprinting strict nan fuel _ h.layout high5 h.compareFuel
  have high6 : CatAppletFlags.Above (argMatches h.parsedMatches) (after6 (argMatches h.parsedMatches)) :=
    (high5.trans (CatAppletFlags.enter _ 1111784#32 16#32)).trans (CatAppletFlags.leave _)
  have getFlag7 : f29 (wasi strict nan) (fuel+11) (after6 (argMatches h.parsedMatches)) (mid start stdin prior)
      982368#32 0#32 982396#32 1111829#32 9#32 =
      .ok [.i32 0#32] ⟨after7 (argMatches h.parsedMatches), [.i32 982368#32, .i32 0#32], mid start stdin prior⟩ :=
    CatAppletFlags.show_ends strict nan fuel _ h.layout high6 h.compareFuel
  have high7 : CatAppletFlags.Above (argMatches h.parsedMatches) (after7 (argMatches h.parsedMatches)) :=
    (high6.trans (CatAppletFlags.enter _ 1111829#32 9#32)).trans (CatAppletFlags.leave _)
  have getFlag8 : f29 (wasi strict nan) (fuel+11) (after7 (argMatches h.parsedMatches)) (mid start stdin prior)
      982368#32 0#32 982396#32 1111812#32 8#32 =
      .ok [.i32 0#32] ⟨after8 (argMatches h.parsedMatches), [.i32 982368#32, .i32 0#32], mid start stdin prior⟩ :=
    CatAppletFlags.show_all strict nan fuel _ h.layout high7 h.compareFuel
  have high8 : CatAppletFlags.Above (argMatches h.parsedMatches) (after8 (argMatches h.parsedMatches)) :=
    (high7.trans (CatAppletFlags.enter _ 1111812#32 8#32)).trans (CatAppletFlags.leave _)
  have getFlag9 : f29 (wasi strict nan) (fuel+11) (after8 (argMatches h.parsedMatches)) (mid start stdin prior)
      982368#32 0#32 982396#32 1111800#32 1#32 =
      .ok [.i32 0#32] ⟨after9 (argMatches h.parsedMatches), [.i32 982368#32, .i32 0#32], mid start stdin prior⟩ :=
    CatAppletFlags.e strict nan fuel _ h.layout high8 h.compareFuel
  have high9 : CatAppletFlags.Above (argMatches h.parsedMatches) (after9 (argMatches h.parsedMatches)) :=
    (high8.trans (CatAppletFlags.enter _ 1111800#32 1#32)).trans (CatAppletFlags.leave _)
  have getFlag10 : f29 (wasi strict nan) (fuel+11) (after9 (argMatches h.parsedMatches)) (mid start stdin prior)
      982368#32 0#32 982396#32 1111812#32 8#32 =
      .ok [.i32 0#32] ⟨after10 (argMatches h.parsedMatches), [.i32 982368#32, .i32 0#32], mid start stdin prior⟩ :=
    CatAppletFlags.show_all strict nan fuel _ h.layout high9 h.compareFuel
  have high10 : CatAppletFlags.Above (argMatches h.parsedMatches) (after10 (argMatches h.parsedMatches)) :=
    (high9.trans (CatAppletFlags.enter _ 1111812#32 8#32)).trans (CatAppletFlags.leave _)
  have getFlag11 : f29 (wasi strict nan) (fuel+11) (after10 (argMatches h.parsedMatches)) (mid start stdin prior)
      982368#32 0#32 982396#32 1111838#32 9#32 =
      .ok [.i32 0#32] ⟨after11 (argMatches h.parsedMatches), [.i32 982368#32, .i32 0#32], mid start stdin prior⟩ :=
    CatAppletFlags.show_tabs strict nan fuel _ h.layout high10 h.compareFuel
  have high11 : CatAppletFlags.Above (argMatches h.parsedMatches) (after11 (argMatches h.parsedMatches)) :=
    (high10.trans (CatAppletFlags.enter _ 1111838#32 9#32)).trans (CatAppletFlags.leave _)
  have getFlag12 : f29 (wasi strict nan) (fuel+11) (after11 (argMatches h.parsedMatches)) (mid start stdin prior)
      982368#32 0#32 982396#32 1111801#32 1#32 =
      .ok [.i32 0#32] ⟨after12 (argMatches h.parsedMatches), [.i32 982368#32, .i32 0#32], mid start stdin prior⟩ :=
    CatAppletFlags.t strict nan fuel _ h.layout high11 h.compareFuel
  have high12 : CatAppletFlags.Above (argMatches h.parsedMatches) (after12 (argMatches h.parsedMatches)) :=
    (high11.trans (CatAppletFlags.enter _ 1111801#32 1#32)).trans (CatAppletFlags.leave _)
  have getFlag13 : f29 (wasi strict nan) (fuel+11) (after12 (argMatches h.parsedMatches)) (mid start stdin prior)
      982368#32 0#32 982396#32 1111756#32 13#32 =
      .ok [.i32 0#32] ⟨after13 (argMatches h.parsedMatches), [.i32 982368#32, .i32 0#32], mid start stdin prior⟩ :=
    CatAppletFlags.squeeze_blank strict nan fuel _ h.layout high12 h.compareFuel
  generalize @f17.n42 Wasi.State = n42, @f17.n55 Wasi.State = n55, @f17.n64 Wasi.State = n64,
    @f17.n73 Wasi.State = n73, @f17.n81 Wasi.State = n81, @f17.n89 Wasi.State = n89,
    @f29 Wasi.State = f29
    at e42 e55 e64 e73 e81 getFlag1 getFlag2 getFlag3 getFlag4 getFlag5 getFlag6 getFlag7 getFlag8 getFlag9
      getFlag10 getFlag11 getFlag12 getFlag13 ⊢
  as_aux_lemma =>
    obtain ⟨s27, s28, s29, s30, s31⟩ := stores26 h
    applet_step [e42, h.load982444At42, h.load982452At42, h.load982440At42, getFlag1, getFlag2,
      s27, s28, s29, s30, s31]
    applet_step [e55, getFlag3, getFlag4, getFlag5, getFlag6]
    applet_step [e64, getFlag7, getFlag8, getFlag9]
    applet_step [e73, getFlag10, getFlag11, getFlag12]
    applet_step [e81, getFlag13]

private theorem find_files (h : Inputs strict nan fuel start m stdin prior) :
    f17.n89 (wasi strict nan) (fuel+11) (fuel+11) (after13 (argMatches h.parsedMatches)) (mid start stdin prior) 982368#32 0#32 0#32
      982368#32 1624748#32 0#32
      1624688#32 1#32 1679296#32 1658992#32 88#32 0#32 1#32 6977981826203651#64 0#32 0#32 0#32 0#32
      0#64 0#32 0#32 0#32 0#64 0#64 0#64 0#64 0#64 0#32 0#32 0#32 0#64 0#32 0#64 0#32 0#32 0#32 0#32
      0#64 0#32 0#64 =
    f17.n103 (wasi strict nan) (fuel+11) (after13 (argMatches h.parsedMatches)) (mid start stdin prior) 982368#32 0#32 0#32 982368#32
      1624748#32 0#32 1624688#32
      1679440#32 11#32 1658992#32 88#32 0#32 1#32 16768734776706384730#64 0#32 0#32 0#32 0#32
      1601765980019928199#64 0#32 0#32 0#32 0#64 0#64 0#64 0#64 0#64 0#32 0#32 0#32 0#64 0#32 0#64
      0#32 0#32 0#32 0#32 0#64 0#32 0#64 := by
  have e89 := @f17.n89.eq_succ Wasi.State
  have e97 := @f17.n97.eq Wasi.State
  have e102 := @f17.n102.eq Wasi.State
  generalize @f17.n89 Wasi.State = n89, @f17.n97 Wasi.State = n97, @f17.n102 Wasi.State = n102,
    @f17.n103 Wasi.State = n103
    at e89 e97 e102 ⊢
  as_aux_lemma =>
    applet_step [e89, h.load1679300At89, h.load1679296At89, h.load1111802At89]
    applet_step [e97, h.load982416At97, h.load982412At97, h.load1679440At97]
    applet_step [e102, h.load1679444At102, h.load1679452At102]

private theorem setup_iterator (h : Inputs strict nan fuel start m stdin prior) :
    f17.n103 (wasi strict nan) (fuel+11) (after13 (argMatches h.parsedMatches)) (mid start stdin prior) 982368#32 0#32 0#32 982368#32
      1624748#32 0#32 1624688#32
      1679440#32 11#32 1658992#32 88#32 0#32 1#32 16768734776706384730#64 0#32 0#32 0#32 0#32
      1601765980019928199#64 0#32 0#32 0#32 0#64 0#64 0#64 0#64 0#64 0#32 0#32 0#32 0#64 0#32 0#64
      0#32 0#32 0#32 0#32 0#64 0#32 0#64 =
    f17.n108 (wasi strict nan) (fuel+11) (fuel+11) (iterator (after13 (argMatches h.parsedMatches))) (mid start stdin prior) 982368#32
      0#32 0#32 982368#32
      1670780#32 0#32 1624688#32 1679440#32 1#32 1658992#32 1670768#32 982431#32 1#32
      16768734776706384730#64 0#32 0#32 0#32 0#32 1601765980019928199#64 1113540#32 1#32 0#32
      4295949980#64 982512#64 8590917104#64 982528#64 12885884416#64 982688#32 0#32 0#32
      4776226971451394#64 982536#32 4765042876612610#64 1381155674#32 982521#32 982523#32 0#32 0#64
      0#32 0#64 := by
  have e103 := @f17.n103.eq Wasi.State
  generalize @f17.n103 Wasi.State = n103, @f17.n108 Wasi.State = n108
    at e103 ⊢
  as_aux_lemma =>
    obtain ⟨s45, s46, s47, s48, s49, s50, s51, s52, s53, s54, s55, s56, s57, s58, s59, s60, s61, s62⟩ :=
      stores44 h
    applet_step [e103, h.load1679476At103, h.load1679480At103, h.load1111704At103, h.load1111707At103,
      line_word _ h.flag13Fits, h.load1112064At103, h.load1109464At103, s45, s46, s47, s48, s49, s50, s51,
      s52, s53,
      s54, s55, s56, s57, s58, s59, s60, s61, s62]

private theorem downcast (h : Inputs strict nan fuel start m stdin prior) :
    f17.n108 (wasi strict nan) (fuel+11) (fuel+11) (iterator (after13 (argMatches h.parsedMatches))) (mid start stdin prior) 982368#32
      0#32 0#32 982368#32
      1670780#32 0#32 1624688#32 1679440#32 1#32 1658992#32 1670768#32 982431#32 1#32
      16768734776706384730#64 0#32 0#32 0#32 0#32 1601765980019928199#64 1113540#32 1#32 0#32
      4295949980#64 982512#64 8590917104#64 982528#64 12885884416#64 982688#32 0#32 0#32
      4776226971451394#64 982536#32 4765042876612610#64 1381155674#32 982521#32 982523#32 0#32 0#64
      0#32 0#64 =
    f17.n116 (wasi strict nan) (fuel+11) (fuel+10) (typed (iterator (after13 (argMatches h.parsedMatches)))) (mid start stdin prior)
      982368#32 0#32 1060356#32 982368#32 1670780#32
      1676248#32 1624688#32 1679440#32 1670912#32 1#32 1670780#32 982431#32 1670896#32
      16768734776706384730#64 1#32 0#32 0#32 0#32 1601765980019928199#64 1113540#32 1#32 0#32
      4295949980#64 982512#64 8590917104#64 982528#64 12885884416#64 982688#32 0#32 0#32
      4776226971451394#64 982536#32 4765042876612610#64 1676248#32 982521#32 982523#32 1670924#32 0#64
      0#32 0#64 := by
  have e108 := @f17.n108.eq_succ Wasi.State
  have e111 := @f17.n111.eq Wasi.State
  have e114 := @f17.n114.eq_succ Wasi.State
  have e120 := @f17.n120.eq Wasi.State
  have e112 := @f17.n112.eq Wasi.State
  generalize @f17.n108 Wasi.State = n108, @f17.n111 Wasi.State = n111, @f17.n114 Wasi.State = n114,
    @f17.n120 Wasi.State = n120, @f17.n112 Wasi.State = n112, @f17.n116 Wasi.State = n116
    at e108 e111 e114 e120 e112 ⊢
  as_aux_lemma =>
    applet_step [e108]
    applet_step [e111]
    applet_step [e114, h.load1670776At114]
    applet_step [e120, h.load1670772At120]
    have call := downcast_type strict nan (fuel+10) (iterator (after13 (argMatches h.parsedMatches))) (mid start stdin prior) h.typeHi h.typeLo
    have words := type_words _ h.typeHi
    applet_step [e112, h.load1676224At112, h.load1676228At112, h.load1060364At112, h.load1060368At112,
      call, words.1, words.2, h.load1670924At112, h.load1670928At112]

private theorem select_stdin (h : Inputs strict nan fuel start m stdin prior)
    (writerReady : m.load8 1623728 = some 3#8) :
    f17.n116 (wasi strict nan) (fuel+11) (fuel+10) (typed (iterator (after13 (argMatches h.parsedMatches)))) (mid start stdin prior)
      982368#32 0#32 1060356#32 982368#32 1670780#32
      1676248#32 1624688#32 1679440#32 1670912#32 1#32 1670780#32 982431#32 1670896#32
      16768734776706384730#64 1#32 0#32 0#32 0#32 1601765980019928199#64 1113540#32 1#32 0#32
      4295949980#64 982512#64 8590917104#64 982528#64 12885884416#64 982688#32 0#32 0#32
      4776226971451394#64 982536#32 4765042876612610#64 1676248#32 982521#32 982523#32 1670924#32 0#64
      0#32 0#64 =
    f17.n143 (wasi strict nan) (fuel+11) (fuel+10) m ⟨Wasi.catInitial stdin, CatAppletInit.trace start m
      prior⟩ 982368#32 0#32 1060356#32 982368#32 1670780#32
      1676248#32 1624688#32 1679440#32 45#32 1#32 1670780#32 982431#32 1670896#32
      16768734776706384730#64 1#32 0#32 0#32 0#32 1601765980019928199#64 1113540#32 1#32 0#32
      4295949980#64 982512#64 8590917104#64 982528#64 12885884416#64 982688#32 0#32 0#32
      4776226971451394#64 982536#32 4765042876612610#64 1676248#32 982521#32 982523#32 1670924#32 0#64
      0#32 0#64 := by
  have e116 := @f17.n116.eq Wasi.State
  have e121 := @f17.n121.eq Wasi.State
  have e131 := @f17.n131.eq Wasi.State
  have init := init_stdin (wasi strict nan) (fuel+10) _ _ (mid start stdin prior) 1680928#32 (by decide)
      h.load1623796At121
    (CatAppletAlloc.buffer _ _ _ _ h.stdinFits h.stdinTop h.trees h.bin h.stdinVictim h.topSize)
    (Nat.le_trans (by decide) h.bufferFit)
  have probe := isatty strict nan (fuel+9) (initialized h.bufferMem 1680928#32) stdin
    (stdoutTrace start prior) (by simp only [initialized, Wasi.size_writeBytes]; exact h.bufferFit)
  have post : preheader (initialized h.bufferMem 1680928#32) = m := h.post
  rw [post] at probe
  change f45 (wasi strict nan) (fuel+11) (typed (iterator (after13 (argMatches h.parsedMatches)))) (mid start stdin prior)
    982368#32 0#32 =
    .ok [] ⟨initialized h.bufferMem 1680928#32, [.i32 982368#32, .i32 0#32],
      mid start stdin prior⟩ at init
  change f784 (wasi strict nan) (fuel+11) (initialized h.bufferMem 1680928#32)
    (mid start stdin prior) 982368#32 0#32 0#32 =
    .ok [.i32 0#32] ⟨m, [.i32 982368#32, .i32 0#32],
      ⟨Wasi.catInitial stdin, CatAppletInit.trace start m prior⟩⟩ at probe
  generalize @f17.n116 Wasi.State = n116, @f17.n121 Wasi.State = n121, @f17.n131 Wasi.State = n131,
    @f17.n143 Wasi.State = n143, @f45 Wasi.State = f45, @f784 Wasi.State = f784
    at e116 e121 e131 init probe ⊢
  as_aux_lemma =>
    applet_step [e116, h.load1670896At116]
    applet_step [e121, h.load1623796At121, init]
    applet_step [e131, probe, writerReady] <;> rfl

/-- Dispatch to the actual stdin preheader. The pending range is empty
    at 1670780, the non-null file iterator is exhausted at 1676248,
    and the plain-mode flag in local 19 is zero. -/
theorem to_preheader (h : Inputs strict nan fuel start m stdin prior)
    (writerReady : m.load8 1623728 = some 3#8) :
    f17 (Wasi.host Coreutils.module nan strict) (fuel+12) start ⟨Wasi.catInitial stdin, prior⟩ 1048384#32
      0#32 1048512#32 =
    f17.n143 (wasi strict nan) (fuel+11) (fuel+10) m ⟨Wasi.catInitial stdin, CatAppletInit.trace start m
      prior⟩ 982368#32 0#32 1060356#32 982368#32 1670780#32
      1676248#32 1624688#32 1679440#32 45#32 1#32 1670780#32 982431#32 1670896#32
      16768734776706384730#64 1#32 0#32 0#32 0#32 1601765980019928199#64 1113540#32 1#32 0#32
      4295949980#64 982512#64 8590917104#64 982528#64 12885884416#64 982688#32 0#32 0#32
      4776226971451394#64 982536#32 4765042876612610#64 1676248#32 982521#32 982523#32 1670924#32 0#64
      0#32 0#64 := by
  change f17 (wasi strict nan) ((fuel+11)+1) start ⟨Wasi.catInitial stdin, prior⟩ 1048384#32 0#32 1048512#32 = _
  rw [f17.eq_succ, move_argv h, prepare_path h, split_name h, parse_args h, read_options h, find_files h,
    setup_iterator h, downcast h, select_stdin h writerReady]

#print axioms ready
#print axioms to_preheader

end
end CatAppletPrefix
