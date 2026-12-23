/- Compose the exact f26 parser and f28 cleanup with caller descriptors.
   Only the initial memory model, residual constructor-owned words, and
   explicitly listed readbacks outside these certificates remain assumed. -/
import CatParseMatches
import CatDropMatches
import CatAppletParseSetup
import CatAppletParseReadback
open Wasm2Lean Coreutils CatHeapTrace CatStartupTrace CatAppletPrefix CatAppletInit

namespace CatAppletParserBridge
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option Elab.async false
set_option linter.all false

def before (command : Mem) := CatAppletParseSetup.before command
def parsed (command : Mem) := CatAppletParseWords.after (before command)
def released (command : Mem) := CatAppletParseReadback.after (parsed command)
def matched (command : Mem) := CatAppletPostMatches.after (released command)
def flags (command : Mem) := after13 (argMatches (matched command))
def iter (command : Mem) := iterator (flags command)
def typedMem (command : Mem) := typed (iter command)

structure Seed (command : Mem) : Prop where
  fit : 1703936 ≤ command.size
  name : command.load32 1624684 = some 19#32
  nextName : command.load32 1624700 = some 19#32
  parser : CatByteTrace.Models (before command) CatParseMatchesData.snapshot0.get
  residual : Trace.Models (released command) CatAppletParseReadback.residual.get

theorem beforeFits (command : Mem) (h : Seed command) : 1703936 ≤ (before command).size := by
  unfold before
  rw [CatAppletParseSetup.sizeBefore command (by have := h.fit; omega)]
  exact h.fit

theorem parsedFits (command : Mem) (h : Seed command) : 1703936 ≤ (parsed command).size := by
  unfold parsed
  rw [CatAppletParseWords.sizeAfter]
  exact beforeFits command h

theorem parsedModel (command : Mem) (h : Seed command) :
    CatByteTrace.Models (parsed command) CatParseMatchesData.finalSnapshot.get :=
  CatAppletParseWords.byteModel _ (beforeFits command h) h.parser

theorem cleanupSeed (command : Mem) (h : Seed command) : Trace.Models (released command) CatDropMatchesData.seed :=
  CatAppletParseReadback.seed _ (parsedFits command h) (parsedModel command h) h.residual

theorem cleanupExtra (command : Mem) (h : Seed command) : CatAppletPostMatches.Extra (released command) :=
  CatAppletParseReadback.extra _ (parsedFits command h) (parsedModel command h) h.residual

theorem matchedModel (command : Mem) (h : Seed command) :
    Trace.Models (matched command) (CatDropMatchesData.finalSnapshot ++ CatAppletPostMatches.extra).get :=
  CatAppletPostMatches.model _ (cleanupSeed command h) (cleanupExtra command h)

theorem callParser (strict : Bool) (nan : NanChoice) (budget : Nat) (enough : 92 ≤ budget)
    (command : Mem) (h : Seed command) (w : World Wasi.State) :
    f26 (wasi strict nan) budget (commandName (CatAppletAlloc.reserveName (validatedName command))) w
      982368#32 0#32 982432#32 982688#32 982496#32 1#32 =
        .ok [] ⟨parsed command, [.i32 982368#32, .i32 0#32], w⟩ :=
  CatParseMatches.run_stable _ _ _ rfl (beforeFits command h) h.parser budget enough

theorem callCleanup (strict : Bool) (nan : NanChoice) (budget : Nat) (enough : 92 ≤ budget)
    (command : Mem) (h : Seed command) (w : World Wasi.State) :
    f28 (wasi strict nan) budget (CatAppletFree.releasedArgs (parsed command)) w
      982368#32 0#32 982688#32 =
        .ok [] ⟨matched command, [.i32 982368#32, .i32 0#32], w⟩ :=
  CatDropMatches.run_stable _ _ _ (cleanupSeed command h) budget enough

theorem descriptor (command : Mem) (h : Seed command) :
    (parsed command).load32 982496 = some 1#32 ∧
    (parsed command).load32 982500 = some 1669904#32 ∧
    (parsed command).load32 1669904 = some 3#32 ∧
    (parsed command).load32 1669908 = some 1624688#32 ∧
    (parsed command).load32 1669900 = some 19#32 :=
  CatAppletParseSetup.resultDescriptor _ (by have := h.fit; omega)

theorem parsedLayout (command : Mem) (h : Seed command) : CatAppletFree.Parsed (parsed command) :=
  CatAppletParseSetup.parsedLayout _ h.fit h.name h.nextName h.parser

theorem layout (command : Mem) (h : Seed command) :
    CatAppletFlags.Layout (argMatches (matched command)) :=
  CatAppletPostMatches.layout _ (cleanupSeed command h) (cleanupExtra command h)

private theorem pathSize (p : Path) (m : Mem) : (p.effect m).size = m.size := by
  induction p generalizing m with
  | skip => rfl
  | leaf t => exact CatAppletObservation.traceSize t m
  | seq x y hx hy => exact (hy _).trans (hx _)

theorem matchedFit (command : Mem) (h : Seed command) : 1703936 ≤ (matched command).size := by
  change 1703936 ≤ (CatDropMatchesData.t0.effect (released command)).size
  rw [pathSize]
  change 1703936 ≤ (CatAppletParseReadback.after (parsed command)).size
  rw [CatAppletParseReadback.sizeAfter]
  exact parsedFits command h

private theorem argFrame (m : Mem) : Mem.EqAbove 982424 m (argMatches m) := by
  dsimp only [argMatches, matchB, matchA]
  exact (Mem.EqAbove.write64 m 7213139875594256#64 (s := 982424) (a := 982408) (by decide)).trans
    ((Mem.EqAbove.write64 _ 11#64 (a := 982416) (by decide)).trans
    ((Mem.EqAbove.write32 _ 11#32 (a := 982404) (by decide)).trans
    ((Mem.EqAbove.write32 _ 1679296#32 (a := 982400) (by decide)).trans
      (Mem.EqAbove.write32 _ 16#32 (a := 982396) (by decide)))))

private theorem flagFrame (m : Mem) (name len : BitVec 32) :
    Mem.EqAbove 982368 m (CatAppletFlags.checked m name len) :=
  (CatAppletFlags.enter m name len).trans (CatAppletFlags.leave _)

private theorem flagsFrame (m : Mem) : Mem.EqAbove 982368 m (after13 m) := by
  unfold after13 after12 after11 after10 after9 after8 after7 after6 after5 after4 after3 after2 after1
  exact (flagFrame m 1111769#32 15#32).trans
    ((flagFrame _ 1111806#32 6#32).trans
    ((flagFrame _ 1111812#32 8#32).trans
    ((flagFrame _ 1111800#32 1#32).trans
    ((flagFrame _ 1111801#32 1#32).trans
    ((flagFrame _ 1111784#32 16#32).trans
    ((flagFrame _ 1111829#32 9#32).trans
    ((flagFrame _ 1111812#32 8#32).trans
    ((flagFrame _ 1111800#32 1#32).trans
    ((flagFrame _ 1111812#32 8#32).trans
    ((flagFrame _ 1111838#32 9#32).trans
    ((flagFrame _ 1111801#32 1#32).trans
      (flagFrame _ 1111756#32 13#32))))))))))))

private theorem highFlags (m : Mem) : Mem.EqAbove 982424 m (after13 (argMatches m)) :=
  (argFrame m).trans ((flagsFrame _).mono (by decide))

private theorem optionsFrame (m : Mem) : Mem.EqAbove 982720 m (options m) := by
  unfold options
  exact (Mem.EqAbove.write8 m 0#8 (a := 982430) (by decide)).trans
    ((Mem.EqAbove.write8 _ 0#8 (a := 982428) (by decide)).trans
    ((Mem.EqAbove.write8 _ 0#8 (a := 982427) (by decide)).trans
    ((Mem.EqAbove.write8 _ 0#8 (a := 982431) (by decide)).trans
      (Mem.EqAbove.write8 _ 0#8 (a := 982429) (by decide)))))

private theorem headFrame (m : Mem) : Mem.EqAbove 982720 m (lineHead m) := by
  unfold lineHead
  exact (optionsFrame m).trans
    ((Mem.EqAbove.write32 _ 538976288#32 (a := 982713) (by decide)).trans
      (Mem.EqAbove.write8 _ 48#8 (a := 982712) (by decide)))

private theorem tailFrame (m : Mem) : Mem.EqAbove 982720 m (lineTail m) := by
  unfold lineTail
  exact (headFrame m).trans
    ((Mem.EqAbove.write32 _ 154214432#32 (a := 982716) (by decide)).trans
    ((Mem.EqAbove.write64 _ 3472328296227680304#64 (a := 982432) (by decide)).trans
    ((Mem.EqAbove.write64 _ 3472328296227680304#64 (a := 982440) (by decide)).trans
    ((Mem.EqAbove.write64 _ 3472328296227680304#64 (a := 982448) (by decide)).trans
    ((Mem.EqAbove.write64 _ 128849018905#64 (a := 982464) (by decide)).trans
      (Mem.EqAbove.write32 _ 31#32 (a := 982472) (by decide)))))))

private theorem iterFrame (m : Mem) : Mem.EqAbove 982720 m (iterator m) := by
  unfold iterator
  exact (tailFrame m).trans
    ((Mem.EqAbove.write64 _ 662345942550192176#64 (a := 982456) (by decide)).trans
    ((Mem.EqAbove.write8 _ 0#8 (a := 982478) (by decide)).trans
    ((Mem.EqAbove.write16 _ 1#16 (a := 982476) (by decide)).trans
    ((Mem.EqAbove.write32 _ 0#32 (a := 982492) (by decide)).trans
      (Mem.EqAbove.write64 _ 17179869184#64 (a := 982484) (by decide))))))

private theorem typedFrame (m : Mem) : Mem.EqAbove 982720 m (typed m) := by
  unfold typed
  exact (Mem.EqAbove.write64 m 1601765980019928199#64 (a := 982696) (by decide)).trans
    (Mem.EqAbove.write64 _ 16768734776706384730#64 (a := 982688) (by decide))

private theorem highIter (command : Mem) : Mem.EqAbove 982720 (matched command) (iter command) :=
  ((highFlags (matched command)).mono (by decide)).trans (iterFrame _)

private theorem highTyped (command : Mem) : Mem.EqAbove 982720 (matched command) (typedMem command) :=
  (highIter command).trans (typedFrame _)

private theorem wordAt {s : Nat} {m n : Mem} (f : Mem.EqAbove s m n) (a : Nat)
    (ha : s ≤ a) (v : BitVec 32) (h : m.load32 a = some v) : n.load32 a = some v := by
  obtain ⟨fit, hv⟩ := Mem.load32_eq_some_iff.mp h
  exact Mem.load32_eq_some_iff.mpr ⟨by rw [f.size]; exact fit, (Mem.EqAbove.read32 f ha).trans hv⟩

private theorem longAt {s : Nat} {m n : Mem} (f : Mem.EqAbove s m n) (a : Nat)
    (ha : s ≤ a) (v : BitVec 64) (h : m.load64 a = some v) : n.load64 a = some v := by
  obtain ⟨fit, hv⟩ := Mem.load64_eq_some_iff.mp h
  exact Mem.load64_eq_some_iff.mpr ⟨by rw [f.size]; exact fit, (Mem.EqAbove.read64 f ha).trans hv⟩

private theorem byteAt {s : Nat} {m n : Mem} (f : Mem.EqAbove s m n) (a : Nat)
    (ha : s ≤ a) (v : BitVec 8) (h : m.load8 a = some v) : n.load8 a = some v := by
  obtain ⟨fit, hv⟩ := Mem.load8_eq_some_iff.mp h
  exact Mem.load8_eq_some_iff.mpr ⟨by rw [f.size]; exact fit, (Mem.EqAbove.read8 f ha).trans hv⟩

private theorem matchWord (command : Mem) (h : Seed command) (a v : Nat)
    (ha : a % 4 = 0) (hv : (CatDropMatchesData.finalSnapshot ++ CatAppletPostMatches.extra).get a = some v) :
    (matched command).load32 a = some (BitVec.ofNat 32 v) :=
  (matchedModel command h).load a v ha hv

private theorem matchLong (command : Mem) (h : Seed command) (a v1 v2 : Nat)
    (ha : a % 4 = 0)
    (hv1 : (CatDropMatchesData.finalSnapshot ++ CatAppletPostMatches.extra).get a = some v1)
    (hv2 : (CatDropMatchesData.finalSnapshot ++ CatAppletPostMatches.extra).get (a+4) = some v2) :
    (matched command).load64 a = some (CatWordPairs.pair (BitVec.ofNat 32 v1) (BitVec.ofNat 32 v2)) :=
  CatWordPairs.load_pair _ a _ _ (matchWord command h a v1 ha hv1)
    (matchWord command h (a+4) v2 (by omega) hv2)

/-- Readbacks outside the certified cleanup snapshot. All refer to the
    cleanup output before the caller's stack stores, which preserve them. -/
structure ResidualReadbacks (m : Mem) : Prop where
  lineA : m.load32 1111704 = some 538976288#32
  lineB : m.load32 1111707 = some 154214432#32
  tableA : m.load64 1112064 = some 4776226971451394#64
  tableB : m.load64 1109464 = some 4765042876612610#64
  downcastA : m.load32 1060364 = some 4#32
  downcastB : m.load32 1060368 = some 108#32
  initialized : m.load8 1623796 = some 0#8
  bin : m.load32 1624504 = some 0#32

private theorem loadByteNat (m : Mem) (a v : Nat) (fit : a+1 ≤ m.size)
    (h : (m.byte a).toNat = v) : m.load8 a = some (BitVec.ofNat 8 v) := by
  rw [Mem.load8_eq_some fit, Mem.read8]
  change some (BitVec.ofNat 8 ((m.byte a).toNat + 256*0)) = _
  rw [h]
  rfl

private theorem dashByte (command : Mem) (h : Seed command) :
    (matched command).load8 1670896 = some 45#8 := by
  have fit := matchedFit command h
  have hb := CatAppletParseReadback.bytes _ (parsedFits command h) (parsedModel command h)
  have val : ((released command).byte 1670896).toNat = 45 := hb 1670896 45 (by kernel_rfl)
  have eq : (matched command).byte 1670896 = (released command).byte 1670896 :=
    CatAppletObservation.pathPreserve CatDropMatchesData.t0 _ _ (by kernel_rfl)
  exact loadByteNat _ _ _ (by omega) ((congrArg UInt8.toNat eq).trans val)

private theorem fileWord (command : Mem) (h : Seed command) :
    (matched command).load32 1111802 = some 1701603686#32 := by
  let m := matched command
  have lo := matchWord command h 1111800 1768322149 (by decide) (by kernel_rfl)
  have hi := matchWord command h 1111804 1970169196 (by decide) (by kernel_rfl)
  have b0 := CatAppletObservation.byteOfWord m 1111800 2 1768322149#32 lo (by decide)
  have b1 := CatAppletObservation.byteOfWord m 1111800 3 1768322149#32 lo (by decide)
  have b2 := CatAppletObservation.byteOfWord m 1111804 0 1970169196#32 hi (by decide)
  have b3 := CatAppletObservation.byteOfWord m 1111804 1 1970169196#32 hi (by decide)
  have fit := matchedFit command h
  rw [Mem.load32_eq_some (by omega)]
  change some (BitVec.ofNat 32 ((m.byte (1111800+2)).toNat + 256 *
    ((m.byte (1111800+3)).toNat + 256 *
    ((m.byte (1111804+0)).toNat + 256 *
    ((m.byte (1111804+1)).toNat + 256*0))))) = _
  rw [b0, b1, b2, b3]
  rfl

private theorem firstMatchFrame (m : Mem) : Mem.EqAbove 982424 m (matchA m) :=
  Mem.EqAbove.write64 m 7213139875594256#64 (a := 982408) (by decide)
private theorem secondMatchFrame (m : Mem) : Mem.EqAbove 982424 m (matchB m) :=
  (firstMatchFrame m).trans (Mem.EqAbove.write64 _ 11#64 (a := 982416) (by decide))

/-- The full original prefix inputs, with the two guest call results
    and all certified readbacks removed from the hypotheses. -/
structure Reduced (strict : Bool) (nan : NanChoice) (fuel : Nat) (start m : Mem)
    (stdin : List UInt8) (prior : List Event) where
  command : Mem
  seeds : Seed command
  enough : 81 ≤ fuel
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
  remaining : ResidualReadbacks (matched command)
  post : preheader (initialized (bufferAfter (matched command)) 1680928#32) = m

def inputs {strict : Bool} {nan : NanChoice} {fuel : Nat} {start m : Mem}
    {stdin : List UInt8} {prior : List Event}
    (h : Reduced strict nan fuel start m stdin prior) :
    CatAppletPrefix.Inputs strict nan fuel start m stdin prior := by
  let c := h.command
  let k := h.seeds
  let L := layout c k
  let r := descriptor c k
  have fFlags := highFlags (matched c)
  have fIter := highIter c
  have fTyped := highTyped c
  have enough : 92 ≤ fuel+11 := by have := h.enough; omega
  have fit := matchedFit c k
  exact {
    command := c
    parsed := parsed c
    parsedMatches := matched c
    layout := L
    compareFuel := by omega
    commandFits := Nat.le_trans (by decide) k.fit
    callCommand := h.callCommand
    load1048532At0 := h.load1048532At0
    load1048528At0 := h.load1048528At0
    load1048524At0 := h.load1048524At0
    load1048520At0 := h.load1048520At0
    load1048516At0 := h.load1048516At0
    load1048512At0 := h.load1048512At0
    commandTop := h.commandTop
    victimSize := h.victimSize
    victim := h.victim
    oldString := h.oldString
    oldLength := h.oldLength
    oldHeap := h.oldHeap
    commandTag := h.commandTag
    nameBytes := h.nameBytes
    sentinel := h.sentinel
    callParsed := callParser strict nan (fuel+11) enough c k _
    load982500At14 := r.2.1
    load982504At14 := (CatAppletParseWords.readback _ (parsedFits c k) (parsedModel c k)).1
    load1669904At21 := r.2.2.1
    load1669908At21 := r.2.2.2.1
    parsedLayout := parsedLayout c k
    count := r.1
    callParsedMatches := callCleanup strict nan (fuel+11) enough c k _
    load982436At30 := matchWord c k 982436 1679296 (by decide) (by kernel_rfl)
    load982432At30 := matchWord c k 982432 16 (by decide) (by kernel_rfl)
    load982444At42 := matchLong c k 982444 16 1679440 (by decide) (by kernel_rfl) (by kernel_rfl)
    load982452At42 := longAt (firstMatchFrame _) 982452 (by decide) _ (matchLong c k 982452 11 0 (by decide) (by kernel_rfl) (by kernel_rfl))
    load982440At42 := wordAt (secondMatchFrame _) 982440 (by decide) _ (matchWord c k 982440 11 (by decide) (by kernel_rfl))
    load1679300At89 := wordAt fFlags 1679300 (by decide) _ (matchWord c k 1679300 4 (by decide) (by kernel_rfl))
    load1679296At89 := wordAt fFlags 1679296 (by decide) _ (matchWord c k 1679296 1111802 (by decide) (by kernel_rfl))
    load1111802At89 := wordAt fFlags 1111802 (by decide) _ (fileWord c k)
    load982416At97 := wordAt (flagsFrame _) 982416 (by decide) _ L.at982416
    load982412At97 := wordAt (flagsFrame _) 982412 (by decide) _ L.at982412
    load1679440At97 := wordAt fFlags 1679440 (by decide) _ (matchWord c k 1679440 1 (by decide) (by kernel_rfl))
    load1679476At103 := wordAt fFlags 1679476 (by decide) _ (matchWord c k 1679476 1670768 (by decide) (by kernel_rfl))
    load1679480At103 := wordAt fFlags 1679480 (by decide) _ (matchWord c k 1679480 1 (by decide) (by kernel_rfl))
    load1670776At114 := wordAt fIter 1670776 (by decide) _ (matchWord c k 1670776 1 (by decide) (by kernel_rfl))
    load1670772At120 := wordAt fIter 1670772 (by decide) _ (matchWord c k 1670772 1676224 (by decide) (by kernel_rfl))
    load1676224At112 := wordAt fIter 1676224 (by decide) _ (matchWord c k 1676224 1670912 (by decide) (by kernel_rfl))
    load1676228At112 := wordAt fIter 1676228 (by decide) _ (matchWord c k 1676228 1060356 (by decide) (by kernel_rfl))
    load1670924At112 := wordAt fTyped 1670924 (by decide) _ (matchWord c k 1670924 1670896 (by decide) (by kernel_rfl))
    load1670928At112 := wordAt fTyped 1670928 (by decide) _ (matchWord c k 1670928 1 (by decide) (by kernel_rfl))
    stdinTop := wordAt fTyped 1624184 (by decide) _ (matchWord c k 1624184 1680920 (by decide) (by kernel_rfl))
    trees := wordAt fTyped 1624164 (by decide) _ (matchWord c k 1624164 273 (by decide) (by kernel_rfl))
    stdinVictim := wordAt fTyped 1624168 (by decide) _ (matchWord c k 1624168 0 (by decide) (by kernel_rfl))
    topSize := wordAt fTyped 1624172 (by decide) _ (matchWord c k 1624172 22960 (by decide) (by kernel_rfl))
    load1679444At102 := longAt fFlags 1679444 (by decide) _ (matchLong c k 1679444 1381155674 3904275311 (by decide) (by kernel_rfl) (by kernel_rfl))
    load1679452At102 := longAt fFlags 1679452 (by decide) _ (matchLong c k 1679452 476359815 372940204 (by decide) (by kernel_rfl) (by kernel_rfl))
    typeHi := longAt fIter 1060348 (by decide) _ (matchLong c k 1060348 476359815 372940204 (by decide) (by kernel_rfl) (by kernel_rfl))
    typeLo := longAt fIter 1060340 (by decide) _ (matchLong c k 1060340 1381155674 3904275311 (by decide) (by kernel_rfl) (by kernel_rfl))
    load1111704At103 := wordAt (((fFlags).mono (by decide)).trans (optionsFrame _)) 1111704 (by decide) _ h.remaining.lineA
    load1111707At103 := wordAt (((fFlags).mono (by decide)).trans (headFrame _)) 1111707 (by decide) _ h.remaining.lineB
    load1112064At103 := longAt fIter 1112064 (by decide) _ h.remaining.tableA
    load1109464At103 := longAt fIter 1109464 (by decide) _ h.remaining.tableB
    load1060364At112 := wordAt fIter 1060364 (by decide) _ h.remaining.downcastA
    load1060368At112 := wordAt fIter 1060368 (by decide) _ h.remaining.downcastB
    load1670896At116 := byteAt fTyped 1670896 (by decide) _ (dashByte c k)
    load1623796At121 := byteAt fTyped 1623796 (by decide) _ h.remaining.initialized
    stdinFits := by change 1689136 ≤ (typedMem c).size; rw [fTyped.size]; omega
    bin := wordAt fTyped 1624504 (by decide) _ h.remaining.bin
    post := h.post
  }

theorem to_preheader {strict : Bool} {nan : NanChoice} {fuel : Nat} {start m : Mem}
    {stdin : List UInt8} {prior : List Event}
    (h : Reduced strict nan fuel start m stdin prior)
    (writerReady : m.load8 1623728 = some 3#8) :
    f17 (Wasi.host Coreutils.module nan strict) (fuel+12) start ⟨Wasi.catInitial stdin, prior⟩ 1048384#32
      0#32 1048512#32 =
    f17.n143 (wasi strict nan) (fuel+11) (fuel+10) m ⟨Wasi.catInitial stdin, CatAppletInit.trace start m
      prior⟩ 982368#32 0#32 1060356#32 982368#32 1670780#32
      1676248#32 1624688#32 1679440#32 45#32 1#32 1670780#32 982431#32 1670896#32
      16768734776706384730#64 1#32 0#32 0#32 0#32 1601765980019928199#64 1113540#32 1#32 0#32
      4295949980#64 982512#64 8590917104#64 982528#64 12885884416#64 982688#32 0#32 0#32
      4776226971451394#64 982536#32 4765042876612610#64 1676248#32 982521#32 982523#32 1670924#32 0#64
      0#32 0#64 :=
  CatAppletPrefix.to_preheader (inputs h) writerReady

#print axioms to_preheader
#print axioms inputs
#print axioms callParser
#print axioms callCleanup
#print axioms layout
end CatAppletParserBridge
