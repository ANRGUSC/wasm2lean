/- The applet's final caller stores and stdin buffer allocation do not
   alter the stdout writer or Rust's exit status. -/
import CatAppletPrefix
import CatDefaultReturn
open Wasm2Lean Wasi CatAppletPrefix CatAppletInit
namespace CatAppletWriterFrame
set_option maxHeartbeats 1500000
set_option maxRecDepth 100000
set_option Elab.async false
set_option linter.all false

def region (i : Nat) : Prop :=
  (1623688 ≤ i ∧ i < 1623769) ∨ (1623968 ≤ i ∧ i < 1623972)

def pre (m : Mem) := preheader (initialized (bufferAfter m) 1680928#32)

private theorem apart8 (m : Mem) (a : Nat) (v : BitVec 8) (i : Nat)
    (h : region i) (away : a+1 ≤ 1623688 ∨ 1623769 ≤ a ∧ a+1 ≤ 1623968 ∨ 1623972 ≤ a) :
    (m.write8 a v).byte i = m.byte i := by
  unfold region at h
  exact Mem.byte_write8_of_disjoint (by omega)
private theorem apart16 (m : Mem) (a : Nat) (v : BitVec 16) (i : Nat)
    (h : region i) (away : a+2 ≤ 1623688 ∨ 1623769 ≤ a ∧ a+2 ≤ 1623968 ∨ 1623972 ≤ a) :
    (m.write16 a v).byte i = m.byte i := by
  unfold region at h
  exact Mem.byte_write16_of_disjoint (by omega)
private theorem apart32 (m : Mem) (a : Nat) (v : BitVec 32) (i : Nat)
    (h : region i) (away : a+4 ≤ 1623688 ∨ 1623769 ≤ a ∧ a+4 ≤ 1623968 ∨ 1623972 ≤ a) :
    (m.write32 a v).byte i = m.byte i := by
  unfold region at h
  exact Mem.byte_write32_of_disjoint (by omega)
private theorem apart64 (m : Mem) (a : Nat) (v : BitVec 64) (i : Nat)
    (h : region i) (away : a+8 ≤ 1623688 ∨ 1623769 ≤ a ∧ a+8 ≤ 1623968 ∨ 1623972 ≤ a) :
    (m.write64 a v).byte i = m.byte i := by
  unfold region at h
  exact Mem.byte_write64_of_disjoint (by omega)
private theorem apartBytes (m : Mem) (a : Nat) (v : List UInt8) (i : Nat)
    (h : region i) (away : a+v.length ≤ 1623688 ∨ 1623769 ≤ a ∧ a+v.length ≤ 1623968 ∨ 1623972 ≤ a) :
    (writeBytes m a v).byte i = m.byte i := by
  unfold region at h
  exact byte_writeBytes _ _ _ _ (by omega)

private theorem frame8 (m : Mem) (a : Nat) (v : BitVec 8)
    (h : a+1 ≤ 1623688 ∨ 1623769 ≤ a ∧ a+1 ≤ 1623968 ∨ 1623972 ≤ a) :
    Mem.EqOn region m (m.write8 a v) :=
  ⟨Mem.size_write8 _ _ _, Mem.maxPages_write8 _ _ _, fun i hi => apart8 _ _ _ _ hi h⟩
private theorem frame16 (m : Mem) (a : Nat) (v : BitVec 16)
    (h : a+2 ≤ 1623688 ∨ 1623769 ≤ a ∧ a+2 ≤ 1623968 ∨ 1623972 ≤ a) :
    Mem.EqOn region m (m.write16 a v) :=
  ⟨Mem.size_write16 _ _ _, Mem.maxPages_write16 _ _ _, fun i hi => apart16 _ _ _ _ hi h⟩
private theorem frame32 (m : Mem) (a : Nat) (v : BitVec 32)
    (h : a+4 ≤ 1623688 ∨ 1623769 ≤ a ∧ a+4 ≤ 1623968 ∨ 1623972 ≤ a) :
    Mem.EqOn region m (m.write32 a v) :=
  ⟨Mem.size_write32 _ _ _, Mem.maxPages_write32 _ _ _, fun i hi => apart32 _ _ _ _ hi h⟩
private theorem frame64 (m : Mem) (a : Nat) (v : BitVec 64)
    (h : a+8 ≤ 1623688 ∨ 1623769 ≤ a ∧ a+8 ≤ 1623968 ∨ 1623972 ≤ a) :
    Mem.EqOn region m (m.write64 a v) :=
  ⟨Mem.size_write64 _ _ _, Mem.maxPages_write64 _ _ _, fun i hi => apart64 _ _ _ _ hi h⟩
private theorem frameBytes (m : Mem) (a : Nat) (v : List UInt8)
    (h : a+v.length ≤ 1623688 ∨ 1623769 ≤ a ∧ a+v.length ≤ 1623968 ∨ 1623972 ≤ a) :
    Mem.EqOn region m (writeBytes m a v) :=
  ⟨size_writeBytes _ _ _, maxPages_writeBytes _ _ _, fun i hi => apartBytes _ _ _ _ hi h⟩
private theorem frameFlag (m : Mem) (name len : BitVec 32) :
    Mem.EqOn region m (CatAppletFlags.checked m name len) :=
  ((CatAppletFlags.enter m name len).trans (CatAppletFlags.leave (CatAppletFlags.staged m name len))).mono
    (by intro i hi; unfold region at hi; omega)

private theorem matchFrame (m : Mem) : Mem.EqOn region m (argMatches m) := by
  let m1 := (m.write64 982408 7213139875594256#64)
  have h1 := frame64 m 982408 7213139875594256#64 (by decide)
  let m2 := (m1.write64 982416 11#64)
  have h2 := frame64 m1 982416 11#64 (by decide)
  let m3 := (m2.write32 982404 11#32)
  have h3 := frame32 m2 982404 11#32 (by decide)
  let m4 := (m3.write32 982400 1679296#32)
  have h4 := frame32 m3 982400 1679296#32 (by decide)
  let m5 := (m4.write32 982396 16#32)
  have h5 := frame32 m4 982396 16#32 (by decide)
  exact h1.trans (h2.trans (h3.trans (h4.trans (h5))))

private theorem checksFrame (m : Mem) : Mem.EqOn region m (after13 m) := by
  have h1 := frameFlag m 1111769#32 15#32
  have h2 := frameFlag (after1 m) 1111806#32 6#32
  have h3 := frameFlag (after2 m) 1111812#32 8#32
  have h4 := frameFlag (after3 m) 1111800#32 1#32
  have h5 := frameFlag (after4 m) 1111801#32 1#32
  have h6 := frameFlag (after5 m) 1111784#32 16#32
  have h7 := frameFlag (after6 m) 1111829#32 9#32
  have h8 := frameFlag (after7 m) 1111812#32 8#32
  have h9 := frameFlag (after8 m) 1111800#32 1#32
  have h10 := frameFlag (after9 m) 1111812#32 8#32
  have h11 := frameFlag (after10 m) 1111838#32 9#32
  have h12 := frameFlag (after11 m) 1111801#32 1#32
  have h13 := frameFlag (after12 m) 1111756#32 13#32
  exact h1.trans (h2.trans (h3.trans (h4.trans (h5.trans (h6.trans (h7.trans (h8.trans (h9.trans (h10.trans (h11.trans (h12.trans (h13))))))))))))

private theorem iterFrame (m : Mem) : Mem.EqOn region m (iterator m) := by
  let m1 := (m.write8 982430 0#8)
  have h1 := frame8 m 982430 0#8 (by decide)
  let m2 := (m1.write8 982428 0#8)
  have h2 := frame8 m1 982428 0#8 (by decide)
  let m3 := (m2.write8 982427 0#8)
  have h3 := frame8 m2 982427 0#8 (by decide)
  let m4 := (m3.write8 982431 0#8)
  have h4 := frame8 m3 982431 0#8 (by decide)
  let m5 := (m4.write8 982429 0#8)
  have h5 := frame8 m4 982429 0#8 (by decide)
  let m6 := (m5.write32 982713 538976288#32)
  have h6 := frame32 m5 982713 538976288#32 (by decide)
  let m7 := (m6.write8 982712 48#8)
  have h7 := frame8 m6 982712 48#8 (by decide)
  let m8 := (m7.write32 982716 154214432#32)
  have h8 := frame32 m7 982716 154214432#32 (by decide)
  let m9 := (m8.write64 982432 3472328296227680304#64)
  have h9 := frame64 m8 982432 3472328296227680304#64 (by decide)
  let m10 := (m9.write64 982440 3472328296227680304#64)
  have h10 := frame64 m9 982440 3472328296227680304#64 (by decide)
  let m11 := (m10.write64 982448 3472328296227680304#64)
  have h11 := frame64 m10 982448 3472328296227680304#64 (by decide)
  let m12 := (m11.write64 982464 128849018905#64)
  have h12 := frame64 m11 982464 128849018905#64 (by decide)
  let m13 := (m12.write32 982472 31#32)
  have h13 := frame32 m12 982472 31#32 (by decide)
  let m14 := (m13.write64 982456 662345942550192176#64)
  have h14 := frame64 m13 982456 662345942550192176#64 (by decide)
  let m15 := (m14.write8 982478 0#8)
  have h15 := frame8 m14 982478 0#8 (by decide)
  let m16 := (m15.write16 982476 1#16)
  have h16 := frame16 m15 982476 1#16 (by decide)
  let m17 := (m16.write32 982492 0#32)
  have h17 := frame32 m16 982492 0#32 (by decide)
  let m18 := (m17.write64 982484 17179869184#64)
  have h18 := frame64 m17 982484 17179869184#64 (by decide)
  exact h1.trans (h2.trans (h3.trans (h4.trans (h5.trans (h6.trans (h7.trans (h8.trans (h9.trans (h10.trans (h11.trans (h12.trans (h13.trans (h14.trans (h15.trans (h16.trans (h17.trans (h18)))))))))))))))))

private theorem typedFrame (m : Mem) : Mem.EqOn region m (typed m) := by
  let m1 := (m.write64 982696 1601765980019928199#64)
  have h1 := frame64 m 982696 1601765980019928199#64 (by decide)
  let m2 := (m1.write64 982688 16768734776706384730#64)
  have h2 := frame64 m1 982688 16768734776706384730#64 (by decide)
  exact h1.trans (h2)

private theorem allocFrame (m : Mem) : Mem.EqOn region m (CatAppletAlloc.reserveBuffer m) := by
  let m1 := (m.write32 1689132 14753#32)
  have h1 := frame32 m 1689132 14753#32 (by decide)
  let m2 := (m1.write32 1624184 1689128#32)
  have h2 := frame32 m1 1624184 1689128#32 (by decide)
  let m3 := (m2.write32 1624172 14752#32)
  have h3 := frame32 m2 1624172 14752#32 (by decide)
  let m4 := (m3.write32 1680924 8211#32)
  have h4 := frame32 m3 1680924 8211#32 (by decide)
  exact h1.trans (h2.trans (h3.trans (h4)))

private theorem initFrame (m : Mem) : Mem.EqOn region m (initialized m 1680928#32) := by
  let a := writeBytes m 1623784 (List.replicate 8 0)
  let b := writeBytes a 1623780 (le 4 8192)
  let c := writeBytes b 1623776 (le 4 1680928)
  let d := writeBytes c 1623796 [3]
  let e := writeBytes d 1623772 [0]
  exact (frameBytes m 1623784 (List.replicate 8 0) (by decide)).trans
    ((frameBytes a 1623780 (le 4 8192) (by decide)).trans
    ((frameBytes b 1623776 (le 4 1680928) (by decide)).trans
    ((frameBytes c 1623796 [3] (by decide)).trans
    ((frameBytes d 1623772 [0] (by decide)).trans
    (frameBytes e 1623792 [0] (by decide))))))

private theorem statFrame (m : Mem) : Mem.EqOn region m (preheader m) :=
  (frameBytes m 982344 statBytes (by decide)).trans
    (frameBytes (stat m) 1623988 (le 4 59) (by decide))

theorem preserved (m : Mem) : Mem.EqOn region m (pre m) := by
  let a := argMatches m
  let b := after13 a
  let c := iterator b
  let d := typed c
  let e := initializing d
  let f := CatAppletAlloc.reserveBuffer e
  exact (matchFrame m).trans ((checksFrame a).trans ((iterFrame b).trans
    ((typedFrame c).trans ((frame8 d 1623796 2#8 (by decide)).trans
      ((allocFrame e).trans ((initFrame f).trans (statFrame (initialized f 1680928#32))))))))

private theorem byte {m n : Mem} (h : Mem.EqOn region m n) (a : Nat) (ha : ∀ i, i<1 → region (a+i))
    (v : BitVec 8) (hv : m.load8 a = some v) : n.load8 a = some v := by
  obtain ⟨fit,e⟩ := Mem.load8_eq_some_iff.mp hv
  exact Mem.load8_eq_some_iff.mpr ⟨by rw [h.size]; exact fit, (h.read8 a ha).trans e⟩
private theorem word {m n : Mem} (h : Mem.EqOn region m n) (a : Nat) (ha : ∀ i, i<4 → region (a+i))
    (v : BitVec 32) (hv : m.load32 a = some v) : n.load32 a = some v := by
  obtain ⟨fit,e⟩ := Mem.load32_eq_some_iff.mp hv
  exact Mem.load32_eq_some_iff.mpr ⟨by rw [h.size]; exact fit, (h.read32 a ha).trans e⟩
private theorem long {m n : Mem} (h : Mem.EqOn region m n) (a : Nat) (ha : ∀ i, i<8 → region (a+i))
    (v : BitVec 64) (hv : m.load64 a = some v) : n.load64 a = some v := by
  obtain ⟨fit,e⟩ := Mem.load64_eq_some_iff.mp hv
  exact Mem.load64_eq_some_iff.mpr ⟨by rw [h.size]; exact fit, (h.read64 a ha).trans e⟩

theorem writerOfFrame {m n : Mem} (hf : Mem.EqOn region m n) (c p : BitVec 32)
    (hw : CatDefaultReturn.Writer m c p) : CatDefaultReturn.Writer n c p := by
  refine ⟨by rw [hf.size]; exact hw.fit,
    byte hf 1623768 (by intro i hi; unfold region; omega) _ hw.flag,
    byte hf 1623728 (by intro i hi; unfold region; omega) _ hw.ready,
    long hf 1623752 (by intro i hi; unfold region; omega) _ hw.tid,
    long hf 1623688 (by intro i hi; unfold region; omega) _ hw.owner,
    byte hf 1623700 (by intro i hi; unfold region; omega) _ hw.unlocked,
    word hf 1623704 (by intro i hi; unfold region; omega) _ hw.count,
    byte hf 1623720 (by intro i hi; unfold region; omega) _ hw.noTag,
    word hf 1623716 (by intro i hi; unfold region; omega) _ hw.empty,
    word hf 1623708 (by intro i hi; unfold region; omega) _ hw.cap,
    hw.allocated,
    word hf 1623712 (by intro i hi; unfold region; omega) _ hw.buffer⟩

theorem writer (m : Mem) (c p : BitVec 32) (hw : CatDefaultReturn.Writer m c p) :
    CatDefaultReturn.Writer (pre m) c p :=
  writerOfFrame (preserved m) c p hw

theorem exitStatusOfFrame {m n : Mem} (hf : Mem.EqOn region m n)
    (h : m.load32 1623968 = some 0#32) :
    n.load32 1623968 = some 0#32 :=
  word hf _ (by intro i hi; unfold region; omega) _ h

theorem exitStatus (m : Mem) (h : m.load32 1623968 = some 0#32) :
    (pre m).load32 1623968 = some 0#32 :=
  word (preserved m) _ (by intro i hi; unfold region; omega) _ h

#print axioms preserved
#print axioms writer
#print axioms exitStatus
end CatAppletWriterFrame
