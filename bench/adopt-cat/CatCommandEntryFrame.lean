/- Preserve decoded image and startup residual through the exact locale
   caller, drop and dispatch operations. -/
import CatCommandEntryStatic
import CatCommand
import CatLocaleMid
import CatGrowingUntouched
open Wasm2Lean CatByteTrace
namespace CatCommandEntryFrame
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option Elab.async false
set_option linter.unusedSimpArgs false
attribute [local irreducible] Mem.write32 Mem.write64 Mem.write8 Mem.write16 Mem.writeN Mem.copied Coreutils.module

def region (i : Nat) : Prop :=
  (1048576 ≤ i ∧ i < 1623402) ∨ i < 982068 ∨
  (1623408 ≤ i ∧ i < 1623412) ∨ i = 1623420 ∨
  (1623428 ≤ i ∧ i < 1623437) ∨ (1623660 ≤ i ∧ i < 1623664) ∨
  i = 1623728 ∨ i = 1623964 ∨ (1624016 ≤ i ∧ i < 1624020) ∨
  (1624720 ≤ i ∧ i < 1624723) ∨ (1624740 ≤ i ∧ i < 1624748) ∨
  (1624668 ≤ i ∧ i < 1624672) ∨ i = 1623796 ∨ (1624504 ≤ i ∧ i < 1624508) ∨
  (1676208 ≤ i ∧ i < 1676220) ∨ (1677616 ≤ i ∧ i < 1677628) ∨ (1678112 ≤ i ∧ i < 1678124) ∨ i=1623768 ∨ (1623752≤i ∧ i<1623760) ∨
  (1623968≤i ∧ i<1623972) ∨ (1624684≤i ∧ i<1624688)

def ranges : CatGrowingUntouched.Ranges :=
  [(1048576,1623402),(0,982068),(1623408,1623412),(1623420,1623421),
   (1623428,1623437),(1623660,1623664),(1623728,1623729),(1623964,1623965),
   (1624016,1624020),(1624720,1624723),(1624740,1624748),(1624668,1624672),(1623796,1623797),(1624504,1624508),(1676208,1676220),(1677616,1677628),(1678112,1678124),(1623768,1623769),(1623752,1623760),(1623968,1623972),(1624684,1624688)]

theorem cover (i : Nat) (h : region i) : CatGrowingUntouched.Contains ranges i := by
  unfold region at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exact ⟨(1048576,1623402), by decide, by omega, by omega⟩
  · exact ⟨(0,982068), by decide, by omega, by omega⟩
  · exact ⟨(1623408,1623412), by decide, by omega, by omega⟩
  · exact ⟨(1623420,1623421), by decide, by omega, by omega⟩
  · exact ⟨(1623428,1623437), by decide, by omega, by omega⟩
  · exact ⟨(1623660,1623664), by decide, by omega, by omega⟩
  · exact ⟨(1623728,1623729), by decide, by omega, by omega⟩
  · exact ⟨(1623964,1623965), by decide, by omega, by omega⟩
  · exact ⟨(1624016,1624020), by decide, by omega, by omega⟩
  · exact ⟨(1624720,1624723), by decide, by omega, by omega⟩
  · exact ⟨(1624740,1624748), by decide, by omega, by omega⟩
  · exact ⟨(1624668,1624672), by decide, by omega, by omega⟩
  · exact ⟨(1623796,1623797), by decide, by omega, by omega⟩
  · exact ⟨(1624504,1624508), by decide, by omega, by omega⟩
  · exact ⟨(1676208,1676220), by decide, by omega, by omega⟩
  · exact ⟨(1677616,1677628), by decide, by omega, by omega⟩
  · exact ⟨(1678112,1678124), by decide, by omega, by omega⟩
  · exact ⟨(1623768,1623769), by decide, by omega, by omega⟩
  · exact ⟨(1623752,1623760), by decide, by omega, by omega⟩
  · exact ⟨(1623968,1623972), by decide, by omega, by omega⟩
  · exact ⟨(1624684,1624688), by decide, by omega, by omega⟩

theorem frameOfCheck (p : CatGrowingTrace.Path) (m : Mem)
    (rs : CatGrowingUntouched.Ranges)
    (sub : ∀ x ∈ ranges, x ∈ rs) (hc : CatGrowingUntouched.check rs p = true)
    (i : Nat) (h : region i) : (p.effect m).byte i = m.byte i := by
  obtain ⟨q,hq,lo,hi⟩ := cover i h
  exact CatGrowingUntouched.preserve rs p m i hc ⟨q,sub q hq,lo,hi⟩

private theorem support (xs : Snapshot) (i v : Nat) (h : xs.get i = some v) :
    ∃ p ∈ xs, p.1 ≤ i ∧ i < p.1+p.2.1 := by
  induction xs with
  | nil => simp [Snapshot.get] at h
  | cons p xs ih =>
    rcases p with ⟨a,n,w⟩
    simp only [Snapshot.get,put] at h
    split at h
    · exact ⟨(a,n,w), by simp, by assumption⟩
    · obtain ⟨q,hq,hr⟩ := ih h
      exact ⟨q, by simp [hq],hr⟩

theorem staticSupport (i v : Nat) (h : CatCommandSeedParts.static.get i = some v) : region i := by
  obtain ⟨⟨a,n,w⟩, hm, lo,hi⟩ := support _ _ _ h
  unfold CatCommandSeedParts.static at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  unfold region
  repeat' rcases hm with hm|hm
  all_goals try simp only [Prod.mk.injEq] at hm
  all_goals simp only [Prod.fst,Prod.snd] at lo hi
  all_goals omega

theorem residualSupport (i v : Nat) (h : CatCommandSeedParts.residual.get i = some v) : region i := by
  obtain ⟨⟨a,n,w⟩, hm, lo,hi⟩ := support _ _ _ h
  unfold CatCommandSeedParts.residual at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  unfold region
  repeat' rcases hm with hm|hm
  all_goals try simp only [Prod.mk.injEq] at hm
  all_goals simp only [Prod.fst,Prod.snd] at lo hi
  all_goals omega

theorem transport (stdin : List UInt8) (m : Mem)
    (frame : ∀ i, region i → m.byte i = (CatLocale660Seed.before stdin).byte i) :
    Models m CatCommandSeedParts.static.get ∧ Models m CatCommandSeedParts.residual.get := by
  constructor
  · intro i v h; rw [frame i (staticSupport i v h)]; exact CatCommandEntryStatic.staticModel stdin i v h
  · intro i v h; rw [frame i (residualSupport i v h)]; exact CatCommandEntryStatic.residualModel stdin i v h

private theorem copyByte (r : CatLocale.Room) (d s n : Nat) (hs : s+n ≤ 1638400)
    (hd : d+n ≤ 1638400) (i : Nat) (h : i < d ∨ d+n ≤ i) :
    ((r.move d s n hs hd).mem).byte i = r.mem.byte i := by
  rw [CatLocale.Room.move, Mem.byte_copied _ _ _ _ _ (Nat.le_trans hs r.fit) (Nat.le_trans hd r.fit), ite_eq_right (by omega)]

theorem tailFrame {m : Mem} (fr : CatLocale.Frames m) (i : Nat) (h : region i) :
    (fr.snap 101).byte i = (fr.snap 45).byte i := by
  unfold region at h
  simp (disch := omega) only [CatLocale.Frames.snap,CatLocale.Frames.timeline,copyByte,
    CatLocale.Room.put32,CatLocale.Room.put64,CatLocaleAlloc.after49,
    Mem.byte_write32_of_disjoint,Mem.byte_write64_of_disjoint]

private theorem wordByte (m : Mem) (a : Nat) (v : BitVec 32) (i : Nat) (h : i<a ∨ a+4≤i) :
    (CatStartupPrefix.word m a v).byte i = m.byte i := by
  unfold CatStartupPrefix.word
  apply Wasi.byte_writeBytes
  simpa only [Wasi.le,List.length_map,List.length_range] using h

theorem dispatchFrame (m : Mem) (i : Nat) (h : region i) :
    (CatCommand.dispatch (CatLocaleDrop.result m)).byte i = m.byte i := by
  unfold region at h
  simp (disch := omega) only [CatCommand.dispatch,CatDispatchAllocation.reserved,CatLocaleDrop.result,
    CatLocaleDrop.release,CatHeapTrace.Trace.effect,CatDefaultFlow.dispatchMemory,
    wordByte,BitVec.reduceToNat,Nat.reduceAdd,
    Mem.byte_write32_of_disjoint]
def entry (stdin : List UInt8) (late45 : CatLocale.Room) : Mem :=
  CatCommand.dispatch (CatLocaleDrop.result ((CatLocaleMid.frames stdin late45).snap 101))

theorem atEntry (stdin : List UInt8) (late45 : CatLocale.Room)
    (frame : ∀ i, region i → late45.mem.byte i = (CatLocale660Seed.before stdin).byte i) :
    Models (entry stdin late45) CatCommandSeedParts.static.get ∧
    Models (entry stdin late45) CatCommandSeedParts.residual.get := by
  apply transport stdin
  intro i hi
  rw [entry, dispatchFrame _ i hi, tailFrame _ i hi]
  exact frame i hi

#print axioms frameOfCheck
#print axioms atEntry
#print axioms transport
#print axioms tailFrame
#print axioms dispatchFrame
end CatCommandEntryFrame
