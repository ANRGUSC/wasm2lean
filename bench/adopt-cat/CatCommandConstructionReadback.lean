/- Readbacks from the certified f18 memory path, not an f18 execution theorem.
   The untouched caller/argv/static facts remain transport obligations
   from the earlier actual locale and dispatch state. -/
import CatCommandConstructionData
import CatAppletParseFrame
import CatDefaultReturn
open Wasm2Lean CatByteTrace
namespace CatCommandConstructionReadback
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option Elab.async false

abbrev path := CatCommandConstructionData.t0
abbrev seed := CatCommandConstructionData.snapshot0
abbrev output := CatCommandConstructionData.finalSnapshot
def after (m : Mem) : Mem := path.effect m

theorem byteModel (m : Mem) (fit : 1703936 ≤ m.size)
    (h : Models m seed.get) :
    Models (after m) output.get :=
  (CatStartupCopy.Snapshot.sound _ _ _ _ _ fit h CatCommandConstructionData.verified).2

theorem size (m : Mem) : (after m).size = m.size := path.size m

private theorem word (m : Mem) (fit : 1703936 ≤ m.size)
    (h : Models m output.get) (a v : Nat) (ha : a+4 ≤ 1703936)
    (hv : readLE output.get a 4 = some v) :
    m.load32 a = some (BitVec.ofNat 32 v) :=
  Width.read_ok .b32 m a v (Nat.le_trans ha fit) (readLE_ok h a 4 v hv)

private theorem byte (m : Mem) (fit : 1703936 ≤ m.size)
    (h : Models m output.get) (a v : Nat) (ha : a+1 ≤ 1703936)
    (hv : readLE output.get a 1 = some v) :
    m.load8 a = some (BitVec.ofNat 8 v) :=
  Width.read_ok .b8 m a v (Nat.le_trans ha fit) (readLE_ok h a 1 v hv)

private theorem long (m : Mem) (fit : 1703936 ≤ m.size)
    (h : Models m output.get) (a v : Nat) (ha : a+8 ≤ 1703936)
    (hv : readLE output.get a 8 = some v) :
    m.load64 a = some (BitVec.ofNat 64 v) :=
  Width.read_ok .b64 m a v (Nat.le_trans ha fit) (readLE_ok h a 8 v hv)

theorem metadata (m : Mem) (fit : 1703936 ≤ m.size)
    (h : Models m output.get) :
    m.load32 1624184 = some 1675960#32 ∧
    m.load32 1624168 = some 1040#32 ∧
    m.load32 1624180 = some 1669896#32 ∧
    m.load32 1624160 = some 16#32 ∧
    m.load32 983012 = some 136#32 ∧
    m.load32 982840 = some 4294967295#32 :=
  ⟨word m fit h _ _ (by decide) (by kernel_rfl),
    word m fit h _ _ (by decide) (by kernel_rfl),
    word m fit h _ _ (by decide) (by kernel_rfl),
    word m fit h _ _ (by decide) (by kernel_rfl),
    word m fit h _ _ (by decide) (by kernel_rfl),
    word m fit h _ _ (by decide) (by kernel_rfl)⟩

theorem callerFrame (m : Mem) : Mem.EqOn (fun i => 1048512 ≤ i ∧ i < 1048536) m (after m) :=
  CatAppletParseFrame.frame path m _ _ (by kernel_rfl)

theorem nameFrame (m : Mem) : Mem.EqOn (fun i => 1624684 ≤ i ∧ i < 1624704) m (after m) :=
  CatAppletParseFrame.frame path m _ _ (by kernel_rfl)

theorem oldVectorFrame (m : Mem) : Mem.EqOn (fun i => 1658988 ≤ i ∧ i < 1659008) m (after m) :=
  CatAppletParseFrame.frame path m _ _ (by kernel_rfl)

theorem staticFrame (m : Mem) : Mem.EqOn (fun i => 1048576 ≤ i ∧ i < 1623402) m (after m) :=
  CatAppletParseFrame.frame path m _ _ (by kernel_rfl)

theorem statusFrame (m : Mem) : Mem.EqOn (fun i => 1623968 ≤ i ∧ i < 1623972) m (after m) :=
  CatAppletParseFrame.frame path m _ _ (by kernel_rfl)

theorem stdinFlagFrame (m : Mem) : Mem.EqOn (fun i => 1623796 ≤ i ∧ i < 1623797) m (after m) :=
  CatAppletParseFrame.frame path m _ _ (by kernel_rfl)

theorem binFrame (m : Mem) : Mem.EqOn (fun i => 1624504 ≤ i ∧ i < 1624508) m (after m) :=
  CatAppletParseFrame.frame path m _ _ (by kernel_rfl)

theorem freshHeapFrame (m : Mem) : Mem.EqOn (fun i => 1676208 ≤ i ∧ i < 1678124) m (after m) :=
  CatAppletParseFrame.frame path m _ _ (by kernel_rfl)

private theorem flagFrame (m : Mem) : Mem.EqOn (fun i => 1623768 ≤ i ∧ i < 1623769) m (after m) :=
  CatAppletParseFrame.frame path m _ _ (by kernel_rfl)

private theorem tidFrame (m : Mem) : Mem.EqOn (fun i => 1623752 ≤ i ∧ i < 1623760) m (after m) :=
  CatAppletParseFrame.frame path m _ _ (by kernel_rfl)

theorem writer (m : Mem) (fit : 1703936 ≤ m.size)
    (h : Models m seed.get) (flag : m.load8 1623768 = some 0#8)
    (tid : m.load64 1623752 = some 1#64) :
    CatDefaultReturn.Writer (after m) 1024#32 1668400#32 := by
  have hf : 1703936 ≤ (after m).size := by rwa [size]
  have hm := byteModel m fit h
  have flag' : (after m).load8 1623768 = some 0#8 := by
    obtain ⟨b,e⟩ := Mem.load8_eq_some_iff.mp flag
    exact Mem.load8_eq_some_iff.mpr ⟨by rw [size]; exact b,
      (flagFrame m).read8 _ (by intro i hi; omega) |>.trans e⟩
  have tid' : (after m).load64 1623752 = some 1#64 := by
    obtain ⟨b,e⟩ := Mem.load64_eq_some_iff.mp tid
    exact Mem.load64_eq_some_iff.mpr ⟨by rw [size]; exact b,
      (tidFrame m).read64 _ (by intro i hi; omega) |>.trans e⟩
  exact ⟨by omega, flag', byte _ hf hm _ _ (by decide) (by kernel_rfl), tid',
    long _ hf hm _ _ (by decide) (by kernel_rfl),
    byte _ hf hm _ _ (by decide) (by kernel_rfl),
    word _ hf hm _ _ (by decide) (by kernel_rfl),
    byte _ hf hm _ _ (by decide) (by kernel_rfl),
    word _ hf hm _ _ (by decide) (by kernel_rfl),
    word _ hf hm _ _ (by decide) (by kernel_rfl), by decide,
    word _ hf hm _ _ (by decide) (by kernel_rfl)⟩

#print axioms metadata
#print axioms callerFrame
#print axioms nameFrame
#print axioms oldVectorFrame
#print axioms staticFrame
#print axioms statusFrame
#print axioms stdinFlagFrame
#print axioms binFrame
#print axioms freshHeapFrame
#print axioms writer
end CatCommandConstructionReadback
