/- Read the exact dispatch and command poststate descriptors. -/
import CatCommandParserEntry
import CatAppletResidualStartup
import CatAppletParserBridge
open Wasm2Lean CatByteTrace
namespace CatAppletCommandFacts
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option Elab.async false
open CatCommandConstructionReadback (after)
abbrev entry := CatCommandEntryFrame.entry
abbrev command := CatCommandParserEntry.command
structure Facts (m : Mem) : Prop where
  caller0 : m.load32 1048532 = some 1624748#32
  caller1 : m.load32 1048528 = some 1624748#32
  caller2 : m.load32 1048524 = some 1659004#32
  caller3 : m.load32 1048520 = some 1#32
  caller4 : m.load32 1048516 = some 1658992#32
  caller5 : m.load32 1048512 = some 1658992#32
  top : m.load32 1624184 = some 1675960#32
  victimSize : m.load32 1624168 = some 1040#32
  victim : m.load32 1624180 = some 1669896#32
  oldString : m.load64 1658992 = some 6977981826203651#64
  oldLength : m.load32 1659000 = some 3#32
  oldHeap : CatAppletFree.Copied m
  commandTag : m.load32 983012 = some 136#32
  nameBytes : CatAppletName.bytes m
  sentinel : m.load32 982840 = some 4294967295#32
  nextName : m.load32 1624700 = some 19#32

private theorem word {P : Nat → Prop} {m n : Mem} (h : Mem.EqOn P m n)
    (a : Nat) (ha : ∀ i, i<4 → P (a+i)) (v : BitVec 32) (hv : m.load32 a = some v) :
    n.load32 a = some v := by
  obtain ⟨fit,e⟩ := Mem.load32_eq_some_iff.mp hv
  exact Mem.load32_eq_some_iff.mpr ⟨by rw [h.size]; exact fit, (h.read32 a ha).trans e⟩
private theorem long {P : Nat → Prop} {m n : Mem} (h : Mem.EqOn P m n)
    (a : Nat) (ha : ∀ i, i<8 → P (a+i)) (v : BitVec 64) (hv : m.load64 a = some v) :
    n.load64 a = some v := by
  obtain ⟨fit,e⟩ := Mem.load64_eq_some_iff.mp hv
  exact Mem.load64_eq_some_iff.mpr ⟨by rw [h.size]; exact fit, (h.read64 a ha).trans e⟩
private theorem byte {P : Nat → Prop} {m n : Mem} (h : Mem.EqOn P m n)
    (a : Nat) (ha : ∀ i, i<1 → P (a+i)) (v : BitVec 8) (hv : m.load8 a = some v) :
    n.load8 a = some v := by
  obtain ⟨fit,e⟩ := Mem.load8_eq_some_iff.mp hv
  exact Mem.load8_eq_some_iff.mpr ⟨by rw [h.size]; exact fit, (h.read8 a ha).trans e⟩

theorem facts (stdin : List UInt8) (late45 : CatLocale.Room)
    (fit : 1703936 ≤ late45.mem.size)
    (known : Models late45.mem CatCommandModeledTransferCore.known.get)
    (residual : Models late45.mem CatLocaleTailSeed.residual.get)
    (frame : ∀ i, CatCommandEntryFrame.region i →
      late45.mem.byte i = (CatLocale660Seed.before stdin).byte i) :
    Facts (command stdin late45) := by
  let m := entry stdin late45
  let c := command stdin late45
  have hf : 1703936 ≤ m.size := by rw [CatCommandEntryProof.entrySize]; exact fit
  have hc : 1703936 ≤ c.size := by rw [CatCommandConstructionReadback.size]; exact hf
  have h : Models m CatCommandModeledTransferCore.dispatchSeed.get :=
    CatCommandModeledTransfer.dispatchModel _ _ fit known residual
  have hm := CatCommandConstructionReadback.byteModel m hf (CatCommandEntryProof.seed _ _ fit known residual frame)
  obtain ⟨top,sz,victim,bins,tag,sentinel⟩ := CatCommandConstructionReadback.metadata c hc hm
  have cf := CatCommandConstructionReadback.callerFrame m
  have vf := CatCommandConstructionReadback.oldVectorFrame m
  have nf := CatCommandConstructionReadback.nameFrame m
  refine ⟨?_,?_,?_,?_,?_,?_,top,sz,victim,?_,?_,⟨?_,?_,bins⟩,tag,⟨?_,?_,?_⟩,sentinel,?_⟩
  · exact word cf 1048532 (by intro i hi; omega) 1624748#32 (Width.read_ok .b32 m 1048532 1624748 (Nat.le_trans (by decide) hf) (readLE_ok h 1048532 4 1624748 (by kernel_rfl)))
  · exact word cf 1048528 (by intro i hi; omega) 1624748#32 (Width.read_ok .b32 m 1048528 1624748 (Nat.le_trans (by decide) hf) (readLE_ok h 1048528 4 1624748 (by kernel_rfl)))
  · exact word cf 1048524 (by intro i hi; omega) 1659004#32 (Width.read_ok .b32 m 1048524 1659004 (Nat.le_trans (by decide) hf) (readLE_ok h 1048524 4 1659004 (by kernel_rfl)))
  · exact word cf 1048520 (by intro i hi; omega) 1#32 (Width.read_ok .b32 m 1048520 1 (Nat.le_trans (by decide) hf) (readLE_ok h 1048520 4 1 (by kernel_rfl)))
  · exact word cf 1048516 (by intro i hi; omega) 1658992#32 (Width.read_ok .b32 m 1048516 1658992 (Nat.le_trans (by decide) hf) (readLE_ok h 1048516 4 1658992 (by kernel_rfl)))
  · exact word cf 1048512 (by intro i hi; omega) 1658992#32 (Width.read_ok .b32 m 1048512 1658992 (Nat.le_trans (by decide) hf) (readLE_ok h 1048512 4 1658992 (by kernel_rfl)))
  · exact long vf 1658992 (by intro i hi; omega) 6977981826203651#64 (Width.read_ok .b64 m 1658992 6977981826203651 (Nat.le_trans (by decide) hf) (readLE_ok h 1658992 8 6977981826203651 (by kernel_rfl)))
  · exact word vf 1659000 (by intro i hi; omega) 3#32 (Width.read_ok .b32 m 1659000 3 (Nat.le_trans (by decide) hf) (readLE_ok h 1659000 4 3 (by kernel_rfl)))
  · exact word vf 1658988 (by intro i hi; omega) 19#32 (Width.read_ok .b32 m 1658988 19 (Nat.le_trans (by decide) hf) (readLE_ok h 1658988 4 19 (by kernel_rfl)))
  · exact word vf 1659004 (by intro i hi; omega) 51#32 (Width.read_ok .b32 m 1659004 51 (Nat.le_trans (by decide) hf) (readLE_ok h 1659004 4 51 (by kernel_rfl)))
  · exact byte nf 1624688 (by intro i hi; omega) 99#8 (Width.read_ok .b8 m 1624688 99 (Nat.le_trans (by decide) hf) (readLE_ok h 1624688 1 99 (by kernel_rfl)))
  · exact byte nf 1624689 (by intro i hi; omega) 97#8 (Width.read_ok .b8 m 1624689 97 (Nat.le_trans (by decide) hf) (readLE_ok h 1624689 1 97 (by kernel_rfl)))
  · exact byte nf 1624690 (by intro i hi; omega) 116#8 (Width.read_ok .b8 m 1624690 116 (Nat.le_trans (by decide) hf) (readLE_ok h 1624690 1 116 (by kernel_rfl)))
  · exact word nf 1624700 (by intro i hi; omega) 19#32 (Width.read_ok .b32 m 1624700 19 (Nat.le_trans (by decide) hf) (readLE_ok h 1624700 4 19 (by kernel_rfl)))

#print axioms facts
end CatAppletCommandFacts
