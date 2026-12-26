/- Four caller readbacks follow from the certified parser output snapshot.
   Other words (not loaded or stored by f26) are carried from its input. -/
import CatParseMatchesData
import CatAppletFree
open Wasm2Lean CatByteTrace
namespace CatAppletParseWords
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

def after (m : Mem) := CatParseMatchesData.t0.effect m

theorem byteModel (m : Mem) (fit : 1703936 ≤ m.size)
    (h : Models m CatParseMatchesData.snapshot0.get) :
    Models (after m) CatParseMatchesData.finalSnapshot.get :=
  (CatStartupCopy.Snapshot.sound _ _ _ _ _ fit h CatParseMatchesData.verified).2

theorem sizeAfter (m : Mem) : (after m).size = m.size :=
  CatStartupCopy.Path.size _ _

private theorem word (m : Mem) (fit : 1703936 ≤ m.size)
    (h : Models m CatParseMatchesData.finalSnapshot.get)
    (a v : Nat) (ha : a+4 ≤ 1703936)
    (hv : readLE CatParseMatchesData.finalSnapshot.get a 4 = some v) :
    m.load32 a = some (BitVec.ofNat 32 v) :=
  Width.read_ok .b32 m a v (Nat.le_trans ha fit) (readLE_ok h a 4 v hv)

theorem readback (m : Mem) (fit : 1703936 ≤ m.size)
    (h : Models m CatParseMatchesData.finalSnapshot.get) :
    m.load32 982504 = some 1#32 ∧ m.load32 1624160 = some 4#32 ∧
    m.load32 1624224 = some 1670680#32 ∧ m.load32 1669916 = some 19#32 :=
  ⟨word m fit h 982504 1 (by decide) (by kernel_rfl),
    word m fit h 1624160 4 (by decide) (by kernel_rfl),
    word m fit h 1624224 1670680 (by decide) (by kernel_rfl),
    word m fit h 1669916 19 (by decide) (by kernel_rfl)⟩

theorem parsedLayout (m : Mem) (fit : 1703936 ≤ m.size)
    (h : Models m CatParseMatchesData.finalSnapshot.get)
    (name : m.load32 1624684 = some 19#32)
    (nextName : m.load32 1624700 = some 19#32)
    (vector : m.load32 1669900 = some 19#32) :
    CatAppletFree.Parsed m :=
  let r := readback m fit h
  ⟨by omega, name, nextName, r.2.1, r.2.2.1, vector, r.2.2.2⟩

#print axioms byteModel
#print axioms readback
#print axioms parsedLayout
end CatAppletParseWords
