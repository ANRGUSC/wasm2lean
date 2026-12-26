import CatParserResidualCore
open Wasm2Lean CatByteTrace CatAppletParserBridge CatParserResidualCore
namespace CatParserResidualChecks
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option Elab.async false
set_option linter.all false
def wordOK (p : Nat × Nat) : Bool :=
  decide (p.1 + 4 ≤ 1703936) && (readLE finalModel p.1 4 == some p.2)
theorem wordOK_sound (m : Mem) (fit : 1703936 ≤ m.size)
    (hm : Models m finalModel) (p : Nat × Nat) (h : wordOK p = true) :
    m.load32 p.1 = some (BitVec.ofNat 32 p.2) := by
  simp only [wordOK,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  exact Width.read_ok .b32 m p.1 p.2 (Nat.le_trans h.1 fit)
    (readLE_ok hm p.1 4 p.2 h.2)
#print axioms wordOK_sound
end CatParserResidualChecks
