import CatParserResidualChecks0
import CatParserResidualChecks1
import CatParserResidualChecks2
import CatParserResidualChecks3
import CatParserResidualChecks4
open Wasm2Lean CatByteTrace CatAppletParserBridge CatParserResidualCore
open CatParserResidualChecks CatParserResidualChecks0 CatParserResidualChecks1 CatParserResidualChecks2 CatParserResidualChecks3 CatParserResidualChecks4
namespace CatParserResidualSeed
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option Elab.async false
set_option linter.all false
private theorem checked : CatAppletParseReadback.residual.all wordOK = true := by
  have eq : CatAppletParseReadback.residual = chunk0 ++ chunk1 ++ chunk2 ++ chunk3 ++ chunk4 ++ chunk5 ++ chunk6 ++ chunk7 ++ chunk8 ++ chunk9 ++ chunk10 ++ chunk11 ++ chunk12 ++ chunk13 ++ chunk14 ++ chunk15 ++ chunk16 ++ chunk17 ++ chunk18 ++ chunk19 ++ chunk20 ++ chunk21 ++ chunk22 ++ chunk23 ++ chunk24 ++ chunk25 ++ chunk26 ++ chunk27 ++ chunk28 ++ chunk29 ++ chunk30 ++ chunk31 ++ chunk32 ++ chunk33 := by kernel_rfl
  rw [eq]
  simp only [List.all_append, chunkOK0, chunkOK1, chunkOK2, chunkOK3, chunkOK4, chunkOK5, chunkOK6, chunkOK7, chunkOK8, chunkOK9, chunkOK10, chunkOK11, chunkOK12, chunkOK13, chunkOK14, chunkOK15, chunkOK16, chunkOK17, chunkOK18, chunkOK19, chunkOK20, chunkOK21, chunkOK22, chunkOK23, chunkOK24, chunkOK25, chunkOK26, chunkOK27, chunkOK28, chunkOK29, chunkOK30, chunkOK31, chunkOK32, chunkOK33, Bool.and_self]

theorem residual (m : Mem) (fit : 1703936 ≤ m.size)
    (h : Models m CatCommandConstructionReadback.output.get)
    (hs : Models m staticSeed.get)
    (parser : Models (before m) CatParseMatchesData.snapshot0.get) :
    CatHeapTrace.Trace.Models (released m) CatAppletParseReadback.residual.get := by
  have hm := residualByteModel m fit h hs parser
  have hf : 1703936 ≤ (released m).size := by
    change 1703936 ≤ (CatAppletParseReadback.after (CatAppletParseWords.after (CatAppletParseSetup.before m))).size
    rw [CatAppletParseReadback.sizeAfter, CatAppletParseWords.sizeAfter, CatAppletParseSetup.sizeBefore m (by omega)]
    exact fit
  apply CatAppletObservation.modelsOfWords _ _ (by omega)
  intro a v hv
  have ok := List.all_eq_true.mp checked (a,v) hv
  simp only [wordOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
  exact Width.read_ok .b32 _ a v (Nat.le_trans ok.1 hf) (readLE_ok hm a 4 v ok.2)

theorem seed (m : Mem) (fit : 1703936 ≤ m.size)
    (name : m.load32 1624684 = some 19#32) (nextName : m.load32 1624700 = some 19#32)
    (h : Models m CatCommandConstructionReadback.output.get)
    (hs : Models m staticSeed.get)
    (parser : Models (before m) CatParseMatchesData.snapshot0.get) : Seed m :=
  ⟨fit,name,nextName,parser,residual m fit h hs parser⟩

#print axioms seed
#print axioms residual
end CatParserResidualSeed
