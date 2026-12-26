/- A checked concrete growing path, with the exact startup seed, yields
   the complete locale output footprint and caller frame. -/
import CatLocaleOutputProof
import CatGrowingCheckpoint
open Wasm2Lean CatByteTrace CatGrowingTrace
namespace CatLocaleExecutionBridge
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option Elab.async false
structure Result (stdin : List UInt8) (m : Mem) : Prop where
  size : m.size = 1703936
  known : Models m CatCommandModeledTransferCore.known.get
  residual : Models m CatLocaleTailSeed.residual.get
  frame : ∀ i, CatCommandEntryFrame.region i → m.byte i = (CatLocale660Seed.before stdin).byte i

theorem derived (stdin : List UInt8) (p : CatGrowingTrace.Path) (target : CatGrowingTrace.Snapshot.State)
    (size : target.1 = 1703936)
    (checked : CatGrowingCheckpoint.Checked 65536 p (1638400, CatLocale660Seed.snapshot) target)
    (project : ∀ m, Models m target.2.get → Models m CatCommandModeledTransferCore.known.get)
    (rs : CatGrowingUntouched.Ranges)
    (ok : CatGrowingUntouched.check rs p = true)
    (covR : ∀ x ∈ CatLocaleOutputProof.residualRanges, x ∈ rs)
    (covC : ∀ x ∈ CatCommandEntryFrame.ranges, x ∈ rs) :
    Result stdin (p.effect (CatLocale660Seed.before stdin)) := by
  have actual := CatGrowingCheckpoint.sound 65536 p (CatLocale660Seed.before stdin)
    (1638400, CatLocale660Seed.snapshot) target (CatLocaleInputProof.size stdin).symm
    (CatLocaleInputProof.maximum stdin).symm (CatLocale660Seed.models stdin) checked
  exact ⟨actual.2.1.symm.trans size,project _ actual.2.2,
    CatLocaleOutputProof.residual stdin p rs covR ok,
    CatCommandEntryFrame.frameOfCheck p _ rs covC ok⟩

def room (stdin : List UInt8) (m : Mem) (h : Result stdin m) : CatLocale.Room :=
  ⟨m,by rw [h.size]; decide⟩
#print axioms derived
end CatLocaleExecutionBridge
