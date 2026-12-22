import Sound
import IntegerReceipt
import Replay

namespace Joint
open IntervalGuard Wasm2Lean Wasm2Lean.VesperSource
open Vesper.CertificateTheory Vesper.Kernel.CLI

def wire (q : Bounds) : ByteArray := ⟨q.bytes.toArray⟩

variable {σ : Type}

/-- The tag-4 proof with weights [1,1] yields exactly the original checker's
mathematical test, for any pair of integer bounds. -/
theorem independent (upper lower : Int) :
    VesperInstances.replay Fixture.key Fixture.receipt (Fixture.rows upper lower) = true ↔
    upper < lower := by
  change checkInteger (Fixture.rows upper lower) [1,1] [1,1] = true ↔ _
  exact Fixture.check_iff upper lower

theorem replayed (core : Module) (host : Host σ) (fuel : Nat) (st : Store σ)
    (a : Args) (q : Bounds)
    (bound : BoundInput st.mem a q Fixture.receipt ByteArray.empty)
    (run : succeeds (guarded core host fuel st a)) :
    succeeds (invoke host fuel core 1920 a.values st) ∧
    VesperInstances.replay Fixture.key Fixture.receipt (Fixture.rows q.upper q.lower) = true ∧
    ¬ ∃ x : Point, ∀ r ∈ Fixture.rows q.upper q.lower, r.Holds x := by
  obtain ⟨called, separated⟩ := IntervalGuard.sound core host fuel st a q
    Fixture.receipt ByteArray.empty bound run
  have verified := (independent q.upper q.lower).mpr separated
  exact ⟨called, verified, VesperInstances.replay_sound verified⟩

#print axioms independent
#print axioms replayed
end Joint
