import Refinement
import Forced

/-! Identify index 1920 by the export vector of the pinned Vesper artifact. -/
namespace IntervalGuard.Pinned
open Wasm2Lean Wasm2Lean.VesperSource
open Vesper.CertificateTheory Vesper.Kernel.CLI

theorem check_export {σ : Type} (host : Host σ) (fuel : Nat) (st : Store σ)
    (a : Args) (q : Bounds)
    (bound : BoundInput st.mem a q Fixture.receipt ByteArray.empty)
    (run : succeeds (runOn Core0.bytes host fuel st a)) :
    ∃ core, decode Core0.bytes = some core ∧ core.exports[8]? = some entry ∧
      succeeds (invoke host fuel core entry.idx a.values st) ∧
      verify (Fixture.manifest q.upper q.lower) (pinsFromBytes ByteArray.empty) Fixture.receipt = true ∧
      ¬ ∃ x : Point, ∀ r ∈ Fixture.rows q.upper q.lower, r.Holds x := by
  obtain ⟨core, hd, h⟩ := verified host fuel st a q bound run
  exact ⟨core, hd, VesperRoute.forced_exports hd, h⟩

#print axioms check_export
end IntervalGuard.Pinned
