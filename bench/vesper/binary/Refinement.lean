import Pinned
namespace IntervalGuard.Pinned
open Wasm2Lean Wasm2Lean.VesperSource Vesper.CertificateTheory Vesper.Kernel.CLI
variable {σ : Type}

theorem verified (host : Host σ) (fuel : Nat) (st : Store σ)
    (a : Args) (q : Bounds)
    (bound : BoundInput st.mem a q Fixture.receipt ByteArray.empty)
    (run : succeeds (runOn Core0.bytes host fuel st a)) :
    ∃ core, decode Core0.bytes = some core ∧
      succeeds (invoke host fuel core 1920 a.values st) ∧
      verify (Fixture.manifest q.upper q.lower) (pinsFromBytes ByteArray.empty) Fixture.receipt = true ∧
      ¬ ∃ x : Point, ∀ r ∈ Fixture.rows q.upper q.lower, r.Holds x := by
  obtain ⟨core, hd, called, replay, unsat⟩ := acceptance host fuel st a q bound run
  have lt := (Joint.independent q.upper q.lower).mp replay
  exact ⟨core, hd, called, (Fixture.verify_iff q.upper q.lower).mpr lt, unsat⟩

/-- Both parser hypotheses refer to the manifest in pre-call memory. -/
theorem toBytes (host : Host σ) (fuel : Nat) (st : Store σ)
    (a : Args) (q : Bounds) (text : String)
    (bound : BoundInput st.mem a q Fixture.receipt ByteArray.empty)
    (fits : (Joint.wire q).size ≤ 64 * 1024 * 1024)
    (utf8 : String.fromUTF8? (Joint.wire q) = some text)
    (parsed : parseManifest text = .ok (Fixture.manifest q.upper q.lower))
    (run : succeeds (runOn Core0.bytes host fuel st a)) :
    checkBytes (Joint.wire q) Fixture.receipt ByteArray.empty = true := by
  obtain ⟨_, _, _, replay, _⟩ := acceptance host fuel st a q bound run
  exact (Fixture.checkBytes_iff fits utf8 parsed).mpr ((Joint.independent _ _).mp replay)

def exampleBounds : Bounds := ⟨1, 2, [], [], rfl, by decide, by decide⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem example_wire : Joint.wire exampleBounds = Fixture.fixtureWire := by
  decide +kernel

#print axioms verified
#print axioms toBytes
#print axioms example_wire
end IntervalGuard.Pinned
