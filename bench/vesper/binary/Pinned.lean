import Core0.Blob
import Joint

/-! The binary boundary. Both the guard and the Vesper core have pinned byte
    strings. The wrapper fails closed on decode failure. These
    are safety theorems, without a claim of termination or existence of an
    accepting Vesper execution. An independent decode certificate eliminates the check
    once the complete core decode certificate is available. -/

namespace IntervalGuard.Pinned
open Wasm2Lean Wasm2Lean.VesperSource
open Vesper.CertificateTheory Vesper.Kernel.CLI

def name (s : String) : List Nat := s.toUTF8.data.toList.map UInt8.toNat

def entry : Export := ⟨name "vesper:certificate/kernel@0.1.0#check", 0, 1920⟩

theorem guard_interface :
    decode Guard.bytes = some Guard.module ∧
    Guard.module.exports = [⟨name "guard", 0, 1⟩] ∧
    Guard.module.imports = [
      ⟨name "vesper", name "memory", .mem ⟨1, none⟩⟩,
      ⟨name "vesper", entry.name, .func 0⟩] := by
  exact ⟨Guard.decode_eq, by decide +kernel, by decide +kernel⟩

variable {σ : Type}

noncomputable def runOn (bytes : List Nat) (host : Host σ) (fuel : Nat) (st : Store σ)
    (a : Args) : FRes (Instance σ) :=
  match decode bytes with
  | none => .invalid
  | some core =>
    guarded core host fuel st a

theorem opened (bytes : List Nat) (host : Host σ) (fuel : Nat)
    (st : Store σ) (a : Args) (run : succeeds (runOn bytes host fuel st a)) :
    ∃ core, decode bytes = some core ∧
      succeeds (guarded core host fuel st a) := by
  unfold runOn at run
  cases hd : decode bytes with
  | none => simp [hd, succeeds] at run
  | some core =>
    exact ⟨core, rfl, by simpa only [hd] using run⟩

theorem acceptance (host : Host σ) (fuel : Nat) (st : Store σ)
    (a : Args) (q : Bounds)
    (bound : BoundInput st.mem a q Fixture.receipt ByteArray.empty)
    (run : succeeds (runOn Core0.bytes host fuel st a)) :
    ∃ core, decode Core0.bytes = some core ∧
      succeeds (invoke host fuel core 1920 a.values st) ∧
      VesperInstances.replay Fixture.key Fixture.receipt (Fixture.rows q.upper q.lower) = true ∧
      ¬ ∃ x : Point, ∀ r ∈ Fixture.rows q.upper q.lower, r.Holds x := by
  obtain ⟨core, hd, h⟩ := opened Core0.bytes host fuel st a run
  exact ⟨core, hd, Joint.replayed core host fuel st a q bound h⟩

#print axioms guard_interface
#print axioms acceptance
end IntervalGuard.Pinned
