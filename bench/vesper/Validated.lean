import Wasm2Lean.Decode
import Call
import Replay
import Core0.Blob

/-! An alternative for arbitrary tag-4 integer refutations. The caller retains
its immutable input bytes and validates the arithmetic after a successful
return. The theorem applies even if the compiled checker is unsound. -/
namespace Validated
open Wasm2Lean IntervalGuard Vesper.CertificateTheory Vesper.Kernel.CLI

/-- Parse the original manifest and return its sole integer request only on
a successful independent proof replay. No source axioms or pins are admitted. -/
def post (wire receipt pins : ByteArray) : Option (List Row) :=
  if pins.isEmpty then
    match String.fromUTF8? wire with
    | some text =>
      match parseManifest text with
      | .ok ⟨[⟨key, .integer _ rows⟩], []⟩ =>
        if VesperInstances.replay key receipt rows then some rows else none
      | _ => none
    | none => none
  else none

theorem post_sound {wire receipt pins : ByteArray} {rows : List Row}
    (ok : post wire receipt pins = some rows) :
    ∃ text key n, String.fromUTF8? wire = some text ∧
      parseManifest text = .ok ⟨[⟨key, .integer n rows⟩], []⟩ ∧
      VesperInstances.replay key receipt rows = true ∧
      ¬ ∃ x : Point, ∀ r ∈ rows, r.Holds x := by
  unfold post at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i text hu
  split at ok <;> try contradiction
  rename_i key n rs hp
  split at ok <;> try contradiction
  rename_i h
  cases ok
  exact ⟨text, key, n, hu, hp, h, VesperInstances.replay_sound h⟩

variable {σ : Type}

/-- Resolve the shipped core from its pinned bytes. Reject traps, timeouts,
unsupported operations, and any result other than a single i32 equal to one. -/
noncomputable def run (bytes : List Nat) (host : Host σ) (fuel : Nat) (st : Store σ) (a : Args)
    (wire receipt pins : ByteArray) : Option (List Row) :=
  match decode bytes with
  | none => none
  | some core =>
    match invoke host fuel core 1920 a.values st with
    | .ok [.i32 b] _ => if b == 1#32 then post wire receipt pins else none
    | _ => none

structure Input (wire receipt pins : ByteArray) (st : Store σ) (a : Args) : Prop where
  manifest : Encodes st.mem a.mp a.ms wire.data.toList
  record : Encodes st.mem a.rp a.rs receipt.data.toList
  policy : Encodes st.mem a.pp a.ps pins.data.toList

theorem sound {bytes : List Nat} {host : Host σ} {fuel : Nat} {st : Store σ} {a : Args}
    {wire receipt pins : ByteArray} {rows : List Row}
    (bound : Input wire receipt pins st a)
    (ok : run bytes host fuel st a wire receipt pins = some rows) :
    Input wire receipt pins st a ∧
    (∃ core, decode bytes = some core ∧ succeeds (invoke host fuel core 1920 a.values st)) ∧
    (∃ text key n, String.fromUTF8? wire = some text ∧
      parseManifest text = .ok ⟨[⟨key, .integer n rows⟩], []⟩ ∧
      VesperInstances.replay key receipt rows = true) ∧
    ¬ ∃ x : Point, ∀ r ∈ rows, r.Holds x := by
  unfold run at ok
  split at ok <;> try contradiction
  rename_i core hd
  split at ok <;> try contradiction
  rename_i b out hrun
  split at ok <;> try contradiction
  rename_i hb
  have eq : b = 1#32 := by simpa using hb
  subst b
  obtain ⟨text, key, n, hu, hp, h, unsat⟩ := post_sound ok
  exact ⟨bound, ⟨core, hd, out, hrun⟩, ⟨text, key, n, hu, hp, h⟩, unsat⟩

theorem pinned {host : Host σ} {fuel : Nat} {st : Store σ} {a : Args}
    {wire receipt pins : ByteArray} {rows : List Row}
    (bound : Input wire receipt pins st a)
    (ok : run Core0.bytes host fuel st a wire receipt pins = some rows) :
    (∃ core, decode Core0.bytes = some core ∧ succeeds (invoke host fuel core 1920 a.values st)) ∧
    ¬ ∃ x : Point, ∀ r ∈ rows, r.Holds x := by
  have h := sound bound ok
  exact ⟨h.2.1, h.2.2.2⟩

#print axioms pinned
#print axioms post_sound
#print axioms sound
end Validated
