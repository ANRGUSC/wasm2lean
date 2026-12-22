import KernelReceiptMain

/-! The imported Vesper checker consumes a JSON manifest, binary receipt and
caller-provided pins. The conclusions use Vesper's mathematical row semantics. -/
namespace Wasm2Lean.VesperSource

open Vesper.CertificateTheory Vesper.Kernel Vesper.Kernel.Stream Vesper.Kernel.CLI

/-- Bind every obligation to the supplied manifest and to an ordered,
    contiguous stream of accepted records. This also accounts for pins. -/
theorem replay_of_checkBytes {manifest receipt pins : ByteArray} {text : String} {m : Manifest}
    (utf8 : String.fromUTF8? manifest = some text)
    (parsed : parseManifest text = .ok m)
    (ok : checkBytes manifest receipt pins = true) :
    pins.size % Frame.digestBytes = 0 ∧
    (∀ digest ∈ m.sourceAxioms, digest ∈ pinsFromBytes pins) ∧
    Frame.Replay accepts receipt 0 m.obligations := by
  unfold checkBytes at ok
  split at ok
  · contradiction
  rename_i size
  simp only [utf8, parsed] at ok
  refine ⟨?_, (verify_sound ok).1, Frame.check_trace (Bool.and_eq_true_iff.mp ok).2⟩
  apply Classical.byContradiction
  intro h
  simp [h] at size

/-- The manifest may also contain other obligations. A model record for the
    same matrix is a different claim and cannot satisfy the membership premise. -/
theorem integer_of_checkBytes {manifest receipt pins : ByteArray} {text : String}
    {m : Manifest} {key : ByteArray} {columns : Nat} {rows : List Row}
    (utf8 : String.fromUTF8? manifest = some text)
    (parsed : parseManifest text = .ok m)
    (requested : (⟨key, .integer columns rows⟩ : Expected) ∈ m.obligations)
    (ok : checkBytes manifest receipt pins = true) :
    (∀ digest ∈ m.sourceAxioms, digest ∈ pinsFromBytes pins) ∧
    ¬ ∃ x : Point, ∀ r ∈ rows, r.Holds x := by
  obtain ⟨_, _, htext, hm, approved, valid⟩ := checkBytes_sound ok
  rw [utf8] at htext
  cases htext
  rw [parsed] at hm
  cases hm
  exact ⟨approved, fun ⟨x, hx⟩ => valid _ requested x hx⟩

private theorem finished_at_end {receipt : ByteArray} {p : Nat}
    (trace : Frame.Replay accepts receipt p []) : p = receipt.size := by
  cases trace
  rfl

private theorem one_record {receipt : ByteArray} {p : Nat} {q : Expected}
    (trace : Frame.Replay accepts receipt p [q]) :
    ∃ r, Frame.read receipt q.key p = some r ∧ accepts q.claim r.tag r.payload = true ∧
      r.next = receipt.size := by
  cases trace with
  | next read accepted rest => exact ⟨_, read, accepted, finished_at_end rest⟩

/-- In the singleton case the unique payload starts at byte 41 and occupies
    all remaining bytes. The query supplies both the 32-byte key and rows. -/
theorem single_integer_of_checkBytes {manifest receipt pins key : ByteArray} {text : String}
    {columns : Nat} {rows : List Row} {axioms : List (Array UInt8)}
    (utf8 : String.fromUTF8? manifest = some text)
    (parsed : parseManifest text = .ok ⟨[⟨key, .integer columns rows⟩], axioms⟩)
    (ok : checkBytes manifest receipt pins = true) :
    pins.size % 32 = 0 ∧
    (∀ digest ∈ axioms, digest ∈ pinsFromBytes pins) ∧
    key.size = 32 ∧ 41 ≤ receipt.size ∧
    (receipt.extract 0 32).data = key.data ∧
    Frame.readWord receipt 33 = some (receipt.size - 41) ∧
    accepts (.integer columns rows) receipt[32]! (receipt.extract 41 receipt.size) = true ∧
    ¬ ∃ x : Point, ∀ r ∈ rows, r.Holds x := by
  obtain ⟨aligned, approved, trace⟩ := replay_of_checkBytes utf8 parsed ok
  have unsat := (integer_of_checkBytes utf8 parsed (List.mem_cons_self ..) ok).2
  obtain ⟨r, read, accepted, eof⟩ := one_record trace
  obtain ⟨ks, header, bound, n, size, nextPos, _, payload, tag⟩ := Frame.read_sound read
  have total : receipt.size = 41 + n := eof.symm.trans nextPos
  have len : receipt.size - 41 = n := by omega
  refine ⟨aligned, approved, ks, header, bound, ?_, ?_, unsat⟩
  · rw [len]
    exact size
  · rw [payload, tag, eof] at accepted
    exact accepted

#print axioms replay_of_checkBytes
#print axioms integer_of_checkBytes
#print axioms single_integer_of_checkBytes

end Wasm2Lean.VesperSource
namespace Wasm2Lean.VesperSource.Fixture
open Vesper.CertificateTheory Vesper.Kernel Vesper.Kernel.Stream Vesper.Kernel.CLI

def rows (upper lower : Int) : List Row := [⟨[1], upper⟩, ⟨[-1], -lower⟩]

def key : ByteArray := ⟨#[
  0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,
  16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31]⟩

def manifest (upper lower : Int) : Manifest := ⟨[⟨key, .integer 1 (rows upper lower)⟩], []⟩

def receipt : ByteArray := ⟨#[
  0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,
  16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,
  4, 26,0,0,0,0,0,0,0,
  2,0,0,0,0,0,0,0,
  1,0,0,0,0,0,0,0,49,
  1,0,0,0,0,0,0,0,49]⟩

set_option maxHeartbeats 5000000
set_option maxRecDepth 32768
theorem check_iff (upper lower : Int) :
    checkInteger (rows upper lower) [1,1] [1,1] = true ↔ upper < lower := by
  change decide (1 * (upper / 1) + (1 * (-lower / 1) + 0) < 0) = true ↔ _
  simp
  omega

end Wasm2Lean.VesperSource.Fixture
