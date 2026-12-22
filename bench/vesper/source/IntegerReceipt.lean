import KernelReceiptMain
import Std.Data.String.ToInt
import Lean.Elab.Tactic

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

-- The pinned parser helpers are private declarations. Expand their actual
-- definitions using Lean's fully qualified internal names. The kernel checks
-- the resulting proof terms against the original imported definitions.
private def hidden (n : Lean.Name) : Lean.Name :=
  (Lean.Name.num `_private.KernelReceiptStream 0) ++ `Vesper.Kernel.Stream ++ n

elab "stream%" n:ident : term => do
  return Lean.mkConst (hidden n.getId)


def digit : ByteArray := ⟨#[49]⟩
def data : ByteArray := ⟨#[2,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,49,1,0,0,0,0,0,0,0,49]⟩

set_option exponentiation.threshold 5000
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000
private theorem digit_one : (stream% decimalMember) digit = some 1 := by
  have d : "1".toInt? = some 1 := Int.toInt?_repr 1
  change ("1".toInt?.bind fun n => do
    guard (n.natAbs < 2 ^ (128 * 32))
    return n) = some 1
  rw [d]
  rfl

elab "unfoldStream" n:ident : tactic => do
  Lean.Elab.Tactic.deltaTarget #[hidden n.getId]

-- Rewrite decimal parsing only on the one-byte string "1". The equality
-- below follows by extensionality. Every other input keeps its original value.
private theorem read_ok : (stream% readIntegers) data 0 2 = some ([1, 1], 26) := by
  have override : (stream% decimalMember) =
      (fun b => if b.data = digit.data then some 1 else (stream% decimalMember) b) := by
    funext b
    split
    · rename_i h
      cases b
      simp only [digit] at h
      cases h
      exact digit_one
    · rfl
  unfoldStream readIntegers
  rw [override]
  simp only [Std.Legacy.Range.forIn_eq_forIn_range']
  rfl

theorem check_iff (upper lower : Int) :
    checkInteger (rows upper lower) [1,1] [1,1] = true ↔ upper < lower := by
  change decide (1 * (upper / 1) + (1 * (-lower / 1) + 0) < 0) = true ↔ _
  simp
  omega

/-- The same 67-byte unrounded Farkas receipt works for all contradictory
    two-row intervals and is rejected on every feasible one. -/
theorem verify_iff (upper lower : Int) :
    verify (manifest upper lower) (pinsFromBytes ByteArray.empty) receipt = true ↔ upper < lower := by
  have parsed : (stream% integerProof) 1 2 4 data =
      some ((stream% IntegerProof.combination) [1,1] [1,1]) := by
    unfoldStream integerProof
    rw [read_ok]
    rfl
  have accepted : accepts (.integer 1 (rows upper lower)) 4 data =
      checkInteger (rows upper lower) [1,1] [1,1] := by
    change (stream% checkIntegerPayload) 1 (rows upper lower) 4 data = _
    unfoldStream checkIntegerPayload
    rw [show (rows upper lower).length = 2 from rfl, parsed]
    rfl
  change (accepts (.integer 1 (rows upper lower)) 4 data && true) = true ↔ _
  rw [accepted]
  simp [check_iff]

theorem verified {upper lower : Int} (h : upper < lower) :
    verify (manifest upper lower) (pinsFromBytes ByteArray.empty) receipt = true :=
  (verify_iff upper lower).mpr h

/-- Transfer to raw JSON under explicit size, UTF-8 and parse conditions. -/
theorem checkBytes_iff {wire : ByteArray} {text : String} {upper lower : Int}
    (fits : wire.size ≤ 64 * 1024 * 1024)
    (utf8 : String.fromUTF8? wire = some text)
    (parsed : parseManifest text = .ok (manifest upper lower)) :
    checkBytes wire receipt ByteArray.empty = true ↔ upper < lower := by
  unfold checkBytes
  split
  · rename_i h
    change (decide (wire.size > 64 * 1024 * 1024) || false || false) = true at h
    simp at h
    omega
  · simp only [utf8, parsed]
    exact verify_iff upper lower

/-- Reference request used in the compiled differential tests. -/
def fixtureWire : ByteArray :=
  r#"{"schema": "vesper-kernel-obligations/1", "obligations": [{"key": "000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f", "kind": "integer", "columns": 1, "rows": [{"coefficients": [1], "bound": 1}, {"coefficients": [-1], "bound": -2}]}], "sourceAxioms": []}"#.toUTF8

-- Runtime observations only. Lean's JSON parser contains partial definitions.
#guard checkBytes fixtureWire receipt ByteArray.empty
#guard !(checkBytes fixtureWire (receipt.extract 0 66) ByteArray.empty)

theorem concrete : verify (manifest 1 2) (pinsFromBytes ByteArray.empty) receipt = true :=
  verified (by decide)

theorem refuted {upper lower : Int} (h : upper < lower) :
    ¬ ∃ x : Point, ∀ r ∈ rows upper lower, r.Holds x := by
  rintro ⟨x, hx⟩
  exact (verify_sound (verified h)).2 ⟨key, .integer 1 (rows upper lower)⟩
    (List.mem_cons_self ..) x hx

#print axioms concrete
#print axioms refuted

#print axioms check_iff
#print axioms verify_iff
#print axioms checkBytes_iff
end Wasm2Lean.VesperSource.Fixture
