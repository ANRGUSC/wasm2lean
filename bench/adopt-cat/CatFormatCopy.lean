/- Bridge the byte trace to a single compiled memory.copy operation, with
   snapshot semantics even when source and destination overlap. -/
import CatByteTrace
open Wasm2Lean
namespace CatFormatCopy
def Reads (m : Mem) (a : Nat) : List (BitVec 8) → Prop
  | [] => True
  | v::vs => m.load8 a = some v ∧ Reads m (a+1) vs

def writeBytes (m : Mem) (a : Nat) : List (BitVec 8) → Mem
  | [] => m
  | v::vs => writeBytes (m.write8 a v) (a+1) vs

theorem size (m : Mem) (a : Nat) (vs : List (BitVec 8)) :
    (writeBytes m a vs).size = m.size := by
  induction vs generalizing m a with
  | nil => rfl
  | cons v vs ih => rw [writeBytes, ih, Mem.size_write8]

theorem maxPages (m : Mem) (a : Nat) (vs : List (BitVec 8)) :
    (writeBytes m a vs).maxPages = m.maxPages := by
  induction vs generalizing m a with
  | nil => rfl
  | cons v vs ih => rw [writeBytes, ih, Mem.maxPages_write8]

theorem frame (m : Mem) (a : Nat) (vs : List (BitVec 8)) (j : Nat)
    (h : j < a ∨ a+vs.length ≤ j) :
    (writeBytes m a vs).byte j = m.byte j := by
  induction vs generalizing m a with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.length_cons] at h
    rw [writeBytes, ih _ _ (by omega), Mem.byte_write8_of_disjoint (by omega)]

theorem byte_load {m : Mem} {a : Nat} {v : BitVec 8} (h : m.load8 a = some v) :
    m.byte a = UInt8.ofNat v.toNat := by
  have hr := (Mem.load8_eq_some_iff.mp h).2
  have h' := congrArg BitVec.toNat hr
  change (m.byte a).toNat % 256 = v.toNat at h'
  apply UInt8.toNat_inj.mp
  rw [Nat.mod_eq_of_lt (m.byte a).toNat_lt] at h'
  change (m.byte a).toNat = v.toNat % 256
  rwa [Nat.mod_eq_of_lt v.isLt]

theorem written (m : Mem) (a : Nat) (vs : List (BitVec 8)) (j : Nat)
    (fit : a+vs.length ≤ m.size) (h : j < vs.length) :
    (writeBytes m a vs).byte (a+j) = UInt8.ofNat vs[j].toNat := by
  induction vs generalizing m a j with
  | nil => simp at h
  | cons v vs ih =>
    simp only [List.length_cons] at h fit
    cases j with
    | zero =>
      simp only [Nat.add_zero, List.getElem_cons_zero, writeBytes]
      rw [frame _ _ _ _ (Or.inl (by omega))]
      have hw := Mem.byte_writeN_in m a 1 v.toNat 0 (by omega) (by decide)
      simpa only [Mem.write8, Nat.add_zero, Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt v.isLt] using hw
    | succ j =>
      rw [writeBytes, show a + (j+1) = (a+1)+j by omega]
      simpa only [List.getElem_cons_succ] using
        ih (m.write8 a v) (a+1) j (by rw [Mem.size_write8]; omega) (by omega)

theorem source (m : Mem) (a : Nat) (vs : List (BitVec 8)) (r : Reads m a vs)
    (j : Nat) (h : j < vs.length) : m.byte (a+j) = UInt8.ofNat vs[j].toNat := by
  induction vs generalizing a j with
  | nil => simp at h
  | cons v vs ih =>
    cases j with
    | zero => exact byte_load r.1
    | succ j =>
      rw [show a+(j+1) = (a+1)+j by omega]
      exact ih (a+1) r.2 j (by simpa using h)

theorem copy (m : Mem) (d s : Nat) (vs : List (BitVec 8))
    (hs : s+vs.length ≤ m.size) (hd : d+vs.length ≤ m.size)
    (r : Reads m s vs) : m.copy d s vs.length = some (writeBytes m d vs) := by
  rw [Mem.copy_eq_some hs hd]
  congr 1
  apply Mem.ext_of_bytes ((Mem.size_copied _ _ _ _ hs hd).trans (size _ _ _).symm)
    (by rw [Mem.maxPages_copied, maxPages])
  intro j hj
  rw [Mem.byte_copied _ _ _ _ _ hs hd]
  by_cases b : d ≤ j ∧ j < d+vs.length
  · rw [if_pos b]
    have hj' : j-d < vs.length := by omega
    rw [source _ _ _ r _ hj', ← written _ d _ _ hd hj', show d+(j-d) = j by omega]
  · rw [if_neg b, frame _ _ _ _ (by omega)]
#print axioms copy
end CatFormatCopy
