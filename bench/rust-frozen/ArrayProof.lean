import ArrayO3
open Wasm2Lean
set_option maxRecDepth 4096
namespace ArrayProof

/-- Reverse the four byte lanes of a little-endian load. -/
def fromBigEndian (x : BitVec 32) : BitVec 32 :=
  ((x &&& 255#32) <<< (24 : Nat)) |||
  (((x >>> (8 : Nat)) &&& 255#32) <<< (16 : Nat)) |||
  (((x >>> (16 : Nat)) &&& 255#32) <<< (8 : Nat)) |||
  ((x >>> (24 : Nat)) &&& 255#32)

theorem laneOrder (x : BitVec 32) :
    I32.rotr (x &&& 16711935#32) 8#32 ||| (I32.rotr x 24#32 &&& 16711935#32) =
    fromBigEndian x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have possibilities : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 := by omega
  rcases possibilities with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp (config := {decide := true}) [fromBigEndian, I32.rotr]

/-- The compiled export returns the big-endian word at length four; it
    returns four bytes of value nine at other lengths without reading memory.
    In the four-byte case an invalid address traps, leaving the store intact. -/
theorem exact_array_result {σ : Type} (host : Host σ) (w : World σ) (m : Mem)
    (g0 g1 address length : BitVec 32) (fuel : Nat) :
    ArrayO3.f1 host (fuel+1) m w g0 g1 address length =
      let st := (⟨m, [.i32 g0, .i32 g1], w⟩ : Store σ)
      if length = 4#32 then
        if address.toNat + 4 ≤ m.size then
          .ok [.i32 (fromBigEndian (BitVec.ofNat 32 (Mem.readLE m.bytes address.toNat 4)))] st
        else .trap st
      else .ok [.i32 151587081#32] st := by
  rw [ArrayO3.f1.eq_succ, ArrayO3.f1.n0.eq]
  simp only [I32.isZero_ofBool, bne, Bool.not_not, Nat.add_zero]
  by_cases same : length = 4#32
  · subst length
    simp only [beq_self_eq_true, Bool.cond_true, ite_true]
    rw [Mem.load32_eq]
    simp only [Mem.load32Impl]
    split
    · simp only [optK, ArrayO3.f1.n1.eq, laneOrder]
    · rfl
  · have beqFalse : (length == 4#32) = false := by simp [same]
    simp only [beqFalse, Bool.cond_false, ite_eq_right same, ArrayO3.f1.n1.eq]

#print axioms exact_array_result
end ArrayProof
