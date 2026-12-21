import AnyAllO3
open Wasm2Lean
namespace AnyAllFull
set_option maxRecDepth 4096
attribute [local irreducible] AnyAllO3.f1.n0 AnyAllO3.f1.n1 AnyAllO3.f1.n2

private theorem cond_ne (a b : BitVec 32) :
    I32.isZero (I32.ofBool (a == b)) = (a != b) := by
  have bool (t : Bool) : I32.isZero (I32.ofBool t) = !t := by
    cases t <;> simp [I32.isZero, I32.ofBool, sealv_eq]
  exact bool (a == b)

def flagSpec (x : BitVec 32) : BitVec 32 :=
  if x &&& 255#32 = 255#32 then 3#32 else if x = 0#32 then 0#32 else 1#32

private theorem mask1 (x : BitVec 32) (hz : x &&& 1#32 ≠ 0#32) :
    x &&& 1#32 = 1#32 := by
  apply BitVec.eq_of_toNat_eq
  have nonzero : (x &&& 1#32).toNat ≠ 0 := fun hz' =>
    hz (BitVec.eq_of_toNat_eq (by simpa using hz'))
  rw [BitVec.toNat_and] at nonzero ⊢
  change x.toNat &&& 1 ≠ 0 at nonzero
  change x.toNat &&& 1 = 1
  rw [show (1:Nat)=2^1-1 by rfl, Nat.and_two_pow_sub_one_eq_mod] at nonzero ⊢
  omega

private theorem evenSpec (x : BitVec 32) (even : x &&& 1#32 = 0#32) :
    I32.ofBool (x != 0#32) = flagSpec x := by
  have nonfull : x &&& 255#32 ≠ 255#32 := by
    intro full
    have bit := congrArg (fun y : BitVec 32 => y &&& 1#32) full
    rw [BitVec.and_assoc, show 255#32 &&& 1#32 = 1#32 by rfl, even] at bit
    exact (by decide : (0#32 : BitVec 32) ≠ 1#32) bit
  unfold flagSpec
  rw [ite_eq_right nonfull]
  by_cases zero : x = 0#32
  · subst x; rfl
  · have ones : (x != 0#32) = true := bne_iff_ne.mpr zero
    simp only [ite_eq_right zero, I32.ofBool, ones, Bool.cond_true]

private theorem oddSpec (x : BitVec 32) (odd : x &&& 1#32 ≠ 0#32) :
    (bif I32.isZero (I32.ofBool ((x &&& 254#32) == 254#32)) then 1#32 else 3#32) =
      flagSpec x := by
  have nonzero : x ≠ 0#32 := by intro z; subst x; exact odd rfl
  have reduced : x &&& 255#32 = 255#32 ↔ x &&& 254#32 = 254#32 := by
    constructor
    · intro h
      have top := congrArg (fun y : BitVec 32 => y &&& 254#32) h
      simpa only [BitVec.and_assoc, show 255#32 &&& 254#32 = 254#32 by rfl] using top
    · intro h
      rw [show (255#32 : BitVec 32) = 254#32 ||| 1#32 by rfl, BitVec.and_or_distrib_left, h, mask1 x odd]
  rw [cond_ne]
  by_cases h : x &&& 254#32 = 254#32
  · have t : (x &&& 254#32 != 254#32) = false := bne_eq_false_iff_eq.mpr h
    simp only [flagSpec, ite_eq_left (reduced.mpr h), t, Bool.cond_false]
  · have t : (x &&& 254#32 != 254#32) = true := bne_iff_ne.mpr h
    simp only [flagSpec, ite_eq_right (mt reduced.mp h), ite_eq_right nonzero, t, Bool.cond_true]

def bitAt (x : BitVec 32) (i : Nat) : BitVec 32 :=
  I32.shrU x (BitVec.ofNat 32 i) &&& 1#32

/-- A source-level specification: sum each of the 32 individual bits. -/
def countBits (x : BitVec 32) : BitVec 32 :=
  (List.range 32).foldl (fun acc i => acc + bitAt x i) 0#32

private theorem topBit (x : BitVec 32) :
    I32.shrU x 31#32 &&& 1#32 = I32.shrU x 31#32 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  change ((x >>> (31:Nat)).toNat &&& 1) = (x >>> (31:Nat)).toNat
  apply Nat.and_two_pow_sub_one_of_lt_two_pow (n := 1)
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hx := x.isLt
  omega

private theorem lifted_count (x : BitVec 32) :
    ((((((((((((((((((((((((((((((((I32.shrU x 31#32) + (x &&& 1#32)) + ((I32.shrU x 1#32) &&& 1#32)) + ((I32.shrU x 2#32) &&& 1#32)) + ((I32.shrU x 3#32) &&& 1#32)) + ((I32.shrU x 4#32) &&& 1#32)) + ((I32.shrU x 5#32) &&& 1#32)) + ((I32.shrU x 6#32) &&& 1#32)) + ((I32.shrU x 7#32) &&& 1#32)) + ((I32.shrU x 8#32) &&& 1#32)) + ((I32.shrU x 9#32) &&& 1#32)) + ((I32.shrU x 10#32) &&& 1#32)) + ((I32.shrU x 11#32) &&& 1#32)) + ((I32.shrU x 12#32) &&& 1#32)) + ((I32.shrU x 13#32) &&& 1#32)) + ((I32.shrU x 14#32) &&& 1#32)) + ((I32.shrU x 15#32) &&& 1#32)) + ((I32.shrU x 16#32) &&& 1#32)) + ((I32.shrU x 17#32) &&& 1#32)) + ((I32.shrU x 18#32) &&& 1#32)) + ((I32.shrU x 19#32) &&& 1#32)) + ((I32.shrU x 20#32) &&& 1#32)) + ((I32.shrU x 21#32) &&& 1#32)) + ((I32.shrU x 22#32) &&& 1#32)) + ((I32.shrU x 23#32) &&& 1#32)) + ((I32.shrU x 24#32) &&& 1#32)) + ((I32.shrU x 25#32) &&& 1#32)) + ((I32.shrU x 26#32) &&& 1#32)) + ((I32.shrU x 27#32) &&& 1#32)) + ((I32.shrU x 28#32) &&& 1#32)) + ((I32.shrU x 29#32) &&& 1#32)) + ((I32.shrU x 30#32) &&& 1#32)) = countBits x := by
  rw [← topBit x]
  have unfoldSum : countBits x = bitAt x 0 + bitAt x 1 + bitAt x 2 + bitAt x 3 + bitAt x 4 + bitAt x 5 + bitAt x 6 + bitAt x 7 + bitAt x 8 + bitAt x 9 + bitAt x 10 + bitAt x 11 + bitAt x 12 + bitAt x 13 + bitAt x 14 + bitAt x 15 + bitAt x 16 + bitAt x 17 + bitAt x 18 + bitAt x 19 + bitAt x 20 + bitAt x 21 + bitAt x 22 + bitAt x 23 + bitAt x 24 + bitAt x 25 + bitAt x 26 + bitAt x 27 + bitAt x 28 + bitAt x 29 + bitAt x 30 + bitAt x 31 := by
    unfold countBits
    change (0#32 + bitAt x 0 + bitAt x 1 + bitAt x 2 + bitAt x 3 + bitAt x 4 + bitAt x 5 + bitAt x 6 + bitAt x 7 + bitAt x 8 + bitAt x 9 + bitAt x 10 + bitAt x 11 + bitAt x 12 + bitAt x 13 + bitAt x 14 + bitAt x 15 + bitAt x 16 + bitAt x 17 + bitAt x 18 + bitAt x 19 + bitAt x 20 + bitAt x 21 + bitAt x 22 + bitAt x 23 + bitAt x 24 + bitAt x 25 + bitAt x 26 + bitAt x 27 + bitAt x 28 + bitAt x 29 + bitAt x 30 + bitAt x 31) = _
    rw [BitVec.zero_add]
  rw [unfoldSum]
  have first : x &&& 1#32 = bitAt x 0 := by rfl
  rw [first]
  change bitAt x 31 + bitAt x 0 + bitAt x 1 + bitAt x 2 + bitAt x 3 + bitAt x 4 + bitAt x 5 + bitAt x 6 + bitAt x 7 + bitAt x 8 + bitAt x 9 + bitAt x 10 + bitAt x 11 + bitAt x 12 + bitAt x 13 + bitAt x 14 + bitAt x 15 + bitAt x 16 + bitAt x 17 + bitAt x 18 + bitAt x 19 + bitAt x 20 + bitAt x 21 + bitAt x 22 + bitAt x 23 + bitAt x 24 + bitAt x 25 + bitAt x 26 + bitAt x 27 + bitAt x 28 + bitAt x 29 + bitAt x 30 = _
  ac_rfl


private theorem finish {σ : Type} (h : Host σ) (m : Mem) (w : World σ) (g0 g1 x flags : BitVec 32)
    (fuel : Nat) :
    AnyAllO3.f1.n2 h fuel m w g0 g1 x (x &&& 1#32) flags =
      .ok [.i32 (flags ||| I32.shl (countBits x) 2#32)] ⟨m, [.i32 g0, .i32 g1], w⟩ := by
  rw [AnyAllO3.f1.n2.eq, lifted_count]

/-- Full result of the exact optimized Rust export for any positive fuel:
    any bit set, all low eight bits set, and the count of all 32 set bits
    encoded above those flags. The function changes no memory, globals, or
    modeled world, and neither traps nor runs out of fuel at that budget. -/
theorem any_all_correct {σ : Type} (h : Host σ) (m : Mem) (w : World σ) (g0 g1 x : BitVec 32)
    (fuel : Nat) :
    AnyAllO3.f1 h (fuel+1) m w g0 g1 x =
      .ok [.i32 (flagSpec x ||| I32.shl (countBits x) 2#32)] ⟨m, [.i32 g0, .i32 g1], w⟩ := by
  rw [AnyAllO3.f1.eq_succ, AnyAllO3.f1.n0.eq]
  by_cases even : x &&& 1#32 = 0#32
  · rw [(I32.isZero_true_iff _).2 even, Bool.cond_true, finish, evenSpec x even]
  · rw [(I32.isZero_false_iff _).2 even, Bool.cond_false, AnyAllO3.f1.n1.eq,
      finish, oddSpec x even]

#print axioms any_all_correct
end AnyAllFull
