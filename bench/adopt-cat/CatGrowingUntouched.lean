/- Kernel checker for preservation of a finite union of concrete ranges.
   Successful checks imply the original Path.untouched predicate. -/
import CatGrowingTrace
open Wasm2Lean CatGrowingTrace
namespace CatGrowingUntouched
abbrev Ranges := List (Nat × Nat)
def Contains (rs : Ranges) (i : Nat) : Prop := ∃ p ∈ rs, p.1 ≤ i ∧ i < p.2
def apart (rs : Ranges) (a n : Nat) : Bool :=
  rs.all (fun p => decide (a+n ≤ p.1 ∨ p.2 ≤ a))
theorem apart_ok (rs : Ranges) (a n i : Nat) (h : apart rs a n = true)
    (hi : Contains rs i) : i < a ∨ a+n ≤ i := by
  obtain ⟨p,hp,lo,hi⟩ := hi
  have e := List.all_eq_true.mp h p hp
  simp only [decide_eq_true_eq] at e
  omega

def byteCheck (rs : Ranges) : CatByteTrace.Path → Bool
  | .skip | .read .. => true
  | .write w a _ => apart rs a w.bytes
  | .seq x y => byteCheck rs x && byteCheck rs y

theorem byte_ok (rs : Ranges) (p : CatByteTrace.Path) (i : Nat)
    (hc : byteCheck rs p = true) (hi : Contains rs i) : p.untouched i := by
  induction p with
  | skip | read => exact True.intro
  | write w a v => exact apart_ok rs a w.bytes i hc hi
  | seq x y hx hy =>
    simp only [byteCheck,Bool.and_eq_true] at hc
    exact ⟨hx hc.1, hy hc.2⟩

def copyCheck (rs : Ranges) : CatStartupCopy.Path → Bool
  | .skip => true
  | .leaf p => byteCheck rs p
  | .copy d _ n _ => apart rs d n
  | .seq x y => copyCheck rs x && copyCheck rs y

theorem copy_ok (rs : Ranges) (p : CatStartupCopy.Path) (i : Nat)
    (hc : copyCheck rs p = true) (hi : Contains rs i) : p.untouched i := by
  induction p with
  | skip => exact True.intro
  | leaf p => exact byte_ok rs p i hc hi
  | copy d s n v => exact apart_ok rs d n i hc hi
  | seq x y hx hy =>
    simp only [copyCheck,Bool.and_eq_true] at hc
    exact ⟨hx hc.1, hy hc.2⟩

def check (rs : Ranges) : Path → Bool
  | .skip | .pages .. | .grow .. => true
  | .leaf p => copyCheck rs p
  | .seq x y => check rs x && check rs y

theorem sound (rs : Ranges) (p : Path) (i : Nat)
    (hc : check rs p = true) (hi : Contains rs i) : p.untouched i := by
  induction p with
  | skip | pages | grow => exact True.intro
  | leaf p => exact copy_ok rs p i hc hi
  | seq x y hx hy =>
    simp only [check,Bool.and_eq_true] at hc
    exact ⟨hx hc.1, hy hc.2⟩

theorem join (rs : Ranges) (p q : Path) (hp : check rs p = true) (hq : check rs q = true) :
    check rs (.seq p q) = true := by simp only [check,hp,hq,Bool.and_self]

theorem preserve (rs : Ranges) (p : Path) (m : Mem) (i : Nat)
    (hc : check rs p = true) (hi : Contains rs i) : (p.effect m).byte i = m.byte i :=
  p.preserve m i (sound rs p i hc hi)

#print axioms sound
#print axioms preserve
end CatGrowingUntouched
