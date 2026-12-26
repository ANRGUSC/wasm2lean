/- Chunk checking for a single Wasm bulk copy. Splitting the proof of
   its source word does not split the operation: the entire original source
   is read before the destination range is written, even for overlap. -/
import CatStartupCopy

open Wasm2Lean CatByteTrace
namespace CatCopyChunks

theorem readJoin (f : Model) (a n k x y : Nat)
    (lo : readLE f a n = some x) (hi : readLE f (a+n) k = some y) :
    readLE f a (n+k) = some (x + 256^n*y) := by
  induction n generalizing a x with
  | zero =>
    simp only [readLE, Option.some.injEq] at lo
    subst x
    simpa only [Nat.zero_add, Nat.add_zero, Nat.pow_zero, Nat.one_mul] using hi
  | succ n ih =>
    change (do let b ← f a; let v ← readLE f (a+1) n; pure (b%256+256*v)) = some x at lo
    cases hb : f a with
    | none => simp [hb] at lo
    | some b =>
      cases hv : readLE f (a+1) n with
      | none => simp [hb,hv] at lo
      | some v =>
        simp [hb,hv] at lo
        subst x
        have hh : readLE f (a+1+n) k = some y := by
          rw [show a+1+n = a+(n+1) by omega]
          exact hi
        have hjoin := ih (a+1) v hv hh
        rw [Nat.succ_add]
        simp only [readLE, hb, hjoin, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq]
        rw [Nat.mul_add, Nat.pow_succ, Nat.add_assoc, Nat.mul_comm (256^n) 256, Nat.mul_assoc]

theorem readJoinTo (f : Model) (a n k x y z : Nat)
    (lo : readLE f a n = some x) (hi : readLE f (a+n) k = some y)
    (eq : x + 256^n*y = z) :
    readLE f a (n+k) = some z := by rw [←eq]; exact readJoin f a n k x y lo hi

theorem applyCopy (xs : CatStartupCopy.Snapshot.Seed) (limit d s n v : Nat)
    (hs : s+n ≤ limit) (hd : d+n ≤ limit)
    (h : readLE xs.get s n = some v) :
    CatStartupCopy.Snapshot.applyPath (.copy d s n v) limit xs =
      some ((d,n,v)::xs) := by
  simp only [CatStartupCopy.Snapshot.applyPath, hs, hd, decide_true, h, beq_self_eq_true,
    Bool.and_self, ↓reduceIte]

#print axioms readJoin
#print axioms readJoinTo
#print axioms applyCopy
end CatCopyChunks
