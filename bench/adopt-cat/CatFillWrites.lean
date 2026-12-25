/- Reconcile the trace's individual byte stores with atomic memory.fill. -/
import Wasm2Lean.MemLemmas
open Wasm2Lean
namespace CatFillWrites
def writes (m : Mem) (a : Nat) (v : BitVec 8) : Nat → Mem
  | 0 => m
  | n+1 => writes (m.write8 a v) (a+1) v n
theorem writes_eq (m : Mem) (a : Nat) (v : BitVec 32) (n : Nat) :
    writes m a (v.setWidth 8) n = m.filled a v n := by
  induction n generalizing m a with
  | zero => rfl
  | succ n ih =>
    rw [writes, ih]
    simp only [Mem.filled, Mem.write8, Mem.writeN, Mem.writeLE, Mem.fillBytes,
      BitVec.toNat_setWidth]
    rw [Nat.mod_mod]
theorem exactFill (m : Mem) (a : Nat) (v : BitVec 32) (n : Nat)
    (fit : a+n ≤ m.size) : m.fill a v n = some (writes m a (v.setWidth 8) n) := by
  rw [writes_eq]
  exact Mem.fill_eq_some fit
#print axioms exactFill
end CatFillWrites
