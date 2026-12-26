/- A lossless compaction step for finite byte models. Only ranges wholly
   shadowed by a newer write are discarded; partially overlapping ranges
   remain intact. The certificate generator is not in the trusted base. -/
import CatByteTrace

open Wasm2Lean CatByteTrace
namespace CatSnapshotCompact

def prune (a n : Nat) : Snapshot → Snapshot
  | [] => []
  | (b,k,v)::xs =>
    if a ≤ b ∧ b+k ≤ a+n then prune a n xs
    else (b,k,v)::prune a n xs

theorem prune_outside (a n j : Nat) (xs : Snapshot)
    (outside : j < a ∨ a+n ≤ j) :
    (prune a n xs).get j = xs.get j := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    rcases p with ⟨b,k,v⟩
    rw [prune]
    split
    · rename_i covered
      have notInside : ¬ (b ≤ j ∧ j < b+k) := by omega
      rw [Snapshot.get, put, ite_eq_right notInside]
      exact ih
    · simp only [Snapshot.get, put, ih]

def push (a n v : Nat) (xs : Snapshot) : Snapshot :=
  (a,n,v)::prune a n xs

theorem push_get (a n v : Nat) (xs : Snapshot) :
    (push a n v xs).get = Snapshot.get ((a,n,v)::xs) := by
  funext j
  simp only [push, Snapshot.get, put]
  split
  · rfl
  · rename_i outside
    apply prune_outside
    omega

theorem push_models (m : Mem) (a n v : Nat) (xs : Snapshot)
    (h : Models m (Snapshot.get ((a,n,v)::xs))) : Models m (push a n v xs).get := by
  rw [push_get]
  exact h

def compact : Snapshot → Snapshot
  | [] => []
  | (a,n,v)::xs => push a n v (compact xs)

theorem compact_get (xs : Snapshot) : (compact xs).get = xs.get := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    rcases p with ⟨a,n,v⟩
    rw [compact, push_get]
    simp only [Snapshot.get, ih]

theorem compact_models (m : Mem) (xs : Snapshot) (h : Models m xs.get) :
    Models m (compact xs).get := by
  rw [compact_get]
  exact h

/-- Normalize only newly added ranges. The tail may already have been
    compacted at an earlier checkpoint. -/
def compactPrefix : Nat → Snapshot → Snapshot
  | 0, xs => xs
  | _+1, [] => []
  | k+1, (a,n,v)::xs => push a n v (compactPrefix k xs)

theorem compactPrefix_get (k : Nat) (xs : Snapshot) :
    (compactPrefix k xs).get = xs.get := by
  induction k generalizing xs with
  | zero => rfl
  | succ k ih =>
    cases xs with
    | nil => rfl
    | cons p xs =>
      rcases p with ⟨a,n,v⟩
      rw [compactPrefix, push_get]
      simp only [Snapshot.get, ih]

theorem compactPrefix_models (k : Nat) (m : Mem) (xs : Snapshot) (h : Models m xs.get) :
    Models m (compactPrefix k xs).get := by
  rw [compactPrefix_get]
  exact h

-- Partial overlap is not silently erased, while a completely superseded
-- four-byte write and a nested one-byte write are removed.
example : compact [(10,4,256), (12,1,8), (10,4,0), (9,2,33), (8,1,7)] =
    [(10,4,256), (9,2,33), (8,1,7)] := by decide

#print axioms compact_get
#print axioms compact_models
#print axioms compactPrefix_get
end CatSnapshotCompact
