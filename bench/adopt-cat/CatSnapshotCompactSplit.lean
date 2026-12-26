import CatSnapshotCompact
open Wasm2Lean CatByteTrace
namespace CatSnapshotCompactSplit
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
set_option Elab.async false

abbrev Write := Nat × Nat × Nat
def covers (p q : Write) : Bool :=
  decide (p.1 ≤ q.1 ∧ q.1 + q.2.1 ≤ p.1 + p.2.1)
def keep (ps : Snapshot) (q : Write) : Bool :=
  !(ps.any fun p => covers p q)
def tailFilter (ps xs : Snapshot) : Snapshot := xs.filter (keep ps)

theorem prune_append (a n : Nat) (xs ys : Snapshot) :
    CatSnapshotCompact.prune a n (xs ++ ys) =
    CatSnapshotCompact.prune a n xs ++ CatSnapshotCompact.prune a n ys := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    rcases p with ⟨b,k,v⟩
    simp only [List.cons_append,CatSnapshotCompact.prune]
    split <;> simp_all only [List.cons_append]

theorem prune_filter (p : Write) (xs : Snapshot) :
    CatSnapshotCompact.prune p.1 p.2.1 xs = xs.filter (fun q => !covers p q) := by
  induction xs with
  | nil => rfl
  | cons q xs ih =>
    rcases q with ⟨b,k,v⟩
    by_cases h : p.1 ≤ b ∧ b+k ≤ p.1+p.2.1
    · simp only [CatSnapshotCompact.prune,h,↓reduceIte,ih,List.filter_cons,covers]
      simp [h]
    · simp only [CatSnapshotCompact.prune,h,↓reduceIte,ih,List.filter_cons,covers]
      simp [h]

theorem filter_cons (p : Write) (ps xs : Snapshot) :
    CatSnapshotCompact.prune p.1 p.2.1 (tailFilter ps xs) =
    tailFilter (p::ps) xs := by
  rw [prune_filter]
  simp only [tailFilter,List.filter_filter]
  congr 1
  funext q
  change (!covers p q && !(ps.any fun p => covers p q)) =
    !(covers p q || (ps.any fun p => covers p q))
  rw [Bool.not_or]

theorem split (ps xs : Snapshot) :
    CatSnapshotCompact.compactPrefix ps.length (ps ++ xs) =
    CatSnapshotCompact.compact ps ++ tailFilter ps xs := by
  induction ps with
  | nil =>
    change xs = xs.filter (fun _ => true)
    exact (List.filter_eq_self.mpr (fun _ _ => rfl)).symm
  | cons p ps ih =>
    rcases p with ⟨a,n,v⟩
    simp only [List.length_cons,List.cons_append,CatSnapshotCompact.compactPrefix,
      CatSnapshotCompact.compact,CatSnapshotCompact.push,ih,prune_append]
    rw [filter_cons (a,n,v)]

theorem filter_append (ps xs ys : Snapshot) :
    tailFilter ps (xs ++ ys) = tailFilter ps xs ++ tailFilter ps ys := by
  simp only [tailFilter,List.filter_append]

theorem filter_append_checked (ps xs ys xr yr : Snapshot)
    (hx : tailFilter ps xs = xr) (hy : tailFilter ps ys = yr) :
    tailFilter ps (xs ++ ys) = xr ++ yr := by
  rw [filter_append,hx,hy]

theorem split_checked (ps xs compactPs filteredXs : Snapshot)
    (hp : CatSnapshotCompact.compact ps = compactPs)
    (hx : tailFilter ps xs = filteredXs) :
    CatSnapshotCompact.compactPrefix ps.length (ps ++ xs) = compactPs ++ filteredXs := by
  rw [split,hp,hx]

#print axioms split_checked
end CatSnapshotCompactSplit
