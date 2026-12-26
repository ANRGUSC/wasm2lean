/- Verified interval-tree pruning for sparse snapshot projection. -/
import CatSnapshotFilter
open Wasm2Lean CatByteTrace CatGrowingUntouched
namespace CatSnapshotTreeFilter
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option Elab.async false

inductive Tree where
  | leaf (lo hi : Nat)
  | node (lo hi : Nat) (l r : Tree)

def Tree.lo : Tree → Nat
  | .leaf lo _ | .node lo _ _ _ => lo
def Tree.hi : Tree → Nat
  | .leaf _ hi | .node _ hi _ _ => hi
def Tree.ranges : Tree → Ranges
  | .leaf lo hi => [(lo,hi)]
  | .node _ _ l r => l.ranges ++ r.ranges
def Tree.valid : Tree → Bool
  | .leaf _ _ => true
  | .node lo hi l r => decide (lo ≤ l.lo ∧ l.hi ≤ hi ∧ lo ≤ r.lo ∧ r.hi ≤ hi) && l.valid && r.valid

def Tree.apart (t : Tree) (a n : Nat) : Bool :=
  if a+n ≤ t.lo ∨ t.hi ≤ a then true else
  match t with
  | .leaf _ _ => false
  | .node _ _ l r => l.apart a n && r.apart a n

private theorem bounds (t : Tree) (v : t.valid = true) (i : Nat)
    (h : Contains t.ranges i) : t.lo ≤ i ∧ i<t.hi := by
  induction t with
  | leaf lo hi =>
    obtain ⟨q,hq,l,u⟩ := h
    simp only [Tree.ranges,List.mem_singleton] at hq
    subst q
    exact ⟨l,u⟩
  | node lo hi l r il ir =>
    simp only [Tree.valid,Bool.and_eq_true,decide_eq_true_eq] at v
    obtain ⟨q,hq,ql,qu⟩ := h
    simp only [Tree.ranges,List.mem_append] at hq
    rcases hq with hl|hr
    · have e := il v.1.2 ⟨q,hl,ql,qu⟩
      simp only [Tree.lo,Tree.hi]
      omega
    · have e := ir v.2 ⟨q,hr,ql,qu⟩
      simp only [Tree.lo,Tree.hi]
      omega

theorem apart_ok (t : Tree) (a n i : Nat) (v : t.valid = true)
    (h : t.apart a n = true) (hi : Contains t.ranges i) : i<a ∨ a+n≤i := by
  induction t with
  | leaf lo up =>
    have hb := bounds (.leaf lo up) v i hi
    unfold Tree.apart at h
    split at h
    · rename_i far
      omega
    · contradiction
  | node lo up l r il ir =>
    have hb := bounds (.node lo up l r) v i hi
    unfold Tree.apart at h
    split at h
    · rename_i far
      omega
    · simp only [Bool.and_eq_true] at h
      simp only [Tree.valid,Bool.and_eq_true,decide_eq_true_eq] at v
      obtain ⟨q,hq,ql,qu⟩ := hi
      simp only [Tree.ranges,List.mem_append] at hq
      rcases hq with hl|hr
      · exact il v.1.2 h.1 ⟨q,hl,ql,qu⟩
      · exact ir v.2 h.2 ⟨q,hr,ql,qu⟩

def keep (t : Tree) (p : Nat × Nat × Nat) : Bool := !(t.apart p.1 p.2.1)
def filter (t : Tree) (xs : Snapshot) : Snapshot := xs.filter (keep t)

theorem get (t : Tree) (xs : Snapshot) (i : Nat) (v : t.valid = true)
    (hi : Contains t.ranges i) : (filter t xs).get i = xs.get i := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    rcases p with ⟨a,n,w⟩
    unfold filter keep at *
    cases h : t.apart a n with
    | false =>
      simp only [List.filter_cons,Bool.not_false,h,↓reduceIte,Snapshot.get,put,ih]
    | true =>
      have away := apart_ok t a n i v h hi
      have outside : ¬(a≤i ∧ i<a+n) := by omega
      simp only [List.filter_cons,h,Bool.not_true,Bool.false_eq_true,↓reduceIte,
        Snapshot.get,put,ite_eq_right outside,ih]

theorem append (t : Tree) (xs ys : Snapshot) :
    filter t (xs ++ ys) = filter t xs ++ filter t ys := by
  simp only [filter,List.filter_append]

theorem appendChecked (t : Tree) (xs ys xr yr : Snapshot)
    (hx : filter t xs = xr) (hy : filter t ys = yr) : filter t (xs ++ ys) = xr ++ yr := by
  rw [append,hx,hy]

theorem project (m : Mem) (xs target : Snapshot) (h : Models m xs.get)
    (t : Tree) (valid : t.valid = true) (cover : t.ranges = CatSnapshotFilter.targetRanges target)
    (reduced : Snapshot) (equal : filter t xs = reduced)
    (ok : CatLocaleTailSeed.projected reduced.get target = true) : Models m target.get := by
  apply CatSnapshotFilter.projectAux m reduced.get t.ranges target
  · intro i v hi e
    apply h i v
    rw [←get t xs i valid hi,equal]
    exact e
  · intro a n v hp i lo hi
    rw [cover]
    exact ⟨(a,a+n),List.mem_map.mpr ⟨(a,n,v),hp,rfl⟩,lo,hi⟩
  · exact ok

#print axioms get
#print axioms project
end CatSnapshotTreeFilter
