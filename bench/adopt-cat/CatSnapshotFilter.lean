/- A sparse projection of a finite byte snapshot. Discarding writes whose
   intervals are disjoint from target ranges preserves exactly those bytes. -/
import CatGrowingUntouched
import CatLocaleTailSeed
open Wasm2Lean CatByteTrace CatGrowingUntouched
namespace CatSnapshotFilter
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

def keep (rs : Ranges) (p : Nat × Nat × Nat) : Bool := !(apart rs p.1 p.2.1)

def filter (rs : Ranges) (xs : Snapshot) : Snapshot := xs.filter (keep rs)

theorem get (rs : Ranges) (xs : Snapshot) (i : Nat) (hi : Contains rs i) :
    (filter rs xs).get i = xs.get i := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    rcases p with ⟨a,n,v⟩
    unfold filter keep at *
    cases h : apart rs a n with
    | false =>
      simp only [List.filter_cons,Bool.not_false,h,↓reduceIte,Snapshot.get,put,ih]
    | true =>
      have away := apart_ok rs a n i h hi
      have outside : ¬(a≤i ∧ i<a+n) := by omega
      simp only [List.filter_cons,h,Bool.not_true,Bool.false_eq_true,↓reduceIte,
        Snapshot.get,put,ite_eq_right outside,ih]

theorem append (rs : Ranges) (xs ys : Snapshot) :
    filter rs (xs ++ ys) = filter rs xs ++ filter rs ys := by
  simp only [filter,List.filter_append]

def targetRanges (xs : Snapshot) : Ranges := xs.map fun p => (p.1,p.1+p.2.1)

private theorem targetMem (xs : Snapshot) (a n v i : Nat)
    (h : (a,n,v) ∈ xs) (lo : a≤i) (hi : i<a+n) : Contains (targetRanges xs) i := by
  exact ⟨(a,a+n),List.mem_map.mpr ⟨(a,n,v),h,rfl⟩,lo,hi⟩

theorem projectAux (m : Mem) (f : Model) (rs : Ranges) (xs : Snapshot)
    (h : ∀ i v, Contains rs i → f i = some v → (m.byte i).toNat = v % 256)
    (hc : ∀ a n v, (a,n,v) ∈ xs → ∀ i, a≤i → i<a+n → Contains rs i)
    (ok : CatLocaleTailSeed.projected f xs = true) : Models m xs.get := by
  induction xs with
  | nil => intro a v e; contradiction
  | cons p xs ih =>
    rcases p with ⟨a,n,v⟩
    simp only [CatLocaleTailSeed.projected,List.all_cons,Bool.and_eq_true] at ok
    apply CatLocale660Seed.consModel
    · intro i hi
      have e := List.all_eq_true.mp ok.1 i (List.mem_range.mpr hi)
      have e' : f (a+i) = some (v / 256^i % 256) := by simpa using e
      rw [h _ _ (hc a n v (by simp) (a+i) (by omega) (by omega)) e',Nat.mod_mod]
    · exact ih (fun a n v hp i lo hi => hc a n v (by simp [hp]) i lo hi) ok.2

theorem project (m : Mem) (xs target : Snapshot) (h : Models m xs.get)
    (reduced : Snapshot) (equal : filter (targetRanges target) xs = reduced)
    (ok : CatLocaleTailSeed.projected reduced.get target = true) : Models m target.get := by
  apply projectAux m reduced.get (targetRanges target) target
  · intro i v hi e
    apply h i v
    rw [←get (targetRanges target) xs i hi,equal]
    exact e
  · exact fun a n v h i lo hi => targetMem target a n v i h lo hi
  · exact ok

/-- Filtering to just a few target ranges is also a sound byte-check
    optimization; this can be repeated independently per target chunk. -/
theorem projectedFilter (xs target reduced : Snapshot)
    (equal : filter (targetRanges target) xs = reduced)
    (ok : CatLocaleTailSeed.projected reduced.get target = true) :
    CatLocaleTailSeed.projected xs.get target = true := by
  unfold CatLocaleTailSeed.projected at *
  apply List.all_eq_true.mpr
  intro p hp
  rcases p with ⟨a,n,v⟩
  apply List.all_eq_true.mpr
  intro i hi
  have inside := targetMem target a n v (a+i) hp (by omega)
    (by have il := List.mem_range.mp hi; omega)
  rw [← get (targetRanges target) xs (a+i) inside, equal]
  exact List.all_eq_true.mp (List.all_eq_true.mp ok _ hp) _ hi

#print axioms get
#print axioms project
end CatSnapshotFilter
