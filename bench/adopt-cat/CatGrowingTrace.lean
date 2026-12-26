/- Sparse startup paths may grow memory once or more. The snapshot
   checker tracks the exact byte limit and the declared maximum page count.
   Growth itself is independently checked with the core memory lemmas. -/
import CatStartupCopy
open Wasm2Lean CatByteTrace
namespace CatGrowingTrace

inductive Path where
  | skip
  | leaf (p : CatStartupCopy.Path)
  | pages (n : Nat)
  | grow (old n : Nat)
  | seq (x y : Path)

namespace Path
def effect : Path → Mem → Mem
  | .skip, m | .pages _, m => m
  | .leaf p, m => p.effect m
  | .grow _ n, m => m.grown n
  | .seq x y, m => y.effect (x.effect m)

def Valid : Path → Mem → Prop
  | .skip, _ => True
  | .pages n, m => m.pages = n
  | .leaf p, m => p.Valid m
  | .grow old n, m => m.pages = old ∧ m.grow n = some (m.grown n)
  | .seq x y, m => x.Valid m ∧ y.Valid (x.effect m)

theorem maxPages (p : Path) (m : Mem) : (p.effect m).maxPages = m.maxPages := by
  have bytes (q : CatByteTrace.Path) (a : Mem) : (q.effect a).maxPages = a.maxPages := by
    induction q generalizing a with
    | skip | read => rfl
    | write w b v => rw [CatByteTrace.Path.effect, Width.write_eq, Mem.maxPages_writeN]
    | seq x y hx hy => exact (hy _).trans (hx _)
  have copied (q : CatStartupCopy.Path) (a : Mem) : (q.effect a).maxPages = a.maxPages := by
    induction q generalizing a with
    | skip => rfl
    | leaf p => exact bytes p a
    | copy d s n v => exact Mem.maxPages_writeN _ _ _ _
    | seq x y hx hy => exact (hy _).trans (hx _)
  induction p generalizing m with
  | skip | pages => rfl
  | leaf q => exact copied q m
  | grow old n => rfl
  | seq x y hx hy => exact (hy _).trans (hx _)

def untouched : Path → Nat → Prop
  | .skip, _ | .pages _, _ | .grow _ _, _ => True
  | .leaf p, j => p.untouched j
  | .seq x y, j => x.untouched j ∧ y.untouched j

theorem preserve (p : Path) (m : Mem) (j : Nat) (h : p.untouched j) :
    (p.effect m).byte j = m.byte j := by
  induction p generalizing m with
  | skip | pages => rfl
  | leaf p => exact p.preserve m j h
  | grow old n => exact Mem.byte_grown m n j
  | seq x y hx hy => exact (hy _ h.2).trans (hx _ h.1)

end Path

namespace Snapshot
abbrev Seed := CatByteTrace.Snapshot
abbrev State := Nat × Seed

def applyPath : Path → Nat → State → Option State
  | .skip, _, s => some s
  | .pages n, _, s => if s.1 / Mem.pageSize = n then some s else none
  | .leaf p, _, (limit,xs) => (CatStartupCopy.Snapshot.applyPath p limit xs).map (fun ys => (limit,ys))
  | .grow old n, maximum, (limit,xs) =>
    if limit = old * Mem.pageSize ∧ old+n ≤ maximum then
      some (limit+n*Mem.pageSize, (limit,n*Mem.pageSize,0)::xs)
    else none
  | .seq x y, maximum, s => (applyPath x maximum s).bind (applyPath y maximum)

theorem zeroGrowth (m : Mem) (n : Nat) (xs : Seed) (h : Models m xs.get) :
    Models (m.grown n) (CatByteTrace.Snapshot.get ((m.size,n*Mem.pageSize,0)::xs)) := by
  intro j v hv
  rw [CatByteTrace.Snapshot.get, CatByteTrace.put] at hv
  split at hv
  next hnew =>
    simp only [Nat.zero_div, Nat.zero_mod, Option.some.injEq] at hv
    subst v
    rw [Mem.byte_grown, Mem.byte_of_size_le hnew.1]
    rfl
  next _ =>
    rw [Mem.byte_grown]
    exact h _ _ hv

theorem sound (p : Path) (m : Mem) (maximum : Nat) (s t : State)
    (fit : s.1 = m.size) (max : maximum = m.maxPages) (h : Models m s.2.get)
    (ok : applyPath p maximum s = some t) :
    p.Valid m ∧ t.1 = (p.effect m).size ∧ Models (p.effect m) t.2.get := by
  induction p generalizing m s t with
  | skip =>
    cases Option.some.inj ok
    exact ⟨True.intro, fit, h⟩
  | pages n =>
    simp only [applyPath] at ok
    split at ok
    next hp =>
      cases Option.some.inj ok
      exact ⟨by change m.size / Mem.pageSize = n; rw [← fit]; exact hp, fit, h⟩
    next _ => contradiction
  | leaf p =>
    rcases s with ⟨limit,xs⟩
    simp only [applyPath] at ok
    cases e : CatStartupCopy.Snapshot.applyPath p limit xs with
    | none => rw [e] at ok; contradiction
    | some ys =>
      rw [e] at ok
      cases Option.some.inj ok
      have hs := CatStartupCopy.Snapshot.sound p m limit xs ys (Nat.le_of_eq fit) h e
      exact ⟨hs.1, fit.trans (CatStartupCopy.Path.size p m).symm, hs.2⟩
  | grow old n =>
    rcases s with ⟨limit,xs⟩
    simp only [applyPath] at ok
    split at ok
    next hg =>
      cases Option.some.inj ok
      change limit = m.size at fit
      have pg : m.pages = old := by
        change m.size / Mem.pageSize = old
        rw [← fit, hg.1]
        simp [Mem.pageSize]
      have grown : m.grow n = some (m.grown n) := Mem.grow_eq_some (by rw [pg, ← max]; exact hg.2)
      refine ⟨⟨pg,grown⟩, ?_, ?_⟩
      · rw [Path.effect, Mem.size_grown]; exact congrArg (· + n*Mem.pageSize) fit
      · rw [fit]
        exact zeroGrowth m n xs h
    next _ => contradiction
  | seq x y ix iy =>
    simp only [applyPath] at ok
    cases e : applyPath x maximum s with
    | none => rw [e] at ok; contradiction
    | some u =>
      rw [e] at ok
      have hx := ix m s u fit max h e
      have hy := iy (x.effect m) u t hx.2.1 (max.trans (Path.maxPages x m).symm) hx.2.2 ok
      exact ⟨⟨hx.1,hy.1⟩, hy.2⟩

theorem applySeq (x y : Path) (maximum : Nat) (s u t : State)
    (hx : applyPath x maximum s = some u) (hy : applyPath y maximum u = some t) :
    applyPath (.seq x y) maximum s = some t := by simp only [applyPath, hx, Option.bind_some, hy]

end Snapshot
#print axioms Snapshot.sound
#print axioms Path.preserve
end CatGrowingTrace
