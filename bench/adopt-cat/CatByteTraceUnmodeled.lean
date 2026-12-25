/- The append-only snapshot records every store, including writes to
   previously unmodeled addresses; a missing final byte was not touched. -/
import CatStartupCopy
open Wasm2Lean CatByteTrace
namespace CatByteTraceUnmodeled
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

private theorem absentPut (f : Model) (a n v i : Nat)
    (h : put f a n v i = none) : (i < a ∨ a+n ≤ i) ∧ f i = none := by
  unfold put at h
  split at h
  · contradiction
  · rename_i away
    exact ⟨by omega, h⟩

theorem absentByte (p : Path) (limit : Nat) (xs ys : Snapshot) (i : Nat)
    (ok : Snapshot.applyPath p limit xs = some ys) (h : ys.get i = none) :
    p.untouched i ∧ xs.get i = none := by
  induction p generalizing xs ys with
  | skip =>
    cases Option.some.inj ok
    exact ⟨True.intro,h⟩
  | read w a v =>
    simp only [Snapshot.applyPath] at ok
    split at ok
    · cases Option.some.inj ok
      exact ⟨True.intro,h⟩
    · contradiction
  | write w a v =>
    simp only [Snapshot.applyPath] at ok
    split at ok
    · cases Option.some.inj ok
      exact absentPut _ _ _ _ _ h
    · contradiction
  | seq x y ix iy =>
    simp only [Snapshot.applyPath] at ok
    cases he : Snapshot.applyPath x limit xs with
    | none => rw [he] at ok; contradiction
    | some zs =>
      rw [he, Option.bind_some] at ok
      obtain ⟨hy,hz⟩ := iy zs ys ok h
      obtain ⟨hx,hs⟩ := ix xs zs he hz
      exact ⟨⟨hx,hy⟩,hs⟩

theorem absentCopy (p : CatStartupCopy.Path) (limit : Nat) (xs ys : Snapshot) (i : Nat)
    (ok : CatStartupCopy.Snapshot.applyPath p limit xs = some ys) (h : ys.get i = none) :
    p.untouched i ∧ xs.get i = none := by
  induction p generalizing xs ys with
  | skip =>
    cases Option.some.inj ok
    exact ⟨True.intro,h⟩
  | leaf p => exact absentByte p limit xs ys i ok h
  | copy d s n v =>
    simp only [CatStartupCopy.Snapshot.applyPath] at ok
    split at ok
    · cases Option.some.inj ok
      exact absentPut _ _ _ _ _ h
    · contradiction
  | seq x y ix iy =>
    simp only [CatStartupCopy.Snapshot.applyPath] at ok
    cases he : CatStartupCopy.Snapshot.applyPath x limit xs with
    | none => rw [he] at ok; contradiction
    | some zs =>
      rw [he, Option.bind_some] at ok
      obtain ⟨hy,hz⟩ := iy zs ys ok h
      obtain ⟨hx,hs⟩ := ix xs zs he hz
      exact ⟨⟨hx,hy⟩,hs⟩

def overlay (f g : Model) : Model := fun i => (f i).or (g i)

theorem soundOverlay (p : CatStartupCopy.Path) (m : Mem) (limit : Nat) (xs ys : Snapshot)
    (g : Model) (fit : limit ≤ m.size) (h : Models m xs.get) (hg : Models m g)
    (ok : CatStartupCopy.Snapshot.applyPath p limit xs = some ys) :
    Models (p.effect m) (overlay ys.get g) := by
  have hm := (CatStartupCopy.Snapshot.sound p m limit xs ys fit h ok).2
  intro i v hv
  unfold overlay at hv
  cases he : ys.get i with
  | some x =>
    rw [he] at hv
    change some x = some v at hv
    exact hm i v (by rw [he]; exact hv)
  | none =>
    rw [he] at hv
    change g i = some v at hv
    rw [p.preserve m i (absentCopy p limit xs ys i ok he).1]
    exact hg i v hv
#print axioms soundOverlay
end CatByteTraceUnmodeled
