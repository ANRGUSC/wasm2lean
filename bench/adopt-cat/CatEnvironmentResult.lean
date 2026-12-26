/- Exact frame of the guest's empty-environment lookup. -/
import CatEnvironment
open Wasm2Lean
namespace CatEnvironmentResult
set_option maxRecDepth 30000
set_option maxHeartbeats 400000
set_option Elab.async false
attribute [local irreducible] Mem.write32 Mem.write8 Mem.copied

/-- Only the scratch key, the None record and the environment flag change. -/
def region (i : Nat) : Prop :=
  i < 1047400 ∨ (1047413 ≤ i ∧ i < 1047928) ∨
  (1047940 ≤ i ∧ i < 1623660) ∨ 1623664 ≤ i

private theorem copied_frame (m : Mem) (fit : 1638400 ≤ m.size) :
    Mem.EqOn region m (CatEnvironment.copied m) := by
  refine ⟨Mem.size_copied _ _ _ _ (by omega) (by omega), Mem.maxPages_copied _ _ _ _, ?_⟩
  intro i hi
  unfold region at hi
  rw [CatEnvironment.copied, Mem.byte_copied _ _ _ _ _ (by omega) (by omega), ite_eq_right (by omega)]

private theorem put8 (m : Mem) (a : Nat) (v : BitVec 8)
    (far : ∀ i, region i → i < a ∨ a+1 ≤ i) : Mem.EqOn region m (m.write8 a v) :=
  ⟨Mem.size_write8 _ _ _, Mem.maxPages_write8 _ _ _, fun i hi => Mem.byte_write8_of_disjoint (far i hi)⟩

private theorem put32 (m : Mem) (a : Nat) (v : BitVec 32)
    (far : ∀ i, region i → i < a ∨ a+4 ≤ i) : Mem.EqOn region m (m.write32 a v) :=
  ⟨Mem.size_write32 _ _ _, Mem.maxPages_write32 _ _ _, fun i hi => Mem.byte_write32_of_disjoint (far i hi)⟩

theorem frame (m : Mem) (fit : 1638400 ≤ m.size) :
    Mem.EqOn region m (CatEnvironment.after m) := by
  let c := CatEnvironment.copied m
  let p := CatEnvironment.prepared m
  let s := CatEnvironment.sized p
  let t := CatEnvironment.initialized p
  have h0 := copied_frame m fit
  have h1 : Mem.EqOn region c p := put8 c 1047412 0#8 (by intro i hi; unfold region at hi; omega)
  have h2 : Mem.EqOn region p s :=
    (put32 p 1047404 0#32 (by intro i hi; unfold region at hi; omega)).trans
      (put32 _ 1047400 0#32 (by intro i hi; unfold region at hi; omega))
  have h3 : Mem.EqOn region s t := put32 s 1623660 1624016#32 (by intro i hi; unfold region at hi; omega)
  have h4 : Mem.EqOn region t (CatEnvironment.after m) :=
    (put32 t 1047936 0#32 (by intro i hi; unfold region at hi; omega)).trans
      ((put32 _ 1047932 1#32 (by intro i hi; unfold region at hi; omega)).trans
        (put32 _ 1047928 4294967295#32 (by intro i hi; unfold region at hi; omega)))
  exact (((h0.trans h1).trans h2).trans h3).trans h4

#print axioms frame
end CatEnvironmentResult
