/- Checked traces of integer-only startup helpers. Leaf effects reuse the
   established aligned allocator trace and its byte-level memory soundness. -/
import CatHeapTrace

open Wasm2Lean CatHeapTrace
namespace CatStartupTrace

inductive Path where
  | skip
  | leaf (t : Trace)
  | seq (x y : Path)

namespace Path
def effect : Path → Mem → Mem
  | .skip, m => m
  | .leaf t, m => t.effect m
  | .seq x y, m => y.effect (x.effect m)

def Valid : Path → Mem → Prop
  | .skip, _ => True
  | .leaf t, m => t.Valid m
  | .seq x y, m => x.Valid m ∧ y.Valid (x.effect m)

def writes : Path → Nat → Option Nat
  | .skip, _ => none
  | .leaf t, a => t.writes a
  | .seq x y, a => (y.writes a).or (x.writes a)

def update (p : Path) (f : Trace.Model) : Trace.Model := fun a => (p.writes a).or (f a)

theorem update_seq (x y : Path) (f : Trace.Model) :
    (seq x y).update f = y.update (x.update f) := by
  funext a
  simp only [update, writes]
  cases y.writes a <;> rfl

def check : Path → Trace.Model → Bool
  | .skip, _ => true
  | .leaf t, f => t.check f
  | .seq x y, f => x.check f && y.check (x.update f)

theorem sound (p : Path) (m : Mem) (f : Trace.Model) (h : Trace.Models m f)
    (ok : p.check f = true) :
    p.Valid m ∧ Trace.Models (p.effect m) (p.update f) ∧ Trace.Frame m (p.effect m) := by
  induction p generalizing m f with
  | skip => exact ⟨True.intro, h, Mem.EqOn.refl _ _⟩
  | leaf t => exact t.sound m f h ok
  | seq x y ix iy =>
    simp only [check, Bool.and_eq_true] at ok
    obtain ⟨xv, xm, xf⟩ := ix m f h ok.1
    obtain ⟨yv, ym, yf⟩ := iy _ _ xm ok.2
    rw [update_seq]
    exact ⟨⟨xv, yv⟩, ym, xf.trans yf⟩

theorem checkSeq (x y : Path) (f : Trace.Model)
    (hx : x.check f = true) (hy : y.check (x.update f) = true) :
    (seq x y).check f = true := by
  simp only [check, hx, hy, Bool.and_self]
end Path

/-- Finite snapshots use shadowing association lists. Each certificate can
    check a small Path and its exact successor list separately; this avoids
    evaluating a very large chain of functional model updates in the kernel. -/
abbrev Snapshot := List (Nat × Nat)

namespace Snapshot
def get : Snapshot → Trace.Model
  | [], _ => none
  | (a,v) :: rest, b => bif b == a then some v else get rest b

def applyTrace : Trace → Snapshot → Option Snapshot
  | .read a v, f => if (Trace.read a v).check f.get then some f else none
  | .write a v, f => if (Trace.write a v).check f.get then some ((a,v)::f) else none
  | .clear a, f => if (Trace.clear a).check f.get then some ((a+4,0)::(a,0)::f) else none
  | .seq x y, f => (applyTrace x f).bind (applyTrace y)

theorem applyTrace_sound (t : Trace) (m : Mem) (f f' : Snapshot)
    (h : Trace.Models m f.get) (ok : applyTrace t f = some f') :
    t.Valid m ∧ Trace.Models (t.effect m) f'.get ∧ Trace.Frame m (t.effect m) := by
  induction t generalizing m f f' with
  | read a v =>
    simp only [applyTrace] at ok
    split at ok
    · rename_i hc
      cases Option.some.inj ok
      exact Trace.sound _ _ _ h hc
    · contradiction
  | write a v =>
    simp only [applyTrace] at ok
    split at ok
    · rename_i hc
      cases Option.some.inj ok
      have hs := Trace.sound _ _ _ h hc
      rw [Trace.update_write] at hs
      exact hs
    · contradiction
  | clear a =>
    simp only [applyTrace] at ok
    split at ok
    · rename_i hc
      cases Option.some.inj ok
      have hs := Trace.sound _ _ _ h hc
      rw [Trace.update_clear] at hs
      exact hs
    · contradiction
  | seq x y ix iy =>
    simp only [applyTrace] at ok
    cases he : applyTrace x f with
    | none => rw [he] at ok; contradiction
    | some f1 =>
      rw [he] at ok
      obtain ⟨xv, xm, xf⟩ := ix m f f1 h he
      obtain ⟨yv, ym, yf⟩ := iy (x.effect m) f1 f' xm ok
      exact ⟨⟨xv,yv⟩,ym,xf.trans yf⟩

def applyPath : Path → Snapshot → Option Snapshot
  | .skip, f => some f
  | .leaf t, f => applyTrace t f
  | .seq x y, f => (applyPath x f).bind (applyPath y)

theorem applyPath_sound (p : Path) (m : Mem) (f f' : Snapshot)
    (h : Trace.Models m f.get) (ok : applyPath p f = some f') :
    p.Valid m ∧ Trace.Models (p.effect m) f'.get ∧ Trace.Frame m (p.effect m) := by
  induction p generalizing m f f' with
  | skip =>
    cases Option.some.inj ok
    exact ⟨True.intro,h,Mem.EqOn.refl _ _⟩
  | leaf t => exact applyTrace_sound t m f f' h ok
  | seq x y ix iy =>
    simp only [applyPath] at ok
    cases he : applyPath x f with
    | none => rw [he] at ok; contradiction
    | some f1 =>
      rw [he] at ok
      obtain ⟨xv,xm,xf⟩ := ix m f f1 h he
      obtain ⟨yv,ym,yf⟩ := iy (x.effect m) f1 f' xm ok
      exact ⟨⟨xv,yv⟩,ym,xf.trans yf⟩

theorem applySeq (x y : Path) (f f1 f2 : Snapshot)
    (hx : applyPath x f = some f1) (hy : applyPath y f1 = some f2) :
    applyPath (.seq x y) f = some f2 := by
  simp only [applyPath,hx,Option.bind_some,hy]

end Snapshot

#print axioms Path.sound
#print axioms Snapshot.applyPath_sound
end CatStartupTrace
