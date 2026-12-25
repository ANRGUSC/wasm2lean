/- A byte-addressed memory certificate for startup traces that mix access
   widths or use unaligned loads and stores. The checker considers only
   the finite input footprint and prior writes. A successful check helps
   prove the exact Wasm equations; it does not establish the guest path
   independently of those equations. -/
import Wasm2Lean.MemLemmas
open Wasm2Lean
namespace CatByteTrace

inductive Width where
  | b8 | b16 | b32 | b64

def Width.bytes : Width → Nat
  | .b8 => 1
  | .b16 => 2
  | .b32 => 4
  | .b64 => 8

def Width.read (w : Width) (m : Mem) (a v : Nat) : Prop :=
  match w with
  | .b8 => m.load8 a = some (BitVec.ofNat 8 v)
  | .b16 => m.load16 a = some (BitVec.ofNat 16 v)
  | .b32 => m.load32 a = some (BitVec.ofNat 32 v)
  | .b64 => m.load64 a = some (BitVec.ofNat 64 v)

def Width.write (w : Width) (m : Mem) (a v : Nat) : Mem :=
  match w with
  | .b8 => m.write8 a (BitVec.ofNat 8 v)
  | .b16 => m.write16 a (BitVec.ofNat 16 v)
  | .b32 => m.write32 a (BitVec.ofNat 32 v)
  | .b64 => m.write64 a (BitVec.ofNat 64 v)

theorem Width.write_eq (w : Width) (m : Mem) (a v : Nat) :
    w.write m a v = m.writeN a w.bytes (v % 256 ^ w.bytes) := by
  cases w <;> rfl

def Width.store (w : Width) (m : Mem) (a v : Nat) : Prop :=
  match w with
  | .b8 => m.store8 a (BitVec.ofNat 8 v) = some (w.write m a v)
  | .b16 => m.store16 a (BitVec.ofNat 16 v) = some (w.write m a v)
  | .b32 => m.store32 a (BitVec.ofNat 32 v) = some (w.write m a v)
  | .b64 => m.store64 a (BitVec.ofNat 64 v) = some (w.write m a v)

theorem Width.store_ok (w : Width) (m : Mem) (a v : Nat) (h : a+w.bytes ≤ m.size) :
    w.store m a v := by
  cases w with
  | b8 =>
    change m.store8 a (BitVec.ofNat 8 v) = some (m.write8 a (BitVec.ofNat 8 v))
    exact Mem.store8_eq_some h
  | b16 =>
    change m.store16 a (BitVec.ofNat 16 v) = some (m.write16 a (BitVec.ofNat 16 v))
    exact Mem.store16_eq_some h
  | b32 =>
    change m.store32 a (BitVec.ofNat 32 v) = some (m.write32 a (BitVec.ofNat 32 v))
    exact Mem.store32_eq_some h
  | b64 =>
    change m.store64 a (BitVec.ofNat 64 v) = some (m.write64 a (BitVec.ofNat 64 v))
    exact Mem.store64_eq_some h

theorem Width.read_ok (w : Width) (m : Mem) (a v : Nat)
    (h : a+w.bytes ≤ m.size) (e : m.readN a w.bytes = v) : w.read m a v := by
  cases w <;> simp only [Width.bytes] at e
  case b8 => rw [Width.read, Mem.load8_eq_some h, Mem.read8, e]
  case b16 => rw [Width.read, Mem.load16_eq_some h, Mem.read16, e]
  case b32 => rw [Width.read, Mem.load32_eq_some h, Mem.read32, e]
  case b64 => rw [Width.read, Mem.load64_eq_some h, Mem.read64, e]

abbrev Model := Nat → Option Nat

def Models (m : Mem) (f : Model) : Prop :=
  ∀ a v, f a = some v → (m.byte a).toNat = v % 256

def readLE (f : Model) (a : Nat) : Nat → Option Nat
  | 0 => some 0
  | n+1 => do
    let x ← f a
    let y ← readLE f (a+1) n
    pure (x % 256 + 256*y)

def put (f : Model) (a n v : Nat) : Model := fun j =>
  if a ≤ j ∧ j < a+n then some (v / 256 ^ (j-a) % 256) else f j

theorem readLE_ok {m : Mem} {f : Model} (h : Models m f) (a n v : Nat)
    (e : readLE f a n = some v) : m.readN a n = v := by
  induction n generalizing a v with
  | zero =>
    simp only [readLE, Option.some.injEq] at e
    subst v; rfl
  | succ n ih =>
    simp only [readLE, Option.bind_eq_bind, Option.pure_def] at e
    cases hx : f a with
    | none => simp [hx] at e
    | some x =>
      cases hy : readLE f (a+1) n with
      | none => simp [hx, hy] at e
      | some y =>
        simp [hx, hy] at e
        subst v
        change (m.byte a).toNat + 256 * m.readN (a+1) n = _
        rw [h _ _ hx, ih _ _ hy]

theorem put_ok {m : Mem} {f : Model} (h : Models m f) (a n v : Nat)
    (fit : a+n ≤ m.size) : Models (m.writeN a n v) (put f a n v) := by
  intro j x e
  by_cases hj : a ≤ j ∧ j < a+n
  · simp only [put, ite_eq_left hj, Option.some.injEq] at e
    subst x
    rw [Mem.byte_writeN, ite_eq_left (by omega : a ≤ j ∧ j < a+n ∧ j < m.size)]
    simp
  · simp only [put, ite_eq_right hj] at e
    rw [Mem.byte_writeN_of_disjoint _ _ _ _ _ (by omega)]
    exact h _ _ e

inductive Path where
  | skip
  | read (w : Width) (a v : Nat)
  | write (w : Width) (a v : Nat)
  | seq (x y : Path)

namespace Path

def effect : Path → Mem → Mem
  | .skip, m | .read _ _ _, m => m
  | .write w a v, m => w.write m a v
  | .seq x y, m => y.effect (x.effect m)

def Valid : Path → Mem → Prop
  | .skip, _ => True
  | .read w a v, m => w.read m a v
  | .write w a v, m => w.store m a v
  | .seq x y, m => x.Valid m ∧ y.Valid (x.effect m)

def update : Path → Model → Model
  | .skip, f | .read _ _ _, f => f
  | .write w a v, f => put f a w.bytes (v % 256 ^ w.bytes)
  | .seq x y, f => y.update (x.update f)

def check : Path → Nat → Model → Bool
  | .skip, _, _ => true
  | .read w a v, limit, f => a+w.bytes ≤ limit && readLE f a w.bytes == some v
  | .write w a _, limit, _ => a+w.bytes ≤ limit
  | .seq x y, limit, f => x.check limit f && y.check limit (x.update f)

theorem size (p : Path) (m : Mem) : (p.effect m).size = m.size := by
  induction p generalizing m with
  | skip | read => rfl
  | write w a v => rw [effect, Width.write_eq, Mem.size_writeN]
  | seq x y hx hy => exact (hy _).trans (hx _)

theorem sound (p : Path) (m : Mem) (limit : Nat) (f : Model)
    (fit : limit ≤ m.size) (h : Models m f) (ok : p.check limit f = true) :
    p.Valid m ∧ Models (p.effect m) (p.update f) := by
  induction p generalizing m f with
  | skip => exact ⟨True.intro, h⟩
  | read w a v =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
    exact ⟨w.read_ok m a v (Nat.le_trans ok.1 fit) (readLE_ok h a w.bytes v ok.2), h⟩
  | write w a v =>
    simp only [check, decide_eq_true_eq] at ok
    have fits := Nat.le_trans ok fit
    refine ⟨w.store_ok m a v fits, ?_⟩
    rw [effect, Width.write_eq]
    exact put_ok h a w.bytes (v % 256 ^ w.bytes) fits
  | seq x y ix iy =>
    simp only [check, Bool.and_eq_true] at ok
    obtain ⟨xv, xm⟩ := ix m f fit h ok.1
    obtain ⟨yv, ym⟩ := iy _ _ (by rwa [size]) xm ok.2
    exact ⟨⟨xv, yv⟩, ym⟩

/-- Locations outside all trace writes retain their original value. -/
def untouched : Path → Nat → Prop
  | .skip, _ | .read _ _ _, _ => True
  | .write w a _, j => j < a ∨ a+w.bytes ≤ j
  | .seq x y, j => x.untouched j ∧ y.untouched j

theorem preserve (p : Path) (m : Mem) (j : Nat) (h : p.untouched j) :
    (p.effect m).byte j = m.byte j := by
  induction p generalizing m with
  | skip | read => rfl
  | write w a v => rw [effect, Width.write_eq]; exact Mem.byte_writeN_of_disjoint _ _ _ _ _ h
  | seq x y hx hy => exact (hy _ h.2).trans (hx _ h.1)

end Path

/-- Finite snapshots store whole written ranges in reverse execution
    order. New ranges shadow old bytes. Splitting a long certificate at
    snapshots allows each kernel reduction to stay small. -/
abbrev Snapshot := List (Nat × Nat × Nat)

namespace Snapshot
def get : Snapshot → Model
  | [] => fun _ => none
  | (a,n,v)::xs => put (get xs) a n v

def applyPath : Path → Nat → Snapshot → Option Snapshot
  | .skip, _, xs => some xs
  | .read w a v, limit, xs =>
    if (Path.read w a v).check limit xs.get then some xs else none
  | .write w a v, limit, xs =>
    if (Path.write w a v).check limit xs.get then
      some ((a,w.bytes,v % 256 ^ w.bytes)::xs) else none
  | .seq x y, limit, xs => (applyPath x limit xs).bind (applyPath y limit)

theorem sound (p : Path) (m : Mem) (limit : Nat) (xs ys : Snapshot)
    (fit : limit ≤ m.size) (h : Models m xs.get)
    (ok : applyPath p limit xs = some ys) :
    p.Valid m ∧ Models (p.effect m) ys.get := by
  induction p generalizing m xs ys with
  | skip =>
    cases Option.some.inj ok
    exact ⟨True.intro, h⟩
  | read w a v =>
    simp only [applyPath] at ok
    split at ok
    · rename_i hc
      cases Option.some.inj ok
      exact Path.sound _ m limit _ fit h hc
    · contradiction
  | write w a v =>
    simp only [applyPath] at ok
    split at ok
    · rename_i hc
      cases Option.some.inj ok
      exact Path.sound _ m limit _ fit h hc
    · contradiction
  | seq x y ix iy =>
    simp only [applyPath] at ok
    cases he : applyPath x limit xs with
    | none => rw [he] at ok; contradiction
    | some zs =>
      rw [he] at ok
      obtain ⟨xv, xm⟩ := ix _ _ _ fit h he
      obtain ⟨yv, ym⟩ := iy _ _ _ (by rwa [Path.size]) xm ok
      exact ⟨⟨xv, yv⟩, ym⟩

theorem applySeq (x y : Path) (limit : Nat) (xs zs ys : Snapshot)
    (hx : applyPath x limit xs = some zs) (hy : applyPath y limit zs = some ys) :
    applyPath (.seq x y) limit xs = some ys := by
  simp only [applyPath, hx, Option.bind_some, hy]

end Snapshot

#print axioms Path.sound
#print axioms Path.preserve
end CatByteTrace
