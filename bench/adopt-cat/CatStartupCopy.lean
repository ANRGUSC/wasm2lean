/- Bulk-copy certificates. The compressed write describes the bytes read
   from the original source (including overlapping copies), not a host
   approximation to memory.copy. -/
import CatByteTrace
open Wasm2Lean CatByteTrace
namespace CatStartupCopy

private theorem digit (m : Mem) (s n i : Nat) (hi : i < n) :
    UInt8.ofNat (m.readN s n / 256 ^ i % 256) = m.byte (s+i) := by
  induction n generalizing s i with
  | zero => omega
  | succ n ih =>
    have low : (m.byte s).toNat < 256 := UInt8.toNat_lt _
    have split : m.readN s (n+1) = (m.byte s).toNat + 256 * m.readN (s+1) n := rfl
    cases i with
    | zero =>
      rw [split, Nat.pow_zero, Nat.div_one, Nat.add_zero]
      have hm : ((m.byte s).toNat + 256 * m.readN (s+1) n) % 256 = (m.byte s).toNat := by omega
      rw [hm]
      simp
    | succ i =>
      rw [Nat.pow_succ, Nat.mul_comm (256^i) 256, ← Nat.div_div_eq_div_mul]
      have q : m.readN s (n+1) / 256 = m.readN (s+1) n := by rw [split]; omega
      rw [q, ih _ _ (by omega)]
      congr 1 <;> omega

/-- Successful Wasm memory.copy is a little-endian write of the source
    word, for arbitrarily many bytes; source overlap is allowed. -/
theorem copy_matches (m : Mem) (d s n v : Nat)
    (hs : s+n ≤ m.size) (hd : d+n ≤ m.size) (read : m.readN s n = v) :
    m.copy d s n = some (m.writeN d n v) := by
  rw [Mem.copy_eq_some hs hd, Option.some.injEq]
  apply Mem.ext_of_bytes (by rw [Mem.size_copied _ _ _ _ hs hd, Mem.size_writeN]) (by simp)
  intro j hj
  rw [Mem.byte_copied _ _ _ _ _ hs hd, Mem.byte_writeN]
  by_cases h : d ≤ j ∧ j < d+n
  · rw [ite_eq_left h, ite_eq_left ⟨h.1, h.2, by omega⟩, ← read]
    exact (digit _ _ _ _ (by omega)).symm
  · rw [ite_eq_right h, ite_eq_right (by omega)]

/-- Mixed-width trace segments with compressed source-before-destination
    copies. Every copy is checked against all of its source bytes. -/
inductive Path where
  | skip
  | leaf (p : CatByteTrace.Path)
  | copy (d s n v : Nat)
  | seq (x y : Path)

namespace Path
def effect : Path → Mem → Mem
  | .skip, m => m
  | .leaf p, m => p.effect m
  | .copy d _ n v, m => m.writeN d n v
  | .seq x y, m => y.effect (x.effect m)

def Valid : Path → Mem → Prop
  | .skip, _ => True
  | .leaf p, m => p.Valid m
  | .copy d s n v, m => m.copy d s n = some (m.writeN d n v)
  | .seq x y, m => x.Valid m ∧ y.Valid (x.effect m)

theorem size (p : Path) (m : Mem) : (p.effect m).size = m.size := by
  induction p generalizing m with
  | skip => rfl
  | leaf p => exact p.size m
  | copy d s n v => exact Mem.size_writeN _ _ _ _
  | seq x y hx hy => exact (hy _).trans (hx _)

def untouched : Path → Nat → Prop
  | .skip, _ => True
  | .leaf p, j => p.untouched j
  | .copy d _ n _, j => j < d ∨ d+n ≤ j
  | .seq x y, j => x.untouched j ∧ y.untouched j

theorem preserve (p : Path) (m : Mem) (j : Nat) (h : p.untouched j) :
    (p.effect m).byte j = m.byte j := by
  induction p generalizing m with
  | skip => rfl
  | leaf p => exact p.preserve m j h
  | copy d s n v => exact Mem.byte_writeN_of_disjoint _ _ _ _ _ h
  | seq x y hx hy => exact (hy _ h.2).trans (hx _ h.1)
end Path

namespace Snapshot
abbrev Seed := CatByteTrace.Snapshot

def applyPath : Path → Nat → Seed → Option Seed
  | .skip, _, xs => some xs
  | .leaf p, limit, xs => CatByteTrace.Snapshot.applyPath p limit xs
  | .copy d s n v, limit, xs =>
    if s+n ≤ limit && d+n ≤ limit && readLE xs.get s n == some v then
      some ((d,n,v)::xs) else none
  | .seq x y, limit, xs => (applyPath x limit xs).bind (applyPath y limit)

theorem sound (p : Path) (m : Mem) (limit : Nat) (xs ys : Seed)
    (fit : limit ≤ m.size) (h : Models m xs.get)
    (ok : applyPath p limit xs = some ys) :
    p.Valid m ∧ Models (p.effect m) ys.get := by
  induction p generalizing m xs ys with
  | skip =>
    cases Option.some.inj ok
    exact ⟨True.intro, h⟩
  | leaf p => exact CatByteTrace.Snapshot.sound p m limit xs ys fit h ok
  | copy d s n v =>
    simp only [applyPath] at ok
    split at ok
    · rename_i hc
      cases Option.some.inj ok
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
      exact ⟨copy_matches m d s n v (by omega) (by omega)
        (readLE_ok h s n v hc.2), put_ok h d n v (by omega)⟩
    · contradiction
  | seq x y ix iy =>
    simp only [applyPath] at ok
    cases he : applyPath x limit xs with
    | none => rw [he] at ok; contradiction
    | some zs =>
      rw [he] at ok
      obtain ⟨xv, xm⟩ := ix m xs zs fit h he
      obtain ⟨yv, ym⟩ := iy (x.effect m) zs ys (by rwa [Path.size]) xm ok
      exact ⟨⟨xv, yv⟩, ym⟩

theorem applySeq (x y : Path) (limit : Nat) (xs zs ys : Seed)
    (hx : applyPath x limit xs = some zs) (hy : applyPath y limit zs = some ys) :
    applyPath (.seq x y) limit xs = some ys := by
  simp only [applyPath, hx, Option.bind_some, hy]

end Snapshot

#print axioms copy_matches
#print axioms Snapshot.sound
#print axioms Path.preserve
end CatStartupCopy
