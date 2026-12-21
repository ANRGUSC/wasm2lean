/- A certificate for the concrete allocator's reads and writes. Each read
   must come from the supplied finite footprint or from an earlier write.
   The generated guest equations separately prove that the compiled Wasm
   follows this certificate, including branch and indirect-call choices. -/
import Wasm2Lean.MemLemmas
open Wasm2Lean
namespace CatHeapTrace

/-- Addresses are byte offsets. The guest also zeroes pairs of words
    with a single, possibly unaligned, i64.store. -/
inductive Trace where
  | read (a v : Nat)
  | write (a v : Nat)
  | clear (a : Nat)
  | seq (x y : Trace)

namespace Trace

def effect : Trace → Mem → Mem
  | .read _ _, m => m
  | .write a v, m => m.write32 a (BitVec.ofNat 32 v)
  | .clear a, m => m.write64 a 0#64
  | .seq x y, m => y.effect (x.effect m)

def Valid : Trace → Mem → Prop
  | .read a v, m => m.load32 a = some (BitVec.ofNat 32 v)
  | .write a v, m => m.store32 a (BitVec.ofNat 32 v) = some (m.write32 a (BitVec.ofNat 32 v))
  | .clear a, m => m.store64 a 0#64 = some (m.write64 a 0#64)
  | .seq x y, m => x.Valid m ∧ y.Valid (x.effect m)

abbrev Model := Nat → Option Nat

def put (f : Model) (a v : Nat) : Model := fun b => bif b == a then some v else f b

def writes : Trace → Nat → Option Nat
  | .read _ _, _ => none
  | .write a v, b => bif b == a then some v else none
  | .clear a, b => bif b == (a+4) then some 0 else bif b == a then some 0 else none
  | .seq x y, b => (y.writes b).or (x.writes b)

def update (t : Trace) (f : Model) : Model := fun b => (t.writes b).or (f b)

theorem update_write (a v : Nat) (f : Model) :
    (write a v).update f = put f a v := by
  funext b
  simp only [update, writes, put]
  cases b == a <;> rfl

theorem update_clear (a : Nat) (f : Model) :
    (clear a).update f = put (put f a 0) (a+4) 0 := by
  funext b
  simp only [update, writes, put]
  cases b == (a+4) <;> cases b == a <;> rfl

theorem update_seq (x y : Trace) (f : Model) :
    (seq x y).update f = y.update (x.update f) := by
  funext b
  simp only [update, writes]
  cases y.writes b <;> rfl

/-- The interval [1624160,1680928) covers allocator metadata and all
    released chunks. In particular no write reaches Rust's exit status,
    lock, writer, caller stack or stdin buffer. -/
abbrev Frame := Mem.EqOutside 1624160 1680928

def check : Trace → Model → Bool
  | .read a v, f => a % 4 == 0 && f a == some v
  | .write a _, _ => a % 4 == 0 && 1624160 ≤ a && a + 4 ≤ 1680928
  | .clear a, _ => a % 4 == 0 && 1624160 ≤ a && a + 8 ≤ 1680928
  | .seq x y, f => x.check f && y.check (x.update f)

structure Models (m : Mem) (f : Model) : Prop where
  size : 1680928 ≤ m.size
  load : ∀ a v, a % 4 = 0 → f a = some v → m.load32 a = some (BitVec.ofNat 32 v)

theorem Models.put32 {m : Mem} {f : Model} (h : Models m f) (a v : Nat)
    (ha : a % 4 = 0) (fit : a + 4 ≤ m.size) :
    Models (m.write32 a (BitVec.ofNat 32 v)) (put f a v) := by
  refine ⟨by rw [Mem.size_write32]; exact h.size, ?_⟩
  intro b w hb hv
  unfold put at hv
  by_cases e : b = a
  · subst b
    simp only [beq_self_eq_true, Bool.cond_true, Option.some.injEq] at hv
    subst w
    rw [Mem.load32_eq_some (by rw [Mem.size_write32]; exact fit), Mem.read32_write32_same fit]
  · rw [show (b == a) = false from by simp [e], Bool.cond_false] at hv
    obtain ⟨hb', hw⟩ := Mem.load32_eq_some_iff.mp (h.load b w hb hv)
    rw [Mem.load32_eq_some (by rw [Mem.size_write32]; exact hb'),
        Mem.read32_write32_disjoint (by omega), hw]

theorem clear_pair (m : Mem) (a : Nat) :
    m.write64 a 0#64 = (m.write32 a 0#32).write32 (a+4) 0#32 := by
  simp only [Mem.write64, Mem.write32, Mem.writeN, Mem.writeLE, BitVec.toNat_ofNat,
    Nat.reducePow, Nat.reduceDiv, Nat.reduceMod, Nat.add_assoc, Nat.reduceAdd]

theorem sound (t : Trace) (m : Mem) (f : Model) (h : Models m f) (ok : t.check f = true) :
    t.Valid m ∧ Models (t.effect m) (t.update f) ∧ Frame m (t.effect m) := by
  induction t generalizing m f with
  | read a v =>
    simp only [check, Bool.and_eq_true, beq_iff_eq] at ok
    exact ⟨h.load a v ok.1 ok.2, h, Mem.EqOn.refl _ _⟩
  | write a v =>
    simp only [check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
    have fit := Nat.le_trans ok.2 h.size
    rw [update_write]
    exact ⟨Mem.store32_eq_some fit, h.put32 a v ok.1.1 fit,
      Mem.EqOutside.write32 _ _ ok.1.2 ok.2⟩
  | clear a =>
    simp only [check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
    have fit := Nat.le_trans ok.2 h.size
    have low := h.put32 a 0 ok.1.1 (by omega)
    refine ⟨Mem.store64_eq_some fit, ?_, Mem.EqOutside.write64 _ _ ok.1.2 ok.2⟩
    rw [effect, clear_pair, update_clear]
    exact low.put32 (a+4) 0 (by omega) (by rw [Mem.size_write32]; exact fit)
  | seq x y ix iy =>
    simp only [check, Bool.and_eq_true] at ok
    obtain ⟨xv, xm, xf⟩ := ix m f h ok.1
    obtain ⟨yv, ym, yf⟩ := iy _ _ xm ok.2
    rw [update_seq]
    exact ⟨⟨xv, yv⟩, ym, xf.trans yf⟩

#print axioms sound
end Trace
end CatHeapTrace
