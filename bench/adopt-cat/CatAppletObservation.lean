/- Extend a checked aligned allocator certificate with additional observed
   words. Reads already covered by the certificate do not depend on its
   extension, and its new final snapshot retains any extra words not overwritten. -/
import CatStartupTrace
import CatByteTrace
open Wasm2Lean CatHeapTrace CatStartupTrace
namespace CatAppletObservation

theorem getAppend (s e : Snapshot) (a : Nat) :
    (s ++ e).get a = (s.get a).or (e.get a) := by
  induction s with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨b,v⟩ := p
    simp only [List.cons_append, Snapshot.get]
    cases a == b <;> simp [ih]

theorem checkAppend (t : Trace) (s e : Snapshot) (ok : Snapshot.applyTrace t s = some s') :
    Snapshot.applyTrace t (s ++ e) = some (s' ++ e) := by
  induction t generalizing s s' with
  | read a v =>
    simp only [Snapshot.applyTrace] at ok ⊢
    split at ok <;> rename_i h
    · cases Option.some.inj ok
      have he : (Trace.read a v).check (s' ++ e).get = true := by
        simp only [Trace.check, Bool.and_eq_true, beq_iff_eq] at h ⊢
        exact ⟨h.1, by rw [getAppend, h.2]; rfl⟩
      rw [ite_eq_left he]
    · contradiction
  | write a v =>
    simp only [Snapshot.applyTrace] at ok ⊢
    split at ok <;> rename_i h
    · cases Option.some.inj ok
      exact ite_eq_left h
    · contradiction
  | clear a =>
    simp only [Snapshot.applyTrace] at ok ⊢
    split at ok <;> rename_i h
    · cases Option.some.inj ok
      exact ite_eq_left h
    · contradiction
  | seq x y ix iy =>
    simp only [Snapshot.applyTrace] at ok ⊢
    cases h : Snapshot.applyTrace x s with
    | none => rw [h] at ok; contradiction
    | some u =>
      rw [h] at ok
      rw [ix s h, Option.bind_some]
      exact iy u ok

theorem pathAppend (p : Path) (s e : Snapshot) (ok : Snapshot.applyPath p s = some s') :
    Snapshot.applyPath p (s ++ e) = some (s' ++ e) := by
  induction p generalizing s s' with
  | skip => cases Option.some.inj ok; rfl
  | leaf t => exact checkAppend t s e ok
  | seq x y ix iy =>
    simp only [Snapshot.applyPath] at ok ⊢
    cases h : Snapshot.applyPath x s with
    | none => rw [h] at ok; contradiction
    | some u =>
      rw [h] at ok
      rw [ix s h, Option.bind_some]
      exact iy u ok

theorem appendModels {m : Mem} {s e : Snapshot}
    (hs : Trace.Models m s.get) (he : Trace.Models m e.get) :
    Trace.Models m (s ++ e).get := by
  refine ⟨hs.size, ?_⟩
  intro a v ha hv
  rw [getAppend] at hv
  cases h : s.get a with
  | none => rw [h] at hv; exact he.load a v ha hv
  | some k => rw [h] at hv; exact hs.load a v ha (by rw [h]; exact hv)

theorem extOutput (p : Path) (m : Mem) (s e s' : Snapshot)
    (hs : Trace.Models m s.get) (he : Trace.Models m e.get)
    (ok : Snapshot.applyPath p s = some s') :
    Trace.Models (p.effect m) (s' ++ e).get :=
  (Snapshot.applyPath_sound p m (s ++ e) (s' ++ e)
    (appendModels hs he) (pathAppend p s e ok)).2.1

#print axioms extOutput
def traceUntouched : Trace → Nat → Bool
  | .read _ _, _ => true
  | .write a _, j => decide (j < a ∨ a+4 ≤ j)
  | .clear a, j => decide (j < a ∨ a+8 ≤ j)
  | .seq x y, j => traceUntouched x j && traceUntouched y j

theorem tracePreserve (t : Trace) (m : Mem) (j : Nat) (h : traceUntouched t j = true) :
    (t.effect m).byte j = m.byte j := by
  induction t generalizing m with
  | read => rfl
  | write a v => exact Mem.byte_write32_of_disjoint (of_decide_eq_true h)
  | clear a => exact Mem.byte_write64_of_disjoint (of_decide_eq_true h)
  | seq x y ihx ihy =>
    simp only [traceUntouched, Bool.and_eq_true] at h
    exact (ihy _ h.2).trans (ihx _ h.1)

def pathUntouched : Path → Nat → Bool
  | .skip, _ => true
  | .leaf t, j => traceUntouched t j
  | .seq x y, j => pathUntouched x j && pathUntouched y j

theorem pathPreserve (p : Path) (m : Mem) (j : Nat) (h : pathUntouched p j = true) :
    (p.effect m).byte j = m.byte j := by
  induction p generalizing m with
  | skip => rfl
  | leaf t => exact tracePreserve t m j h
  | seq x y ihx ihy =>
    simp only [pathUntouched, Bool.and_eq_true] at h
    exact (ihy _ h.2).trans (ihx _ h.1)

theorem digit (m : Mem) (s n i : Nat) (hi : i < n) :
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

theorem byteOfWord (m : Mem) (a i : Nat) (v : BitVec 32) (h : m.load32 a = some v)
    (hi : i < 4) :
    m.byte (a+i) = UInt8.ofNat (v.toNat / 256 ^ i % 256) := by
  have hv := (Mem.load32_eq_some_iff.mp h).2
  have q : m.readN a 4 < 2^32 := by
    exact Nat.lt_of_lt_of_le (Mem.readN_lt m a 4) (by decide)
  change BitVec.ofNat 32 (m.readN a 4) = v at hv
  have e := congrArg BitVec.toNat hv
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt q] at e
  rw [← e]
  exact (digit _ _ _ _ hi).symm

#print axioms pathPreserve
#print axioms byteOfWord
theorem getMem (s : Snapshot) (a v : Nat) (h : s.get a = some v) : (a,v) ∈ s := by
  induction s with
  | nil => contradiction
  | cons p xs ih =>
    obtain ⟨b,w⟩ := p
    simp only [Snapshot.get] at h
    cases he : a == b with
    | false =>
      rw [he, Bool.cond_false] at h
      exact List.mem_cons_of_mem _ (ih h)
    | true =>
      have hab := beq_iff_eq.mp he
      rw [he, Bool.cond_true, Option.some.injEq] at h
      subst b; subst v
      exact List.mem_cons_self

theorem modelsOfWords (s : Snapshot) (m : Mem) (fit : 1680928 ≤ m.size)
    (h : ∀ a v, (a,v) ∈ s → m.load32 a = some (BitVec.ofNat 32 v)) :
    Trace.Models m s.get :=
  ⟨fit, fun a v _ hv => h _ _ (getMem s a v hv)⟩

theorem traceSize (t : Trace) (m : Mem) : (t.effect m).size = m.size := by
  induction t generalizing m with
  | read => rfl
  | write => exact Mem.size_write32 _ _ _
  | clear => exact Mem.size_write64 _ _ _
  | seq x y hx hy => exact (hy _).trans (hx _)

theorem traceWord (t : Trace) (m : Mem) (a : Nat) (v : BitVec 32)
    (hv : m.load32 a = some v)
    (h : ∀ i, i < 4 → traceUntouched t (a+i) = true) :
    (t.effect m).load32 a = some v := by
  obtain ⟨fit, eq⟩ := Mem.load32_eq_some_iff.mp hv
  exact Mem.load32_eq_some_iff.mpr ⟨by rw [traceSize]; exact fit,
    (Mem.read32_congr (fun i hi => tracePreserve _ _ _ (h i hi))).trans eq⟩
#print axioms modelsOfWords
#print axioms traceWord
def byteUpdate : Trace → CatByteTrace.Model → CatByteTrace.Model
  | .read _ _, f => f
  | .write a v, f => CatByteTrace.put f a 4 (v % 2^32)
  | .clear a, f => CatByteTrace.put f a 8 0
  | .seq x y, f => byteUpdate y (byteUpdate x f)

def traceFits : Trace → Nat → Bool
  | .read _ _, _ => true
  | .write a _, n => decide (a+4 ≤ n)
  | .clear a, n => decide (a+8 ≤ n)
  | .seq x y, n => traceFits x n && traceFits y n

theorem traceByteSound (t : Trace) (m : Mem) (n : Nat) (f : CatByteTrace.Model)
    (fit : n ≤ m.size) (h : CatByteTrace.Models m f) (ok : traceFits t n = true) :
    CatByteTrace.Models (t.effect m) (byteUpdate t f) := by
  induction t generalizing m f with
  | read => exact h
  | write a v =>
    have af : a+4 ≤ m.size := Nat.le_trans (of_decide_eq_true ok) fit
    exact CatByteTrace.put_ok h a 4 (v % 2^32) af
  | clear a =>
    exact CatByteTrace.put_ok h a 8 0 (Nat.le_trans (of_decide_eq_true ok) fit)
  | seq x y hx hy =>
    simp only [traceFits, Bool.and_eq_true] at ok
    exact hy _ _ (by rw [traceSize]; exact fit) (hx _ _ fit h ok.1) ok.2
end CatAppletObservation
