/- Exact interval preservation for the argument parser and parser cleanup.
   The check includes writes of every width and bulk copies, not only
   accesses appearing in the input footprint. -/
import CatAppletWriterFrame
import CatAppletParseWords
import CatAppletObservation
import CatDropMatchesData
open Wasm2Lean CatByteTrace
namespace CatAppletParseFrame
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option Elab.async false

def byteAway : CatByteTrace.Path → Nat → Nat → Bool
  | .skip, _, _ | .read _ _ _, _, _ => true
  | .write w a _, lo, hi => decide (a+w.bytes ≤ lo ∨ hi ≤ a)
  | .seq p q, lo, hi => byteAway p lo hi && byteAway q lo hi

def away : CatStartupCopy.Path → Nat → Nat → Bool
  | .skip, _, _ => true
  | .leaf p, lo, hi => byteAway p lo hi
  | .copy d _ n _, lo, hi => decide (d+n ≤ lo ∨ hi ≤ d)
  | .seq p q, lo, hi => away p lo hi && away q lo hi

private theorem byteUntouched (p : CatByteTrace.Path) (lo hi i : Nat)
    (h : byteAway p lo hi = true) (hl : lo ≤ i) (hh : i < hi) :
    p.untouched i := by
  induction p with
  | skip | read => trivial
  | write w a v =>
    have hd : a+w.bytes ≤ lo ∨ hi ≤ a := of_decide_eq_true h
    change i < a ∨ a+w.bytes ≤ i
    omega
  | seq p q hp hq =>
    simp only [byteAway, Bool.and_eq_true] at h
    exact ⟨hp h.1,hq h.2⟩

theorem untouched (p : CatStartupCopy.Path) (lo hi i : Nat)
    (h : away p lo hi = true) (hl : lo ≤ i) (hh : i < hi) :
    p.untouched i := by
  induction p with
  | skip => trivial
  | leaf p => exact byteUntouched p lo hi i h hl hh
  | copy d s n v =>
    have hd : d+n ≤ lo ∨ hi ≤ d := of_decide_eq_true h
    change i < d ∨ d+n ≤ i
    omega
  | seq p q hp hq =>
    simp only [away, Bool.and_eq_true] at h
    exact ⟨hp h.1,hq h.2⟩

private theorem maxPages (p : CatStartupCopy.Path) (m : Mem) : (p.effect m).maxPages = m.maxPages := by
  have bytes (q : CatByteTrace.Path) (a : Mem) : (q.effect a).maxPages = a.maxPages := by
    induction q generalizing a with
    | skip | read => rfl
    | write w b v => rw [CatByteTrace.Path.effect, Width.write_eq, Mem.maxPages_writeN]
    | seq x y hx hy => exact (hy _).trans (hx _)
  induction p generalizing m with
  | skip => rfl
  | leaf p => exact bytes p m
  | copy d s n v => exact Mem.maxPages_writeN _ _ _ _
  | seq x y hx hy => exact (hy _).trans (hx _)

theorem frame (p : CatStartupCopy.Path) (m : Mem) (lo hi : Nat) (h : away p lo hi = true) :
    Mem.EqOn (fun i => lo ≤ i ∧ i < hi) m (p.effect m) :=
  ⟨p.size m, maxPages p m, fun i hi' => p.preserve m i (untouched p lo hi i h hi'.1 hi'.2)⟩

theorem writerFrame (m : Mem) :
    Mem.EqOn CatAppletWriterFrame.region m (CatAppletParseWords.after m) :=
  (frame CatParseMatchesData.t0 m 1623688 1623972 (by kernel_rfl)).mono
    (by intro i hi; unfold CatAppletWriterFrame.region at hi; omega)

theorem staticFrame (m : Mem) :
    Mem.EqOn (fun i => 1048576 ≤ i ∧ i < 1623402) m (CatAppletParseWords.after m) :=
  frame CatParseMatchesData.t0 m 1048576 1623402 (by kernel_rfl)

private theorem word {m n : Mem} {a : Nat} (hf : Mem.EqOn (fun i => a ≤ i ∧ i < a+4) m n)
    {v : BitVec 32} (h : m.load32 a = some v) : n.load32 a = some v := by
  obtain ⟨fit, e⟩ := Mem.load32_eq_some_iff.mp h
  exact Mem.load32_eq_some_iff.mpr ⟨by rw [hf.size]; exact fit, (hf.read32 a (by intro i hi; omega)).trans e⟩

theorem count (m : Mem) (h : m.load32 982496 = some 1#32) :
    (CatAppletParseWords.after m).load32 982496 = some 1#32 :=
  word (frame CatParseMatchesData.t0 m 982496 982500 (by kernel_rfl)) h

theorem vectorPtr (m : Mem) (h : m.load32 982500 = some 1669904#32) :
    (CatAppletParseWords.after m).load32 982500 = some 1669904#32 :=
  word (frame CatParseMatchesData.t0 m 982500 982504 (by kernel_rfl)) h

theorem length (m : Mem) (h : m.load32 1669904 = some 3#32) :
    (CatAppletParseWords.after m).load32 1669904 = some 3#32 :=
  word (frame CatParseMatchesData.t0 m 1669904 1669908 (by kernel_rfl)) h

theorem namePtr (m : Mem) (h : m.load32 1669908 = some 1624688#32) :
    (CatAppletParseWords.after m).load32 1669908 = some 1624688#32 :=
  word (frame CatParseMatchesData.t0 m 1669908 1669912 (by kernel_rfl)) h

theorem nameChunk (m : Mem) (h : m.load32 1624684 = some 19#32) :
    (CatAppletParseWords.after m).load32 1624684 = some 19#32 :=
  word (frame CatParseMatchesData.t0 m 1624684 1624688 (by kernel_rfl)) h

theorem nextName (m : Mem) (h : m.load32 1624700 = some 19#32) :
    (CatAppletParseWords.after m).load32 1624700 = some 19#32 :=
  word (frame CatParseMatchesData.t0 m 1624700 1624704 (by kernel_rfl)) h

theorem vectorChunk (m : Mem) (h : m.load32 1669900 = some 19#32) :
    (CatAppletParseWords.after m).load32 1669900 = some 19#32 :=
  word (frame CatParseMatchesData.t0 m 1669900 1669904 (by kernel_rfl)) h

#print axioms writerFrame
#print axioms staticFrame
#print axioms count
#print axioms vectorChunk
end CatAppletParseFrame
