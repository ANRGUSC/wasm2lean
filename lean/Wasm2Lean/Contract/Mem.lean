/-
  Wasm2Lean.Contract.Mem — the memory during symbolic execution.

  Memory is seen as spaces: space 0 is the module's own memory `[0, hb)` (data, stack), space
  `k+1` is argument region `k`, which lies anywhere above `hb`.  A trie from words of a space
  to four byte terms holds what was written; everything else still has its initial value.
-/
import Wasm2Lean.Contract.Ops
import Wasm2Lean.MemLemmas
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace Wasm2Lean.Contract

/-- four bytes -/
structure Ch where
  a : T
  b : T
  c : T
  d : T
  deriving Repr, Inhabited

inductive Tr
  | nil
  | leaf (k : Nat) (x : Ch)
  | node (l r : Tr)
  | both (a b : Tr)
  deriving Repr, Inhabited

namespace Tr
def bit (k d : Nat) : Bool := Nat.beq (Nat.land (Nat.shiftRight k d) 1) 1

def get : Tr → Nat → Nat → Option Ch
  | nil, _, _ => none
  | leaf k' x, _, k => bif Nat.beq k k' then some x else none
  | node l r, d, k => bif bit k d then get r (Nat.add d 1) k else get l (Nat.add d 1) k
  | both a b, d, k => match get a d k with | some x => some x | none => get b d k

def join : Nat → Nat → Nat → Ch → Nat → Ch → Tr
  | 0, _, k', x', k, x => both (leaf k x) (leaf k' x')
  | f+1, d, k', x', k, x =>
    bif bit k' d then
      bif bit k d then node nil (join f (Nat.add d 1) k' x' k x) else node (leaf k x) (leaf k' x')
    else
      bif bit k d then node (leaf k' x') (leaf k x) else node (join f (Nat.add d 1) k' x' k x) nil

def set : Tr → Nat → Nat → Ch → Tr
  | nil, _, k, x => leaf k x
  | leaf k' x', d, k, x => bif Nat.beq k k' then leaf k x else join 24 d k' x' k x
  | node l r, d, k, x => bif bit k d then node l (set r (Nat.add d 1) k x) else node (set l (Nat.add d 1) k x) r
  | both a b, d, k, x => both (set a d k x) b

theorem get_join {k k' : Nat} (hk : k ≠ k') (x x' : Ch) (q : Nat) : ∀ f d,
    get (join f d k' x' k x) d q = if q = k then some x else if q = k' then some x' else none := by
  have lf : ∀ k x d, get (leaf k x) d q = if q = k then some x else none := by
    intro k x d
    simp only [get]
    by_cases h : q = k
    · subst h; simp
    · have : Nat.beq q k = false := by
        cases hb : Nat.beq q k
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true hb) h
      simp [this, h]
  intro f
  induction f with
  | zero =>
    intro d; simp only [join]; rw [get, lf, lf]
    by_cases h : q = k <;> simp [h]
  | succ f ih =>
    intro d
    simp only [join]
    cases h' : bit k' d <;> cases h : bit k d <;> simp only [Bool.cond_true, Bool.cond_false, get]
    · rw [ih]; cases hq : bit q d
      · rfl
      · have h1 : q ≠ k := fun e => by subst e; simp [hq] at h
        have h2 : q ≠ k' := fun e => by subst e; simp [hq] at h'
        simp [h1, h2]
    · cases hq : bit q d
      · have h1 : q ≠ k := fun e => by subst e; simp [hq] at h
        simp only [Bool.cond_false]; have := lf k' x' 0; simp only [get] at this; rw [this]; simp [h1]
      · have h2 : q ≠ k' := fun e => by subst e; simp [hq] at h'
        simp only [Bool.cond_true]; have := lf k x 0; simp only [get] at this; rw [this]; simp [h2]
    · cases hq : bit q d
      · have h2 : q ≠ k' := fun e => by subst e; simp [hq] at h'
        simp only [Bool.cond_false]; have := lf k x 0; simp only [get] at this; rw [this]; simp [h2]
      · have h1 : q ≠ k := fun e => by subst e; simp [hq] at h
        simp only [Bool.cond_true]; have := lf k' x' 0; simp only [get] at this; rw [this]; simp [h1]
    · rw [ih]; cases hq : bit q d
      · have h1 : q ≠ k := fun e => by subst e; simp [hq] at h
        have h2 : q ≠ k' := fun e => by subst e; simp [hq] at h'
        simp [h1, h2]
      · rfl

theorem get_set (k : Nat) (x : Ch) (q : Nat) : ∀ (t : Tr) (d : Nat),
    get (set t d k x) d q = if q = k then some x else get t d q
  | nil, d => by
    simp only [set, get]
    by_cases h : q = k
    · subst h; simp
    · have : Nat.beq q k = false := by
        cases hb : Nat.beq q k
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true hb) h
      simp [this, h]
  | leaf k' x', d => by
    simp only [set]
    cases hk : Nat.beq k k'
    · have hne : k ≠ k' := fun e => by subst e; simp at hk
      simp only [Bool.cond_false]
      rw [get_join hne]
      by_cases h : q = k
      · simp [h]
      · simp only [h, ite_false, get]
        by_cases h' : q = k'
        · subst h'; simp
        · have : Nat.beq q k' = false := by
            cases hb : Nat.beq q k'
            · rfl
            · exact absurd (Nat.eq_of_beq_eq_true hb) h'
          simp [this, h']
    · have := Nat.eq_of_beq_eq_true hk; subst this
      simp only [Bool.cond_true, get]
      by_cases h : q = k
      · subst h; simp
      · have : Nat.beq q k = false := by
          cases hb : Nat.beq q k
          · rfl
          · exact absurd (Nat.eq_of_beq_eq_true hb) h
        simp [this, h]
  | node l r, d => by
    simp only [set]
    cases h : bit k d <;> simp only [Bool.cond_true, Bool.cond_false, get]
    · cases hq : bit q d
      · exact get_set k x q l _
      · have : q ≠ k := fun e => by subst e; simp [hq] at h
        simp [this]
    · cases hq : bit q d
      · have : q ≠ k := fun e => by subst e; simp [hq] at h
        simp [this]
      · exact get_set k x q r _
  | both a b, d => by
    simp only [set, get, get_set k x q a d]
    by_cases h : q = k <;> simp [h]

/-- the words that were written -/
def keys : Tr → List Nat → List Nat
  | nil, acc => acc
  | leaf k _, acc => k :: acc
  | node l r, acc => keys l (keys r acc)
  | both a b, acc => keys a (keys b acc)
theorem keys_acc : ∀ (t : Tr) (acc : List Nat) (k), k ∈ acc → k ∈ keys t acc
  | nil, _, _, h => h
  | leaf _ _, _, _, h => List.mem_cons_of_mem _ h
  | node l r, acc, k, h => keys_acc l _ k (keys_acc r acc k h)
  | both a b, acc, k, h => keys_acc a _ k (keys_acc b acc k h)
theorem mem_keys : ∀ (t : Tr) (acc : List Nat) (d k : Nat) (x : Ch), get t d k = some x → k ∈ keys t acc
  | nil, _, _, _, _, h => by simp [get] at h
  | leaf k' _, _, _, k, _, h => by
    simp only [get] at h
    cases hk : Nat.beq k k'
    · simp [hk] at h
    · exact Nat.eq_of_beq_eq_true hk ▸ List.mem_cons_self ..
  | node l r, acc, d, k, x, h => by
    simp only [get] at h
    cases hb : bit k d <;> simp only [hb, Bool.cond_true, Bool.cond_false] at h
    · exact mem_keys l _ _ k x h
    · exact keys_acc l _ k (mem_keys r acc _ k x h)
  | both a b, acc, d, k, x, h => by
    simp only [get] at h
    split at h
    · rename_i y hy; exact mem_keys a _ d k y hy
    · exact keys_acc a _ k (mem_keys b acc d k x h)
end Tr

/-- The layout of memory: size of the module's own part, lengths of the regions, and the bytes that
    the data segments put there (start, length, little-endian number), and input bytes whose value
    is fixed in the case at hand (variable, value). -/
structure Lay where
  hb : Nat
  lens : List Nat
  rom : List (Nat × Nat × Nat)
  fix : List (Nat × Nat)
  /-- the mutable globals whose start value is assumed; the others are unknowns -/
  glo : List Nat := []
  /-- read a constant table at an unknown index as one term (`T.rd`) -/
  tab : Bool := false
  /-- read one also where the form of the index does not keep the read inside: with a condition on the path (`tabG`) -/
  grd : Bool := false

def look : List (Nat × Nat) → Nat → Option Nat
  | [], _ => none
  | (i, x) :: r, j => bif Nat.beq i j then some x else look r j

def getN : List Nat → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: r, n+1 => getN r n

def romB : List (Nat × Nat × Nat) → Nat → Option Nat
  | [], _ => none
  | (s, n, v) :: r, a =>
    bif Nat.ble s a && Nat.blt a (Nat.add s n) then some (Nat.mod (Nat.shiftRight v (Nat.mul 8 (Nat.sub a s))) 256) else romB r a

/-- `n` bytes from `a` on, if they lie in one data segment -/
def romS : List (Nat × Nat × Nat) → Nat → Nat → Option Nat
  | [], _, _ => none
  | (s, k, v) :: r, a, n =>
    bif Nat.ble s a && Nat.ble (Nat.add a n) (Nat.add s k) then some (Nat.shiftRight v (Nat.mul 8 (Nat.sub a s)))
    else bif Nat.ble (Nat.add a n) s || Nat.ble (Nat.add s k) a then romS r a n else none

theorem romS_ok : ∀ {rom : List (Nat × Nat × Nat)} {a n v : Nat}, romS rom a n = some v → ∀ i, i < n →
    romB rom (a + i) = some (Nat.shiftRight v (8 * i) % 256)
  | [], _, _, _, h, _, _ => by simp [romS] at h
  | (s, k, w) :: r, a, n, v, h, i, hi => by
    simp only [romS] at h
    show (bif Nat.ble s (a + i) && Nat.blt (a + i) (s + k) then some (Nat.shiftRight w (8 * (a + i - s)) % 256) else romB r (a + i)) = _
    cases h1 : (Nat.ble s a && Nat.ble (Nat.add a n) (Nat.add s k))
    · rw [h1] at h
      simp only [Bool.cond_false] at h
      cases h2 : (Nat.ble (Nat.add a n) s || Nat.ble (Nat.add s k) a)
      · rw [h2] at h; simp at h
      · rw [h2] at h
        simp only [Bool.cond_true] at h
        have h3 : (Nat.ble s (a + i) && Nat.blt (a + i) (s + k)) = false := by
          rw [Bool.eq_false_iff]
          intro h4
          simp only [Bool.and_eq_true, Bool.or_eq_true] at h2 h4
          have h5 : s ≤ a + i := Nat.le_of_ble_eq_true h4.1
          have h6 : a + i + 1 ≤ s + k := Nat.le_of_ble_eq_true h4.2
          rcases h2 with h2 | h2
          · have : a + n ≤ s := Nat.le_of_ble_eq_true h2
            omega
          · have : s + k ≤ a := Nat.le_of_ble_eq_true h2
            omega
        rw [h3]; exact romS_ok h i hi
    · rw [h1] at h
      simp only [Bool.cond_true, Option.some.injEq] at h
      simp only [Bool.and_eq_true] at h1
      have h5 : s ≤ a := Nat.le_of_ble_eq_true h1.1
      have h6 : a + n ≤ s + k := Nat.le_of_ble_eq_true h1.2
      have h3 : (Nat.ble s (a + i) && Nat.blt (a + i) (s + k)) = true := by
        rw [Bool.and_eq_true]; exact ⟨Nat.ble_eq_true_of_le (by omega), Nat.ble_eq_true_of_le (by show a + i + 1 ≤ s + k; omega)⟩
      rw [h3, ← h]
      show some (w >>> (8 * (a + i - s)) % 256) = some ((w >>> (8 * (a - s))) >>> (8 * i) % 256)
      rw [← Nat.shiftRight_add, show 8 * (a - s) + 8 * i = 8 * (a + i - s) by omega]

/-- nothing was written to the bytes from `lo` to `hi` of the module's own memory -/
def clr : List Nat → Nat → Nat → Bool
  | [], _, _ => true
  | k :: r, lo, hi =>
    bif Nat.beq (Nat.mod k 8) 0 then
      (bif Nat.ble (Nat.add (Nat.mul (Nat.div k 8) 4) 4) lo || Nat.ble hi (Nat.mul (Nat.div k 8) 4) then clr r lo hi else false)
    else clr r lo hi
theorem clr_ok : ∀ {l : List Nat} {lo hi : Nat}, clr l lo hi = true → ∀ w, w * 8 ∈ l → w * 4 + 4 ≤ lo ∨ hi ≤ w * 4
  | [], _, _, _, _, h => by cases h
  | k :: r, lo, hi, h, w, hw => by
    simp only [clr] at h
    cases h1 : Nat.beq (Nat.mod k 8) 0
    · rw [h1] at h
      rcases List.mem_cons.mp hw with e | hw
      · subst e
        have : Nat.beq (Nat.mod (w * 8) 8) 0 = true := by
          show Nat.beq (w * 8 % 8) 0 = true
          rw [Nat.mul_mod_left]; rfl
        rw [this] at h1; cases h1
      · exact clr_ok h w hw
    · rw [h1] at h
      simp only [Bool.cond_true] at h
      cases h2 : (Nat.ble (Nat.add (Nat.mul (Nat.div k 8) 4) 4) lo || Nat.ble hi (Nat.mul (Nat.div k 8) 4))
      · rw [h2] at h; cases h
      · rw [h2] at h
        rcases List.mem_cons.mp hw with e | hw
        · subst e
          have e : Nat.div (w * 8) 8 = w := Nat.mul_div_cancel w (by decide)
          rw [e] at h2
          rcases Bool.or_eq_true _ _ ▸ h2 with h2 | h2
          · exact Or.inl (Nat.le_of_ble_eq_true h2)
          · exact Or.inr (Nat.le_of_ble_eq_true h2)
        · exact clr_ok h w hw

namespace Lay
def len (L : Lay) (sp : Nat) : Nat :=
  match sp with
  | 0 => L.hb
  | k+1 => getN L.lens k

/-- initial byte -/
def dflt (L : Lay) (sp off : Nat) : T :=
  match sp with
  | 0 => match romB L.rom off with
    | some b => .c b
    | none => .v 8 (bvar 0 off)
  | k+1 => match look L.fix (bvar (k+1) off) with
    | some b => .c b
    | none => .v 8 (bvar (k+1) off)

def getCh (L : Lay) (t : Tr) (sp w : Nat) : Ch :=
  match t.get 0 (Nat.add (Nat.mul w 8) sp) with
  | some x => x
  | none => ⟨L.dflt sp (Nat.mul w 4), L.dflt sp (Nat.add (Nat.mul w 4) 1), L.dflt sp (Nat.add (Nat.mul w 4) 2), L.dflt sp (Nat.add (Nat.mul w 4) 3)⟩

def _root_.Wasm2Lean.Contract.Ch.nth (x : Ch) : Nat → T
  | 0 => x.a
  | 1 => x.b
  | 2 => x.c
  | _ => x.d
def _root_.Wasm2Lean.Contract.Ch.upd (x : Ch) (j : Nat) (t : T) : Ch :=
  match j with
  | 0 => ⟨t, x.b, x.c, x.d⟩
  | 1 => ⟨x.a, t, x.c, x.d⟩
  | 2 => ⟨x.a, x.b, t, x.d⟩
  | _ => ⟨x.a, x.b, x.c, t⟩

def byteAt (L : Lay) (t : Tr) (sp off : Nat) : T := (L.getCh t sp (Nat.div off 4)).nth (Nat.mod off 4)

def rdG (L : Lay) (t : Tr) (sp : Nat) : Nat → Nat → List T
  | 0, _ => []
  | n+1, off => L.byteAt t sp off :: rdG L t sp n (Nat.add off 1)

/-- read `n` bytes -/
def rdN (L : Lay) (t : Tr) (sp n off : Nat) : List T :=
  bif Nat.beq (Nat.mod off 4) 0 then
    match n with
    | 4 => match L.getCh t sp (Nat.div off 4) with | ⟨a, b, c, d⟩ => [a, b, c, d]
    | 8 => match L.getCh t sp (Nat.div off 4), L.getCh t sp (Nat.add (Nat.div off 4) 1) with
      | ⟨a, b, c, d⟩, ⟨a', b', c', d'⟩ => [a, b, c, d, a', b', c', d']
    | n => L.rdG t sp n off
  else L.rdG t sp n off

def setB (L : Lay) (t : Tr) (sp off : Nat) (b : T) : Tr :=
  t.set 0 (Nat.add (Nat.mul (Nat.div off 4) 8) sp) ((L.getCh t sp (Nat.div off 4)).upd (Nat.mod off 4) b)
def wrG (L : Lay) (t : Tr) (sp : Nat) : List T → Nat → Tr
  | [], _ => t
  | b :: r, off => wrG L (L.setB t sp off b) sp r (Nat.add off 1)

/-- the table that a read of `n` bytes at the unknown address `a + off` takes its bytes from: the index and the bytes from index 0 on.
    Only constant data that nothing has written to, and only if a bound of the index (`ub`) keeps the read inside. -/
def tabAt (L : Lay) (t : Tr) (a : T) (off n : Nat) : Option (T × Nat) :=
  bif L.tab then
    match T.peel a with
    | (x, k) =>
      let lo := Nat.add off k
      let len := Nat.add (T.ub x) n
      bif Nat.ble (Nat.add lo len) L.hb && clr (t.keys []) lo (Nat.add lo len) then
        match romS L.rom lo len with
        | some v => some (x, v)
        | none => none
      else none
  else none
/-- bytes `j`, …, `j + n - 1` after index `x` -/
def tabB (x : T) (v : Nat) : Nat → Nat → List T
  | 0, _ => []
  | n+1, j => .rd x (Nat.shiftRight v (Nat.mul 8 j)) :: tabB x v n (Nat.add j 1)

/-- how many bytes there are from `a` to the end of its data segment -/
def _root_.Wasm2Lean.Contract.romE : List (Nat × Nat × Nat) → Nat → Nat
  | [], _ => 0
  | (s, k, _) :: r, a => bif Nat.ble s a && Nat.blt a (Nat.add s k) then Nat.sub (Nat.add s k) a else romE r a

/-- an address without its constant part, whatever the size of the rest -/
def _root_.Wasm2Lean.Contract.T.peelG : T → T × Nat
  | .o32 .add a (.c k) => (a, k)
  | t => (t, 0)

/-- As `tabAt`, up to the end of the data segment, for an index that must be shown to be at most the third answer: the executor
    makes that a condition of the path, whose other side is no run. -/
def tabG (L : Lay) (t : Tr) (a : T) (off n : Nat) : Option (T × Nat × Nat) :=
  bif L.grd then
    match T.peelG a with
    | (x, k) =>
      let lo := Nat.add off k
      let len := romE L.rom lo
      bif Nat.ble n len && Nat.ble (T.wd x) 32 && Nat.ble (Nat.add lo len) L.hb && Nat.blt (Nat.add lo len) 4294967296 && clr (t.keys []) lo (Nat.add lo len) then
        match romS L.rom lo len with
        | some v => some (x, v, Nat.sub len n)
        | none => none
      else none
  else none

/-- write bytes -/
def wrN (L : Lay) (t : Tr) (sp : Nat) (l : List T) (off : Nat) : Tr :=
  bif Nat.beq (Nat.mod off 4) 0 then
    match l with
    | [a, b, c, d] => t.set 0 (Nat.add (Nat.mul (Nat.div off 4) 8) sp) ⟨a, b, c, d⟩
    | [a, b, c, d, a', b', c', d'] =>
      (t.set 0 (Nat.add (Nat.mul (Nat.div off 4) 8) sp) ⟨a, b, c, d⟩).set 0 (Nat.add (Nat.mul (Nat.add (Nat.div off 4) 1) 8) sp) ⟨a', b', c', d'⟩
    | l => L.wrG t sp l off
  else L.wrG t sp l off

/-! ### what reads and writes do, byte by byte -/

theorem getCh_set (L : Lay) (t : Tr) {sp sp' : Nat} (h : sp < 8) (h' : sp' < 8) (w w' : Nat) (x : Ch) :
    L.getCh (t.set 0 (w * 8 + sp) x) sp' w' = if sp' = sp ∧ w' = w then x else L.getCh t sp' w' := by
  unfold getCh
  have : (Nat.add (Nat.mul w' 8) sp') = w' * 8 + sp' := rfl
  rw [this, Tr.get_set]
  by_cases e : sp' = sp ∧ w' = w
  · rw [e.1, e.2]; simp
  · have : ¬ w' * 8 + sp' = w * 8 + sp := by omega
    simp only [this, e, ite_false]

theorem byteAt_def (L : Lay) (t : Tr) (sp off : Nat) : L.byteAt t sp off = (L.getCh t sp (off / 4)).nth (off % 4) := rfl

theorem byteAt_setB (L : Lay) (t : Tr) {sp sp' : Nat} (h : sp < 8) (h' : sp' < 8) (off off' : Nat) (b : T) :
    L.byteAt (L.setB t sp off b) sp' off' = if sp' = sp ∧ off' = off then b else L.byteAt t sp' off' := by
  simp only [byteAt_def]
  show (L.getCh (t.set 0 (off / 4 * 8 + sp) ((L.getCh t sp (off/4)).upd (off % 4) b)) sp' (off' / 4)).nth (off' % 4) = _
  rw [getCh_set L t h h']
  have h4 := Nat.mod_lt off' (show 4 > 0 by decide)
  have h4' := Nat.mod_lt off (show 4 > 0 by decide)
  by_cases e : sp' = sp ∧ off' / 4 = off / 4
  · simp only [e, and_self, ite_true]
    by_cases e2 : off' = off
    · subst e2
      simp only [ite_true, true_and]
      have : off' % 4 = 0 ∨ off' % 4 = 1 ∨ off' % 4 = 2 ∨ off' % 4 = 3 := by omega
      rcases this with h | h | h | h <;> rw [h] <;> rfl
    · simp only [e2, ite_false, and_false]
      have hne : off' % 4 ≠ off % 4 := by omega
      rcases (show off' % 4 = 0 ∨ off' % 4 = 1 ∨ off' % 4 = 2 ∨ off' % 4 = 3 by omega) with h | h | h | h <;>
        rcases (show off % 4 = 0 ∨ off % 4 = 1 ∨ off % 4 = 2 ∨ off % 4 = 3 by omega) with g | g | g | g <;>
        first
          | (exact absurd (h.trans g.symm) hne)
          | (rw [h, g]; rfl)
  · have : ¬ (sp' = sp ∧ off' = off) := fun ⟨a, b⟩ => e ⟨a, by rw [b]⟩
    simp only [e, this, ite_false]

theorem byteAt_wrG (L : Lay) {sp sp' : Nat} (h : sp < 8) (h' : sp' < 8) : ∀ (l : List T) (t : Tr) (off off' : Nat),
    L.byteAt (L.wrG t sp l off) sp' off' =
      if sp' = sp ∧ off ≤ off' then (l[off' - off]?).getD (L.byteAt t sp' off') else L.byteAt t sp' off'
  | [], t, off, off' => by simp [wrG]
  | b :: r, t, off, off' => by
    have hoff : Nat.add off 1 = off + 1 := rfl
    simp only [wrG, hoff]
    rw [byteAt_wrG L h h' r, byteAt_setB L t h h']
    by_cases e : sp' = sp
    · by_cases e2 : off' = off
      · subst e2; have : ¬ off' + 1 ≤ off' := by omega
        simp [e, this]
      · by_cases e3 : off ≤ off'
        · have h1 : off + 1 ≤ off' := by omega
          have h2 : off' - off = (off' - (off+1)) + 1 := by omega
          simp only [e, h1, e2, e3, and_self, and_false, ite_true, ite_false, h2, List.getElem?_cons_succ]
        · have h1 : ¬ off + 1 ≤ off' := by omega
          simp [e, h1, e2, e3]
    · simp [e]

theorem byteAt_wrN (L : Lay) {sp sp' : Nat} (h : sp < 8) (h' : sp' < 8) (l : List T) (t : Tr) (off off' : Nat) :
    L.byteAt (L.wrN t sp l off) sp' off' =
      if sp' = sp ∧ off ≤ off' then (l[off' - off]?).getD (L.byteAt t sp' off') else L.byteAt t sp' off' := by
  unfold wrN
  cases h4 : Nat.beq (Nat.mod off 4) 0
  · exact byteAt_wrG L h h' l t off off'
  · have h4 : off % 4 = 0 := Nat.eq_of_beq_eq_true h4
    have small : ∀ (x : Ch) (i : Nat), i < 4 → [x.a, x.b, x.c, x.d][i]? = some (x.nth i) := by
      intro x i hi
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with h | h | h | h <;> subst h <;> rfl
    simp only [Bool.cond_true]
    split
    · rename_i a b c d
      show L.byteAt (t.set 0 (off / 4 * 8 + sp) ⟨a, b, c, d⟩) sp' off' = _
      rw [byteAt_def, getCh_set L t h h']
      by_cases e : sp' = sp ∧ off' / 4 = off / 4
      · have h1 : off ≤ off' := by omega
        have h2 : off' - off = off' % 4 := by omega
        have := small ⟨a, b, c, d⟩ (off' % 4) (by omega)
        simp only [e, h1, h2, and_self, ite_true]
        rw [this]; rfl
      · by_cases e2 : sp' = sp ∧ off ≤ off'
        · have h3 : off' - off ≥ 4 := by omega
          rw [if_neg e, if_pos e2, List.getElem?_eq_none (by simpa using h3)]; rfl
        · simp only [e, e2, ite_false]; rfl
    · rename_i a b c d a' b' c' d'
      show L.byteAt ((t.set 0 (off / 4 * 8 + sp) ⟨a, b, c, d⟩).set 0 ((off / 4 + 1) * 8 + sp) ⟨a', b', c', d'⟩) sp' off' = _
      rw [byteAt_def, getCh_set L _ h h', getCh_set L t h h']
      by_cases e : sp' = sp ∧ off' / 4 = off / 4
      · have h1 : off ≤ off' := by omega
        have h2 : off' - off = off' % 4 := by omega
        have h5 : ¬ (sp' = sp ∧ off' / 4 = off / 4 + 1) := by omega
        have := small ⟨a, b, c, d⟩ (off' % 4) (by omega)
        simp only [e, h1, h2, h5, and_self, ite_true, ite_false]
        have h6 : ¬ (off / 4 = off / 4 + 1) := by omega
        simp only [h6, and_false, ite_false]
        rw [show [a, b, c, d, a', b', c', d'] = [a, b, c, d] ++ [a', b', c', d'] from rfl,
          List.getElem?_append_left (by simp; omega), this]; rfl
      · by_cases e3 : sp' = sp ∧ off' / 4 = off / 4 + 1
        · have h1 : off ≤ off' := by omega
          have h2 : off' - off = 4 + off' % 4 := by omega
          have := small ⟨a', b', c', d'⟩ (off' % 4) (by omega)
          simp only [e3, h1, h2, and_self, ite_true]
          rw [show [a, b, c, d, a', b', c', d'] = [a, b, c, d] ++ [a', b', c', d'] from rfl,
            List.getElem?_append_right (by simp)]
          simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.add_sub_cancel_left]
          rw [this]; rfl
        · by_cases e2 : sp' = sp ∧ off ≤ off'
          · have h3 : off' - off ≥ 8 := by omega
            rw [if_neg e3, if_neg e, if_pos e2, List.getElem?_eq_none (by simpa using h3)]; rfl
          · simp only [e, e2, e3, ite_false]; rfl
    · exact byteAt_wrG L h h' l t off off'

theorem rdN_eq (L : Lay) (t : Tr) (sp n off : Nat) : L.rdN t sp n off = L.rdG t sp n off := by
  unfold rdN
  cases h4 : Nat.beq (Nat.mod off 4) 0
  · rfl
  · have h4 : off % 4 = 0 := Nat.eq_of_beq_eq_true h4
    have key : ∀ i j, i < 4 → L.byteAt t sp (off + (4 * j + i)) = (L.getCh t sp (off / 4 + j)).nth i := by
      intro i j hi
      rw [byteAt_def]
      have h1 : (off + (4 * j + i)) / 4 = off / 4 + j := by omega
      have h2 : (off + (4 * j + i)) % 4 = i := by omega
      rw [h1, h2]
    simp only [Bool.cond_true]
    split
    · show [(L.getCh t sp (off/4)).a, (L.getCh t sp (off/4)).b, (L.getCh t sp (off/4)).c, (L.getCh t sp (off/4)).d] =
        [L.byteAt t sp (off + (4*0+0)), L.byteAt t sp (off + (4*0+1)), L.byteAt t sp (off + (4*0+2)), L.byteAt t sp (off + (4*0+3))]
      rw [key 0 0 (by decide), key 1 0 (by decide), key 2 0 (by decide), key 3 0 (by decide)]; rfl
    · show [(L.getCh t sp (off/4)).a, (L.getCh t sp (off/4)).b, (L.getCh t sp (off/4)).c, (L.getCh t sp (off/4)).d,
          (L.getCh t sp (off/4+1)).a, (L.getCh t sp (off/4+1)).b, (L.getCh t sp (off/4+1)).c, (L.getCh t sp (off/4+1)).d] =
        [L.byteAt t sp (off + (4*0+0)), L.byteAt t sp (off + (4*0+1)), L.byteAt t sp (off + (4*0+2)), L.byteAt t sp (off + (4*0+3)),
         L.byteAt t sp (off + (4*1+0)), L.byteAt t sp (off + (4*1+1)), L.byteAt t sp (off + (4*1+2)), L.byteAt t sp (off + (4*1+3))]
      rw [key 0 0 (by decide), key 1 0 (by decide), key 2 0 (by decide), key 3 0 (by decide),
        key 0 1 (by decide), key 1 1 (by decide), key 2 1 (by decide), key 3 1 (by decide)]; rfl
    · rfl

end Lay
end Wasm2Lean.Contract
