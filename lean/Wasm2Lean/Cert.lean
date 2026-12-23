/-
  Wasm2Lean.Cert — lemmas that certificates are assembled from.

  Nothing here is trusted: every statement is proved from the definitions in
  `Semantics` and `Decode` and checked by the kernel.  The lifter uses them to
  split one large certificate into many small ones:

  * `loopK_succ`, `invoke_succ`: one unfolding step of the interpreter, stated as
    equations so that a certificate can take the step without the kernel choosing
    what to unfold;
  * `Decode.Reads`, `Decode.Parses` and the lemmas below them: the decode
    certificate of a module is composed from facts about byte ranges of the file
    (`Wasm2Lean.Slice`).  A *leaf* fact is checked by running a parser on a range of
    a few hundred bytes; every other fact is a lemma applied to facts, and the
    kernel compares only range endpoints (numeric literals).  Byte strings that are
    only copied or skipped (data segments, custom sections) are never unpacked.
-/
import Wasm2Lean.Semantics
import Wasm2Lean.Decode
import Wasm2Lean.Slice
set_option linter.unusedSimpArgs false
namespace Wasm2Lean

variable {σ : Type}

theorem loopK_succ {α : Type} (body : Config σ → (Res σ → α) → α) (np nr : Nat) (below : List Value)
    (k : Res σ → α) (f : Nat) (c : Config σ) :
    loopK body np nr below k (f + 1) c =
      body c (loopStepK (loopK body np nr below k f) np nr below k) := rfl

theorem loopK_zero {α : Type} (body : Config σ → (Res σ → α) → α) (np nr : Nat) (below : List Value)
    (k : Res σ → α) (c : Config σ) : loopK body np nr below k 0 c = k .oof := rfl

/-- Entering a defined function: one step of `invoke`. -/
theorem invoke_succ (host : Host σ) (fuel : Nat) (m : Module) (f : Nat) (args : List Value) (st : Store σ)
    (fn : Func) (hi : decide (f < m.nImportedFuncs) = false)
    (hf : m.funcs[f - m.nImportedFuncs]? = some fn) :
    invoke host (fuel + 1) m f args st =
      execK fn.body (mkEnv m host fuel) ⟨[], args ++ fn.locals.map ValType.zero, st⟩
        (finishK (m.nResults fn.type)) := by
  have h : ¬ f < m.nImportedFuncs := by simpa using hi
  simp only [invoke, h, ite_false, hf, mkEnv]

theorem invoke_zero (host : Host σ) (m : Module) (f : Nat) (args : List Value) (st : Store σ) :
    invoke host 0 m f args st = .oof := rfl

/-! ### finding a function in a long list

`m.funcs[i]?` decided by evaluation walks `i` cells of the list, and every function of a
module needs its own lookup: quadratic in the number of functions (about 0.1 ms a cell, so
0.85 s for one lookup at index 7,600 of a module of a megabyte). The module file instead
proves once, for every group of functions, which suffix of the list starts at the group
(`funcs.atJ : module.funcs.drop n = funcs.tlJ`, each from the one before by
`drop_append_step`), and a function's lookup only walks its own group. -/

theorem drop_append_step {α : Type} {l a t : List α} {n : Nat} (h : l.drop n = a ++ t) (k : Nat)
    (hk : a.length = k) : l.drop (n + k) = t := by
  subst hk; rw [← List.drop_drop, h, List.drop_left]

theorem getElem?_of_drop {α : Type} {l t : List α} {n : Nat} (h : l.drop n = t) (p : Nat) :
    l[n + p]? = t[p]? := by
  rw [← h, List.getElem?_drop]

/-- `invoke_succ` with the function found through a suffix of the function list. -/
theorem invoke_succ_at (host : Host σ) (fuel : Nat) (m : Module) (f : Nat) (args : List Value)
    (st : Store σ) (fn : Func) (n p : Nat) (t : List Func) (hi : decide (f < m.nImportedFuncs) = false)
    (hd : m.funcs.drop n = t) (hx : f - m.nImportedFuncs = n + p) (hf : t[p]? = some fn) :
    invoke host (fuel + 1) m f args st =
      execK fn.body (mkEnv m host fuel) ⟨[], args ++ fn.locals.map ValType.zero, st⟩
        (finishK (m.nResults fn.type)) :=
  invoke_succ host fuel m f args st fn hi (by rw [hx, getElem?_of_drop hd, hf])

namespace Decode

/-! ### taking and dropping byte ranges -/

theorem takeN_append (l rest : List Nat) : takeN l.length (l ++ rest) = some (l, rest) := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [takeN, ih]

theorem dropN_append (l rest : List Nat) : dropN l.length (l ++ rest) = some rest := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [dropN, ih]

/-- Taking a whole range: the kernel does not look at the bytes. -/
theorem takeN_sl (F : File) (a b : Nat) (rest : List Nat) (hab : a ≤ b) (hb : b ≤ F.len) :
    takeN (b - a) (F.sl a b rest) = some (F.sl a b [], rest) := by
  have h := takeN_append (F.sl a b []) rest
  rw [File.sl_length F a b hab hb, ← File.sl_app] at h
  exact h

theorem dropN_sl (F : File) (a b : Nat) (rest : List Nat) (hab : a ≤ b) (hb : b ≤ F.len) :
    dropN (b - a) (F.sl a b rest) = some rest := by
  have h := dropN_append (F.sl a b []) rest
  rw [File.sl_length F a b hab hb, ← File.sl_app] at h
  exact h

theorem range_of_ble {a b n : Nat} (h : (Nat.ble a b && Nat.ble b n) = true) : a ≤ b ∧ b ≤ n := by
  simp only [Bool.and_eq_true] at h
  exact ⟨Nat.le_of_ble_eq_true h.1, Nat.le_of_ble_eq_true h.2⟩

/-! ### what a parser reads from a byte range -/

/-- Parser `p` reads `x` from the bytes `[a, b)` of the file, whatever follows them. -/
def Reads {α : Type} (F : File) (p : List Nat → P α) (a b : Nat) (x : α) : Prop :=
  a ≤ b ∧ b ≤ F.len ∧ ∀ rest, p (F.sl a b rest) = some (x, rest)

/-- A fact the kernel checks by running the parser on the range. -/
theorem Reads.leaf {α : Type} {F : File} {p : List Nat → P α} {a b : Nat} {x : α}
    (hr : (Nat.ble a b && Nat.ble b F.len) = true)
    (h : ∀ rest, p (F.slx a b rest) = some (x, rest)) : Reads F p a b x := by
  obtain ⟨hab, hb⟩ := range_of_ble hr
  exact ⟨hab, hb, fun rest => by rw [← File.slx_eq F a b rest hab hb]; exact h rest⟩

theorem vecN_add {α : Type} {p : List Nat → P α} : ∀ {n m : Nat} {bs r r' : List Nat} {xs ys : List α},
    vecN p n bs = some (xs, r) → vecN p m r = some (ys, r') →
    vecN p (n + m) bs = some (xs ++ ys, r') := by
  intro n
  induction n with
  | zero =>
    intro m bs r r' xs ys h1 h2
    simp only [vecN, Option.some.injEq, Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    simpa using h2
  | succ n ih =>
    intro m bs r r' xs ys h1 h2
    have e : n + 1 + m = (n + m) + 1 := by omega
    rw [e]
    simp only [vecN] at h1 ⊢
    cases hp : p bs with
    | none => simp [hp] at h1
    | some ar =>
      obtain ⟨a, r1⟩ := ar
      simp only [hp] at h1 ⊢
      cases hv : vecN p n r1 with
      | none => simp [hv] at h1
      | some asr =>
        obtain ⟨as, r2⟩ := asr
        simp only [hv, Option.some.injEq, Prod.mk.injEq] at h1
        obtain ⟨rfl, rfl⟩ := h1
        simp [ih hv h2]

theorem Reads.vecN_one {α : Type} {F : File} {p : List Nat → P α} {a b : Nat} {x : α}
    (h : Reads F p a b x) : Reads F (vecN p 1) a b [x] :=
  ⟨h.1, h.2.1, fun rest => by simp only [vecN, h.2.2 rest]⟩

theorem Reads.vecN_cons {α : Type} {F : File} {p : List Nat → P α} {a m b k : Nat}
    {x : α} {xs : List α} (h1 : Reads F p a m x) (h2 : Reads F (vecN p k) m b xs) :
    Reads F (vecN p (k + 1)) a b (x :: xs) :=
  ⟨Nat.le_trans h1.1 h2.1, h2.2.1, fun rest => by
    rw [File.sl_split F a m b rest h1.1 h2.1]
    simp only [vecN, h1.2.2 (F.sl m b rest), h2.2.2 rest]⟩

theorem Reads.vecN_append {α : Type} {F : File} {p : List Nat → P α} {a m b k k' : Nat}
    {xs ys : List α} (h1 : Reads F (vecN p k) a m xs) (h2 : Reads F (vecN p k') m b ys) :
    Reads F (vecN p (k + k')) a b (xs ++ ys) :=
  ⟨Nat.le_trans h1.1 h2.1, h2.2.1, fun rest => by
    rw [File.sl_split F a m b rest h1.1 h2.1]
    exact vecN_add (h1.2.2 (F.sl m b rest)) (h2.2.2 rest)⟩

/-- a vector: its count, then its items -/
theorem Reads.vec {α : Type} {F : File} {p : List Nat → P α} {a m b k : Nat}
    {xs : List α} (hu : Reads F u32 a m k) (hv : Reads F (vecN p k) m b xs) :
    Reads F (Decode.vec p) a b xs :=
  ⟨Nat.le_trans hu.1 hv.1, hv.2.1, fun rest => by
    rw [File.sl_split F a m b rest hu.1 hv.1]
    simp only [Decode.vec, hu.2.2 (F.sl m b rest), hv.2.2 rest]⟩

/-- the empty vector -/
theorem Reads.vec_nil {α : Type} {F : File} (p : List Nat → P α) {a b : Nat}
    (hu : Reads F u32 a b 0) : Reads F (Decode.vec p) a b [] :=
  ⟨hu.1, hu.2.1, fun rest => by simp only [Decode.vec, hu.2.2 rest, vecN]⟩

/-- A parser applied to exactly its range (a section body). -/
theorem Reads.whole {α : Type} {F : File} {p : List Nat → P α} {a b : Nat} {x : α}
    (h : Reads F p a b x) : whole p (F.sl a b []) = some x := by
  simp only [Decode.whole, h.2.2 []]

/-! ### instruction sequences -/

/-- `is` in front of `c` -/
def prepend : List Instr → Instrs → Instrs
  | [], c => c
  | i :: is, c => .cons i (prepend is c)

theorem stepPlain_mono {dc : Bool} {r1 r2 : List Nat → IRes}
    (h : ∀ bs x, r1 bs = some x → r2 bs = some x) {op : Nat} {bs : List Nat} {x : Instrs × Nat × List Nat}
    (hx : stepPlain dc r1 op bs = some x) : stepPlain dc r2 op bs = some x := by
  unfold stepPlain at hx ⊢
  cases hd : decPlain dc op bs with
  | none => simp [hd] at hx
  | some v =>
    obtain ⟨i, r⟩ := v
    simp only [hd] at hx ⊢
    cases h1 : r1 r with
    | none => simp [h1] at hx
    | some w =>
      obtain ⟨rest, t, r'⟩ := w
      simp only [h1] at hx
      simp only [h _ _ h1]
      exact hx

theorem stepBlock_mono {r1 r2 : List Nat → IRes}
    (h : ∀ bs x, r1 bs = some x → r2 bs = some x) {op : Nat} {bs : List Nat} {x : Instrs × Nat × List Nat}
    (hx : stepBlock r1 op bs = some x) : stepBlock r2 op bs = some x := by
  unfold stepBlock at hx ⊢
  cases hb : blockType bs with
  | none => simp [hb] at hx
  | some v =>
    obtain ⟨bt, r⟩ := v
    simp only [hb] at hx ⊢
    cases h1 : r1 r with
    | none => simp [h1] at hx
    | some w =>
      obtain ⟨body, t, q⟩ := w
      simp only [h1] at hx
      simp only [h _ _ h1]
      by_cases ht : t = 0x0B
      · simp only [ht, ite_true] at hx ⊢
        cases h2 : r1 q with
        | none => simp [h2] at hx
        | some w2 =>
          obtain ⟨rest, t', q'⟩ := w2
          simp only [h2] at hx
          simp only [h _ _ h2]
          exact hx
      · simp [ht] at hx

theorem stepIf_mono {r1 r2 : List Nat → IRes}
    (h : ∀ bs x, r1 bs = some x → r2 bs = some x) {bs : List Nat} {x : Instrs × Nat × List Nat}
    (hx : stepIf r1 bs = some x) : stepIf r2 bs = some x := by
  unfold stepIf at hx ⊢
  cases hb : blockType bs with
  | none => simp [hb] at hx
  | some v =>
    obtain ⟨bt, r⟩ := v
    simp only [hb] at hx ⊢
    cases h1 : r1 r with
    | none => simp [h1] at hx
    | some w =>
      obtain ⟨thn, t, q⟩ := w
      simp only [h1] at hx
      simp only [h _ _ h1]
      cases h2 : r1 q with
      | none => simp [h2] at hx
      | some w2 =>
        obtain ⟨els, t2, q2⟩ := w2
        simp only [h2] at hx
        simp only [h _ _ h2]
        by_cases ht : t = 0x05
        · simp only [ht, ite_true] at hx ⊢
          by_cases ht2 : t2 = 0x0B
          · simp only [ht2, ite_true] at hx ⊢
            cases h3 : r1 q2 with
            | none => simp [h3] at hx
            | some w3 =>
              obtain ⟨rest, t', q3⟩ := w3
              simp only [h3] at hx
              simp only [h _ _ h3]
              exact hx
          · simp [ht2] at hx
        · simp only [ht, ite_false] at hx ⊢
          exact hx

/-- more fuel does not change what the instruction decoder reads -/
theorem instrs_mono {dc : Bool} : ∀ {f g : Nat} {bs : List Nat} {x : Instrs × Nat × List Nat},
    instrs dc f bs = some x → f ≤ g → instrs dc g bs = some x := by
  intro f
  induction f with
  | zero => intro g bs x h; simp [instrs] at h
  | succ f ih =>
    intro g bs x h hg
    obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    have hfg : f ≤ g := by omega
    have hrec : ∀ bs x, instrs dc f bs = some x → instrs dc g bs = some x := fun bs x h => ih h hfg
    cases bs with
    | nil => simp [instrs] at h
    | cons op bs =>
      simp only [instrs] at h ⊢
      by_cases h1 : op = 0x0B
      · simp only [h1, ite_true] at h ⊢; exact h
      · by_cases h2 : op = 0x05
        · simp only [h1, h2, ite_true, ite_false] at h ⊢; exact h
        · by_cases h3 : op = 0x02 ∨ op = 0x03
          · simp only [h1, h2, h3, ite_false, ite_true] at h ⊢
            exact stepBlock_mono hrec h
          · by_cases h4 : op = 0x04
            · simp only [h1, h2, h3, h4, ite_false, ite_true] at h ⊢
              exact stepIf_mono hrec h
            · simp only [h1, h2, h3, h4, ite_false] at h ⊢
              exact stepPlain_mono hrec h

/-- one complete instruction with opcode `op`; a structured instruction is read to its
    `end`, its bodies with fuel `f` -/
def item (dc : Bool) (f : Nat) (op : Nat) (bs : List Nat) : P Instr :=
  if op = 0x0B ∨ op = 0x05 then none
  else if op = 0x02 ∨ op = 0x03 then
    match blockType bs with
    | none => none
    | some (bt, r) =>
      match instrs dc f r with
      | some (body, t, r2) =>
        if t = 0x0B then some (if op = 0x02 then .block bt body else .loop bt body, r2) else none
      | none => none
  else if op = 0x04 then
    match blockType bs with
    | none => none
    | some (bt, r) =>
      match instrs dc f r with
      | some (thn, t, r2) =>
        if t = 0x05 then
          match instrs dc f r2 with
          | some (els, t2, r3) => if t2 = 0x0B then some (.ite bt thn els, r3) else none
          | none => none
        else some (.ite bt thn .nil, r2)
      | none => none
  else decPlain dc op bs

/-- exactly `n` complete instructions -/
def items (dc : Bool) (f : Nat) : Nat → List Nat → P (List Instr)
  | 0, bs => some ([], bs)
  | _+1, [] => none
  | n+1, op :: bs =>
    match item dc f op bs with
    | some (i, r) => (match items dc f n r with | some (is, r') => some (i :: is, r') | none => none)
    | none => none

/-- `n` complete instructions, then the terminator of the sequence (`end` or `else`) -/
def itemsEnd (dc : Bool) (f n : Nat) (bs : List Nat) : P (List Instr × Nat) :=
  match items dc f n bs with
  | some (is, t :: r) => if t = 0x0B ∨ t = 0x05 then some ((is, t), r) else none
  | _ => none

/-- `n` complete instructions, then the opcode and block type of a structured
    instruction whose body follows -/
def itemsHdr (dc : Bool) (f n : Nat) (bs : List Nat) : P (List Instr × Nat × BlockType) :=
  match items dc f n bs with
  | some (is, op :: r) =>
    if op = 0x02 ∨ op = 0x03 ∨ op = 0x04 then
      (match blockType r with | some (bt, r') => some ((is, op, bt), r') | none => none)
    else none
  | _ => none

theorem instrs_item {dc : Bool} {f g op : Nat} {bs r r' : List Nat} {i : Instr} {code : Instrs} {t : Nat}
    (hi : item dc f op bs = some (i, r)) (hc : instrs dc g r = some (code, t, r')) (hfg : f ≤ g) :
    instrs dc (g + 1) (op :: bs) = some (.cons i code, t, r') := by
  unfold item at hi
  simp only [instrs]
  by_cases h1 : op = 0x0B ∨ op = 0x05
  · simp [h1] at hi
  · have h1a : ¬ op = 0x0B := fun h => h1 (Or.inl h)
    have h1b : ¬ op = 0x05 := fun h => h1 (Or.inr h)
    simp only [h1, ite_false] at hi
    simp only [h1a, h1b, ite_false]
    by_cases h3 : op = 0x02 ∨ op = 0x03
    · simp only [h3, ite_true] at hi ⊢
      unfold stepBlock
      cases hb : blockType bs with
      | none => simp [hb] at hi
      | some v =>
        obtain ⟨bt, r0⟩ := v
        simp only [hb] at hi ⊢
        cases hbody : instrs dc f r0 with
        | none => simp [hbody] at hi
        | some w =>
          obtain ⟨body, tb, r2⟩ := w
          simp only [hbody] at hi
          by_cases htb : tb = 0x0B
          · simp only [htb, ite_true, Option.some.injEq, Prod.mk.injEq] at hi
            obtain ⟨rfl, rfl⟩ := hi
            subst htb
            simp [instrs_mono hbody hfg, hc]
          · simp [htb] at hi
    · have h4' : ¬ (op = 0x02 ∨ op = 0x03) := h3
      simp only [h3, ite_false] at hi ⊢
      by_cases h4 : op = 0x04
      · simp only [h4, ite_true] at hi ⊢
        unfold stepIf
        cases hb : blockType bs with
        | none => simp [hb] at hi
        | some v =>
          obtain ⟨bt, r0⟩ := v
          simp only [hb] at hi ⊢
          cases hthn : instrs dc f r0 with
          | none => simp [hthn] at hi
          | some w =>
            obtain ⟨thn, tt, r2⟩ := w
            simp only [hthn] at hi
            by_cases htt : tt = 0x05
            · simp only [htt, ite_true] at hi
              subst htt
              cases hels : instrs dc f r2 with
              | none => simp [hels] at hi
              | some w2 =>
                obtain ⟨els, t2, r3⟩ := w2
                simp only [hels] at hi
                by_cases ht2 : t2 = 0x0B
                · simp only [ht2, ite_true, Option.some.injEq, Prod.mk.injEq] at hi
                  obtain ⟨rfl, rfl⟩ := hi
                  subst ht2
                  simp [instrs_mono hthn hfg, instrs_mono hels hfg, hc]
                · simp [ht2] at hi
            · simp only [htt, ite_false, Option.some.injEq, Prod.mk.injEq] at hi
              obtain ⟨rfl, rfl⟩ := hi
              simp [instrs_mono hthn hfg, htt, hc]
      · simp only [h4, ite_false] at hi ⊢
        simp [stepPlain, hi, hc]

theorem instrs_items {dc : Bool} {f : Nat} : ∀ {n g : Nat} {bs r r' : List Nat} {is : List Instr}
    {code : Instrs} {t : Nat},
    items dc f n bs = some (is, r) → instrs dc g r = some (code, t, r') → f ≤ g →
    instrs dc (g + n) bs = some (prepend is code, t, r') := by
  intro n
  induction n with
  | zero =>
    intro g bs r r' is code t h1 h2 _
    simp only [items, Option.some.injEq, Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    simpa [prepend] using h2
  | succ n ih =>
    intro g bs r r' is code t h1 h2 hfg
    cases bs with
    | nil => simp [items] at h1
    | cons op bs =>
      simp only [items] at h1
      cases hi : item dc f op bs with
      | none => simp [hi] at h1
      | some v =>
        obtain ⟨i, r1⟩ := v
        simp only [hi] at h1
        cases hr : items dc f n r1 with
        | none => simp [hr] at h1
        | some w =>
          obtain ⟨is', r2⟩ := w
          simp only [hr, Option.some.injEq, Prod.mk.injEq] at h1
          obtain ⟨rfl, rfl⟩ := h1
          have h3 := ih hr h2 hfg
          have e : g + (n + 1) = (g + n) + 1 := by omega
          rw [e]
          exact instrs_item hi h3 (by omega)

theorem itemsEnd_some {dc : Bool} {f k : Nat} {bs R : List Nat} {is : List Instr} {t : Nat}
    (h : itemsEnd dc f k bs = some ((is, t), R)) :
    items dc f k bs = some (is, t :: R) ∧ (t = 0x0B ∨ t = 0x05) := by
  unfold itemsEnd at h
  cases hi : items dc f k bs with
  | none => simp [hi] at h
  | some v =>
    obtain ⟨is', l⟩ := v
    cases l with
    | nil => simp [hi] at h
    | cons t' r =>
      simp only [hi] at h
      by_cases ht : t' = 0x0B ∨ t' = 0x05
      · simp only [ht, ite_true, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
        exact ⟨rfl, ht⟩
      · simp [ht] at h

theorem itemsHdr_some {dc : Bool} {f k : Nat} {bs R : List Nat} {is : List Instr} {op : Nat} {bt : BlockType}
    (h : itemsHdr dc f k bs = some ((is, op, bt), R)) :
    ∃ r1, items dc f k bs = some (is, op :: r1) ∧ blockType r1 = some (bt, R) := by
  unfold itemsHdr at h
  cases hi : items dc f k bs with
  | none => simp [hi] at h
  | some v =>
    obtain ⟨is', l⟩ := v
    cases l with
    | nil => simp [hi] at h
    | cons op' r =>
      simp only [hi] at h
      by_cases hop : op' = 0x02 ∨ op' = 0x03 ∨ op' = 0x04
      · simp only [hop, ite_true] at h
        cases hb : blockType r with
        | none => simp [hb] at h
        | some w =>
          obtain ⟨bt', r'⟩ := w
          simp only [hb, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := h
          exact ⟨r, rfl, hb⟩
      · simp [hop] at h

/-- With at least `c` fuel the instruction decoder reads `code` and the terminator `t`
    from the bytes `[a, b)` of the file, whatever follows them. -/
def Parses (F : File) (dc : Bool) (c a b : Nat) (code : Instrs) (t : Nat) : Prop :=
  a ≤ b ∧ b ≤ F.len ∧ ∀ f rest, c ≤ f → instrs dc f (F.sl a b rest) = some (code, t, rest)

/-- A whole sequence, with everything nested in it, decoded by one kernel evaluation. -/
theorem Parses.leaf {F : File} {dc : Bool} {c a b : Nat} {code : Instrs} {t : Nat}
    (hr : (Nat.ble a b && Nat.ble b F.len) = true)
    (h : ∀ rest, instrs dc c (F.slx a b rest) = some (code, t, rest)) : Parses F dc c a b code t := by
  obtain ⟨hab, hb⟩ := range_of_ble hr
  exact ⟨hab, hb, fun f rest hf => by
    rw [← File.slx_eq F a b rest hab hb]; exact instrs_mono (h rest) hf⟩

/-- `k` instructions, then the rest of the sequence -/
theorem Parses.items {F : File} {dc : Bool} {f k c a m b t : Nat} {is : List Instr} {code : Instrs}
    (h : Reads F (Decode.items dc f k) a m is) (h2 : Parses F dc c m b code t) :
    Parses F dc (max f c + k) a b (prepend is code) t :=
  ⟨Nat.le_trans h.1 h2.1, h2.2.1, fun f' rest hf => by
    obtain ⟨g, rfl⟩ : ∃ g, f' = g + k := ⟨f' - k, by omega⟩
    have hg1 : f ≤ g := by have := Nat.le_max_left f c; omega
    have hg2 : c ≤ g := by have := Nat.le_max_right f c; omega
    rw [File.sl_split F a m b rest h.1 h2.1]
    exact instrs_items (h.2.2 _) (h2.2.2 g rest hg2) hg1⟩

/-- `k` instructions, then the end of the sequence -/
theorem Parses.items_end {F : File} {dc : Bool} {f k a b t : Nat} {is : List Instr}
    (h : Reads F (itemsEnd dc f k) a b (is, t)) : Parses F dc (max f 1 + k) a b (prepend is .nil) t :=
  ⟨h.1, h.2.1, fun f' rest hf => by
    obtain ⟨g, rfl⟩ : ∃ g, f' = g + k := ⟨f' - k, by omega⟩
    have hg1 : f ≤ g := by have := Nat.le_max_left f 1; omega
    have hg2 : 1 ≤ g := by have := Nat.le_max_right f 1; omega
    obtain ⟨hi, ht⟩ := itemsEnd_some (h.2.2 rest)
    obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    have he : instrs dc (g' + 1) (t :: rest) = some (.nil, t, rest) := by
      rcases ht with ht | ht <;> subst ht <;> simp [instrs]
    exact instrs_items hi he hg1⟩

/-- `k` instructions, a `block`, then the rest of the sequence -/
theorem Parses.items_block {F : File} {dc : Bool} {f k c1 c2 a m m2 b t : Nat} {is : List Instr}
    {bt : BlockType} {body rest : Instrs} (h : Reads F (itemsHdr dc f k) a m (is, 0x02, bt))
    (h1 : Parses F dc c1 m m2 body 0x0B) (h2 : Parses F dc c2 m2 b rest t) :
    Parses F dc (max f (max c1 c2 + 1) + k) a b (prepend is (.cons (.block bt body) rest)) t :=
  ⟨Nat.le_trans h.1 (Nat.le_trans h1.1 h2.1), h2.2.1, fun f' r hf => by
    obtain ⟨g, rfl⟩ : ∃ g, f' = g + k := ⟨f' - k, by omega⟩
    have hg0 : f ≤ g := by have := Nat.le_max_left f (max c1 c2 + 1); omega
    have hg : max c1 c2 + 1 ≤ g := by have := Nat.le_max_right f (max c1 c2 + 1); omega
    obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    have hg1 : c1 ≤ g' := by have := Nat.le_max_left c1 c2; omega
    have hg2 : c2 ≤ g' := by have := Nat.le_max_right c1 c2; omega
    rw [File.sl_split F a m b r h.1 (Nat.le_trans h1.1 h2.1), File.sl_split F m m2 b r h1.1 h2.1]
    obtain ⟨r1, hi, hb⟩ := itemsHdr_some (h.2.2 (F.sl m m2 (F.sl m2 b r)))
    have he : instrs dc (g' + 1) (0x02 :: r1) = some (.cons (.block bt body) rest, t, r) := by
      simp [instrs, stepBlock, hb, h1.2.2 g' _ hg1, h2.2.2 g' r hg2]
    exact instrs_items hi he hg0⟩

/-- `k` instructions, a `loop`, then the rest of the sequence -/
theorem Parses.items_loop {F : File} {dc : Bool} {f k c1 c2 a m m2 b t : Nat} {is : List Instr}
    {bt : BlockType} {body rest : Instrs} (h : Reads F (itemsHdr dc f k) a m (is, 0x03, bt))
    (h1 : Parses F dc c1 m m2 body 0x0B) (h2 : Parses F dc c2 m2 b rest t) :
    Parses F dc (max f (max c1 c2 + 1) + k) a b (prepend is (.cons (.loop bt body) rest)) t :=
  ⟨Nat.le_trans h.1 (Nat.le_trans h1.1 h2.1), h2.2.1, fun f' r hf => by
    obtain ⟨g, rfl⟩ : ∃ g, f' = g + k := ⟨f' - k, by omega⟩
    have hg0 : f ≤ g := by have := Nat.le_max_left f (max c1 c2 + 1); omega
    have hg : max c1 c2 + 1 ≤ g := by have := Nat.le_max_right f (max c1 c2 + 1); omega
    obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    have hg1 : c1 ≤ g' := by have := Nat.le_max_left c1 c2; omega
    have hg2 : c2 ≤ g' := by have := Nat.le_max_right c1 c2; omega
    rw [File.sl_split F a m b r h.1 (Nat.le_trans h1.1 h2.1), File.sl_split F m m2 b r h1.1 h2.1]
    obtain ⟨r1, hi, hb⟩ := itemsHdr_some (h.2.2 (F.sl m m2 (F.sl m2 b r)))
    have he : instrs dc (g' + 1) (0x03 :: r1) = some (.cons (.loop bt body) rest, t, r) := by
      simp [instrs, stepBlock, hb, h1.2.2 g' _ hg1, h2.2.2 g' r hg2]
    exact instrs_items hi he hg0⟩

/-- `k` instructions, an `if` without `else`, then the rest of the sequence -/
theorem Parses.items_ite {F : File} {dc : Bool} {f k c1 c2 a m m2 b t : Nat} {is : List Instr}
    {bt : BlockType} {thn rest : Instrs} (h : Reads F (itemsHdr dc f k) a m (is, 0x04, bt))
    (h1 : Parses F dc c1 m m2 thn 0x0B) (h2 : Parses F dc c2 m2 b rest t) :
    Parses F dc (max f (max c1 c2 + 1) + k) a b (prepend is (.cons (.ite bt thn .nil) rest)) t :=
  ⟨Nat.le_trans h.1 (Nat.le_trans h1.1 h2.1), h2.2.1, fun f' r hf => by
    obtain ⟨g, rfl⟩ : ∃ g, f' = g + k := ⟨f' - k, by omega⟩
    have hg0 : f ≤ g := by have := Nat.le_max_left f (max c1 c2 + 1); omega
    have hg : max c1 c2 + 1 ≤ g := by have := Nat.le_max_right f (max c1 c2 + 1); omega
    obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    have hg1 : c1 ≤ g' := by have := Nat.le_max_left c1 c2; omega
    have hg2 : c2 ≤ g' := by have := Nat.le_max_right c1 c2; omega
    rw [File.sl_split F a m b r h.1 (Nat.le_trans h1.1 h2.1), File.sl_split F m m2 b r h1.1 h2.1]
    obtain ⟨r1, hi, hb⟩ := itemsHdr_some (h.2.2 (F.sl m m2 (F.sl m2 b r)))
    have he : instrs dc (g' + 1) (0x04 :: r1) = some (.cons (.ite bt thn .nil) rest, t, r) := by
      simp [instrs, stepIf, hb, h1.2.2 g' _ hg1, h2.2.2 g' r hg2]
    exact instrs_items hi he hg0⟩

/-- `k` instructions, an `if` with `else`, then the rest of the sequence -/
theorem Parses.items_ite_else {F : File} {dc : Bool} {f k c1 c2 c3 a m m2 m3 b t : Nat} {is : List Instr}
    {bt : BlockType} {thn els rest : Instrs} (h : Reads F (itemsHdr dc f k) a m (is, 0x04, bt))
    (h1 : Parses F dc c1 m m2 thn 0x05) (h2 : Parses F dc c2 m2 m3 els 0x0B)
    (h3 : Parses F dc c3 m3 b rest t) :
    Parses F dc (max f (max c1 (max c2 c3) + 1) + k) a b (prepend is (.cons (.ite bt thn els) rest)) t :=
  ⟨Nat.le_trans h.1 (Nat.le_trans h1.1 (Nat.le_trans h2.1 h3.1)), h3.2.1, fun f' r hf => by
    obtain ⟨g, rfl⟩ : ∃ g, f' = g + k := ⟨f' - k, by omega⟩
    have hg0 : f ≤ g := by have := Nat.le_max_left f (max c1 (max c2 c3) + 1); omega
    have hg : max c1 (max c2 c3) + 1 ≤ g := by
      have := Nat.le_max_right f (max c1 (max c2 c3) + 1); omega
    obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    have hg1 : c1 ≤ g' := by have := Nat.le_max_left c1 (max c2 c3); omega
    have hg23 : max c2 c3 ≤ g' := by have := Nat.le_max_right c1 (max c2 c3); omega
    have hg2 : c2 ≤ g' := by have := Nat.le_max_left c2 c3; omega
    have hg3 : c3 ≤ g' := by have := Nat.le_max_right c2 c3; omega
    have hm2b : m2 ≤ b := Nat.le_trans h2.1 h3.1
    rw [File.sl_split F a m b r h.1 (Nat.le_trans h1.1 hm2b), File.sl_split F m m2 b r h1.1 hm2b,
      File.sl_split F m2 m3 b r h2.1 h3.1]
    obtain ⟨r1, hi, hb⟩ := itemsHdr_some (h.2.2 (F.sl m m2 (F.sl m2 m3 (F.sl m3 b r))))
    have he : instrs dc (g' + 1) (0x04 :: r1) = some (.cons (.ite bt thn els) rest, t, r) := by
      simp [instrs, stepIf, hb, h1.2.2 g' _ hg1, h2.2.2 g' _ hg2, h3.2.2 g' r hg3]
    exact instrs_items hi he hg0⟩

/-! ### code entries -/

/-- One entry of the code section, composed: its size, its locals, its body. -/
theorem Reads.code {F : File} {dc : Bool} {a m1 m2 b size c : Nat} {ls : List (Nat × ValType)}
    {body : Instrs} (hu : Reads F u32 a m1 size) (hl : Reads F (Decode.vec localDecl) m1 m2 ls)
    (hp : Parses F dc c m2 b body 0x0B)
    (hsz : Nat.beq (b - m1) size = true)
    (hlim : Nat.ble (localCount ls) maxLocals = true)
    (hfuel : Nat.ble c (b - m2 + 1) = true) :
    Reads F (Decode.code dc) a b (expandLocals ls, body) := by
  have hm1b : m1 ≤ b := Nat.le_trans hl.1 hp.1
  refine ⟨Nat.le_trans hu.1 hm1b, hp.2.1, fun rest => ?_⟩
  have hsz' : b - m1 = size := Nat.eq_of_beq_eq_true hsz
  have hlim' : localCount ls ≤ maxLocals := Nat.le_of_ble_eq_true hlim
  have hf : c ≤ (F.sl m2 b []).length + 1 := by
    rw [File.sl_length F m2 b hp.1 hp.2.1]; exact Nat.le_of_ble_eq_true hfuel
  have htake : takeN size (F.sl m1 b rest) = some (F.sl m1 b [], rest) := by
    rw [← hsz']; exact takeN_sl F m1 b rest hm1b hp.2.1
  have hloc : Decode.vec localDecl (F.sl m1 b []) = some (ls, F.sl m2 b []) := by
    rw [File.sl_split F m1 m2 b [] hl.1 hp.1]; exact hl.2.2 _
  have hex : Decode.expr dc (F.sl m2 b []) = some (body, []) := by
    simp [Decode.expr, hp.2.2 _ [] hf]
  rw [File.sl_split F a m1 b rest hu.1 hm1b]
  simp only [Decode.code, hu.2.2 _, htake, hloc, hlim', ite_true, hex]

/-! ### data and element segments -/

/-- a data segment up to its bytes: mode and number of bytes -/
def dataHdr (bs : List Nat) : P (SegMode × Nat) :=
  match u32 bs with
  | none => none
  | some (flag, r) =>
    if flag = 0 then
      (match expr true r with
       | some (off, r1) => (match u32 r1 with | some (n, r2) => some ((.active 0 off, n), r2) | none => none)
       | none => none)
    else if flag = 1 then
      (match u32 r with | some (n, r2) => some ((.passive, n), r2) | none => none)
    else if flag = 2 then
      (match u32 r with
       | some (mi, r0) => (match expr true r0 with
          | some (off, r1) => (match u32 r1 with | some (n, r2) => some ((.active mi off, n), r2) | none => none)
          | none => none)
       | none => none)
    else none

theorem data_of_hdr {bs r : List Nat} {mode : SegMode} {n : Nat} (h : dataHdr bs = some ((mode, n), r)) :
    data bs = (match takeN n r with | some (b, r2) => some (⟨mode, b⟩, r2) | none => none) := by
  unfold dataHdr at h
  unfold data
  cases hu : u32 bs with
  | none => simp [hu] at h
  | some v =>
    obtain ⟨flag, r0⟩ := v
    simp only [hu] at h ⊢
    by_cases h0 : flag = 0
    · simp only [h0, ite_true] at h ⊢
      cases he : expr true r0 with
      | none => simp [he] at h
      | some w =>
        obtain ⟨off, r1⟩ := w
        simp only [he] at h ⊢
        cases hn : u32 r1 with
        | none => simp [hn] at h
        | some w2 =>
          obtain ⟨n', r2⟩ := w2
          simp only [hn, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
          simp only [bytesVec, hn]
          cases takeN n' r2 <;> rfl
    · simp only [h0, ite_false] at h ⊢
      by_cases h1 : flag = 1
      · simp only [h1, ite_true] at h ⊢
        cases hn : u32 r0 with
        | none => simp [hn] at h
        | some w2 =>
          obtain ⟨n', r2⟩ := w2
          simp only [hn, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
          simp only [bytesVec, hn]
          cases takeN n' r2 <;> rfl
      · simp only [h1, ite_false] at h ⊢
        by_cases h2 : flag = 2
        · simp only [h2, ite_true] at h ⊢
          cases hm : u32 r0 with
          | none => simp [hm] at h
          | some w0 =>
            obtain ⟨mi, r00⟩ := w0
            simp only [hm] at h ⊢
            cases he : expr true r00 with
            | none => simp [he] at h
            | some w =>
              obtain ⟨off, r1⟩ := w
              simp only [he] at h ⊢
              cases hn : u32 r1 with
              | none => simp [hn] at h
              | some w2 =>
                obtain ⟨n', r2⟩ := w2
                simp only [hn, Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
                simp only [bytesVec, hn]
                cases takeN n' r2 <;> rfl
        · simp [h2] at h

/-- A data segment: its header is read, its bytes are a range of the file. -/
theorem Reads.data {F : File} {a m b n : Nat} {mode : SegMode} (hh : Reads F dataHdr a m (mode, n))
    (hsz : Nat.beq (b - m) n = true) (hr : (Nat.ble m b && Nat.ble b F.len) = true) :
    Reads F Decode.data a b ⟨mode, F.slx m b []⟩ := by
  obtain ⟨hmb, hb⟩ := range_of_ble hr
  have hsz' : b - m = n := Nat.eq_of_beq_eq_true hsz
  refine ⟨Nat.le_trans hh.1 hmb, hb, fun rest => ?_⟩
  rw [File.sl_split F a m b rest hh.1 hmb, data_of_hdr (hh.2.2 _), ← hsz', takeN_sl F m b rest hmb hb,
    File.slx_eq F m b [] hmb hb]

/-- an element segment up to its vector of items; the flag says whether the items are
    expressions (`true`) or function indices -/
def elemHdr (bs : List Nat) : P (SegMode × Bool) :=
  match u32 bs with
  | none => none
  | some (flag, r) =>
    if flag = 0 then
      (match expr true r with | some (off, r1) => some ((.active 0 off, false), r1) | none => none)
    else if flag = 2 then
      (match u32 r with
       | some (t, r0) => (match expr true r0 with
          | some (off, 0 :: r1) => some ((.active t off, false), r1)
          | _ => none)
       | none => none)
    else if flag = 4 then
      (match expr true r with | some (off, r1) => some ((.active 0 off, true), r1) | none => none)
    else none

theorem elem_of_hdr {bs r : List Nat} {mode : SegMode} (h : elemHdr bs = some ((mode, false), r)) :
    elem bs = (match vec funcIdxOpt r with | some (fs, r2) => some (⟨mode, fs, .funcref⟩, r2) | none => none) := by
  unfold elemHdr at h
  unfold elem
  cases hu : u32 bs with
  | none => simp [hu] at h
  | some v =>
    obtain ⟨flag, r0⟩ := v
    simp only [hu] at h ⊢
    by_cases h0 : flag = 0
    · simp only [h0, ite_true] at h ⊢
      cases he : expr true r0 with
      | none => simp [he] at h
      | some w =>
        obtain ⟨off, r1⟩ := w
        simp only [he, Option.some.injEq, Prod.mk.injEq] at h ⊢
        obtain ⟨⟨rfl, _⟩, rfl⟩ := h
        cases vec funcIdxOpt r1 <;> rfl
    · simp only [h0, ite_false] at h ⊢
      by_cases h2 : flag = 2
      · subst h2
        simp at h ⊢
        cases hm : u32 r0 with
        | none => simp [hm] at h
        | some w0 =>
          obtain ⟨t, r00⟩ := w0
          simp only [hm] at h ⊢
          cases he : expr true r00 with
          | none => simp [he] at h
          | some w =>
            obtain ⟨off, l⟩ := w
            cases l with
            | nil => simp [he] at h
            | cons z r1 =>
              simp only [he] at h ⊢
              by_cases hz : z = 0
              · subst hz
                simp only [Option.some.injEq, Prod.mk.injEq] at h ⊢
                obtain ⟨⟨rfl, _⟩, rfl⟩ := h
                cases vec funcIdxOpt r1 <;> rfl
              · simp [hz] at h
      · simp only [h2, ite_false] at h
        by_cases h4 : flag = 4
        · simp only [h4, ite_true] at h
          cases he : expr true r0 with
          | none => simp [he] at h
          | some w =>
            obtain ⟨off, r1⟩ := w
            simp [he] at h
        · simp [h4] at h

/-- An element segment with function indices: header, then the vector. -/
theorem Reads.elem_idx {F : File} {a m b : Nat} {mode : SegMode} {fs : List (Option Nat)}
    (hh : Reads F elemHdr a m (mode, false)) (hv : Reads F (Decode.vec funcIdxOpt) m b fs) :
    Reads F Decode.elem a b ⟨mode, fs, .funcref⟩ :=
  ⟨Nat.le_trans hh.1 hv.1, hv.2.1, fun rest => by
    rw [File.sl_split F a m b rest hh.1 hv.1, elem_of_hdr (hh.2.2 _), hv.2.2 rest]⟩

/-! ### sections -/

theorem sectionBody_types {F : File} {a b : Nat} {xs : List FuncType} {raw : Raw}
    (h : Reads F (vec funcType) a b xs) : sectionBody 1 (F.sl a b []) raw = some { raw with types := xs } := by
  simp [sectionBody, h.whole]

theorem sectionBody_imports {F : File} {a b : Nat} {xs : List Import} {raw : Raw}
    (h : Reads F (vec «import») a b xs) : sectionBody 2 (F.sl a b []) raw = some { raw with imports := xs } := by
  simp [sectionBody, h.whole]

theorem sectionBody_funcTys {F : File} {a b : Nat} {xs : List Nat} {raw : Raw}
    (h : Reads F (vec u32) a b xs) : sectionBody 3 (F.sl a b []) raw = some { raw with funcTys := xs } := by
  simp [sectionBody, h.whole]

theorem sectionBody_tables {F : File} {a b : Nat} {xs : List Table} {raw : Raw}
    (h : Reads F (vec table) a b xs) : sectionBody 4 (F.sl a b []) raw = some { raw with tables := xs } := by
  simp [sectionBody, h.whole]

theorem sectionBody_mems {F : File} {a b : Nat} {xs : List Limits} {raw : Raw}
    (h : Reads F (vec limits) a b xs) : sectionBody 5 (F.sl a b []) raw = some { raw with mems := xs } := by
  simp [sectionBody, h.whole]

theorem sectionBody_globals {F : File} {a b : Nat} {xs : List Global} {raw : Raw}
    (h : Reads F (vec global) a b xs) : sectionBody 6 (F.sl a b []) raw = some { raw with globals := xs } := by
  simp [sectionBody, h.whole]

theorem sectionBody_exports {F : File} {a b : Nat} {xs : List Export} {raw : Raw}
    (h : Reads F (vec «export») a b xs) : sectionBody 7 (F.sl a b []) raw = some { raw with exports := xs } := by
  simp [sectionBody, h.whole]

theorem sectionBody_start {F : File} {a b x : Nat} {raw : Raw}
    (h : Reads F u32 a b x) : sectionBody 8 (F.sl a b []) raw = some { raw with start := some x } := by
  simp [sectionBody, h.whole]

theorem sectionBody_elems {F : File} {a b : Nat} {xs : List Elem} {raw : Raw}
    (h : Reads F (vec elem) a b xs) : sectionBody 9 (F.sl a b []) raw = some { raw with elems := xs } := by
  simp [sectionBody, h.whole]

theorem sectionBody_codes {F : File} {a b : Nat} {xs : List (List ValType × Instrs)}
    {raw : Raw} (dc : Bool) (hdc : raw.dataCount.isSome = dc) (h : Reads F (vec (code dc)) a b xs) :
    sectionBody 10 (F.sl a b []) raw = some { raw with codes := xs } := by
  subst hdc
  simp [sectionBody, h.whole]

theorem sectionBody_datas {F : File} {a b : Nat} {xs : List Data} {raw : Raw}
    (h : Reads F (vec data) a b xs) : sectionBody 11 (F.sl a b []) raw = some { raw with datas := xs } := by
  simp [sectionBody, h.whole]

theorem sectionBody_dataCount {F : File} {a b x : Nat} {raw : Raw}
    (h : Reads F u32 a b x) : sectionBody 12 (F.sl a b []) raw = some { raw with dataCount := some x } := by
  simp [sectionBody, h.whole]

/-- the id and the size of a section -/
def secHdr : List Nat → P (Nat × Nat)
  | [] => none
  | id :: bs => match u32 bs with | some (size, r) => some ((id, size), r) | none => none

/-- the header of a custom section: its size, and the bytes its name takes -/
def custHdr : List Nat → P (Nat × Nat)
  | [] => none
  | id :: bs =>
    if id = 0 then
      match u32 bs with
      | some (size, r) =>
        (match name r with
         | some (nm, r1) => some ((size, lebSize 5 r + nm.length), r1)
         | none => none)
      | none => none
    else none

theorem sections_end {F : File} (f prev : Nat) (raw : Raw) :
    sections (f + 1) prev (F.sl F.len F.len []) raw = some raw := by
  rw [File.sl_self]; rfl

/-- One non-custom section `[a, b)` whose body starts at `m`; the bytes of the body are
    not looked at here. -/
theorem sections_sec {F : File} {f prev id size a m b : Nat} {raw raw' : Raw} {out : Option Raw}
    (hh : Reads F secHdr a m (id, size)) (h0 : Nat.beq id 0 = false)
    (hr : Nat.blt prev (sectionRank id) = true) (hsz : Nat.beq (b - m) size = true)
    (hmb : (Nat.ble m b && Nat.ble b F.len) = true)
    (hb : sectionBody id (F.sl m b []) raw = some raw')
    (hn : sections f (sectionRank id) (F.sl b F.len []) raw' = out) :
    sections (f + 1) prev (F.sl a F.len []) raw = out := by
  obtain ⟨hmb', hbl⟩ := range_of_ble hmb
  have h0' : ¬ id = 0 := by
    intro h; subst h; simp at h0
  have hr' : prev < sectionRank id := Nat.le_of_ble_eq_true hr
  have hsz' : b - m = size := Nat.eq_of_beq_eq_true hsz
  have hml : m ≤ F.len := Nat.le_trans hmb' hbl
  rw [File.sl_split F a m F.len [] hh.1 hml, File.sl_split F m b F.len [] hmb' hbl]
  have hs := hh.2.2 (F.sl m b (F.sl b F.len []))
  cases hl : F.sl a m (F.sl m b (F.sl b F.len [])) with
  | nil => rw [hl] at hs; simp [secHdr] at hs
  | cons i bs =>
    rw [hl] at hs
    simp only [secHdr] at hs
    cases hu : u32 bs with
    | none => simp [hu] at hs
    | some v =>
      obtain ⟨size', r⟩ := v
      simp only [hu, Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hs
      have htake := takeN_sl F m b (F.sl b F.len []) hmb' hbl
      rw [hsz'] at htake
      simp [sections, hu, h0', hr', htake, hb, hn]

/-- One custom section `[a, b)`: its header and name are read, the rest is skipped as
    a range. -/
theorem sections_custom {F : File} {f prev size used a m b : Nat} {raw : Raw} {out : Option Raw}
    (hh : Reads F custHdr a m (size, used)) (hle : Nat.ble used size = true)
    (hb : Nat.beq (m + (size - used)) b = true) (hbl : Nat.ble b F.len = true)
    (hnext : sections f prev (F.sl b F.len []) raw = out) :
    sections (f + 1) prev (F.sl a F.len []) raw = out := by
  have hle' : used ≤ size := Nat.le_of_ble_eq_true hle
  have hb' : m + (size - used) = b := Nat.eq_of_beq_eq_true hb
  have hbl' : b ≤ F.len := Nat.le_of_ble_eq_true hbl
  have hmb : m ≤ b := by omega
  have hml : m ≤ F.len := Nat.le_trans hmb hbl'
  rw [File.sl_split F a m F.len [] hh.1 hml, File.sl_split F m b F.len [] hmb hbl']
  have hs := hh.2.2 (F.sl m b (F.sl b F.len []))
  cases hl : F.sl a m (F.sl m b (F.sl b F.len [])) with
  | nil => rw [hl] at hs; simp [custHdr] at hs
  | cons i bs =>
    rw [hl] at hs
    simp only [custHdr] at hs
    by_cases hi : i = 0
    · subst hi
      simp only [ite_true] at hs
      cases hu : u32 bs with
      | none => simp [hu] at hs
      | some v =>
        obtain ⟨size', r⟩ := v
        simp only [hu] at hs
        cases hnm : name r with
        | none => simp [hnm] at hs
        | some w =>
          obtain ⟨nm, r1⟩ := w
          simp only [hnm, Option.some.injEq, Prod.mk.injEq] at hs
          obtain ⟨⟨rfl, hused⟩, rfl⟩ := hs
          have hdrop := dropN_sl F m b (F.sl b F.len []) hmb hbl'
          have e : b - m = size' - used := by omega
          rw [e] at hdrop
          simp [sections, hu, customSection, hnm, hused, hle', hdrop, hnext]
    · simp [hi] at hs

/-! ### functions -/

theorem zipFuncs_append : ∀ {t1 t2 : List Nat} {c1 c2 : List (List ValType × Instrs)} {f1 f2 : List Func},
    zipFuncs t1 c1 = some f1 → zipFuncs t2 c2 = some f2 →
    zipFuncs (t1 ++ t2) (c1 ++ c2) = some (f1 ++ f2) := by
  intro t1
  induction t1 with
  | nil =>
    intro t2 c1 c2 f1 f2 h1 h2
    cases c1 with
    | nil => simp [zipFuncs] at h1; subst h1; simpa using h2
    | cons c cs => simp [zipFuncs] at h1
  | cons t ts ih =>
    intro t2 c1 c2 f1 f2 h1 h2
    cases c1 with
    | nil => simp [zipFuncs] at h1
    | cons c cs =>
      obtain ⟨ls, b⟩ := c
      simp only [zipFuncs] at h1
      cases hz : zipFuncs ts cs with
      | none => simp [hz] at h1
      | some fs =>
        simp only [hz, Option.some.injEq] at h1
        subst h1
        simp [zipFuncs, ih hz h2]

end Decode

/-- The decode certificate of a module, from the certificate of its sections. -/
theorem decode_of {F : Decode.File} {raw : Decode.Raw} {fs : List Func}
    (hl : Nat.ble 8 F.len = true)
    (hm : F.slx 0 8 [] = [0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00])
    (hs : Decode.sections 1000000 0 (F.sl 8 F.len []) {} = some raw)
    (hz : Decode.zipFuncs raw.funcTys raw.codes = some fs)
    (hd : Decode.dataCountOk raw.dataCount raw.datas.length = true) :
    decode F.bytes =
      some { types := raw.types, imports := raw.imports, funcs := fs, tables := raw.tables,
             mems := raw.mems, globals := raw.globals, exports := raw.exports,
             start := raw.start, elems := raw.elems, datas := raw.datas,
             dataCount := raw.dataCount } := by
  have h8 : 8 ≤ F.len := Nat.le_of_ble_eq_true hl
  have hb : F.bytes = 0x00 :: 0x61 :: 0x73 :: 0x6D :: 0x01 :: 0x00 :: 0x00 :: 0x00 :: F.sl 8 F.len [] := by
    rw [Decode.File.bytes_eq_sl, Decode.File.sl_split F 0 8 F.len [] (Nat.zero_le 8) h8, Decode.File.sl_app,
      ← Decode.File.slx_eq F 0 8 [] (Nat.zero_le 8) h8, hm]
    rfl
  rw [hb]
  simp [decode, hs, hz, hd]

end Wasm2Lean
