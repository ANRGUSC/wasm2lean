/-
  Wasm2Lean.Cert — lemmas that certificates are assembled from.

  Nothing here is trusted: every statement is proved from the definitions in
  `Semantics` and `Decode` and checked by the kernel.  The lifter uses them to
  split one large certificate into many small ones:

  * `loopK_succ`, `invoke_succ`: one unfolding step of the interpreter, stated as
    equations so that a certificate can take the step without the kernel choosing
    what to unfold;
  * `Decode.Chunk` and the lemmas below it: the decode certificate of a module is
    composed from one certificate per function body and per section, and byte
    strings that are only skipped or copied (data segments, custom sections) are
    never unpacked by the kernel.
-/
import Wasm2Lean.Semantics
import Wasm2Lean.Decode
namespace Wasm2Lean

theorem loopK_succ {α : Type} (body : Config → (Res → α) → α) (np nr : Nat) (below : List Value)
    (k : Res → α) (f : Nat) (c : Config) :
    loopK body np nr below k (f + 1) c =
      body c (loopStepK (loopK body np nr below k f) np nr below k) := rfl

theorem loopK_zero {α : Type} (body : Config → (Res → α) → α) (np nr : Nat) (below : List Value)
    (k : Res → α) (c : Config) : loopK body np nr below k 0 c = k .oof := rfl

/-- Entering a defined function: one step of `invoke`. -/
theorem invoke_succ (host : Host) (fuel : Nat) (m : Module) (f : Nat) (args : List Value) (st : Store)
    (fn : Func) (hi : decide (f < m.nImportedFuncs) = false)
    (hf : m.funcs[f - m.nImportedFuncs]? = some fn) :
    invoke host (fuel + 1) m f args st =
      execK fn.body (mkEnv m host fuel) ⟨[], args ++ fn.locals.map ValType.zero, st⟩
        (finishK (m.nResults fn.type)) := by
  have h : ¬ f < m.nImportedFuncs := by simpa using hi
  simp only [invoke, h, ite_false, hf, mkEnv]

theorem invoke_zero (host : Host) (m : Module) (f : Nat) (args : List Value) (st : Store) :
    invoke host 0 m f args st = .oof := rfl

namespace Decode

/-! ### byte chunks -/

/-- `c` puts exactly `n` bytes in front of its argument. -/
def Chunk (c : List Nat → List Nat) (n : Nat) : Prop :=
  ∃ l : List Nat, l.length = n ∧ ∀ rest, c rest = l ++ rest

theorem Chunk.id : Chunk (fun r => r) 0 := ⟨[], rfl, fun _ => rfl⟩

theorem unpackBytes_eq (n x : Nat) (rest : List Nat) :
    unpackBytes n x rest = unpackBytes n x [] ++ rest := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp only [unpackBytes, List.cons_append]; rw [ih]

theorem unpackBytes_length (n x : Nat) : (unpackBytes n x []).length = n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp only [unpackBytes, List.length_cons, ih]

theorem Chunk.unpack (n x : Nat) : Chunk (unpackBytes n x) n :=
  ⟨unpackBytes n x [], unpackBytes_length n x, unpackBytes_eq n x⟩

theorem Chunk.cons (b : Nat) {c : List Nat → List Nat} {n : Nat} (h : Chunk c n) :
    Chunk (fun r => b :: c r) (n + 1) := by
  obtain ⟨l, hl, hc⟩ := h
  exact ⟨b :: l, by simp [hl], fun rest => by simp [hc]⟩

theorem Chunk.comp {c1 c2 : List Nat → List Nat} {n1 n2 : Nat} (h1 : Chunk c1 n1) (h2 : Chunk c2 n2) :
    Chunk (fun r => c1 (c2 r)) (n1 + n2) := by
  obtain ⟨l1, hl1, hc1⟩ := h1
  obtain ⟨l2, hl2, hc2⟩ := h2
  exact ⟨l1 ++ l2, by simp [hl1, hl2], fun rest => by simp [hc1, hc2]⟩

theorem Chunk.length_nil {c : List Nat → List Nat} {n : Nat} (h : Chunk c n) : (c []).length = n := by
  obtain ⟨l, hl, hc⟩ := h
  rw [hc []]; simp [hl]

/-- Several numeric literals of `n` bytes each, in order (long byte strings: data
    segments, custom sections). -/
def unpackAll (n : Nat) : List Nat → List Nat → List Nat
  | [], rest => rest
  | x :: xs, rest => unpackBytes n x (unpackAll n xs rest)

theorem Chunk.unpackAll (n : Nat) (xs : List Nat) : Chunk (unpackAll n xs) (n * xs.length) := by
  induction xs with
  | nil => exact ⟨[], by simp, fun _ => rfl⟩
  | cons x xs ih =>
    have h := Chunk.comp (Chunk.unpack n x) ih
    have e : n + n * xs.length = n * (x :: xs).length := by
      simp [Nat.mul_succ, Nat.add_comm]
    rw [e] at h
    exact h

theorem takeN_append (l rest : List Nat) : takeN l.length (l ++ rest) = some (l, rest) := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [takeN, ih]

theorem dropN_append (l rest : List Nat) : dropN l.length (l ++ rest) = some rest := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [dropN, ih]

/-- Taking a whole chunk: the kernel does not look at the bytes. -/
theorem takeN_chunk {c : List Nat → List Nat} {n : Nat} (h : Chunk c n) (rest : List Nat) :
    takeN n (c rest) = some (c [], rest) := by
  obtain ⟨l, hl, hc⟩ := h
  subst hl
  rw [hc rest, hc [], List.append_nil]
  exact takeN_append l rest

theorem dropN_chunk {c : List Nat → List Nat} {n : Nat} (h : Chunk c n) (rest : List Nat) :
    dropN n (c rest) = some rest := by
  obtain ⟨l, hl, hc⟩ := h
  subst hl
  rw [hc rest]
  exact dropN_append l rest

/-- Equality test the kernel runs in constant stack: used to show that the byte list
    assembled from the pieces of the certificate is the file, written as one literal. -/
def bytesEq : List Nat → List Nat → Bool
  | [], [] => true
  | a :: as, b :: bs => if a = b then bytesEq as bs else false
  | _, _ => false

theorem bytesEq_sound : ∀ {l1 l2 : List Nat}, bytesEq l1 l2 = true → l1 = l2 := by
  intro l1
  induction l1 with
  | nil => intro l2 h; cases l2 with
    | nil => rfl
    | cons b bs => simp [bytesEq] at h
  | cons a as ih => intro l2 h; cases l2 with
    | nil => simp [bytesEq] at h
    | cons b bs =>
      simp only [bytesEq] at h
      by_cases hab : a = b
      · subst hab; simp only [ite_true] at h; rw [ih h]
      · simp [hab] at h

/-! ### what a parser reads from a chunk -/

/-- `B` is a chunk of `n` bytes, and parser `p` reads `x` from it whatever follows. -/
def Reads {α : Type} (p : List Nat → P α) (B : List Nat → List Nat) (n : Nat) (x : α) : Prop :=
  Chunk B n ∧ ∀ rest, p (B rest) = some (x, rest)

/-- A fact the kernel checks by running the parser on a literal chunk. -/
theorem Reads.unpack {α : Type} {p : List Nat → P α} {n x : Nat} {v : α}
    (h : ∀ rest, p (unpackBytes n x rest) = some (v, rest)) : Reads p (unpackBytes n x) n v :=
  ⟨Chunk.unpack n x, h⟩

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

theorem Reads.vecN_nil {α : Type} (p : List Nat → P α) : Reads (vecN p 0) (fun r => r) 0 [] :=
  ⟨Chunk.id, fun _ => rfl⟩

theorem Reads.vecN_one {α : Type} {p : List Nat → P α} {B : List Nat → List Nat} {n : Nat} {x : α}
    (h : Reads p B n x) : Reads (vecN p 1) B n [x] :=
  ⟨h.1, fun rest => by simp only [vecN, h.2 rest]⟩

theorem Reads.vecN_cons {α : Type} {p : List Nat → P α} {B B' : List Nat → List Nat} {n n' k : Nat}
    {x : α} {xs : List α} (h1 : Reads p B n x) (h2 : Reads (vecN p k) B' n' xs) :
    Reads (vecN p (k + 1)) (fun r => B (B' r)) (n + n') (x :: xs) :=
  ⟨Chunk.comp h1.1 h2.1, fun rest => by simp only [vecN, h1.2 (B' rest), h2.2 rest]⟩

theorem Reads.vecN_append {α : Type} {p : List Nat → P α} {B B' : List Nat → List Nat} {n n' k k' : Nat}
    {xs ys : List α} (h1 : Reads (vecN p k) B n xs) (h2 : Reads (vecN p k') B' n' ys) :
    Reads (vecN p (k + k')) (fun r => B (B' r)) (n + n') (xs ++ ys) :=
  ⟨Chunk.comp h1.1 h2.1, fun rest => vecN_add (h1.2 (B' rest)) (h2.2 rest)⟩

theorem Reads.vec {α : Type} {p : List Nat → P α} {U B : List Nat → List Nat} {nu n k : Nat}
    {xs : List α} (hu : Reads u32 U nu k) (hv : Reads (vecN p k) B n xs) :
    Reads (vec p) (fun r => U (B r)) (nu + n) xs :=
  ⟨Chunk.comp hu.1 hv.1, fun rest => by simp only [Decode.vec, hu.2 (B rest), hv.2 rest]⟩

theorem Reads.bytesVec {U C : List Nat → List Nat} {nu n : Nat} (hu : Reads u32 U nu n) (hc : Chunk C n) :
    Reads bytesVec (fun r => U (C r)) (nu + n) (C []) :=
  ⟨Chunk.comp hu.1 hc, fun rest => by simp only [Decode.bytesVec, hu.2 (C rest), takeN_chunk hc rest]⟩

/-- A parser applied to exactly its chunk (a section body). -/
theorem Reads.whole {α : Type} {p : List Nat → P α} {B : List Nat → List Nat} {n : Nat} {x : α}
    (h : Reads p B n x) : whole p (B []) = some x := by
  simp only [Decode.whole, h.2 []]

/-! ### instruction sequences -/

/-- `is` in front of `c` -/
def prepend : List Instr → Instrs → Instrs
  | [], c => c
  | i :: is, c => .cons i (prepend is c)

/-- exactly `n` instructions, none of them structured -/
def plains (dc : Bool) : Nat → List Nat → P (List Instr)
  | 0, bs => some ([], bs)
  | _+1, [] => none
  | n+1, op :: bs =>
    if op = 0x0B ∨ op = 0x05 ∨ op = 0x02 ∨ op = 0x03 ∨ op = 0x04 then none
    else match decPlain dc op bs with
      | some (i, r) => (match plains dc n r with | some (is, r') => some (i :: is, r') | none => none)
      | none => none

theorem instrs_plains {dc : Bool} : ∀ {n f : Nat} {bs r r' : List Nat} {is : List Instr} {code : Instrs} {t : Nat},
    plains dc n bs = some (is, r) → instrs dc f r = some (code, t, r') →
    instrs dc (f + n) bs = some (prepend is code, t, r') := by
  intro n
  induction n with
  | zero =>
    intro f bs r r' is code t h1 h2
    simp only [plains, Option.some.injEq, Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    simpa [prepend] using h2
  | succ n ih =>
    intro f bs r r' is code t h1 h2
    cases bs with
    | nil => simp [plains] at h1
    | cons op bs =>
      simp only [plains] at h1
      by_cases hop : op = 0x0B ∨ op = 0x05 ∨ op = 0x02 ∨ op = 0x03 ∨ op = 0x04
      · simp [hop] at h1
      · simp only [hop, ite_false] at h1
        cases hd : decPlain dc op bs with
        | none => simp [hd] at h1
        | some ir =>
          obtain ⟨i, r1⟩ := ir
          simp only [hd] at h1
          cases hp : plains dc n r1 with
          | none => simp [hp] at h1
          | some isr =>
            obtain ⟨is', r2⟩ := isr
            simp only [hp, Option.some.injEq, Prod.mk.injEq] at h1
            obtain ⟨rfl, rfl⟩ := h1
            have e : f + (n + 1) = (f + n) + 1 := by omega
            have h3 := ih hp h2
            have h0 : ¬ op = 0x0B := fun h => hop (Or.inl h)
            have h5 : ¬ op = 0x05 := fun h => hop (Or.inr (Or.inl h))
            have h23 : ¬ (op = 0x02 ∨ op = 0x03) := fun h =>
              h.elim (fun h => hop (Or.inr (Or.inr (Or.inl h)))) (fun h => hop (Or.inr (Or.inr (Or.inr (Or.inl h)))))
            have h4 : ¬ op = 0x04 := fun h => hop (Or.inr (Or.inr (Or.inr (Or.inr h))))
            rw [e]
            simp only [instrs, h0, h5, h23, h4, ite_false, stepPlain, hd, h3, prepend]

/-- With at least `c` fuel the instruction decoder reads `code` and the terminator `t`
    from the `len` bytes of `X`, whatever follows them. -/
def Parses (dc : Bool) (c : Nat) (X : List Nat → List Nat) (len : Nat) (code : Instrs) (t : Nat) : Prop :=
  Chunk X len ∧ ∀ f rest, c ≤ f → instrs dc f (X rest) = some (code, t, rest)

theorem Parses.end_ (dc : Bool) : Parses dc 1 (fun r => 0x0B :: r) 1 .nil 0x0B :=
  ⟨Chunk.cons 0x0B Chunk.id, fun f rest h => by
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    simp [instrs]⟩

theorem Parses.else_ (dc : Bool) : Parses dc 1 (fun r => 0x05 :: r) 1 .nil 0x05 :=
  ⟨Chunk.cons 0x05 Chunk.id, fun f rest h => by
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    simp [instrs]⟩

theorem Parses.plains {dc : Bool} {k n x c len t : Nat} {is : List Instr} {X : List Nat → List Nat}
    {code : Instrs} (h : Reads (Decode.plains dc k) (unpackBytes n x) n is) (h2 : Parses dc c X len code t) :
    Parses dc (c + k) (fun r => unpackBytes n x (X r)) (n + len) (prepend is code) t :=
  ⟨Chunk.comp h.1 h2.1, fun f rest hf => by
    obtain ⟨g, rfl⟩ : ∃ g, f = g + k := ⟨f - k, by omega⟩
    exact instrs_plains (h.2 (X rest)) (h2.2 g rest (by omega))⟩

theorem Parses.block {dc : Bool} {BT B1 X : List Nat → List Nat} {nbt l1 l2 c1 c2 t : Nat}
    {bt : BlockType} {body rest : Instrs} (hb : Reads blockType BT nbt bt)
    (h1 : Parses dc c1 B1 l1 body 0x0B) (h2 : Parses dc c2 X l2 rest t) :
    Parses dc (max c1 c2 + 1) (fun r => 0x02 :: BT (B1 (X r))) (nbt + (l1 + l2) + 1)
      (.cons (.block bt body) rest) t :=
  ⟨Chunk.cons 0x02 (Chunk.comp hb.1 (Chunk.comp h1.1 h2.1)), fun f r hf => by
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    have hg1 : c1 ≤ g := by have := Nat.le_max_left c1 c2; omega
    have hg2 : c2 ≤ g := by have := Nat.le_max_right c1 c2; omega
    simp [instrs, stepBlock, hb.2 (B1 (X r)), h1.2 g (X r) hg1, h2.2 g r hg2]⟩

theorem Parses.loop {dc : Bool} {BT B1 X : List Nat → List Nat} {nbt l1 l2 c1 c2 t : Nat}
    {bt : BlockType} {body rest : Instrs} (hb : Reads blockType BT nbt bt)
    (h1 : Parses dc c1 B1 l1 body 0x0B) (h2 : Parses dc c2 X l2 rest t) :
    Parses dc (max c1 c2 + 1) (fun r => 0x03 :: BT (B1 (X r))) (nbt + (l1 + l2) + 1)
      (.cons (.loop bt body) rest) t :=
  ⟨Chunk.cons 0x03 (Chunk.comp hb.1 (Chunk.comp h1.1 h2.1)), fun f r hf => by
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    have hg1 : c1 ≤ g := by have := Nat.le_max_left c1 c2; omega
    have hg2 : c2 ≤ g := by have := Nat.le_max_right c1 c2; omega
    simp [instrs, stepBlock, hb.2 (B1 (X r)), h1.2 g (X r) hg1, h2.2 g r hg2]⟩

/-- `if` without `else` -/
theorem Parses.ite {dc : Bool} {BT B1 X : List Nat → List Nat} {nbt l1 l2 c1 c2 t : Nat}
    {bt : BlockType} {thn rest : Instrs} (hb : Reads blockType BT nbt bt)
    (h1 : Parses dc c1 B1 l1 thn 0x0B) (h2 : Parses dc c2 X l2 rest t) :
    Parses dc (max c1 c2 + 1) (fun r => 0x04 :: BT (B1 (X r))) (nbt + (l1 + l2) + 1)
      (.cons (.ite bt thn .nil) rest) t :=
  ⟨Chunk.cons 0x04 (Chunk.comp hb.1 (Chunk.comp h1.1 h2.1)), fun f r hf => by
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    have hg1 : c1 ≤ g := by have := Nat.le_max_left c1 c2; omega
    have hg2 : c2 ≤ g := by have := Nat.le_max_right c1 c2; omega
    simp [instrs, stepIf, hb.2 (B1 (X r)), h1.2 g (X r) hg1, h2.2 g r hg2]⟩

/-- `if` with `else` -/
theorem Parses.ite_else {dc : Bool} {BT B1 B2 X : List Nat → List Nat} {nbt l1 l2 l3 c1 c2 c3 t : Nat}
    {bt : BlockType} {thn els rest : Instrs} (hb : Reads blockType BT nbt bt)
    (h1 : Parses dc c1 B1 l1 thn 0x05) (h2 : Parses dc c2 B2 l2 els 0x0B)
    (h3 : Parses dc c3 X l3 rest t) :
    Parses dc (max c1 (max c2 c3) + 1) (fun r => 0x04 :: BT (B1 (B2 (X r)))) (nbt + (l1 + (l2 + l3)) + 1)
      (.cons (.ite bt thn els) rest) t :=
  ⟨Chunk.cons 0x04 (Chunk.comp hb.1 (Chunk.comp h1.1 (Chunk.comp h2.1 h3.1))), fun f r hf => by
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    have hg1 : c1 ≤ g := by have := Nat.le_max_left c1 (max c2 c3); omega
    have hg23 : max c2 c3 ≤ g := by have := Nat.le_max_right c1 (max c2 c3); omega
    have hg2 : c2 ≤ g := by have := Nat.le_max_left c2 c3; omega
    have hg3 : c3 ≤ g := by have := Nat.le_max_right c2 c3; omega
    simp [instrs, stepIf, hb.2 (B1 (B2 (X r))), h1.2 g (B2 (X r)) hg1, h2.2 g (X r) hg2, h3.2 g r hg3]⟩

/-- the one-byte block types -/
theorem Reads.bt_empty : Reads blockType (unpackBytes 1 0x40) 1 .empty := Reads.unpack fun _ => rfl
theorem Reads.bt_i32 : Reads blockType (unpackBytes 1 0x7F) 1 (.val .i32) := Reads.unpack fun _ => rfl
theorem Reads.bt_i64 : Reads blockType (unpackBytes 1 0x7E) 1 (.val .i64) := Reads.unpack fun _ => rfl
theorem Reads.bt_f32 : Reads blockType (unpackBytes 1 0x7D) 1 (.val .f32) := Reads.unpack fun _ => rfl
theorem Reads.bt_f64 : Reads blockType (unpackBytes 1 0x7C) 1 (.val .f64) := Reads.unpack fun _ => rfl

/-- A constant expression or function body read to its `end`. -/
theorem Reads.expr {dc : Bool} {c len : Nat} {X : List Nat → List Nat} {code : Instrs}
    (h : Parses dc c X len code 0x0B) (hc : Nat.ble c (len + 1) = true) :
    ∀ rest, rest = [] → Decode.expr dc (X rest) = some (code, rest) := by
  intro rest hr
  subst hr
  have hc' : c ≤ (X []).length + 1 := by
    rw [Chunk.length_nil h.1]; exact Nat.le_of_ble_eq_true hc
  simp [Decode.expr, h.2 _ [] hc']

/-! ### code entries -/

theorem Reads.code {dc : Bool} {ns xs nl xl size c len : Nat} {ls : List (Nat × ValType)}
    {X : List Nat → List Nat} {body : Instrs}
    (hu : Reads u32 (unpackBytes ns xs) ns size)
    (hl : Reads (Decode.vec localDecl) (unpackBytes nl xl) nl ls)
    (hp : Parses dc c X len body 0x0B)
    (hsz : Nat.beq (nl + len) size = true)
    (hlim : Nat.ble (localCount ls) maxLocals = true)
    (hfuel : Nat.ble c (len + 1) = true) :
    Reads (Decode.code dc) (fun r => unpackBytes ns xs (unpackBytes nl xl (X r))) (ns + (nl + len))
      (expandLocals ls, body) :=
  ⟨Chunk.comp hu.1 (Chunk.comp hl.1 hp.1), fun rest => by
    have hsz' : nl + len = size := Nat.eq_of_beq_eq_true hsz
    have hch : Chunk (fun r => unpackBytes nl xl (X r)) size := hsz' ▸ Chunk.comp hl.1 hp.1
    have hlim' : localCount ls ≤ maxLocals := Nat.le_of_ble_eq_true hlim
    have he := Reads.expr hp hfuel [] rfl
    simp only [Decode.code, hu.2 _, takeN_chunk hch rest, hl.2 (X []), hlim', ite_true, he]⟩

/-! ### data and element segments -/

theorem Reads.data_active0 {FL E BV : List Nat → List Nat} {nf ne nb c : Nat} {off : Instrs} {b : List Nat}
    (hf : Reads u32 FL nf 0) (he : Parses true c E ne off 0x0B) (hc : Nat.ble c (ne + 1) = true)
    (hb : Reads Decode.bytesVec BV nb b) :
    Reads Decode.data (fun r => FL (E (BV r))) (nf + (ne + nb)) ⟨.active 0 off, b⟩ :=
  ⟨Chunk.comp hf.1 (Chunk.comp he.1 hb.1), fun rest => by
    have hlen : (E (BV rest)).length + 1 ≥ c := by
      obtain ⟨l, hl, hE⟩ := he.1
      rw [hE (BV rest)]
      have := Nat.le_of_ble_eq_true hc
      simp only [List.length_append]; omega
    simp [Decode.data, hf.2 _, Decode.expr, he.2 _ (BV rest) hlen, hb.2 rest]⟩

theorem Reads.data_passive {FL BV : List Nat → List Nat} {nf nb : Nat} {b : List Nat}
    (hf : Reads u32 FL nf 1) (hb : Reads Decode.bytesVec BV nb b) :
    Reads Decode.data (fun r => FL (BV r)) (nf + nb) ⟨.passive, b⟩ :=
  ⟨Chunk.comp hf.1 hb.1, fun rest => by simp [Decode.data, hf.2 _, hb.2 rest]⟩

theorem Reads.data_active {FL MI E BV : List Nat → List Nat} {nf nm ne nb c mi : Nat} {off : Instrs}
    {b : List Nat} (hf : Reads u32 FL nf 2) (hm : Reads u32 MI nm mi)
    (he : Parses true c E ne off 0x0B) (hc : Nat.ble c (ne + 1) = true)
    (hb : Reads Decode.bytesVec BV nb b) :
    Reads Decode.data (fun r => FL (MI (E (BV r)))) (nf + (nm + (ne + nb))) ⟨.active mi off, b⟩ :=
  ⟨Chunk.comp hf.1 (Chunk.comp hm.1 (Chunk.comp he.1 hb.1)), fun rest => by
    have hlen : (E (BV rest)).length + 1 ≥ c := by
      obtain ⟨l, hl, hE⟩ := he.1
      rw [hE (BV rest)]
      have := Nat.le_of_ble_eq_true hc
      simp only [List.length_append]; omega
    simp [Decode.data, hf.2 _, hm.2 _, Decode.expr, he.2 _ (BV rest) hlen, hb.2 rest]⟩

/-- element segment of the common form: flag 0, constant offset, function indices -/
theorem Reads.elem0 {FL E V : List Nat → List Nat} {nf ne nv c : Nat} {off : Instrs}
    {fs : List (Option Nat)} (hf : Reads u32 FL nf 0) (he : Parses true c E ne off 0x0B)
    (hc : Nat.ble c (ne + 1) = true) (hv : Reads (Decode.vec funcIdxOpt) V nv fs) :
    Reads Decode.elem (fun r => FL (E (V r))) (nf + (ne + nv)) ⟨.active 0 off, fs⟩ :=
  ⟨Chunk.comp hf.1 (Chunk.comp he.1 hv.1), fun rest => by
    have hlen : (E (V rest)).length + 1 ≥ c := by
      obtain ⟨l, hl, hE⟩ := he.1
      rw [hE (V rest)]
      have := Nat.le_of_ble_eq_true hc
      simp only [List.length_append]; omega
    simp [Decode.elem, hf.2 _, Decode.expr, he.2 _ (V rest) hlen, hv.2 rest]⟩

/-! ### sections -/

theorem sectionBody_types {B : List Nat → List Nat} {n : Nat} {xs : List FuncType} {raw : Raw}
    (h : Reads (vec funcType) B n xs) : sectionBody 1 (B []) raw = some { raw with types := xs } := by
  simp [sectionBody, h.whole]

theorem sectionBody_imports {B : List Nat → List Nat} {n : Nat} {xs : List Import} {raw : Raw}
    (h : Reads (vec «import») B n xs) : sectionBody 2 (B []) raw = some { raw with imports := xs } := by
  simp [sectionBody, h.whole]

theorem sectionBody_funcTys {B : List Nat → List Nat} {n : Nat} {xs : List Nat} {raw : Raw}
    (h : Reads (vec u32) B n xs) : sectionBody 3 (B []) raw = some { raw with funcTys := xs } := by
  simp [sectionBody, h.whole]

theorem sectionBody_tables {B : List Nat → List Nat} {n : Nat} {xs : List Table} {raw : Raw}
    (h : Reads (vec table) B n xs) : sectionBody 4 (B []) raw = some { raw with tables := xs } := by
  simp [sectionBody, h.whole]

theorem sectionBody_mems {B : List Nat → List Nat} {n : Nat} {xs : List Limits} {raw : Raw}
    (h : Reads (vec limits) B n xs) : sectionBody 5 (B []) raw = some { raw with mems := xs } := by
  simp [sectionBody, h.whole]

theorem sectionBody_globals {B : List Nat → List Nat} {n : Nat} {xs : List Global} {raw : Raw}
    (h : Reads (vec global) B n xs) : sectionBody 6 (B []) raw = some { raw with globals := xs } := by
  simp [sectionBody, h.whole]

theorem sectionBody_exports {B : List Nat → List Nat} {n : Nat} {xs : List Export} {raw : Raw}
    (h : Reads (vec «export») B n xs) : sectionBody 7 (B []) raw = some { raw with exports := xs } := by
  simp [sectionBody, h.whole]

theorem sectionBody_start {B : List Nat → List Nat} {n x : Nat} {raw : Raw}
    (h : Reads u32 B n x) : sectionBody 8 (B []) raw = some { raw with start := some x } := by
  simp [sectionBody, h.whole]

theorem sectionBody_elems {B : List Nat → List Nat} {n : Nat} {xs : List Elem} {raw : Raw}
    (h : Reads (vec elem) B n xs) : sectionBody 9 (B []) raw = some { raw with elems := xs } := by
  simp [sectionBody, h.whole]

theorem sectionBody_codes {B : List Nat → List Nat} {n : Nat} {xs : List (List ValType × Instrs)}
    {raw : Raw} (dc : Bool) (hdc : raw.dataCount.isSome = dc) (h : Reads (vec (code dc)) B n xs) :
    sectionBody 10 (B []) raw = some { raw with codes := xs } := by
  subst hdc
  simp [sectionBody, h.whole]

theorem sectionBody_datas {B : List Nat → List Nat} {n : Nat} {xs : List Data} {raw : Raw}
    (h : Reads (vec data) B n xs) : sectionBody 11 (B []) raw = some { raw with datas := xs } := by
  simp [sectionBody, h.whole]

theorem sectionBody_dataCount {B : List Nat → List Nat} {n x : Nat} {raw : Raw}
    (h : Reads u32 B n x) : sectionBody 12 (B []) raw = some { raw with dataCount := some x } := by
  simp [sectionBody, h.whole]

theorem sections_nil (f prev : Nat) (raw : Raw) : sections (f + 1) prev [] raw = some raw := rfl

/-- One non-custom section; the bytes of its body are not looked at here. -/
theorem sections_sec {f prev id size nsz : Nat} {SZ B : List Nat → List Nat} {rest : List Nat}
    {raw raw' : Raw} {out : Option Raw} (h0 : Nat.beq id 0 = false)
    (hr : Nat.blt prev (sectionRank id) = true) (hu : Reads u32 SZ nsz size) (hc : Chunk B size)
    (hb : sectionBody id (B []) raw = some raw')
    (hn : sections f (sectionRank id) rest raw' = out) :
    sections (f + 1) prev (id :: SZ (B rest)) raw = out := by
  have h0' : ¬ id = 0 := by
    intro h; subst h; simp at h0
  have hr' : prev < sectionRank id := Nat.le_of_ble_eq_true hr
  simp [sections, hu.2 _, h0', hr', takeN_chunk hc rest, hb, hn]

/-- One custom section: its name is read, its payload is skipped as a chunk. -/
theorem sections_custom {f prev size nsz nn used : Nat} {SZ NM PAY : List Nat → List Nat}
    {nm rest : List Nat} {raw : Raw} {out : Option Raw} (hu : Reads u32 SZ nsz size)
    (hn : Reads name NM nn nm) (hl : ∀ r, lebSize 5 (NM r) + nm.length = used)
    (hle : Nat.ble used size = true) (hp : Chunk PAY (size - used))
    (hnext : sections f prev rest raw = out) :
    sections (f + 1) prev (0 :: SZ (NM (PAY rest))) raw = out := by
  have hle' : used ≤ size := Nat.le_of_ble_eq_true hle
  simp [sections, hu.2 _, customSection, hn.2 _, hl _, hle', dropN_chunk hp rest, hnext]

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
theorem decode_of {rest : List Nat} {raw : Decode.Raw} {fs : List Func}
    (hs : Decode.sections 1000000 0 rest {} = some raw)
    (hz : Decode.zipFuncs raw.funcTys raw.codes = some fs)
    (hd : Decode.dataCountOk raw.dataCount raw.datas.length = true) :
    decode (0x00 :: 0x61 :: 0x73 :: 0x6D :: 0x01 :: 0x00 :: 0x00 :: 0x00 :: rest) =
      some { types := raw.types, imports := raw.imports, funcs := fs, tables := raw.tables,
             mems := raw.mems, globals := raw.globals, exports := raw.exports,
             start := raw.start, elems := raw.elems, datas := raw.datas,
             dataCount := raw.dataCount } := by
  simp [decode, hs, hz, hd]

end Wasm2Lean
