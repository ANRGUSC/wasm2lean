/-
  Wasm2Lean.Sim.Term — symbolic values of the simulation checker.

  A term has one shape: a head, a number and at most three arguments. Its meaning `eval` is a
  total function of the values of its variables, so every simplification is an unconditional
  equation. The simplifying constructors (`mk…`) are what the checker runs in the kernel. Each
  comes with the theorem that it does not change the meaning. Nothing here is trusted.
-/
import Wasm2Lean.Sim.Machine
import Wasm2Lean.MemLemmas
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace Wasm2Lean
namespace Sim

variable {σ : Type}

abbrev wb : Width → Nat | .w32 => 32 | .w64 => 64
abbrev wty : Width → ValType | .w32 => .i32 | .w64 => .i64

inductive Hd
  | nil | con (w : Width) | cf32 | cf64
  | var (t : ValType) | vmem | vworld
  | sum (w : Width) | bin (w : Width) (op : IBinOp) | rel (w : Width) (op : IRelOp) | not
  | un (w : Width) (op : IUnOp) | cvt (op : CvtOp) | sel | f1 (o : FOp) | f2 (o : FOp) | fdom (o : FOp)
  | ovf (w : Width)
  | ld (op : LoadOp) | inb | inbn | sto (op : StoreOp) | fill | copy | msz | grok | grow
  | cons | pair | call | host | rval (t : ValType) | rmem | rglob (t : ValType) | rworld
  | as (t : ValType) | asm | ov | os | top
  deriving DecidableEq

/-- a number for ordering heads; only the canonical order of sums and operands depends on it -/
def Hd.rank : Hd → Nat
  | .nil => 0 | .con _ => 1 | .cf32 => 2 | .cf64 => 3 | .var _ => 4 | .vmem => 5 | .vworld => 6
  | .sum _ => 7 | .bin _ op => 100 + op.ctorIdx | .rel _ op => 120 + op.ctorIdx | .not => 8
  | .un _ op => 140 + op.ctorIdx | .cvt op => 150 + op.ctorIdx | .sel => 9 | .f1 _ => 10 | .f2 _ => 11
  | .fdom _ => 12 | .ovf _ => 13 | .ld op => 160 + op.ctorIdx | .inb => 14 | .inbn => 15
  | .sto op => 180 + op.ctorIdx | .fill => 16 | .copy => 17 | .msz => 18 | .grok => 19 | .grow => 20
  | .cons => 21 | .pair => 22 | .call => 23 | .host => 24 | .rval _ => 25 | .rmem => 26 | .rglob _ => 27 | .rworld => 28
  | .as _ => 29 | .asm => 30 | .ov => 31 | .os => 33 | .top => 34

inductive Tm
  | leaf (h : Hd) (n : Nat)
  | node (h : Hd) (n : Nat) (a b c : Tm)

namespace Tm
abbrev nil : Tm := .leaf .nil 0

def beq : Tm → Tm → Bool
  | .leaf h n, .leaf h' n' => Nat.beq n n' && decide (h = h')
  | .node h n a b c, .node h' n' a' b' c' => Nat.beq n n' && decide (h = h') && beq a a' && beq b b' && beq c c'
  | _, _ => false

theorem eq_of_beq : ∀ {a b : Tm}, beq a b = true → a = b
  | .leaf h n, .leaf h' n', e => by
    simp only [beq, Bool.and_eq_true, decide_eq_true_eq] at e
    rw [Nat.eq_of_beq_eq_true e.1, e.2]
  | .node h n a b c, .node h' n' a' b' c', e => by
    simp only [beq, Bool.and_eq_true, decide_eq_true_eq] at e
    rw [Nat.eq_of_beq_eq_true e.1.1.1.1, e.1.1.1.2, eq_of_beq e.1.1.2, eq_of_beq e.1.2, eq_of_beq e.2]
  | .leaf _ _, .node _ _ _ _ _, e => by simp [beq] at e
  | .node _ _ _ _ _, .leaf _ _, e => by simp [beq] at e

/-- three-way comparison: 0 less, 1 equal, 2 greater -/
def cmpN (a b : Nat) : Nat := bif Nat.blt a b then 0 else bif Nat.beq a b then 1 else 2

def cmp : Tm → Tm → Nat
  | .leaf h n, .leaf h' n' =>
    match cmpN h.rank h'.rank with
    | 1 => cmpN n n'
    | r => r
  | .leaf _ _, .node _ _ _ _ _ => 0
  | .node _ _ _ _ _, .leaf _ _ => 2
  | .node h n a b c, .node h' n' a' b' c' =>
    match cmpN h.rank h'.rank with
    | 1 => match cmpN n n' with
      | 1 => match cmp a a' with
        | 1 => match cmp b b' with
          | 1 => cmp c c'
          | r => r
        | r => r
      | r => r
    | r => r
end Tm

/-- what a term can stand for -/
inductive D (σ : Type)
  | v (x : Value) | m (x : Mem) | w (x : World σ) | l (x : List Value) | r (x : FRes σ) | p (a b : D σ)

namespace D
def bv : (w : Width) → D σ → BitVec (wb w)
  | .w32, .v (.i32 x) => x
  | .w64, .v (.i64 x) => x
  | .w32, _ => 0#32
  | .w64, _ => 0#64
def ofBv : (w : Width) → BitVec (wb w) → D σ
  | .w32, x => .v (.i32 x)
  | .w64, x => .v (.i64 x)
@[simp] theorem bv_ofBv (w : Width) (x : BitVec (wb w)) : bv w (ofBv w x : D σ) = x := by cases w <;> rfl
def val : D σ → Value
  | .v x => x
  | _ => .i32 0#32
def mem : D σ → Mem
  | .m x => x
  | _ => ⟨ByteArray.empty, 0⟩
def list : D σ → List Value
  | .l x => x
  | _ => []
/-- a truth value, as the instructions leave it on the stack -/
def b (x : Bool) : D σ := .v (.i32 (I32.ofBool x))
@[simp] theorem bv_b (x : Bool) : bv .w32 (b x : D σ) = I32.ofBool x := rfl
end D

def tyOf : Value → ValType
  | .i32 _ => .i32 | .i64 _ => .i64 | .f32 _ => .f32 | .f64 _ => .f64
  | .v128 _ => .v128 | .funcref _ => .funcref | .externref _ => .externref

/-- `v` if it has type `t` -/
def coerce (t : ValType) (v : Value) : Value := if tyOf v = t then v else t.zero
theorem tyOf_coerce (t : ValType) (v : Value) : tyOf (coerce t v) = t := by
  unfold coerce; split
  · assumption
  · cases t <;> rfl
theorem coerce_of (t : ValType) (v : Value) (h : tyOf v = t) : coerce t v = v := if_pos h

def binT : (w : Width) → IBinOp → BitVec (wb w) → BitVec (wb w) → BitVec (wb w)
  | .w32, op, a, b => I32.binopK op a b id 0#32
  | .w64, op, a, b => I64.binopK op a b id 0#64
def relT : (w : Width) → IRelOp → BitVec (wb w) → BitVec (wb w) → Bool
  | .w32, op, a, b => I32.rel op a b
  | .w64, op, a, b => I64.rel op a b
def unT : (w : Width) → IUnOp → BitVec (wb w) → BitVec (wb w)
  | .w32, op, a => I32.unop op a
  | .w64, op, a => I64.unop op a
def ovfT : (w : Width) → BitVec (wb w) → BitVec (wb w) → Bool
  | .w32, a, b => I32.divSOvf a b
  | .w64, a, b => I64.divSOvf a b

def cvtT : CvtOp → D σ → Value
  | .wrapI64, a => .i32 ((a.bv .w64).setWidth 32)
  | .extendI32S, a => .i64 ((a.bv .w32).signExtend 64)
  | .extendI32U, a => .i64 ((a.bv .w32).setWidth 64)
  | .i32ReinterpretF32, .v (.f32 x) => .i32 x
  | .i32ReinterpretF32, _ => .i32 0#32
  | .i64ReinterpretF64, .v (.f64 x) => .i64 x
  | .i64ReinterpretF64, _ => .i64 0#64
  | .f32ReinterpretI32, a => .f32 (a.bv .w32)
  | .f64ReinterpretI64, a => .f64 (a.bv .w64)

def cvtTy : CvtOp → ValType
  | .wrapI64 => .i32 | .extendI32S => .i64 | .extendI32U => .i64 | .i32ReinterpretF32 => .i32
  | .i64ReinterpretF64 => .i64 | .f32ReinterpretI32 => .f32 | .f64ReinterpretI64 => .f64

theorem tyOf_cvtT (op : CvtOp) (a : D σ) : tyOf (cvtT op a) = cvtTy op := by
  cases op <;> (try rfl) <;> (cases a with
    | v x => cases x <;> rfl
    | _ => rfl)

/-- result type of a float instruction -/
def fTy : FOp → ValType
  | .rel _ _ => .i32
  | .un .w32 _ => .f32 | .un .w64 _ => .f64
  | .bin .w32 _ => .f32 | .bin .w64 _ => .f64
  | .trunc .w32 _ _ => .i32 | .trunc .w64 _ _ => .i64
  | .truncSat .w32 _ _ => .i32 | .truncSat .w64 _ _ => .i64
  | .convert .w32 _ _ => .f32 | .convert .w64 _ _ => .f64
  | .demote => .f32 | .promote => .f64

/-- the value a float instruction leaves -/
def fopT (nan : NanChoice) (o : FOp) (s : List Value) : Value :=
  coerce (fTy o) (fopK nan o s (fun s => s.headD (.i32 0#32)) (.i32 0#32) (.i32 0#32))

/-! ### memory, total -/

def lsz : LoadOp → Nat
  | .i32 => 4 | .i64 => 8 | .f32 => 4 | .f64 => 8 | .i32_8s => 1 | .i32_8u => 1 | .i32_16s => 2 | .i32_16u => 2
  | .i64_8s => 1 | .i64_8u => 1 | .i64_16s => 2 | .i64_16u => 2 | .i64_32s => 4 | .i64_32u => 4
def lty : LoadOp → ValType
  | .i32 => .i32 | .i64 => .i64 | .f32 => .f32 | .f64 => .f64 | .i32_8s => .i32 | .i32_8u => .i32
  | .i32_16s => .i32 | .i32_16u => .i32 | .i64_8s => .i64 | .i64_8u => .i64 | .i64_16s => .i64
  | .i64_16u => .i64 | .i64_32s => .i64 | .i64_32u => .i64
def ssz : StoreOp → Nat
  | .i32 => 4 | .i64 => 8 | .f32 => 4 | .f64 => 8 | .i32_8 => 1 | .i32_16 => 2 | .i64_8 => 1 | .i64_16 => 2 | .i64_32 => 4
def sty : StoreOp → ValType
  | .i32 => .i32 | .i64 => .i64 | .f32 => .f32 | .f64 => .f64 | .i32_8 => .i32 | .i32_16 => .i32
  | .i64_8 => .i64 | .i64_16 => .i64 | .i64_32 => .i64

/-- the value a load finds, whether or not the address is in range -/
def rd (op : LoadOp) (m : Mem) (ea : Nat) : Value :=
  match op with
  | .i32 => .i32 (m.read32 ea) | .i64 => .i64 (m.read64 ea) | .f32 => .f32 (m.read32 ea) | .f64 => .f64 (m.read64 ea)
  | .i32_8s => .i32 ((m.read8 ea).signExtend 32) | .i32_8u => .i32 ((m.read8 ea).setWidth 32)
  | .i32_16s => .i32 ((m.read16 ea).signExtend 32) | .i32_16u => .i32 ((m.read16 ea).setWidth 32)
  | .i64_8s => .i64 ((m.read8 ea).signExtend 64) | .i64_8u => .i64 ((m.read8 ea).setWidth 64)
  | .i64_16s => .i64 ((m.read16 ea).signExtend 64) | .i64_16u => .i64 ((m.read16 ea).setWidth 64)
  | .i64_32s => .i64 ((m.read32 ea).signExtend 64) | .i64_32u => .i64 ((m.read32 ea).setWidth 64)

theorem tyOf_rd (op : LoadOp) (m : Mem) (ea : Nat) : tyOf (rd op m ea) = lty op := by cases op <;> rfl

theorem loadK_rd {α : Type} (op : LoadOp) (m : Mem) (ea : Nat) (ok : Value → α) (trap : α) :
    loadK op m ea ok trap = if ea + lsz op ≤ m.size then ok (rd op m ea) else trap := by
  by_cases h : ea + lsz op ≤ m.size
  · rw [if_pos h]
    cases op <;> simp only [loadK, lsz, rd] at h ⊢ <;>
      first
        | rw [Mem.load8_eq_some h]; rfl
        | rw [Mem.load16_eq_some h]; rfl
        | rw [Mem.load32_eq_some h]; rfl
        | rw [Mem.load64_eq_some h]; rfl
  · rw [if_neg h]
    cases op <;> simp only [loadK, lsz, rd] at h ⊢ <;>
      first
        | rw [Mem.load8_eq_none (by omega)]; rfl
        | rw [Mem.load16_eq_none (by omega)]; rfl
        | rw [Mem.load32_eq_none (by omega)]; rfl
        | rw [Mem.load64_eq_none (by omega)]; rfl

/-- the memory a store leaves, whether or not the address is in range -/
def wr (op : StoreOp) (m : Mem) (ea : Nat) (v : Value) : Mem :=
  match op, v with
  | .i32, .i32 x => m.write32 ea x | .i64, .i64 x => m.write64 ea x
  | .f32, .f32 x => m.write32 ea x | .f64, .f64 x => m.write64 ea x
  | .i32_8, .i32 x => m.write8 ea (x.setWidth 8) | .i32_16, .i32 x => m.write16 ea (x.setWidth 16)
  | .i64_8, .i64 x => m.write8 ea (x.setWidth 8) | .i64_16, .i64 x => m.write16 ea (x.setWidth 16)
  | .i64_32, .i64 x => m.write32 ea (x.setWidth 32)
  | _, _ => m

theorem size_wr (op : StoreOp) (m : Mem) (ea : Nat) (v : Value) : (wr op m ea v).size = m.size := by
  cases op <;> cases v <;> simp [wr]
theorem pages_wr (op : StoreOp) (m : Mem) (ea : Nat) (v : Value) : (wr op m ea v).pages = m.pages := by
  cases op <;> cases v <;> simp [wr]
theorem maxPages_wr (op : StoreOp) (m : Mem) (ea : Nat) (v : Value) : (wr op m ea v).maxPages = m.maxPages := by
  cases op <;> cases v <;> simp [wr]

theorem storeK_wr {α : Type} (op : StoreOp) (m : Mem) (ea : Nat) (v : Value) (ok : Mem → α) (trap inv : α)
    (hv : tyOf v = sty op) :
    storeK op m ea v ok trap inv = if ea + ssz op ≤ m.size then ok (wr op m ea v) else trap := by
  by_cases h : ea + ssz op ≤ m.size
  · rw [if_pos h]
    cases op <;> cases v <;> simp only [tyOf, sty, reduceCtorEq] at hv <;> simp only [storeK, ssz, wr] at h ⊢ <;>
      first
        | rw [Mem.store8_eq_some h]; rfl
        | rw [Mem.store16_eq_some h]; rfl
        | rw [Mem.store32_eq_some h]; rfl
        | rw [Mem.store64_eq_some h]; rfl
  · rw [if_neg h]
    cases op <;> cases v <;> simp only [tyOf, sty, reduceCtorEq] at hv <;> simp only [storeK, ssz, wr] at h ⊢ <;>
      first
        | rw [Mem.store8_eq_none (by omega)]; rfl
        | rw [Mem.store16_eq_none (by omega)]; rfl
        | rw [Mem.store32_eq_none (by omega)]; rfl
        | rw [Mem.store64_eq_none (by omega)]; rfl

/-- a store changes nothing outside its range -/
theorem byte_wr (op : StoreOp) (m : Mem) (ea : Nat) (v : Value) (j : Nat) (h : j < ea ∨ ea + ssz op ≤ j) :
    (wr op m ea v).byte j = m.byte j := by
  cases op <;> cases v <;> simp only [wr, ssz] at h ⊢ <;>
    first
      | with_reducible exact rfl
      | with_reducible exact Mem.byte_write8_of_disjoint h
      | with_reducible exact Mem.byte_write16_of_disjoint h
      | with_reducible exact Mem.byte_write32_of_disjoint h
      | with_reducible exact Mem.byte_write64_of_disjoint h

/-- a load looks at nothing outside its range -/
theorem rd_congr (op : LoadOp) (m m' : Mem) (ea : Nat) (h : ∀ i, i < lsz op → m.byte (ea + i) = m'.byte (ea + i)) :
    rd op m ea = rd op m' ea := by
  cases op <;> simp only [rd, lsz] at h ⊢ <;>
    first
      | rw [Mem.read8_congr h]
      | rw [Mem.read16_congr h]
      | rw [Mem.read32_congr h]
      | rw [Mem.read64_congr h]

theorem rd_wr_disjoint (op : LoadOp) (sop : StoreOp) (m : Mem) (ea eb : Nat) (v : Value)
    (h : ea + lsz op ≤ eb ∨ eb + ssz sop ≤ ea) : rd op (wr sop m eb v) ea = rd op m ea :=
  rd_congr op _ _ _ fun i hi => byte_wr sop m eb v _ (by omega)

/-! ### a memory with other bytes in one range -/

/-- the bytes of `j` at `lo ≤ a < hi`, those of `m` elsewhere -/
def over (lo hi : Nat) (m j : Mem) : Mem :=
  ⟨⟨Array.ofFn (n := m.size) fun i => if lo ≤ i.val ∧ i.val < hi then j.byte i else m.byte i⟩, m.maxPages⟩

@[simp] theorem size_over (lo hi : Nat) (m j : Mem) : (over lo hi m j).size = m.size := by
  show (Array.ofFn _).size = _
  rw [Array.size_ofFn]
@[simp] theorem pages_over (lo hi : Nat) (m j : Mem) : (over lo hi m j).pages = m.pages := by
  show (over lo hi m j).size / _ = m.size / _
  rw [size_over]
@[simp] theorem maxPages_over (lo hi : Nat) (m j : Mem) : (over lo hi m j).maxPages = m.maxPages := rfl
theorem byte_over (lo hi : Nat) (m j : Mem) (a : Nat) (h : a < m.size) :
    (over lo hi m j).byte a = if lo ≤ a ∧ a < hi then j.byte a else m.byte a := by
  show ByteArray.get! _ a = _
  rw [Mem.ba_get!]
  simp only [over, Array.getElem?_ofFn, h, dite_true, Option.getD_some]
theorem byte_over_out (lo hi : Nat) (m j : Mem) (a : Nat) (h : a < lo ∨ hi ≤ a) : (over lo hi m j).byte a = m.byte a := by
  by_cases hs : a < m.size
  · rw [byte_over _ _ _ _ _ hs, if_neg (by omega)]
  · rw [Mem.byte_of_size_le (by rw [size_over]; omega), Mem.byte_of_size_le (by omega)]
theorem over_self (lo hi : Nat) (m : Mem) : over lo hi m m = m := by
  apply Mem.ext_of_bytes (size_over ..) rfl
  intro a h
  rw [size_over] at h
  rw [byte_over _ _ _ _ _ h]; split <;> rfl
theorem over_outside (lo hi : Nat) (m j : Mem) : Mem.EqOutside lo hi (over lo hi m j) m :=
  ⟨(size_over ..).symm, rfl, fun a h => (byte_over_out lo hi m j a h).symm⟩

/-- what a store writes does not depend on the memory -/
theorem byte_wr_in (op : StoreOp) (m m' : Mem) (ea : Nat) (v : Value) (hv : tyOf v = sty op) (h : ea + ssz op ≤ m.size)
    (h' : ea + ssz op ≤ m'.size) (i : Nat) (hi : i < ssz op) :
    (wr op m ea v).byte (ea + i) = (wr op m' ea v).byte (ea + i) := by
  cases op <;> cases v <;> simp only [tyOf, sty, reduceCtorEq] at hv <;> simp only [wr, ssz] at h h' hi ⊢ <;>
    simp only [Mem.write8, Mem.write16, Mem.write32, Mem.write64] <;>
    rw [Mem.byte_writeN_in _ _ _ _ _ h hi, Mem.byte_writeN_in _ _ _ _ _ h' hi]

theorem wr_over_out (lo hi : Nat) (op : StoreOp) (m j : Mem) (ea : Nat) (v : Value) (hv : tyOf v = sty op)
    (h : ea + ssz op ≤ m.size) (hd : ea + ssz op ≤ lo ∨ hi ≤ ea ∨ hi ≤ lo) :
    wr op (over lo hi m j) ea v = over lo hi (wr op m ea v) j := by
  apply Mem.ext_of_bytes (by simp only [size_wr, size_over]) (by simp only [maxPages_wr, maxPages_over])
  intro a ha
  rw [size_wr, size_over] at ha
  rw [byte_over _ _ _ _ _ (by rw [size_wr]; exact ha)]
  by_cases hr : ea ≤ a ∧ a < ea + ssz op
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hr.1
    rw [if_neg (by omega)]
    exact byte_wr_in op _ _ ea v hv (by rw [size_over]; exact h) h i (by omega)
  · rw [byte_wr op _ ea v a (by omega), byte_wr op _ ea v a (by omega), byte_over _ _ _ _ _ ha]

theorem wr_over_in (lo hi : Nat) (op : StoreOp) (m j : Mem) (ea : Nat) (v : Value) (hv : tyOf v = sty op)
    (h : ea + ssz op ≤ m.size) (hj : ea + ssz op ≤ j.size) (h1 : lo ≤ ea) (h2 : ea + ssz op ≤ hi) :
    wr op (over lo hi m j) ea v = over lo hi m (wr op j ea v) := by
  apply Mem.ext_of_bytes (by simp only [size_wr, size_over]) (by simp only [maxPages_wr, maxPages_over])
  intro a ha
  rw [size_wr, size_over] at ha
  rw [byte_over _ _ _ _ _ ha]
  by_cases hr : ea ≤ a ∧ a < ea + ssz op
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hr.1
    rw [if_pos (by omega)]
    exact byte_wr_in op _ _ ea v hv (by rw [size_over]; exact h) hj i (by omega)
  · rw [byte_wr op _ ea v a (by omega), byte_wr op _ ea v a (by omega), byte_over _ _ _ _ _ ha]

theorem rd_over_out (lo hi : Nat) (op : LoadOp) (m j : Mem) (ea : Nat) (hd : ea + lsz op ≤ lo ∨ hi ≤ ea ∨ hi ≤ lo) :
    rd op (over lo hi m j) ea = rd op m ea := by
  apply rd_congr
  intro i hi'
  by_cases hs : ea + i < m.size
  · rw [byte_over _ _ _ _ _ hs, if_neg (by omega)]
  · rw [Mem.byte_of_size_le (by rw [size_over]; omega), Mem.byte_of_size_le (by omega)]

theorem rd_over_in (lo hi : Nat) (op : LoadOp) (m j : Mem) (ea : Nat) (h : ea + lsz op ≤ m.size) (h1 : lo ≤ ea)
    (h2 : ea + lsz op ≤ hi) : rd op (over lo hi m j) ea = rd op j ea :=
  rd_congr op _ _ _ fun i hi' => by rw [byte_over _ _ _ _ _ (by omega), if_pos (by omega)]

/-- the load that reads what `op` writes -/
def back : StoreOp → LoadOp
  | .i32 => .i32 | .i64 => .i64 | .f32 => .f32 | .f64 => .f64 | .i32_8 => .i32_8u | .i32_16 => .i32_16u
  | .i64_8 => .i64_8u | .i64_16 => .i64_16u | .i64_32 => .i64_32u

theorem writeLE_readLE (b : ByteArray) (a n : Nat) : Mem.writeLE b a n (Mem.readLE b a n) = b := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    simp only [Mem.writeLE, Mem.readLE]
    have hb : (b.get! a).toNat < 256 := (b.get! a).toNat_lt
    have h1 : ((b.get! a).toNat + 256 * Mem.readLE b (a+1) n) % 256 = (b.get! a).toNat := by omega
    have h2 : ((b.get! a).toNat + 256 * Mem.readLE b (a+1) n) / 256 = Mem.readLE b (a+1) n := by omega
    rw [h1, h2, UInt8.ofNat_toNat]
    have hs : b.set! a (b.get! a) = b := by
      apply Mem.ba_ext _ _ (Mem.ba_size_set! _ _ _)
      intro i _
      rw [Mem.ba_get!_set!]
      split
      · rename_i h; rw [h.1]
      · rfl
    rw [hs, ih]

theorem writeN_readN (m : Mem) (a n : Nat) : m.writeN a n (m.readN a n) = m := by
  simp only [Mem.writeN, Mem.readN, writeLE_readLE]

/-- writing back what was read changes nothing -/
theorem wr_back (op : StoreOp) (m : Mem) (ea : Nat) : wr op m ea (rd (back op) m ea) = m := by
  have key : ∀ n w : Nat, 256 ^ n = 2 ^ w → m.writeN ea n (BitVec.ofNat w (m.readN ea n)).toNat = m := by
    intro n w h
    rw [BitVec.toNat_ofNat, ← h, Nat.mod_eq_of_lt (Mem.readN_lt _ _ _), writeN_readN]
  have z : ∀ (a b : Nat) (x : BitVec a), a ≤ b → (x.setWidth b).setWidth a = x := by
    intro a b x h
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth]
    have := x.isLt
    have h2 : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) h
    rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le this h2), Nat.mod_eq_of_lt this]
  cases op <;> simp only [wr, back, rd] <;> (try rw [z _ _ _ (by decide)]) <;>
    simp only [Mem.write8, Mem.write16, Mem.write32, Mem.write64, Mem.read8, Mem.read16, Mem.read32, Mem.read64] <;>
    exact key _ _ (by decide)

/-! ### evaluation -/

structure Interp (σ : Type) where
  /-- what a call of a function of the first module comes to -/
  call : Nat → List Value → Store σ → FRes σ
  host : Host σ
  /-- the part of the memory that belongs to the stack -/
  lo : Nat
  hi : Nat

def evalLeaf (ρ : Nat → D σ) (h : Hd) (n : Nat) : D σ :=
  match h with
  | .con w => D.ofBv w (BitVec.ofNat _ n)
  | .cf32 => .v (.f32 (BitVec.ofNat 32 n))
  | .cf64 => .v (.f64 (BitVec.ofNat 64 n))
  | .var t => .v (coerce t (ρ n).val)
  | .vmem => .m (ρ n).mem
  | .vworld => ρ n
  | _ => .l []

def evalNode (I : Interp σ) (h : Hd) (n : Nat) (a b c : D σ) : D σ :=
  match h with
  | .sum w => D.ofBv w (BitVec.ofNat _ n * a.bv w + b.bv w)
  | .bin w op => D.ofBv w (binT w op (a.bv w) (b.bv w))
  | .rel w op => D.b (relT w op (a.bv w) (b.bv w))
  | .not => D.b (a.bv .w32 == 0#32)
  | .un w op => D.ofBv w (unT w op (a.bv w))
  | .cvt op => .v (cvtT op a)
  | .sel => bif a.bv .w32 == 0#32 then c else b
  | .f1 o => .v (fopT I.host.nan o [a.val])
  | .f2 o => .v (fopT I.host.nan o [b.val, a.val])
  | .fdom o => D.b (fopK I.host.nan o [a.val] (fun _ => true) false false)
  | .ovf w => D.b (ovfT w (a.bv w) (b.bv w))
  | .ld op => .v (rd op a.mem ((b.bv .w32).toNat + n))
  | .inb => D.b (decide ((b.bv .w32).toNat + n ≤ a.mem.size))
  | .inbn => D.b (decide ((b.bv .w32).toNat + (c.bv .w32).toNat ≤ a.mem.size))
  | .sto op => .m (wr op a.mem ((b.bv .w32).toNat + n) c.val)
  | .fill => match c with
    | .p v k => .m (a.mem.filled (b.bv .w32).toNat (v.bv .w32) (k.bv .w32).toNat)
    | _ => .m a.mem
  | .copy => match c with
    | .p s k => .m (a.mem.copied (b.bv .w32).toNat (s.bv .w32).toNat (k.bv .w32).toNat)
    | _ => .m a.mem
  | .msz => .v (.i32 (BitVec.ofNat 32 a.mem.pages))
  | .grok => D.b (decide (a.mem.pages + (b.bv .w32).toNat ≤ a.mem.maxPages))
  | .grow => .m (a.mem.grown (b.bv .w32).toNat)
  | .cons => .l (a.val :: b.list)
  | .pair => .p a b
  | .call => match a, b, c with
    | .l args, .p (.m m) (.l g), .w w => .r (I.call n args ⟨m, g, w⟩)
    | _, _, _ => .l []
  | .host => match a, b, c with
    | .l args, .p (.m m) (.l g), .w w => .r (hostCall I.host n args ⟨m, g, w⟩)
    | _, _, _ => .l []
  | .rval t => match a with
    | .r (.ok vs _) => .v (coerce t (vs.getD n (.i32 0#32)))
    | _ => .v t.zero
  | .rmem => match a with
    | .r (.ok _ st) => .m st.mem
    | _ => .m a.mem
  | .rglob t => match a with
    | .r (.ok _ st) => .v (coerce t (st.globals.getD n (.i32 0#32)))
    | _ => .v t.zero
  | .rworld => match a with
    | .r (.ok _ st) => .w st.world
    | _ => .l []
  | .as t => .v (coerce t a.val)
  | .asm => .m a.mem
  | .ov => .m (over ((c.bv .w32).toNat - n) (c.bv .w32).toNat a.mem b.mem)
  | .os => .m (over I.lo I.hi a.mem b.mem)
  | .top => .v (.i32 (BitVec.ofNat 32 I.hi))
  | _ => .l []

def eval (I : Interp σ) (ρ : Nat → D σ) : Tm → D σ
  | .leaf h n => evalLeaf ρ h n
  | .node h n a b c => evalNode I h n (eval I ρ a) (eval I ρ b) (eval I ρ c)

/-! ### types -/

def ty : Tm → Option ValType
  | .leaf (.con w) _ => some (wty w)
  | .leaf .cf32 _ => some .f32
  | .leaf .cf64 _ => some .f64
  | .leaf (.var t) _ => some t
  | .leaf _ _ => none
  | .node h _ _ b c =>
    match h with
    | .sum w => some (wty w)
    | .bin w _ => some (wty w)
    | .un w _ => some (wty w)
    | .rel _ _ => some .i32
    | .not => some .i32
    | .fdom _ => some .i32
    | .ovf _ => some .i32
    | .inb => some .i32
    | .inbn => some .i32
    | .grok => some .i32
    | .msz => some .i32
    | .cvt op => some (cvtTy op)
    | .f1 o => some (fTy o)
    | .f2 o => some (fTy o)
    | .ld op => some (lty op)
    | .rval t => some t
    | .rglob t => some t
    | .as t => some t
    | .sel => match ty b, ty c with
      | some x, some y => if x = y then some x else none
      | _, _ => none
    | _ => none

theorem ofBv_v (w : Width) (x : BitVec (wb w)) : ∃ v, (D.ofBv w x : D σ) = .v v ∧ tyOf v = wty w := by
  cases w <;> exact ⟨_, rfl, rfl⟩

theorem ty_sound (I : Interp σ) (ρ : Nat → D σ) : ∀ (t : Tm) (T : ValType), ty t = some T →
    ∃ v, eval I ρ t = .v v ∧ tyOf v = T
  | .leaf h n, T, e => by
    cases h <;> simp only [ty, Option.some.injEq, reduceCtorEq] at e <;> subst e <;>
      simp only [eval, evalLeaf]
    · exact ofBv_v _ _
    · exact ⟨_, rfl, rfl⟩
    · exact ⟨_, rfl, rfl⟩
    · exact ⟨_, rfl, tyOf_coerce _ _⟩
  | .node h n a b c, T, e => by
    cases h <;> simp only [ty, Option.some.injEq, reduceCtorEq] at e
    case sel =>
      simp only [eval, evalNode]
      cases hb : ty b with
      | none => rw [hb] at e; simp at e
      | some x =>
        cases hc : ty c with
        | none => rw [hb, hc] at e; simp at e
        | some y =>
          rw [hb, hc] at e
          simp only [] at e
          split at e
          · rename_i hxy
            cases e; subst hxy
            cases ((eval I ρ a).bv .w32 == 0#32)
            · exact ty_sound I ρ b _ hb
            · exact ty_sound I ρ c _ hc
          · contradiction
    case rval t =>
      subst e
      simp only [eval, evalNode]
      split
      · exact ⟨_, rfl, tyOf_coerce _ _⟩
      · exact ⟨_, rfl, by cases t <;> rfl⟩
    case rglob t =>
      subst e
      simp only [eval, evalNode]
      split
      · exact ⟨_, rfl, tyOf_coerce _ _⟩
      · exact ⟨_, rfl, by cases t <;> rfl⟩
    all_goals
      subst e
      simp only [eval, evalNode]
      first
        | exact ofBv_v _ _
        | exact ⟨_, rfl, rfl⟩
        | exact ⟨_, rfl, tyOf_cvtT _ _⟩
        | exact ⟨_, rfl, tyOf_coerce _ _⟩
        | exact ⟨_, rfl, tyOf_rd _ _ _⟩

/-- a term of an integer type is determined by its bits -/
theorem eval_int (I : Interp σ) (ρ : Nat → D σ) (w : Width) (t : Tm) (h : ty t = some (wty w)) :
    eval I ρ t = D.ofBv w ((eval I ρ t).bv w) := by
  obtain ⟨v, e, hv⟩ := ty_sound I ρ t _ h
  rw [e]
  cases w <;> cases v <;> simp only [tyOf, wty, reduceCtorEq] at hv <;> rfl

/-! ### sums -/

def cst (w : Width) (n : Nat) : Tm := .leaf (.con w) (n % 2 ^ wb w)

@[simp] theorem eval_cst (I : Interp σ) (ρ : Nat → D σ) (w : Width) (n : Nat) :
    eval I ρ (cst w n) = D.ofBv w (BitVec.ofNat _ n) := by
  simp only [cst, eval, evalLeaf]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp

/-- the number of a constant of width `w` -/
def num (w : Width) : Tm → Option Nat
  | .leaf (.con w') n => if w' = w then some n else none
  | _ => none

theorem num_sound (I : Interp σ) (ρ : Nat → D σ) {w : Width} {t : Tm} {n : Nat} (h : num w t = some n) :
    eval I ρ t = D.ofBv w (BitVec.ofNat _ n) := by
  unfold num at h
  split at h
  · split at h
    · rename_i hw; cases h; subst hw; rfl
    · contradiction
  · contradiction

/-- `k * a + rest`, with nothing for `k = 0` -/
def term (w : Width) (k : Nat) (a rest : Tm) : Tm :=
  let k := k % 2 ^ wb w
  bif Nat.beq k 0 then rest else .node (.sum w) k a rest .nil

theorem bv_term (I : Interp σ) (ρ : Nat → D σ) (w : Width) (k : Nat) (a rest : Tm) :
    (eval I ρ (term w k a rest)).bv w = BitVec.ofNat _ k * (eval I ρ a).bv w + (eval I ρ rest).bv w := by
  have hk : BitVec.ofNat (wb w) (k % 2 ^ wb w) = BitVec.ofNat (wb w) k := by
    apply BitVec.eq_of_toNat_eq; simp
  unfold term
  cases h : Nat.beq (k % 2 ^ wb w) 0 with
  | true =>
    have h0 : k % 2 ^ wb w = 0 := Nat.eq_of_beq_eq_true h
    rw [h0] at hk
    simp only [h, Bool.cond_true, ← hk]
    simp
  | false => simp only [h, Bool.cond_false, eval, evalNode, D.bv_ofBv, hk]

/-- is `t` a node of a sum of width `w`? -/
def isSum (w : Width) : Tm → Bool
  | .node (.sum w') _ _ _ _ => decide (w' = w)
  | _ => false

def toSum (w : Width) (t : Tm) : Tm :=
  bif isSum w t || (num w t).isSome then t else .node (.sum w) 1 t (.leaf (.con w) 0) .nil

theorem bv_toSum (I : Interp σ) (ρ : Nat → D σ) (w : Width) (t : Tm) :
    (eval I ρ (toSum w t)).bv w = (eval I ρ t).bv w := by
  unfold toSum
  cases (isSum w t || (num w t).isSome) with
  | true => rfl
  | false =>
    simp only [Bool.cond_false, eval, evalNode, evalLeaf, D.bv_ofBv]
    cases w <;> simp

theorem addS_aux {n : Nat} (a b c d : BitVec n) : a + b + (c + d) = a + (b + (c + d)) := by
  rw [BitVec.add_assoc]

/-- merge two sums, atoms in the order of `cmp` -/
def addS (w : Width) : Nat → Tm → Tm → Tm
  | 0, a, b => .node (.bin w .add) 0 a b .nil
  | f+1, a, b =>
    match a, b with
    | .node (.sum wa) k t r za, .node (.sum wb') k' t' r' zb =>
      bif decide (wa = w) && decide (wb' = w) then
        bif Tm.beq t t' then term w (k + k') t (addS w f r r')
        else bif Nat.beq (Tm.cmp t t') 0 then term w k t (addS w f r (.node (.sum wb') k' t' r' zb))
        else term w k' t' (addS w f (.node (.sum wa) k t r za) r')
      else .node (.bin w .add) 0 a b .nil
    | .node (.sum wa) k t r _, b =>
      bif decide (wa = w) then term w k t (addS w f r b) else .node (.bin w .add) 0 a b .nil
    | a, .node (.sum wb') k' t' r' _ =>
      bif decide (wb' = w) then term w k' t' (addS w f a r') else .node (.bin w .add) 0 a b .nil
    | a, b =>
      match num w a, num w b with
      | some x, some y => cst w (x + y)
      | _, _ => .node (.bin w .add) 0 a b .nil

theorem bv_plain (I : Interp σ) (ρ : Nat → D σ) (w : Width) (a b : Tm) :
    (eval I ρ (.node (.bin w .add) 0 a b .nil)).bv w = (eval I ρ a).bv w + (eval I ρ b).bv w := by
  simp only [eval, evalNode, D.bv_ofBv]
  cases w <;> rfl

theorem bv_sum (I : Interp σ) (ρ : Nat → D σ) (w : Width) (k : Nat) (a b z : Tm) :
    (eval I ρ (.node (.sum w) k a b z)).bv w =
      BitVec.ofNat _ k * (eval I ρ a).bv w + (eval I ρ b).bv w := by
  simp only [eval, evalNode, D.bv_ofBv]

theorem bv_addS (I : Interp σ) (ρ : Nat → D σ) (w : Width) : ∀ (f : Nat) (a b : Tm),
    (eval I ρ (addS w f a b)).bv w = (eval I ρ a).bv w + (eval I ρ b).bv w
  | 0, a, b => bv_plain I ρ w a b
  | f+1, a, b => by
    unfold addS
    split
    · rename_i wa k t r za wb' k' t' r' zb
      cases hw : (decide (wa = w) && decide (wb' = w)) with
      | false => exact bv_plain I ρ w _ _
      | true =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
        obtain ⟨h1, h2⟩ := hw
        subst h1; subst h2
        simp only [Bool.cond_true]
        cases he : Tm.beq t t' with
        | true =>
          have := Tm.eq_of_beq he
          subst this
          simp only [Bool.cond_true, bv_term, bv_addS I ρ _ f, bv_sum]
          have hk : BitVec.ofNat (wb wb') (k + k') = BitVec.ofNat _ k + BitVec.ofNat _ k' := by
            apply BitVec.eq_of_toNat_eq; simp [Nat.add_mod]
          rw [hk, BitVec.add_mul]
          ac_rfl
        | false =>
          simp only [Bool.cond_false]
          cases Nat.beq (Tm.cmp t t') 0 with
          | true => simp only [Bool.cond_true, bv_term, bv_addS I ρ _ f, bv_sum]; ac_rfl
          | false => simp only [Bool.cond_false, bv_term, bv_addS I ρ _ f, bv_sum]; ac_rfl
    · rename_i wa k t r za _
      cases hw : decide (wa = w) with
      | false => exact bv_plain I ρ w _ _
      | true =>
        have h1 := of_decide_eq_true hw
        subst h1
        simp only [Bool.cond_true, bv_term, bv_addS I ρ _ f, bv_sum]; ac_rfl
    · rename_i wb' k' t' r' zb _
      cases hw : decide (wb' = w) with
      | false => exact bv_plain I ρ w _ _
      | true =>
        have h1 := of_decide_eq_true hw
        subst h1
        simp only [Bool.cond_true, bv_term, bv_addS I ρ _ f, bv_sum]; ac_rfl
    · split
      · rename_i x y hx hy
        rw [num_sound I ρ hx, num_sound I ρ hy]
        simp only [eval_cst, D.bv_ofBv]
        apply BitVec.eq_of_toNat_eq; simp
      · exact bv_plain I ρ w _ _

/-- multiply a sum by a number -/
def scaleS (w : Width) (c : Nat) : Tm → Tm
  | .node h k t r z =>
    bif decide (h = .sum w) then term w (c * k) t (scaleS w c r)
    else .node (.sum w) (c % 2 ^ wb w) (.node h k t r z) (.leaf (.con w) 0) .nil
  | .leaf h n =>
    bif decide (h = .con w) then cst w (c * n)
    else .node (.sum w) (c % 2 ^ wb w) (.leaf h n) (.leaf (.con w) 0) .nil

theorem ofNat_mod (w : Width) (c : Nat) : BitVec.ofNat (wb w) (c % 2 ^ wb w) = BitVec.ofNat (wb w) c := by
  apply BitVec.eq_of_toNat_eq; simp

theorem ofNat_mul' (n a b : Nat) : BitVec.ofNat n (a * b) = BitVec.ofNat n a * BitVec.ofNat n b := by
  apply BitVec.eq_of_toNat_eq; simp [Nat.mul_mod]

theorem bv_scaleS (I : Interp σ) (ρ : Nat → D σ) (w : Width) (c : Nat) : ∀ (t : Tm),
    (eval I ρ (scaleS w c t)).bv w = BitVec.ofNat _ c * (eval I ρ t).bv w
  | .node h k t r z => by
    unfold scaleS
    cases hh : decide (h = .sum w) with
    | true =>
      have h1 := of_decide_eq_true hh
      subst h1
      simp only [Bool.cond_true, bv_term, bv_scaleS I ρ w c r, bv_sum, ofNat_mul', BitVec.mul_add]
      rw [BitVec.mul_assoc]
    | false =>
      simp only [Bool.cond_false]
      rw [bv_sum, ofNat_mod]
      simp [eval, evalLeaf]
  | .leaf h n => by
    unfold scaleS
    cases hh : decide (h = .con w) with
    | true =>
      have h1 := of_decide_eq_true hh
      subst h1
      simp only [Bool.cond_true, eval_cst, D.bv_ofBv, ofNat_mul']
      simp only [eval, evalLeaf, D.bv_ofBv]
    | false =>
      simp only [Bool.cond_false]
      rw [bv_sum, ofNat_mod]
      simp [eval, evalLeaf]

/-- `1 * a + 0` is `a` -/
def ofSum (w : Width) (t : Tm) : Tm :=
  match t with
  | .node (.sum _) k a r _ =>
    bif Nat.beq k 1 && decide (num w r = some 0) then a else t
  | _ => t

theorem bv_ofSum (I : Interp σ) (ρ : Nat → D σ) (w : Width) (t : Tm) (h : isSum w t = true ∨ (num w t).isSome = true) :
    (eval I ρ (ofSum w t)).bv w = (eval I ρ t).bv w := by
  unfold ofSum
  split
  · rename_i w' k a r z
    have hw : w' = w := by
      rcases h with h | h
      · simpa [isSum] using h
      · simp [num] at h
    subst hw
    cases hk : (Nat.beq k 1 && decide (num w' r = some 0)) with
    | false => rfl
    | true =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
      have h1 := Nat.eq_of_beq_eq_true hk.1
      subst h1
      simp only [Bool.cond_true]
      rw [bv_sum, num_sound I ρ hk.2, D.bv_ofBv]
      cases w' <;> simp
  · rfl

/-- keep `t` if it has the type of width `w`, else wrap it -/
def guard (w : Width) (t : Tm) : Tm :=
  bif decide (ty t = some (wty w)) then t else .node (.sum w) 1 t (.leaf (.con w) 0) .nil

theorem eval_guard (I : Interp σ) (ρ : Nat → D σ) (w : Width) (t : Tm) :
    eval I ρ (guard w t) = D.ofBv w ((eval I ρ t).bv w) := by
  unfold guard
  cases h : decide (ty t = some (wty w)) with
  | true => exact eval_int I ρ w t (of_decide_eq_true h)
  | false =>
    simp only [Bool.cond_false, eval, evalNode, evalLeaf, D.bv_ofBv]
    cases w <;> simp

/-- the finished form of a sum -/
def close (w : Width) (t : Tm) : Tm :=
  guard w (bif isSum w t || (num w t).isSome then ofSum w t else t)

theorem eval_close (I : Interp σ) (ρ : Nat → D σ) (w : Width) (t : Tm) :
    eval I ρ (close w t) = D.ofBv w ((eval I ρ t).bv w) := by
  unfold close
  rw [eval_guard]
  cases h : (isSum w t || (num w t).isSome) with
  | true =>
    simp only [Bool.cond_true]
    rw [bv_ofSum I ρ w t (by simpa using h)]
  | false => rfl

def big : Nat := 4096

def mkAdd (w : Width) (a b : Tm) : Tm := close w (addS w big (toSum w a) (toSum w b))
def mkScale (w : Width) (c : Nat) (a : Tm) : Tm := close w (scaleS w c (toSum w a))
def mkSub (w : Width) (a b : Tm) : Tm :=
  close w (addS w big (toSum w a) (scaleS w (2 ^ wb w - 1) (toSum w b)))

theorem eval_mkAdd (I : Interp σ) (ρ : Nat → D σ) (w : Width) (a b : Tm) :
    eval I ρ (mkAdd w a b) = D.ofBv w ((eval I ρ a).bv w + (eval I ρ b).bv w) := by
  simp only [mkAdd, eval_close, bv_addS, bv_toSum]
theorem eval_mkScale (I : Interp σ) (ρ : Nat → D σ) (w : Width) (c : Nat) (a : Tm) :
    eval I ρ (mkScale w c a) = D.ofBv w (BitVec.ofNat _ c * (eval I ρ a).bv w) := by
  simp only [mkScale, eval_close, bv_scaleS, bv_toSum]
theorem eval_mkSub (I : Interp σ) (ρ : Nat → D σ) (w : Width) (a b : Tm) :
    eval I ρ (mkSub w a b) = D.ofBv w ((eval I ρ a).bv w - (eval I ρ b).bv w) := by
  simp only [mkSub, eval_close, bv_addS, bv_scaleS, bv_toSum]
  congr 1
  have h : BitVec.ofNat (wb w) (2 ^ wb w - 1) = -1#(wb w) := by cases w <;> decide
  rw [h, BitVec.sub_eq_add_neg, BitVec.neg_mul, BitVec.one_mul]

/-! ### sums modulo a power of two -/

theorem sum_mod {W z : Nat} (hz : z ∣ 2 ^ W) (k : Nat) (a r : BitVec W) :
    (BitVec.ofNat W k * a + r).toNat % z = (k * a.toNat + r.toNat) % z := by
  rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ hz, Nat.add_mod,
    Nat.mod_mod_of_dvd _ hz, Nat.mul_mod, Nat.mod_mod_of_dvd _ hz, ← Nat.mul_mod, ← Nat.add_mod]

/-- the sum without its multiples of `z` -/
def stripS (w : Width) (z : Nat) : Tm → Tm
  | .node h k t r c =>
    bif decide (h = .sum w) then
      bif Nat.beq (k % z) 0 then stripS w z r else .node (.sum w) k t (stripS w z r) .nil
    else .node h k t r c
  | .leaf h n => bif decide (h = .con w) then cst w (n % z) else .leaf h n

theorem stripS_mod (I : Interp σ) (ρ : Nat → D σ) (w : Width) (z : Nat) (hz : z ∣ 2 ^ wb w) : ∀ t : Tm,
    ((eval I ρ (stripS w z t)).bv w).toNat % z = ((eval I ρ t).bv w).toNat % z
  | .node h k t r c => by
    unfold stripS
    cases hh : decide (h = .sum w) with
    | false => rfl
    | true =>
      have h1 := of_decide_eq_true hh
      subst h1
      have ih := stripS_mod I ρ w z hz r
      simp only [Bool.cond_true]
      rw [bv_sum, sum_mod hz]
      cases hk : Nat.beq (k % z) 0 with
      | true =>
        have hk := Nat.eq_of_beq_eq_true hk
        simp only [Bool.cond_true]
        rw [ih, Nat.add_mod, Nat.mul_mod, hk, Nat.zero_mul, Nat.zero_mod, Nat.zero_add, Nat.mod_mod]
      | false =>
        simp only [Bool.cond_false]
        rw [bv_sum, sum_mod hz, Nat.add_mod, ih, ← Nat.add_mod]
  | .leaf h n => by
    unfold stripS
    cases hh : decide (h = .con w) with
    | false => rfl
    | true =>
      have h1 := of_decide_eq_true hh
      subst h1
      simp only [Bool.cond_true, eval_cst, D.bv_ofBv, eval, evalLeaf, BitVec.toNat_ofNat]
      rw [Nat.mod_mod_of_dvd _ hz, Nat.mod_mod_of_dvd _ hz, Nat.mod_mod]

/-- `m + 1` is a power of two below `2 ^ w` -/
def lowMask (w : Width) (m : Nat) : Bool := Nat.beq (m + 1) (2 ^ Nat.log2 (m + 1)) && Nat.blt (m + 1) (2 ^ wb w)

theorem lowMask_dvd {w : Width} {m : Nat} (h : lowMask w m = true) : (m + 1) ∣ 2 ^ wb w ∧ m + 1 < 2 ^ wb w := by
  simp only [lowMask, Bool.and_eq_true] at h
  have h1 := Nat.eq_of_beq_eq_true h.1
  have h2 : m + 1 < 2 ^ wb w := Nat.le_of_ble_eq_true h.2
  refine ⟨?_, h2⟩
  rw [h1]
  rw [h1] at h2
  exact Nat.pow_dvd_pow 2 (Nat.le_of_lt ((Nat.pow_lt_pow_iff_right (by decide)).mp h2))

theorem and_low {w : Width} {m : Nat} (h : lowMask w m = true) (a : BitVec (wb w)) :
    (a &&& BitVec.ofNat _ m).toNat = a.toNat % (m + 1) := by
  have h2 := (lowMask_dvd h).2
  simp only [lowMask, Bool.and_eq_true] at h
  have h1 := Nat.eq_of_beq_eq_true h.1
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hm : m = 2 ^ Nat.log2 (m + 1) - 1 := by omega
  rw [h1]
  conv => lhs; rw [hm]
  exact Nat.and_two_pow_sub_one_eq_mod _ _

/-- `y` for `y & (2^k - 1)`, if the two are the same modulo `z` -/
def peel (w : Width) (z : Nat) (x : Tm) : Option Tm :=
  match x with
  | .node (.bin w' .and) _ y c _ => match num w c with
    | some m => bif decide (w' = w) && lowMask w m && Nat.beq ((m + 1) % z) 0 then some y else none
    | none => none
  | _ => none

theorem peel_mod (I : Interp σ) (ρ : Nat → D σ) {w : Width} {z : Nat} {x y : Tm} (h : peel w z x = some y) :
    ((eval I ρ y).bv w).toNat % z = ((eval I ρ x).bv w).toNat % z := by
  unfold peel at h
  split at h
  · rename_i w' _ y' c _
    split at h
    · rename_i m hm
      cases hb : (decide (w' = w) && lowMask w m && Nat.beq ((m + 1) % z) 0) with
      | false => rw [hb] at h; simp at h
      | true =>
        rw [hb] at h
        simp only [Bool.cond_true, Option.some.injEq] at h
        subst h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
        obtain ⟨⟨h1, h2⟩, h3⟩ := hb
        subst h1
        have hd : z ∣ m + 1 := Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true h3)
        simp only [eval, evalNode, D.bv_ofBv]
        rw [num_sound I ρ hm, D.bv_ofBv]
        have ha : ∀ a : BitVec (wb w'), binT w' .and a (BitVec.ofNat _ m) = a &&& BitVec.ofNat _ m := by
          intro a; cases w' <;> rfl
        rw [ha, and_low h2, Nat.mod_mod_of_dvd _ hd]
    · contradiction
  · contradiction

def hasLow (w : Width) (z : Nat) : Tm → Bool
  | .node (.sum w') _ x r _ => decide (w' = w) && ((peel w z x).isSome || hasLow w z r)
  | _ => false

/-- the sum modulo `z`, with `y` in place of `y & (2^k - 1)` -/
def unlow (w : Width) (z : Nat) : Tm → Tm
  | .node h k x r c =>
    bif decide (h = .sum w) then mkAdd w (mkScale w k ((peel w z x).getD x)) (unlow w z r) else .node h k x r c
  | .leaf h n => .leaf h n

theorem unlow_mod (I : Interp σ) (ρ : Nat → D σ) (w : Width) (z : Nat) (hz : z ∣ 2 ^ wb w) : ∀ t : Tm,
    ((eval I ρ (unlow w z t)).bv w).toNat % z = ((eval I ρ t).bv w).toNat % z
  | .node h k x r c => by
    unfold unlow
    cases hh : decide (h = .sum w) with
    | false => rfl
    | true =>
      have h1 := of_decide_eq_true hh
      subst h1
      have ih := unlow_mod I ρ w z hz r
      have hp : ((eval I ρ ((peel w z x).getD x)).bv w).toNat % z = ((eval I ρ x).bv w).toNat % z := by
        cases hx : peel w z x with
        | none => rfl
        | some y => exact peel_mod I ρ hx
      simp only [Bool.cond_true]
      rw [eval_mkAdd, eval_mkScale, D.bv_ofBv, D.bv_ofBv, bv_sum, sum_mod hz, sum_mod hz, Nat.add_mod, Nat.mul_mod, hp, ih,
        ← Nat.mul_mod, ← Nat.add_mod]
  | .leaf _ _ => rfl

def strip (w : Width) (z : Nat) (t : Tm) : Tm :=
  bif isSum w t then close w (stripS w z (bif hasLow w z t then toSum w (unlow w z t) else t)) else t

theorem strip_mod (I : Interp σ) (ρ : Nat → D σ) (w : Width) (z : Nat) (hz : z ∣ 2 ^ wb w) (t : Tm) :
    ((eval I ρ (strip w z t)).bv w).toNat % z = ((eval I ρ t).bv w).toNat % z := by
  unfold strip
  cases isSum w t with
  | false => rfl
  | true =>
    simp only [Bool.cond_true, eval_close, D.bv_ofBv]
    rw [stripS_mod I ρ w z hz]
    cases hasLow w z t with
    | false => rfl
    | true => simp only [Bool.cond_true, bv_toSum]; exact unlow_mod I ρ w z hz t

/-- the largest power of two that divides every coefficient of a sum -/
def gcdS (w : Width) : Tm → Nat
  | .node (.sum w') k _ r _ => bif decide (w' = w) then Nat.gcd k (gcdS w r) else 2 ^ wb w
  | _ => 2 ^ wb w

/-- the constant of a sum -/
def cS (w : Width) : Tm → Option Nat
  | .node (.sum w') _ _ r _ => bif decide (w' = w) then cS w r else none
  | t => num w t

theorem cS_mod (I : Interp σ) (ρ : Nat → D σ) (w : Width) (z : Nat) (hz : z ∣ 2 ^ wb w) : ∀ (t : Tm) (c : Nat),
    cS w t = some c → z ∣ gcdS w t → ((eval I ρ t).bv w).toNat % z = c % z
  | .node h k t r x, c, hc, hg => by
    cases h
    case sum w' =>
      simp only [cS, gcdS] at hc hg
      cases hw : decide (w' = w) with
      | false => rw [hw] at hc; simp at hc
      | true =>
        rw [hw] at hc hg
        have h1 := of_decide_eq_true hw
        subst h1
        simp only [Bool.cond_true] at hc hg
        have hk : k % z = 0 := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hg (Nat.gcd_dvd_left _ _))
        have ih := cS_mod I ρ w' z hz r c hc (Nat.dvd_trans hg (Nat.gcd_dvd_right _ _))
        rw [bv_sum, sum_mod hz, Nat.add_mod, Nat.mul_mod, hk, Nat.zero_mul, Nat.zero_mod, Nat.zero_add, ih,
          Nat.mod_mod]
    all_goals (simp only [cS, num] at hc; try contradiction)
  | .leaf h n, c, hc, _ => by
    have hc : num w (.leaf h n) = some c := by cases h <;> exact hc
    rw [num_sound I ρ hc, D.bv_ofBv, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ hz]

theorem gcdS_dvd (w : Width) : ∀ t : Tm, gcdS w t ∣ 2 ^ wb w
  | .node h k t r x => by
    cases h
    case sum w' =>
      simp only [gcdS]
      cases decide (w' = w)
      · exact Nat.dvd_refl _
      · exact Nat.dvd_trans (Nat.gcd_dvd_right _ _) (gcdS_dvd w r)
    all_goals exact Nat.dvd_refl _
  | .leaf h n => by cases h <;> exact Nat.dvd_refl _

/-- a sum of multiples of a power of two and a constant that is not one -/
def odd (w : Width) (t : Tm) : Bool :=
  isSum w t && match cS w t with
    | some c => !Nat.beq (c % gcdS w t) 0
    | none => false

theorem odd_sound (I : Interp σ) (ρ : Nat → D σ) (w : Width) (t : Tm) (h : odd w t = true) :
    ((eval I ρ t).bv w).toNat ≠ 0 := by
  simp only [odd, Bool.and_eq_true] at h
  obtain ⟨_, h⟩ := h
  split at h
  · rename_i c hc
    intro h0
    have := cS_mod I ρ w _ (gcdS_dvd w t) t c hc (Nat.dvd_refl _)
    rw [h0, Nat.zero_mod] at this
    rw [← this] at h
    simp at h
  · contradiction

/-- the first summand `y & m` with coefficient 1 or -1 and a mask of low bits -/
def lowAtom (w : Width) : Tm → Option (Nat × Tm × Tm × Nat)
  | .node (.sum _) k x r _ =>
    bif Nat.beq k 1 || Nat.beq k (2 ^ wb w - 1) then
      match x with
      | .node (.bin w' .and) _ y c _ =>
        match num w c with
        | some m => bif decide (w' = w) && lowMask w m then some (k, x, y, m) else lowAtom w r
        | none => lowAtom w r
      | _ => lowAtom w r
    else lowAtom w r
  | _ => none

theorem lowAtom_sound (I : Interp σ) (ρ : Nat → D σ) (w : Width) : ∀ (t : Tm) (k : Nat) (x y : Tm) (m : Nat),
    lowAtom w t = some (k, x, y, m) →
    lowMask w m = true ∧ (eval I ρ x).bv w = binT w .and ((eval I ρ y).bv w) (BitVec.ofNat _ m)
  | .leaf _ _, _, _, _, _, h => by simp [lowAtom] at h
  | .node h k' x' r z, k, x, y, m, e => by
    cases h
    case sum w0 =>
      have ih := lowAtom_sound I ρ w r k x y m
      simp only [lowAtom] at e
      cases hk : (Nat.beq k' 1 || Nat.beq k' (2 ^ wb w - 1)) with
      | false => rw [hk] at e; exact ih e
      | true =>
        rw [hk] at e
        simp only [Bool.cond_true] at e
        split at e
        · rename_i w' _ y' c _
          split at e
          · rename_i m' hm
            cases hw : (decide (w' = w) && lowMask w m') with
            | false => rw [hw] at e; exact ih e
            | true =>
              rw [hw] at e
              simp only [Bool.cond_true, Option.some.injEq, Prod.mk.injEq] at e
              obtain ⟨_, e2, e3, e4⟩ := e
              subst e2; subst e3; subst e4
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
              obtain ⟨h1, h2⟩ := hw
              subst h1
              refine ⟨h2, ?_⟩
              simp only [eval, evalNode, D.bv_ofBv]
              rw [num_sound I ρ hm, D.bv_ofBv]
          · exact ih e
        · exact ih e
    all_goals simp [lowAtom] at e

/-- `(s, 2^k)` if `t` is `s - (s & (2^k - 1))` or its negation -/
def low (w : Width) (t : Tm) : Option (Tm × Nat) :=
  match lowAtom w t with
  | some (k, x, y, m) =>
    let s := bif Nat.beq k 1 then mkSub w x t else mkAdd w t x
    bif Tm.beq (strip w (m + 1) s) y then some (s, m + 1) else none
  | none => none

theorem sub_and_zero {W : Nat} (s x t : BitVec W) (z : Nat) (hz : 0 < z) (hx : x.toNat = s.toNat % z)
    (h : t = x - s ∨ t = s - x) : (t == 0#W) = decide (s.toNat < z) := by
  have key : t = 0#W ↔ s = x := by
    rcases h with h | h <;> subst h
    · constructor
      · intro h
        have := congrArg (· + s) h
        simpa [BitVec.sub_add_cancel] using this.symm
      · intro h; rw [h]; exact BitVec.sub_self x
    · constructor
      · intro h
        have := congrArg (· + x) h
        simpa [BitVec.sub_add_cancel] using this
      · intro h; rw [h]; exact BitVec.sub_self x
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq, key]
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    rw [hx] at this
    rw [this]; exact Nat.mod_lt _ hz
  · intro h
    apply BitVec.eq_of_toNat_eq
    rw [hx, Nat.mod_eq_of_lt h]

theorem low_sound (I : Interp σ) (ρ : Nat → D σ) (w : Width) (t s : Tm) (z : Nat) (h : low w t = some (s, z)) :
    z < 2 ^ wb w ∧ ((eval I ρ t).bv w == 0#(wb w)) = decide (((eval I ρ s).bv w).toNat < z) := by
  unfold low at h
  split at h
  · rename_i k x y m hl
    obtain ⟨h1, h2⟩ := lowAtom_sound I ρ w t k x y m hl
    have hd := lowMask_dvd h1
    simp only [] at h
    revert h
    generalize hs : (bif Nat.beq k 1 then mkSub w x t else mkAdd w t x) = s'
    intro h
    cases hb : Tm.beq (strip w (m + 1) s') y with
    | false => rw [hb] at h; simp at h
    | true =>
      rw [hb] at h
      simp only [Bool.cond_true, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨e1, e2⟩ := h
      subst e1; subst e2
      refine ⟨hd.2, ?_⟩
      have hy := Tm.eq_of_beq hb
      have ha : binT w .and ((eval I ρ y).bv w) (BitVec.ofNat _ m) = (eval I ρ y).bv w &&& BitVec.ofNat _ m := by
        cases w <;> rfl
      apply sub_and_zero _ ((eval I ρ x).bv w) _ _ (Nat.succ_pos m)
      · rw [h2, ha, and_low h1, ← hy, strip_mod I ρ w _ hd.1]
      · subst hs
        cases Nat.beq k 1 with
        | true =>
          left
          simp only [Bool.cond_true, eval_mkSub, D.bv_ofBv]
          generalize (eval I ρ x).bv w = u
          generalize (eval I ρ t).bv w = v
          have h : v + (u - v) = u := by rw [BitVec.add_comm, BitVec.sub_add_cancel]
          have := congrArg (· - (u - v)) h
          simpa only [BitVec.add_sub_cancel] using this
        | false =>
          right
          simp only [Bool.cond_false, eval_mkAdd, D.bv_ofBv]
          rw [BitVec.add_sub_cancel]
  · contradiction

/-- `t` is not a multiple of `2^k`, with `y` in place of a `y & (2^k - 1)` in it -/
def off (w : Width) (t : Tm) : Bool :=
  match lowAtom w t with
  | some (_, _, _, m) => match num w (strip w (m + 1) t) with
    | some c => !Nat.beq (c % (m + 1)) 0
    | none => false
  | none => false

theorem off_sound (I : Interp σ) (ρ : Nat → D σ) (w : Width) (t : Tm) (h : off w t = true) :
    ((eval I ρ t).bv w).toNat ≠ 0 := by
  unfold off at h
  split at h
  · rename_i k x y m hl
    have hd := (lowMask_dvd (lowAtom_sound I ρ w t k x y m hl).1).1
    split at h
    · rename_i c hc
      intro h0
      have := strip_mod I ρ w _ hd t
      rw [h0, num_sound I ρ hc, D.bv_ofBv, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ hd, Nat.zero_mod] at this
      rw [this] at h
      simp at h
    · contradiction
  · contradiction

/-- `t = 0` -/
def zero (w : Width) (t : Tm) : Tm :=
  bif odd w t || off w t then cst .w32 0 else
  match low w t with
  | some (s, z) => .node (.rel w .ltU) 0 s (cst w z) .nil
  | none => .node (.rel w .eq) 0 t (.leaf (.con w) 0) .nil

theorem relT_ltU (w : Width) (a b : BitVec (wb w)) : relT w .ltU a b = decide (a.toNat < b.toNat) := by
  cases w <;> rfl

theorem eval_zero (I : Interp σ) (ρ : Nat → D σ) (w : Width) (t : Tm) :
    eval I ρ (zero w t) = D.b ((eval I ρ t).bv w == 0#(wb w)) := by
  unfold zero
  cases ho : (odd w t || off w t) with
  | true =>
    have h : ((eval I ρ t).bv w == 0#(wb w)) = false := by
      apply beq_eq_false_iff_ne.mpr
      intro e
      rcases Bool.or_eq_true_iff.mp ho with ho | ho
      · apply odd_sound I ρ w t ho
        rw [e]; simp
      · apply off_sound I ρ w t ho
        rw [e]; simp
    rw [h]; simp only [Bool.cond_true, eval_cst]; rfl
  | false =>
    simp only [Bool.cond_false]
    split
    · rename_i s z hl
      obtain ⟨h1, h2⟩ := low_sound I ρ w t s z hl
      simp only [eval, evalNode, relT_ltU, eval_cst, D.bv_ofBv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1, h2]
    · simp only [eval, evalNode, evalLeaf, D.bv_ofBv]
      cases w <;> rfl

/-! ### truth values -/

/-- the test that `br_if` makes -/
def D.tb (d : D σ) : Bool := !(d.bv .w32 == 0#32)
@[simp] theorem tb_b (x : Bool) : (D.b x : D σ).tb = x := by cases x <;> rfl

/-- is `t` always 0 or 1? -/
def isBool : Tm → Bool
  | .leaf (.con .w32) n => Nat.beq n 0 || Nat.beq n 1
  | .node h _ _ _ _ =>
    match h with
    | .rel _ _ | .not | .inb | .inbn | .fdom _ | .grok | .ovf _ => true
    | _ => false
  | _ => false

theorem isBool_sound (I : Interp σ) (ρ : Nat → D σ) {t : Tm} (h : isBool t = true) :
    eval I ρ t = D.b (eval I ρ t).tb := by
  unfold isBool at h
  split at h
  · rename_i n
    simp only [Bool.or_eq_true] at h
    rcases h with h | h <;> (have h1 := Nat.eq_of_beq_eq_true h; subst h1; rfl)
  · split at h <;> first | contradiction | (simp only [eval, evalNode, tb_b])
  · contradiction

def mkNot (t : Tm) : Tm :=
  match t with
  | .leaf (.con .w32) n => bif Nat.beq (n % 2 ^ 32) 0 then cst .w32 1 else cst .w32 0
  | .node .not _ a _ _ => bif isBool a then a else .node .not 0 t .nil .nil
  | t => bif isBool t then .node .not 0 t .nil .nil else zero .w32 t

theorem b_true : (D.b true : D σ) = D.ofBv .w32 (BitVec.ofNat 32 1) := rfl
theorem b_false : (D.b false : D σ) = D.ofBv .w32 (BitVec.ofNat 32 0) := rfl

theorem not_node (I : Interp σ) (ρ : Nat → D σ) (n : Nat) (t b c : Tm) :
    eval I ρ (.node .not n t b c) = D.b (!(eval I ρ t).tb) := by
  simp only [eval, evalNode, D.tb, Bool.not_not]

theorem eval_mkNot (I : Interp σ) (ρ : Nat → D σ) (t : Tm) :
    eval I ρ (mkNot t) = D.b (!(eval I ρ t).tb) := by
  unfold mkNot
  split
  · rename_i n
    have e : (eval I ρ (.leaf (.con .w32) n)).tb = !(BitVec.ofNat 32 n == 0#32) := rfl
    rw [e]
    cases h : Nat.beq (n % 2 ^ 32) 0 with
    | true =>
      have h0 : BitVec.ofNat 32 n = 0#32 := by
        apply BitVec.eq_of_toNat_eq
        have := Nat.eq_of_beq_eq_true h
        simpa using this
      rw [h0]; simp only [Bool.cond_true, eval_cst]; rfl
    | false =>
      have h0 : (BitVec.ofNat 32 n == 0#32) = false := by
        apply beq_eq_false_iff_ne.mpr
        intro e
        have := congrArg BitVec.toNat e
        simp only [BitVec.toNat_ofNat] at this
        rw [this] at h
        simp at h
      rw [h0]; simp only [Bool.cond_false, eval_cst]; rfl
  · rename_i a _ _
    cases h : isBool a with
    | true =>
      simp only [Bool.cond_true, not_node, tb_b, Bool.not_not]
      exact isBool_sound I ρ h
    | false => exact not_node I ρ _ _ _ _
  · cases isBool _ with
    | true => exact not_node I ρ _ _ _ _
    | false =>
      simp only [Bool.cond_false, eval_zero, D.tb, Bool.not_not]

/-- a 0/1 term that is true where `t` is not zero -/
def mkNz (t : Tm) : Tm := bif isBool t then t else mkNot (mkNot t)

theorem eval_mkNz (I : Interp σ) (ρ : Nat → D σ) (t : Tm) : eval I ρ (mkNz t) = D.b (eval I ρ t).tb := by
  unfold mkNz
  cases h : isBool t with
  | true => exact isBool_sound I ρ h
  | false => simp only [Bool.cond_false, eval_mkNot, tb_b, Bool.not_not]

/-! ### narrow loads -/

theorem cut_z {a b : Nat} (x : BitVec a) (h : a ≤ b) : (x.setWidth b).setWidth a = x := by
  apply BitVec.eq_of_toNat_eq
  have := x.isLt
  have h2 : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) h
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le this h2), Nat.mod_eq_of_lt this]
theorem cut_s {a b : Nat} (x : BitVec a) (h : a ≤ b) : (x.signExtend b).setWidth a = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend]
  simp [hi, Nat.lt_of_lt_of_le hi h]
theorem zz {a b c : Nat} (x : BitVec a) (h : a ≤ b) : (x.setWidth b).setWidth c = x.setWidth c := by
  apply BitVec.eq_of_toNat_eq
  have := x.isLt
  have h2 : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) h
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le this h2)]
theorem ss {a b c : Nat} (x : BitVec a) (h : a ≤ b) (h' : b ≤ c) : (x.signExtend b).signExtend c = x.signExtend c := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le h', BitVec.toInt_signExtend_of_le h, BitVec.toInt_signExtend_of_le (Nat.le_trans h h')]
theorem zs {a b c : Nat} (x : BitVec a) (h : a < b) (h' : b ≤ c) : (x.setWidth b).signExtend c = x.setWidth c := by
  have hx := x.isLt
  have h2 : 2 ^ a ≤ 2 ^ (b-1) := Nat.pow_le_pow_right (by decide) (by omega)
  have h3 : 2 ^ b = 2 * 2 ^ (b-1) := by rw [← Nat.pow_succ']; congr 1; omega
  have hn : (x.setWidth b).toNat = x.toNat := by
    rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega)
  have hm : (x.setWidth b).msb = false := by
    rw [BitVec.msb_eq_false_iff_two_mul_lt, hn]; omega
  rw [BitVec.signExtend_eq_setWidth_of_msb_false hm]
  exact zz x (by omega)
theorem sw {a : Nat} (x : BitVec a) (h : a ≤ 32) : (x.signExtend 64).setWidth 32 = x.signExtend 32 := by
  rw [← ss x h (by decide : 32 ≤ 64)]
  exact cut_s _ (by decide)
theorem s_zero {a b : Nat} (x : BitVec a) (h : a ≤ b) : (x.signExtend b == 0#b) = (x.setWidth b == 0#b) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  constructor
  · intro e; have := cut_s x h; rw [e] at this; rw [← this]; simp
  · intro e; have := cut_z x h; rw [e] at this; rw [← this, BitVec.setWidth_zero]; apply BitVec.eq_of_toInt_eq; rw [BitVec.toInt_signExtend_of_le h]; simp

/-- the load without a sign, for one with a sign -/
def unsigned : LoadOp → LoadOp
  | .i32_8s => .i32_8u | .i32_16s => .i32_16u | .i64_8s => .i64_8u | .i64_16s => .i64_16u | .i64_32s => .i64_32u
  | op => op
def signedL : LoadOp → LoadOp
  | .i32_8u => .i32_8s | .i32_16u => .i32_16s | .i64_8u => .i64_8s | .i64_16u => .i64_16s | .i64_32u => .i64_32s
  | op => op
/-- the mask that a load with a sign needs to lose it -/
def loadMask : LoadOp → Nat
  | .i32_8s => 255 | .i64_8s => 255 | .i32_16s => 65535 | .i64_16s => 65535 | .i64_32s => 4294967295
  | _ => 0

/-! ### relations -/

/-- `t = 0`, where `t` is an integer term of width `w` -/
def mkEqz0 (w : Width) (t : Tm) : Tm :=
  match num w t with
  | some n => bif Nat.beq (n % 2 ^ wb w) 0 then cst .w32 1 else cst .w32 0
  | none =>
    bif isBool t && decide (w = .w32) then mkNot t
    else zero w t

theorem relT_eq (w : Width) (a b : BitVec (wb w)) : relT w .eq a b = (a == b) := by cases w <;> rfl

theorem eval_mkEqz0 (I : Interp σ) (ρ : Nat → D σ) (w : Width) (t : Tm) :
    eval I ρ (mkEqz0 w t) = D.b ((eval I ρ t).bv w == 0#(wb w)) := by
  unfold mkEqz0
  split
  · rename_i n hn
    rw [num_sound I ρ hn, D.bv_ofBv]
    cases h : Nat.beq (n % 2 ^ wb w) 0 with
    | true =>
      have h0 : BitVec.ofNat (wb w) n = 0#(wb w) := by
        apply BitVec.eq_of_toNat_eq
        have := Nat.eq_of_beq_eq_true h
        simpa using this
      rw [h0]; simp only [Bool.cond_true, eval_cst, beq_self_eq_true]; rfl
    | false =>
      have h0 : (BitVec.ofNat (wb w) n == 0#(wb w)) = false := by
        apply beq_eq_false_iff_ne.mpr
        intro e
        have := congrArg BitVec.toNat e
        simp only [BitVec.toNat_ofNat] at this
        rw [this] at h
        simp at h
      rw [h0]; simp only [Bool.cond_false, eval_cst]; rfl
  · cases h : (isBool t && decide (w = .w32)) with
    | true =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨_, hw⟩ := h
      subst hw
      simp only [Bool.cond_true, eval_mkNot, D.tb, Bool.not_not]
    | false => simp only [Bool.cond_false, eval_zero]

/-- the bits of a load with a sign that is extended to width `w` -/
def signBits (w : Width) (l : LoadOp) : Option Nat :=
  match w, l with
  | .w32, .i32_8s => some 8 | .w32, .i32_16s => some 16
  | .w64, .i64_8s => some 8 | .w64, .i64_16s => some 16 | .w64, .i64_32s => some 32
  | _, _ => none

/-- the number `v`, cut to `k` bits, if it is their extension with a sign -/
def cutN (w : Width) (k v : Nat) : Option Nat :=
  let y := v % 2 ^ k
  bif Nat.beq (bif Nat.blt y (2 ^ (k - 1)) then y else y + 2 ^ wb w - 2 ^ k) v then some y else none

/-- `t` as a test for zero: a comparison of a load with a sign, written without the sign -/
def plainEq (w : Width) (t : Tm) : Tm :=
  match t with
  | .node (.sum w') c (.node (.ld l) n m a z) r _ =>
    match signBits w l with
    | some k =>
      bif decide (w' = w) && (Nat.beq c 1 || Nat.beq c (2 ^ wb w - 1)) then
        match num w r with
        | some e =>
          match cutN w k ((bif Nat.beq c 1 then 2 ^ wb w - e % 2 ^ wb w else e) % 2 ^ wb w) with
          | some y => .node (.sum w) 1 (.node (.ld (unsigned l)) n m a z) (cst w (2 ^ wb w - y)) .nil
          | none => t
        | none => match r with
          | .node (.sum w'') c' (.node (.ld l') n' m' a' z') r' _ =>
            bif decide (w'' = w) && decide (l' = l) && Nat.beq c' ((2 ^ wb w - c) % 2 ^ wb w) && decide (num w r' = some 0) then
              .node (.sum w) c (.node (.ld (unsigned l)) n m a z)
                (.node (.sum w) c' (.node (.ld (unsigned l)) n' m' a' z') r' .nil) .nil
            else t
          | _ => t
      else t
    | none => t
  | t => t

theorem cutN_sound {w : Width} {k v y : Nat} (hk : 0 < k) (hkw : k ≤ wb w) (h : cutN w k v = some y) :
    (BitVec.ofNat k v).signExtend (wb w) = BitVec.ofNat (wb w) v ∧ y = v % 2 ^ k := by
  simp only [cutN] at h
  cases hc : Nat.beq (bif Nat.blt (v % 2 ^ k) (2 ^ (k - 1)) then v % 2 ^ k else v % 2 ^ k + 2 ^ wb w - 2 ^ k) v with
  | false => rw [hc] at h; simp at h
  | true =>
    rw [hc] at h
    simp only [Bool.cond_true, Option.some.injEq] at h
    refine ⟨?_, h.symm⟩
    have hc := Nat.eq_of_beq_eq_true hc
    have h2 : 2 ^ k ≤ 2 ^ wb w := Nat.pow_le_pow_right (by decide) hkw
    have h3 : 2 ^ k = 2 * 2 ^ (k-1) := by rw [← Nat.pow_succ']; congr 1; omega
    have h4 := Nat.mod_lt v (Nat.pow_pos (n := k) (by decide : 0 < 2))
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_signExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.msb_eq_decide,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show v % 2 ^ k < 2 ^ wb w by omega)]
    by_cases hb : v % 2 ^ k < 2 ^ (k-1)
    · rw [Nat.blt_eq.mpr hb] at hc
      simp only [Bool.cond_true] at hc
      rw [if_neg (by simp only [decide_eq_true_eq]; omega)]
      rw [Nat.mod_eq_of_lt (show v < 2 ^ wb w by omega)]
      omega
    · have : Nat.blt (v % 2 ^ k) (2 ^ (k-1)) = false := by
        cases hh : Nat.blt (v % 2 ^ k) (2 ^ (k-1)) with
        | false => rfl
        | true => exact absurd (Nat.blt_eq.mp hh) hb
      rw [this] at hc
      simp only [Bool.cond_false] at hc
      rw [if_pos (by simp only [decide_eq_true_eq]; omega)]
      rw [Nat.mod_eq_of_lt (show v < 2 ^ wb w by omega)]
      omega

theorem ext_inj {a b : Nat} (h : a ≤ b) (x y : BitVec a) :
    (x.signExtend b = y.signExtend b) = (x.setWidth b = y.setWidth b) := by
  apply propext
  constructor
  · intro e
    have := congrArg (BitVec.setWidth a) e
    rw [cut_s x h, cut_s y h] at this
    rw [this]
  · intro e
    have := congrArg (BitVec.setWidth a) e
    rw [cut_z x h, cut_z y h] at this
    rw [this]

/-- a load with a sign and the one without extend the same bits -/
theorem sign_ld (w : Width) (l : LoadOp) (k : Nat) (h : signBits w l = some k) (m : Mem) (ea : Nat) :
    0 < k ∧ k ≤ wb w ∧ ∃ x : BitVec k, (D.v (rd l m ea) : D σ).bv w = x.signExtend (wb w) ∧
      (D.v (rd (unsigned l) m ea) : D σ).bv w = x.setWidth (wb w) := by
  unfold signBits at h
  split at h <;> first
    | contradiction
    | (cases h; exact ⟨by decide, by decide, _, rfl, rfl⟩)

theorem unit_sum {W : Nat} (c : BitVec W) (x e : BitVec W) (hc : c = 1#W ∨ c = -1#W) :
    (c * x + e = 0#W) = (x = -(c * e)) := by
  apply propext
  rcases hc with h | h <;> subst h
  · rw [BitVec.one_mul, BitVec.one_mul]
    constructor
    · intro h
      have := congrArg (· - e) h
      simpa [BitVec.add_sub_cancel] using this
    · intro h; rw [h]; simp [BitVec.add_comm, BitVec.add_right_neg]
  · rw [BitVec.neg_mul, BitVec.neg_mul, BitVec.one_mul, BitVec.one_mul, BitVec.neg_neg]
    constructor
    · intro h
      have := congrArg (x + ·) h
      simp only [← BitVec.add_assoc, BitVec.add_right_neg, BitVec.zero_add, BitVec.add_zero] at this
      exact this.symm
    · intro h; rw [h, BitVec.add_comm]; exact BitVec.add_right_neg _

theorem neg_num (w : Width) (n : Nat) : -(BitVec.ofNat (wb w) n) = BitVec.ofNat (wb w) (2 ^ wb w - n % 2 ^ wb w) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_neg, BitVec.toNat_ofNat, BitVec.toNat_ofNat]

theorem plainEq_sound (I : Interp σ) (ρ : Nat → D σ) (w : Width) (t : Tm) :
    ((eval I ρ (plainEq w t)).bv w == 0#(wb w)) = ((eval I ρ t).bv w == 0#(wb w)) := by
  have m1 : BitVec.ofNat (wb w) (2 ^ wb w - 1) = -1#(wb w) := by cases w <;> decide
  unfold plainEq
  split
  · rename_i w' c l n m a z r z2
    split
    · rename_i k hk
      cases hc : (decide (w' = w) && (Nat.beq c 1 || Nat.beq c (2 ^ wb w - 1))) with
      | false => rfl
      | true =>
        simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hc
        obtain ⟨h1, h2⟩ := hc
        subst h1
        have hu : BitVec.ofNat (wb w') c = 1#_ ∨ BitVec.ofNat (wb w') c = -1#_ := by
          rcases h2 with h | h
          · left; rw [Nat.eq_of_beq_eq_true h]
          · right; rw [Nat.eq_of_beq_eq_true h, m1]
        obtain ⟨k0, kw, x, ex, eu⟩ := sign_ld (σ := σ) w' l k hk (eval I ρ m).mem (((eval I ρ a).bv .w32).toNat + n)
        have ex' : (eval I ρ (.node (.ld l) n m a z)).bv w' = x.signExtend (wb w') := ex
        have eu' : (eval I ρ (.node (.ld (unsigned l)) n m a z)).bv w' = x.setWidth (wb w') := eu
        simp only [Bool.cond_true]
        split
        · rename_i e he
          split
          · rename_i y hy
            obtain ⟨c1, c2⟩ := cutN_sound k0 kw hy
            rw [bv_sum, bv_sum, ex', eu', eval_cst, D.bv_ofBv, num_sound I ρ he, D.bv_ofBv]
            apply Bool.eq_iff_iff.mpr
            simp only [beq_iff_eq]
            rw [unit_sum _ _ _ (Or.inl rfl), unit_sum _ _ _ hu]
            have hv : BitVec.ofNat (wb w') ((bif Nat.beq c 1 then 2 ^ wb w' - e % 2 ^ wb w' else e) % 2 ^ wb w') =
                -(BitVec.ofNat _ c * BitVec.ofNat _ e) := by
              rw [ofNat_mod]
              cases h1 : Nat.beq c 1 with
              | true => rw [Nat.eq_of_beq_eq_true h1]; simp only [Bool.cond_true, BitVec.one_mul]; exact (neg_num w' e).symm
              | false =>
                rcases h2 with h | h
                · rw [h1] at h; contradiction
                · rw [Nat.eq_of_beq_eq_true h, m1]; simp only [Bool.cond_false]; rw [BitVec.neg_mul, BitVec.one_mul, BitVec.neg_neg]
            rw [← hv, ← c1, ext_inj kw]
            have hy2 : y < 2 ^ wb w' := by
              rw [c2]
              exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.pow_pos (by decide))) (Nat.pow_le_pow_right (by decide) kw)
            have : -(1#(wb w') * BitVec.ofNat (wb w') (2 ^ wb w' - y)) = (BitVec.ofNat k
                ((bif Nat.beq c 1 then 2 ^ wb w' - e % 2 ^ wb w' else e) % 2 ^ wb w')).setWidth (wb w') := by
              rw [BitVec.one_mul]
              apply BitVec.eq_of_toNat_eq
              rw [BitVec.toNat_neg, BitVec.toNat_ofNat, BitVec.toNat_setWidth, BitVec.toNat_ofNat, ← c2, Nat.mod_eq_of_lt hy2]
              by_cases h0 : y = 0
              · subst h0; simp
              · rw [Nat.mod_eq_of_lt (show 2 ^ wb w' - y < 2 ^ wb w' by omega), Nat.mod_eq_of_lt (by omega)]; omega
            rw [this]
          · rfl
        · split
          · rename_i w'' c' l' n' m' a' z' r' z3 _
            cases hd : (decide (w'' = w') && decide (l' = l) && Nat.beq c' ((2 ^ wb w' - c) % 2 ^ wb w') &&
                decide (num w' r' = some 0)) with
            | false => rfl
            | true =>
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hd
              obtain ⟨⟨⟨d1, d2⟩, d3⟩, d4⟩ := hd
              subst d1; subst d2
              have d3 := Nat.eq_of_beq_eq_true d3
              obtain ⟨_, _, y, ey, ev⟩ := sign_ld (σ := σ) w'' l' k hk (eval I ρ m').mem (((eval I ρ a').bv .w32).toNat + n')
              have ey' : (eval I ρ (.node (.ld l') n' m' a' z')).bv w'' = y.signExtend (wb w'') := ey
              have ev' : (eval I ρ (.node (.ld (unsigned l')) n' m' a' z')).bv w'' = y.setWidth (wb w'') := ev
              have hneg : BitVec.ofNat (wb w'') c' = - BitVec.ofNat (wb w'') c := by
                rw [d3, ofNat_mod, neg_num]
                congr 1
                rcases h2 with h | h <;> rw [Nat.eq_of_beq_eq_true h] <;> cases w'' <;> rfl
              simp only [Bool.cond_true]
              rw [bv_sum, bv_sum, bv_sum, bv_sum, ex', eu', ey', ev', num_sound I ρ d4, D.bv_ofBv, hneg]
              apply Bool.eq_iff_iff.mpr
              simp only [beq_iff_eq]
              rw [unit_sum _ _ _ hu, unit_sum _ _ _ hu]
              have q : ∀ X : BitVec (wb w''), -(BitVec.ofNat (wb w'') c * (-BitVec.ofNat (wb w'') c * X + BitVec.ofNat (wb w'') 0)) = X := by
                intro X
                rcases hu with h | h <;> rw [h] <;> simp
              rw [q, q, ext_inj kw]
          · rfl
    · rfl
  · rfl

/-- the same, past an extension and a shift to the right -/
def mkEqz (w : Width) (t : Tm) : Tm :=
  match t with
  | .node h n a b c =>
    match h with
    | .cvt .extendI32U => bif decide (w = .w64) then mkEqz0 .w32 a else mkEqz0 w t
    | .cvt .extendI32S => bif decide (w = .w64) then mkEqz0 .w32 a else mkEqz0 w t
    | .ld op => mkEqz0 w (.node (.ld (unsigned op)) n a b c)
    | .sum _ => mkEqz0 w (plainEq w t)
    | .bin w' .shrU =>
      match num w b with
      | some k => bif decide (w' = w) && Nat.blt k (wb w) then .node (.rel w .ltU) 0 a (cst w (2 ^ k)) .nil else mkEqz0 w t
      | none => mkEqz0 w t
    | .bin w' .divU =>
      match num w b with
      | some k => bif decide (w' = w) && Nat.blt 0 k && Nat.blt k (2 ^ wb w) then .node (.rel w .ltU) 0 a b .nil else mkEqz0 w t
      | none => mkEqz0 w t
    | _ => mkEqz0 w t
  | t => mkEqz0 w t

theorem ld_zero (w : Width) (op : LoadOp) (m : Mem) (ea : Nat) :
    ((D.v (rd (unsigned op) m ea) : D σ).bv w == 0#(wb w)) = ((D.v (rd op m ea) : D σ).bv w == 0#(wb w)) := by
  cases op <;> (try rfl) <;> cases w <;> (try rfl) <;> exact (s_zero _ (by decide)).symm

theorem shrU_nat (w : Width) (x : BitVec (wb w)) (k : Nat) (h : k < wb w) :
    (binT w .shrU x (BitVec.ofNat _ k)).toNat = x.toNat / 2 ^ k := by
  cases w
  · have h : k < 32 := h
    have e : (BitVec.ofNat 32 k &&& 31#32).toNat = k := by
      rw [BitVec.toNat_and, BitVec.toNat_ofNat]
      show k % 2 ^ 32 &&& (2 ^ 5 - 1) = k
      rw [Nat.and_two_pow_sub_one_eq_mod]; omega
    show (x >>> (BitVec.ofNat 32 k &&& 31#32).toNat).toNat = _
    rw [e, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  · have h : k < 64 := h
    have e : (BitVec.ofNat 64 k &&& 63#64).toNat = k := by
      rw [BitVec.toNat_and, BitVec.toNat_ofNat]
      show k % 2 ^ 64 &&& (2 ^ 6 - 1) = k
      rw [Nat.and_two_pow_sub_one_eq_mod]; omega
    show (x >>> (BitVec.ofNat 64 k &&& 63#64).toNat).toNat = _
    rw [e, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem eval_mkEqz (I : Interp σ) (ρ : Nat → D σ) (w : Width) (t : Tm) :
    eval I ρ (mkEqz w t) = D.b ((eval I ρ t).bv w == 0#(wb w)) := by
  have ext : ∀ x : BitVec 32, (x == 0#32) = (x.setWidth 64 == 0#64) ∧ (x == 0#32) = (x.signExtend 64 == 0#64) := by
    intro x
    have h : (x == 0#32) = (x.setWidth 64 == 0#64) := by
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq]
      constructor
      · intro e; rw [e]; rfl
      · intro e; have := cut_z x (by decide : 32 ≤ 64); rw [e] at this; rw [← this]; rfl
    exact ⟨h, h.trans (s_zero x (by decide)).symm⟩
  unfold mkEqz
  split
  · rename_i h n a b c
    split
    · cases hw : decide (w = .w64) with
      | false => simp only [Bool.cond_false]; exact eval_mkEqz0 I ρ w _
      | true => have := of_decide_eq_true hw; subst this; simp only [Bool.cond_true]; rw [eval_mkEqz0]; exact congrArg D.b (ext _).1
    · cases hw : decide (w = .w64) with
      | false => simp only [Bool.cond_false]; exact eval_mkEqz0 I ρ w _
      | true => have := of_decide_eq_true hw; subst this; simp only [Bool.cond_true]; rw [eval_mkEqz0]; exact congrArg D.b (ext _).2
    · rw [eval_mkEqz0]; exact congrArg D.b (ld_zero _ _ _ _)
    · rw [eval_mkEqz0]; exact congrArg D.b (plainEq_sound I ρ w _)
    · rename_i w'
      split
      · rename_i k hk
        cases hc : (decide (w' = w) && Nat.blt k (wb w)) with
        | false => simp only [Bool.cond_false]; exact eval_mkEqz0 I ρ w _
        | true =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          obtain ⟨h1, h2⟩ := hc
          subst h1
          have h2 : k < wb w' := Nat.le_of_ble_eq_true h2
          simp only [Bool.cond_true, eval, evalNode, eval_cst, D.bv_ofBv]
          rw [num_sound I ρ hk, D.bv_ofBv]
          congr 1
          have hl : relT w' .ltU ((eval I ρ a).bv w') (BitVec.ofNat _ (2 ^ k)) =
              decide (((eval I ρ a).bv w').toNat < 2 ^ k) := by
            have : 2 ^ k < 2 ^ wb w' := Nat.pow_lt_pow_right (by decide) h2
            cases w' <;> simp only [relT, I32.rel, I64.rel, BitVec.ult, BitVec.toNat_ofNat] <;>
              rw [Nat.mod_eq_of_lt this]
          rw [hl]
          apply Bool.eq_iff_iff.mpr
          simp only [decide_eq_true_eq, beq_iff_eq]
          rw [← BitVec.toNat_inj, shrU_nat w' _ k h2]
          show _ ↔ _ = (BitVec.ofNat _ 0).toNat
          rw [BitVec.toNat_ofNat, Nat.zero_mod, Nat.div_eq_zero_iff]
          have : 0 < 2 ^ k := Nat.pow_pos (by decide)
          omega
      · exact eval_mkEqz0 I ρ w _
    · rename_i w'
      split
      · rename_i k hk
        cases hc : (decide (w' = w) && Nat.blt 0 k && Nat.blt k (2 ^ wb w)) with
        | false => simp only [Bool.cond_false]; exact eval_mkEqz0 I ρ w _
        | true =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          obtain ⟨⟨h1, h2⟩, h3⟩ := hc
          subst h1
          have h2 : 0 < k := Nat.le_of_ble_eq_true h2
          have h3 : k < 2 ^ wb w' := Nat.le_of_ble_eq_true h3
          have hb : ((eval I ρ b).bv w').toNat = k := by
            rw [num_sound I ρ hk, D.bv_ofBv, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h3
          simp only [Bool.cond_true, eval, evalNode, D.bv_ofBv]
          congr 1
          have hl : relT w' .ltU ((eval I ρ a).bv w') ((eval I ρ b).bv w') =
              decide (((eval I ρ a).bv w').toNat < ((eval I ρ b).bv w').toNat) := by cases w' <;> rfl
          have hd : binT w' .divU ((eval I ρ a).bv w') ((eval I ρ b).bv w') = (eval I ρ a).bv w' / (eval I ρ b).bv w' := by
            cases w'
            · have : I32.isZero ((eval I ρ b).bv .w32) = false := by
                rw [I32.isZero_eq]; apply beq_eq_false_iff_ne.mpr; intro e; rw [e] at hb; simp at hb; omega
              exact congrArg (fun z => bif z then (0#32) else _) this
            · have : I64.isZero ((eval I ρ b).bv .w64) = false := by
                rw [I64.isZero_eq]; apply beq_eq_false_iff_ne.mpr; intro e; rw [e] at hb; simp at hb; omega
              exact congrArg (fun z => bif z then (0#64) else _) this
          rw [hl, hd, hb]
          apply Bool.eq_iff_iff.mpr
          simp only [decide_eq_true_eq, beq_iff_eq]
          rw [← BitVec.toNat_inj, BitVec.toNat_udiv, hb]
          show _ ↔ _ = (BitVec.ofNat _ 0).toNat
          rw [BitVec.toNat_ofNat, Nat.zero_mod, Nat.div_eq_zero_iff]
          omega
      · exact eval_mkEqz0 I ρ w _
    · exact eval_mkEqz0 I ρ _ _
  · exact eval_mkEqz0 I ρ _ _

/-- the coefficient in front of a sum, for a canonical sign -/
def lead (w : Width) : Tm → Nat
  | .node (.sum w') k _ _ _ => bif decide (w' = w) then k else 0
  | _ => 0

/-- `a = b` -/
def mkEq (w : Width) (a b : Tm) : Tm :=
  let d := mkSub w a b
  bif Nat.ble (2 ^ (wb w - 1)) (lead w d) then mkEqz w (mkScale w (2 ^ wb w - 1) d) else mkEqz w d

theorem sub_eq_zero' {n : Nat} (a b : BitVec n) : (a - b == 0#n) = (a == b) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  constructor
  · intro h
    have := congrArg (· + b) h
    simpa [BitVec.sub_add_cancel] using this
  · intro h; subst h; exact BitVec.sub_self a

theorem neg_eq_zero' {n : Nat} (a : BitVec n) : (-a == 0#n) = (a == 0#n) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  constructor
  · intro h
    have := congrArg (- ·) h
    simpa using this
  · intro h; subst h; simp

theorem eval_mkEq (I : Interp σ) (ρ : Nat → D σ) (w : Width) (a b : Tm) :
    eval I ρ (mkEq w a b) = D.b ((eval I ρ a).bv w == (eval I ρ b).bv w) := by
  unfold mkEq
  have h : BitVec.ofNat (wb w) (2 ^ wb w - 1) = -1#(wb w) := by cases w <;> decide
  have key : ∀ c : Bool, eval I ρ (bif c then mkEqz w (mkScale w (2 ^ wb w - 1) (mkSub w a b))
      else mkEqz w (mkSub w a b)) = D.b ((eval I ρ a).bv w == (eval I ρ b).bv w) := by
    intro c
    cases c with
    | true =>
      simp only [Bool.cond_true, eval_mkEqz, eval_mkScale, eval_mkSub, D.bv_ofBv]
      rw [h, BitVec.neg_mul, BitVec.one_mul, neg_eq_zero', sub_eq_zero']
    | false => simp only [Bool.cond_false, eval_mkEqz, eval_mkSub, D.bv_ofBv, sub_eq_zero']
  exact key _

theorem binT_add (w : Width) (a b : BitVec (wb w)) : binT w .add a b = a + b := by cases w <;> rfl
theorem binT_sub (w : Width) (a b : BitVec (wb w)) : binT w .sub a b = a - b := by cases w <;> rfl
theorem binT_and (w : Width) (a b : BitVec (wb w)) : binT w .and a b = a &&& b := by cases w <;> rfl
theorem binT_or (w : Width) (a b : BitVec (wb w)) : binT w .or a b = a ||| b := by cases w <;> rfl
theorem binT_xor (w : Width) (a b : BitVec (wb w)) : binT w .xor a b = a ^^^ b := by cases w <;> rfl

theorem binT_mul (w : Width) (a b : BitVec (wb w)) : binT w .mul a b = a * b := by cases w <;> rfl

theorem binT_shl (w : Width) (a : BitVec (wb w)) (y : Nat) (h : y < wb w) :
    binT w .shl a (BitVec.ofNat _ y) = BitVec.ofNat _ (2 ^ y) * a := by
  cases w
  · have h : y < 32 := h
    have e : (BitVec.ofNat 32 y &&& 31#32).toNat = y := by
      rw [BitVec.toNat_and, BitVec.toNat_ofNat]
      show y % 2 ^ 32 &&& (2 ^ 5 - 1) = y
      rw [Nat.and_two_pow_sub_one_eq_mod]; omega
    show a <<< (BitVec.ofNat 32 y &&& 31#32).toNat = BitVec.ofNat 32 (2 ^ y) * a
    rw [e]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_mul_mod, Nat.mul_comm]
  · have h : y < 64 := h
    have e : (BitVec.ofNat 64 y &&& 63#64).toNat = y := by
      rw [BitVec.toNat_and, BitVec.toNat_ofNat]
      show y % 2 ^ 64 &&& (2 ^ 6 - 1) = y
      rw [Nat.and_two_pow_sub_one_eq_mod]; omega
    show a <<< (BitVec.ofNat 64 y &&& 63#64).toNat = BitVec.ofNat 64 (2 ^ y) * a
    rw [e]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_mul_mod, Nat.mul_comm]

theorem isZero32_false {b : BitVec 32} (h : b.toNat ≠ 0) : I32.isZero b = false := by
  rw [I32.isZero_eq]; apply beq_eq_false_iff_ne.mpr; intro e; apply h; rw [e]; rfl
theorem isZero64_false {b : BitVec 64} (h : b.toNat ≠ 0) : I64.isZero b = false := by
  rw [I64.isZero_eq]; apply beq_eq_false_iff_ne.mpr; intro e; apply h; rw [e]; rfl

theorem binT_divU (w : Width) (a b : BitVec (wb w)) (h : b.toNat ≠ 0) : binT w .divU a b = a / b := by
  cases w
  · exact congrArg (fun z => bif z then (0#32) else (a / b : BitVec 32)) (isZero32_false h)
  · exact congrArg (fun z => bif z then (0#64) else (a / b : BitVec 64)) (isZero64_false h)
theorem binT_remU (w : Width) (a b : BitVec (wb w)) (h : b.toNat ≠ 0) : binT w .remU a b = a % b := by
  cases w
  · exact congrArg (fun z => bif z then (0#32) else (a % b : BitVec 32)) (isZero32_false h)
  · exact congrArg (fun z => bif z then (0#64) else (a % b : BitVec 64)) (isZero64_false h)

/-- an upper bound of the unsigned value -/
def ubd : Width → Tm → Option Nat
  | w, .leaf (.con w') n => if w' = w then some n else none
  | w, .node h n a b c =>
    bif isBool (.node h n a b c) && decide (w = .w32) then some 1 else
    match h with
    | .ld .i32_8u => if w = .w32 then some 255 else none
    | .ld .i64_8u => if w = .w64 then some 255 else none
    | .ld .i32_16u => if w = .w32 then some 65535 else none
    | .ld .i64_16u => if w = .w64 then some 65535 else none
    | .ld .i64_32u => if w = .w64 then some 4294967295 else none
    | .cvt .extendI32U => if w = .w64 then some ((ubd .w32 a).getD 4294967295) else none
    | .sum w' => if w' = w then (match ubd w a, ubd w b with
      | some u, some v => bif Nat.blt (n * u + v) (2 ^ wb w) then some (n * u + v) else none
      | _, _ => none) else none
    | .bin w' .and => if w' = w then num w b else none
    | .bin w' .remU => if w' = w then (match num w b with
      | some n => bif Nat.blt 0 n && Nat.blt n (2 ^ wb w) then some (n - 1) else none
      | none => none) else none
    | .bin w' .shrU => if w' = w then (match num w b with
      | some k => bif Nat.blt 0 k && Nat.blt k (wb w) then some ((ubd w a).getD (2 ^ wb w - 1) / 2 ^ k) else none
      | none => none) else none
    | .bin w' .divU => if w' = w then (match num w b with
      | some k => bif Nat.blt 0 k && Nat.blt k (2 ^ wb w) then some ((ubd w a).getD (2 ^ wb w - 1) / k) else none
      | none => none) else none
    | .bin w' .or => if w' = w then (match ubd w a, ubd w b with
      | some u, some v => some (2 ^ (Nat.log2 (max u v) + 1) - 1)
      | _, _ => none) else none
    | .bin w' .xor => if w' = w then (match ubd w a, ubd w b with
      | some u, some v => some (2 ^ (Nat.log2 (max u v) + 1) - 1)
      | _, _ => none) else none
    | _ => none
  | _, _ => none

theorem getD_le {W : Nat} {o : Option Nat} {x : BitVec W} (h : ∀ u, o = some u → x.toNat ≤ u) :
    x.toNat ≤ o.getD (2 ^ W - 1) := by
  cases o with
  | none => exact Nat.le_sub_one_of_lt x.isLt
  | some u => exact h u rfl

theorem bits_le {x y u v : Nat} (hx : x ≤ u) (hy : y ≤ v) :
    x < 2 ^ (Nat.log2 (max u v) + 1) ∧ y < 2 ^ (Nat.log2 (max u v) + 1) := by
  have h : max u v < 2 ^ (Nat.log2 (max u v) + 1) := Nat.lt_log2_self
  have h1 := Nat.le_max_left u v
  have h2 := Nat.le_max_right u v
  omega

theorem ubd_sound (I : Interp σ) (ρ : Nat → D σ) : ∀ (w : Width) (t : Tm) (u : Nat), ubd w t = some u →
    ((eval I ρ t).bv w).toNat ≤ u
  | w, .leaf h0 n, u, h => by
    cases h0 <;> simp only [ubd, reduceCtorEq] at h
    split at h
    · rename_i hw
      cases h; subst hw
      simp only [eval, evalLeaf, D.bv_ofBv, BitVec.toNat_ofNat]
      exact Nat.mod_le _ _
    · contradiction
  | w, .node h' n a b c, u, h => by
    have iha := fun w => ubd_sound I ρ w a
    have ihb := fun w => ubd_sound I ρ w b
    unfold ubd at h
    cases hb : (isBool (.node h' n a b c) && decide (w = .w32)) with
    | true =>
      rw [hb] at h
      simp only [Bool.cond_true, Option.some.injEq] at h
      subst h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
      obtain ⟨h1, h2⟩ := hb
      subst h2
      rw [isBool_sound I ρ h1, D.bv_b]
      cases (eval I ρ (.node h' n a b c)).tb <;> decide
    | false =>
      rw [hb] at h
      simp only [Bool.cond_false] at h
      have small : ∀ v : Width, ∀ k, k < 2 ^ wb v → (BitVec.ofNat (wb v) k).toNat = k := fun v k h => by
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h
      split at h <;> (try contradiction) <;> split at h <;> (try contradiction) <;> rename_i hw
      case h_1 | h_2 | h_3 | h_4 | h_5 =>
        cases h; subst hw
        simp only [eval, evalNode, rd, D.bv, BitVec.toNat_setWidth]
        exact Nat.le_trans (Nat.mod_le _ _) (Nat.le_of_lt_succ (BitVec.isLt _))
      case h_6 =>
        cases h; subst hw
        have := getD_le (W := 32) (iha .w32)
        simp only [eval, evalNode, cvtT, D.bv]
        exact Nat.le_trans (by rw [BitVec.toNat_setWidth]; exact Nat.mod_le _ _) this
      case h_7 =>
        subst hw
        split at h
        · rename_i p q hp hq
          revert h
          cases hb : Nat.blt (n * p + q) (2 ^ wb _) with
          | false => intro h; simp at h
          | true =>
            intro h
            simp only [Bool.cond_true, Option.some.injEq] at h
            subst h
            have h1 := iha _ p hp
            have h2 := ihb _ q hq
            rw [bv_sum, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
            refine Nat.le_trans (Nat.mod_le _ _) (Nat.add_le_add (Nat.le_trans (Nat.mod_le _ _) ?_) h2)
            exact Nat.mul_le_mul (Nat.mod_le _ _) h1
        · contradiction
      case h_8 =>
        subst hw
        have hn := num_sound I ρ h
        simp only [eval, evalNode, D.bv_ofBv]
        rw [hn, D.bv_ofBv, binT_and, BitVec.toNat_and, BitVec.toNat_ofNat]
        exact Nat.le_trans Nat.and_le_right (Nat.mod_le _ _)
      case h_9 =>
        subst hw
        split at h
        · rename_i k hk
          revert h
          cases hb : (Nat.blt 0 k && Nat.blt k (2 ^ wb _)) with
          | false => intro h; simp at h
          | true =>
            intro h
            simp only [Bool.cond_true, Option.some.injEq] at h
            subst h
            simp only [Bool.and_eq_true] at hb
            have h1 : 0 < k := Nat.le_of_ble_eq_true hb.1
            have h2 := Nat.le_of_ble_eq_true hb.2
            have hn := num_sound I ρ hk
            simp only [eval, evalNode, D.bv_ofBv]
            rw [hn, D.bv_ofBv, binT_remU _ _ _ (by rw [small _ _ h2]; omega), BitVec.toNat_umod, small _ _ h2]
            exact Nat.le_sub_one_of_lt (Nat.mod_lt _ h1)
        · contradiction
      case h_10 =>
        subst hw
        split at h
        · rename_i k hk
          revert h
          cases hb : (Nat.blt 0 k && Nat.blt k (wb _)) with
          | false => intro h; simp at h
          | true =>
            intro h
            simp only [Bool.cond_true, Option.some.injEq] at h
            subst h
            simp only [Bool.and_eq_true] at hb
            have h2 := Nat.le_of_ble_eq_true hb.2
            have hn := num_sound I ρ hk
            simp only [eval, evalNode, D.bv_ofBv]
            rw [hn, D.bv_ofBv, shrU_nat _ _ _ h2]
            exact Nat.div_le_div_right (getD_le (iha _))
        · contradiction
      case h_11 =>
        subst hw
        split at h
        · rename_i k hk
          revert h
          cases hb : (Nat.blt 0 k && Nat.blt k (2 ^ wb _)) with
          | false => intro h; simp at h
          | true =>
            intro h
            simp only [Bool.cond_true, Option.some.injEq] at h
            subst h
            simp only [Bool.and_eq_true] at hb
            have h1 : 0 < k := Nat.le_of_ble_eq_true hb.1
            have h2 := Nat.le_of_ble_eq_true hb.2
            have hn := num_sound I ρ hk
            simp only [eval, evalNode, D.bv_ofBv]
            rw [hn, D.bv_ofBv, binT_divU _ _ _ (by rw [small _ _ h2]; omega), BitVec.toNat_udiv, small _ _ h2]
            exact Nat.div_le_div_right (getD_le (iha _))
        · contradiction
      case h_12 | h_13 =>
        subst hw
        split at h
        · rename_i p q hp hq
          cases h
          have h1 := bits_le (iha _ p hp) (ihb _ q hq)
          simp only [eval, evalNode, D.bv_ofBv]
          first
            | rw [binT_or, BitVec.toNat_or]; exact Nat.le_sub_one_of_lt (Nat.or_lt_two_pow h1.1 h1.2)
            | rw [binT_xor, BitVec.toNat_xor]; exact Nat.le_sub_one_of_lt (Nat.xor_lt_two_pow h1.1 h1.2)
        · contradiction

/-- `a` is below the constant `b` by its bound -/
def ltBig (w : Width) (a b : Tm) : Bool :=
  match num w b, ubd w a with
  | some y, some u => Nat.blt u y && Nat.blt y (2 ^ wb w)
  | _, _ => false

theorem ltBig_sound (I : Interp σ) (ρ : Nat → D σ) {w : Width} {a b : Tm} (h : ltBig w a b = true) :
    ((eval I ρ a).bv w).toNat < ((eval I ρ b).bv w).toNat := by
  unfold ltBig at h
  split at h
  · rename_i y u hy hu
    simp only [Bool.and_eq_true] at h
    have h1 : u < y := Nat.le_of_ble_eq_true h.1
    have h2 : y < 2 ^ wb w := Nat.le_of_ble_eq_true h.2
    rw [num_sound I ρ hy, D.bv_ofBv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2]
    exact Nat.lt_of_le_of_lt (ubd_sound I ρ w a u hu) h1
  · contradiction

/-- `x / c < b` is `x < c * b` -/
def ltDiv (w : Width) (a b : Tm) : Option (Tm × Nat) :=
  match a, num w b with
  | .node (.bin w' .divU) _ x c _, some y =>
    match num w c with
    | some c => bif decide (w' = w) && Nat.blt 0 (c * y) && Nat.blt (c * y) (2 ^ wb w) && Nat.blt y (2 ^ wb w) && Nat.blt c (2 ^ wb w)
        then some (x, c * y) else none
    | none => none
  | _, _ => none

theorem ltDiv_sound (I : Interp σ) (ρ : Nat → D σ) {w : Width} {a b x : Tm} {n : Nat} (h : ltDiv w a b = some (x, n)) :
    n < 2 ^ wb w ∧ (((eval I ρ a).bv w).toNat < ((eval I ρ b).bv w).toNat ↔ ((eval I ρ x).bv w).toNat < n) := by
  unfold ltDiv at h
  split at h
  · rename_i w' _ x' c _ y hy
    split at h
    · rename_i c' hc
      revert h
      cases hb : (decide (w' = w) && Nat.blt 0 (c' * y) && Nat.blt (c' * y) (2 ^ wb w) && Nat.blt y (2 ^ wb w) &&
        Nat.blt c' (2 ^ wb w)) with
      | false => intro h; simp at h
      | true =>
        intro h
        simp only [Bool.cond_true, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨e1, e2⟩ := h
        subst e1; subst e2
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
        obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hb
        subst h1
        have h2 : 0 < c' * y := Nat.le_of_ble_eq_true h2
        have h3 : c' * y < _ := Nat.le_of_ble_eq_true h3
        have h4 : y < _ := Nat.le_of_ble_eq_true h4
        have h5 : c' < _ := Nat.le_of_ble_eq_true h5
        have h0 : 0 < c' := Nat.pos_of_mul_pos_right h2
        refine ⟨h3, ?_⟩
        simp only [eval, evalNode, D.bv_ofBv]
        rw [num_sound I ρ hy, num_sound I ρ hc, D.bv_ofBv, D.bv_ofBv]
        have ec : (BitVec.ofNat (wb w') c').toNat = c' := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h5
        rw [binT_divU _ _ _ (by rw [ec]; omega), BitVec.toNat_udiv, ec, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h4,
          Nat.div_lt_iff_lt_mul h0, Nat.mul_comm]
    · contradiction
  · contradiction

/-- `a < b`, where `b` may be the constant 1 -/
def ltC (w : Width) (op : IRelOp) (a b : Tm) : Tm :=
  bif decide (op = .ltU) && decide (num w b = some 1) then mkEqz w a
  else bif decide (op = .ltU) && ltBig w a b then cst .w32 1
  else bif decide (op = .ltU) then
    match ltDiv w a b with
    | some (x, n) => .node (.rel w op) 0 x (cst w n) .nil
    | none => .node (.rel w op) 0 a b .nil
  else .node (.rel w op) 0 a b .nil

/-- the largest constant of width `w` in the order `op` -/
def isMax (w : Width) (op : IRelOp) (x : Nat) : Bool :=
  match op with
  | .ltU => Nat.beq x (2 ^ wb w - 1)
  | .ltS => Nat.beq x (2 ^ (wb w - 1) - 1)
  | _ => true

/-- a strict order test, folded on constants; `c < b` is the negation of `b < c + 1` -/
def mkLt (w : Width) (op : IRelOp) (a b : Tm) : Tm :=
  match num w a, num w b with
  | some x, some y => bif relT w op (BitVec.ofNat _ x) (BitVec.ofNat _ y) then cst .w32 1 else cst .w32 0
  | some x, none =>
    bif Nat.blt x (2 ^ wb w) && !isMax w op x then mkNot (ltC w op b (cst w (x + 1)))
    else .node (.rel w op) 0 a b .nil
  | _, _ => ltC w op a b

theorem beq_zero_nat {n : Nat} (a : BitVec n) : (a == 0#n) = decide (a.toNat = 0) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro h; rw [h]; simp
  · intro h; apply BitVec.eq_of_toNat_eq; rw [h]; simp

theorem eval_ltC (I : Interp σ) (ρ : Nat → D σ) (w : Width) (op : IRelOp) (a b : Tm) :
    eval I ρ (ltC w op a b) = D.b (relT w op ((eval I ρ a).bv w) ((eval I ρ b).bv w)) := by
  unfold ltC
  cases h : (decide (op = .ltU) && decide (num w b = some 1)) with
  | false =>
    simp only [Bool.cond_false]
    cases ho : decide (op = .ltU) with
    | false => rfl
    | true =>
      have ho := of_decide_eq_true ho
      subst ho
      simp only [Bool.true_and, Bool.cond_true]
      cases hl : ltBig w a b with
      | true =>
        simp only [Bool.cond_true, eval_cst, relT_ltU]
        rw [decide_eq_true (ltBig_sound I ρ hl)]; rfl
      | false =>
        simp only [Bool.cond_false]
        split
        · rename_i x n hd
          obtain ⟨h1, h2⟩ := ltDiv_sound I ρ hd
          simp only [eval, evalNode, relT_ltU, eval_cst, D.bv_ofBv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1]
          congr 1
          exact decide_eq_decide.mpr h2.symm
        · rfl
  | true =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h1, h2⟩ := h
    subst h1
    simp only [Bool.cond_true, eval_mkEqz, relT_ltU, beq_zero_nat]
    rw [num_sound I ρ h2, D.bv_ofBv]
    congr 1
    apply decide_eq_decide.mpr
    have : (BitVec.ofNat (wb w) 1).toNat = 1 := by cases w <;> rfl
    rw [this]
    omega

theorem slt_succ32 (x : Nat) (b : BitVec 32) (hx : x < 2 ^ 32) (h : x ≠ 2 ^ 31 - 1) :
    (BitVec.ofNat 32 x).slt b = !(b.slt (BitVec.ofNat 32 (x + 1))) := by
  have hb := b.isLt
  simp only [BitVec.slt, BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, ← decide_not]
  apply decide_eq_decide.mpr
  split <;> split <;> split <;> omega

theorem slt_succ64 (x : Nat) (b : BitVec 64) (hx : x < 2 ^ 64) (h : x ≠ 2 ^ 63 - 1) :
    (BitVec.ofNat 64 x).slt b = !(b.slt (BitVec.ofNat 64 (x + 1))) := by
  have hb := b.isLt
  simp only [BitVec.slt, BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, ← decide_not]
  apply decide_eq_decide.mpr
  split <;> split <;> split <;> omega

theorem lt_succ_const (w : Width) (op : IRelOp) (x : Nat) (hx : x < 2 ^ wb w) (h : isMax w op x = false)
    (b : BitVec (wb w)) : relT w op (BitVec.ofNat _ x) b = !relT w op b (BitVec.ofNat _ (x + 1)) := by
  cases op <;> simp only [isMax, Bool.true_eq_false] at h
  · -- signed
    have h : x ≠ 2 ^ (wb w - 1) - 1 := by intro e; subst e; simp at h
    cases w
    · exact slt_succ32 x b hx h
    · exact slt_succ64 x b hx h
  · have h : x ≠ 2 ^ wb w - 1 := by intro e; subst e; simp at h
    rw [relT_ltU, relT_ltU, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx,
      Nat.mod_eq_of_lt (by omega), ← decide_not]
    apply decide_eq_decide.mpr
    omega

theorem eval_mkLt (I : Interp σ) (ρ : Nat → D σ) (w : Width) (op : IRelOp) (a b : Tm) :
    eval I ρ (mkLt w op a b) = D.b (relT w op ((eval I ρ a).bv w) ((eval I ρ b).bv w)) := by
  unfold mkLt
  split
  · rename_i x y hx hy
    rw [num_sound I ρ hx, num_sound I ρ hy, D.bv_ofBv, D.bv_ofBv]
    cases relT w op (BitVec.ofNat _ x) (BitVec.ofNat _ y) <;> simp only [Bool.cond_true, Bool.cond_false, eval_cst] <;> rfl
  · rename_i x hx _
    cases h : (Nat.blt x (2 ^ wb w) && !isMax w op x) with
    | false => rfl
    | true =>
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
      simp only [Bool.cond_true, eval_mkNot, eval_ltC, tb_b, eval_cst, D.bv_ofBv]
      rw [num_sound I ρ hx, D.bv_ofBv, lt_succ_const w op x (Nat.le_of_ble_eq_true h.1) h.2]
  · exact eval_ltC I ρ w op a b

def mkRel0 (w : Width) (op : IRelOp) (a b : Tm) : Tm :=
  match op with
  | .eq => mkEq w a b
  | .ne => mkNot (mkEq w a b)
  | .ltS => mkLt w .ltS a b
  | .ltU => mkLt w .ltU a b
  | .gtS => mkLt w .ltS b a
  | .gtU => mkLt w .ltU b a
  | .leS => mkNot (mkLt w .ltS b a)
  | .leU => mkNot (mkLt w .ltU b a)
  | .geS => mkNot (mkLt w .ltS a b)
  | .geU => mkNot (mkLt w .ltU a b)

theorem sle_not_slt {n : Nat} (a b : BitVec n) : a.sle b = !(b.slt a) := by
  simp only [BitVec.sle, BitVec.slt]
  rw [← decide_not]
  congr 1
  apply propext
  omega
theorem ule_not_ult {n : Nat} (a b : BitVec n) : a.ule b = !(b.ult a) := by
  simp only [BitVec.ule, BitVec.ult]
  rw [← decide_not]
  congr 1
  apply propext
  omega

theorem eval_mkRel0 (I : Interp σ) (ρ : Nat → D σ) (w : Width) (op : IRelOp) (a b : Tm) :
    eval I ρ (mkRel0 w op a b) = D.b (relT w op ((eval I ρ a).bv w) ((eval I ρ b).bv w)) := by
  cases op <;> simp only [mkRel0, eval_mkEq, eval_mkNot, eval_mkLt, tb_b] <;> congr 1 <;>
    cases w <;> simp only [relT, I32.rel, I64.rel, sle_not_slt, ule_not_ult, bne]

/-! ### the other operations -/

/-- a signed order test; between small numbers it is the unsigned one -/
def mkLtS (w : Width) (a b : Tm) : Tm :=
  match ubd w a, ubd w b with
  | some u, some v =>
    bif Nat.blt u (2 ^ (wb w - 1)) && Nat.blt v (2 ^ (wb w - 1)) then
      bif decide (num w b = some 0) then cst .w32 0 else mkLt w .ltU a b
    else mkLt w .ltS a b
  | _, _ => mkLt w .ltS a b

theorem ltS_small (w : Width) (x y : BitVec (wb w)) (hx : x.toNat < 2 ^ (wb w - 1)) (hy : y.toNat < 2 ^ (wb w - 1)) :
    relT w .ltU x y = relT w .ltS x y := by
  cases w <;> simp only [relT, I32.rel, I64.rel, BitVec.ult, BitVec.slt, BitVec.toInt_eq_toNat_cond] <;>
    apply decide_eq_decide.mpr <;> simp only [wb] at hx hy <;> split <;> split <;> omega

theorem eval_mkLtS (I : Interp σ) (ρ : Nat → D σ) (w : Width) (a b : Tm) :
    eval I ρ (mkLtS w a b) = D.b (relT w .ltS ((eval I ρ a).bv w) ((eval I ρ b).bv w)) := by
  unfold mkLtS
  split
  · rename_i u v hu hv
    cases hc : (Nat.blt u (2 ^ (wb w - 1)) && Nat.blt v (2 ^ (wb w - 1))) with
    | false => simp only [Bool.cond_false]; exact eval_mkLt I ρ w _ a b
    | true =>
      simp only [Bool.and_eq_true] at hc
      have h1 := Nat.lt_of_le_of_lt (ubd_sound I ρ w a u hu) (Nat.le_of_ble_eq_true hc.1)
      have h2 := Nat.lt_of_le_of_lt (ubd_sound I ρ w b v hv) (Nat.le_of_ble_eq_true hc.2)
      simp only [Bool.cond_true]
      rw [← ltS_small w _ _ h1 h2]
      cases h0 : decide (num w b = some 0) with
      | false => simp only [Bool.cond_false]; exact eval_mkLt I ρ w _ a b
      | true =>
        simp only [Bool.cond_true]
        rw [relT_ltU, num_sound I ρ (of_decide_eq_true h0), D.bv_ofBv, eval_cst]
        simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.not_lt_zero, decide_false]
        rfl
  · exact eval_mkLt I ρ w _ a b

def mkRel (w : Width) (op : IRelOp) (a b : Tm) : Tm :=
  match op with
  | .ltS => mkLtS w a b
  | .gtS => mkLtS w b a
  | .leS => mkNot (mkLtS w b a)
  | .geS => mkNot (mkLtS w a b)
  | op => mkRel0 w op a b

theorem eval_mkRel (I : Interp σ) (ρ : Nat → D σ) (w : Width) (op : IRelOp) (a b : Tm) :
    eval I ρ (mkRel w op a b) = D.b (relT w op ((eval I ρ a).bv w) ((eval I ρ b).bv w)) := by
  cases op <;> simp only [mkRel, eval_mkRel0, eval_mkNot, eval_mkLtS, tb_b] <;> congr 1 <;>
    cases w <;> simp only [relT, I32.rel, I64.rel, sle_not_slt]

/-- `x & (2^k - 1)` where `x` is small enough -/
def small (w : Width) (a b : Tm) : Bool :=
  match num w b, ubd w a with
  | some m, some u => Nat.ble u m && Nat.beq (m + 1) (2 ^ Nat.log2 (m + 1)) && Nat.blt m (2 ^ wb w)
  | _, _ => false

theorem small_sound (I : Interp σ) (ρ : Nat → D σ) (w : Width) (a b : Tm) (h : small w a b = true) :
    (eval I ρ a).bv w &&& (eval I ρ b).bv w = (eval I ρ a).bv w := by
  unfold small at h
  split at h
  · rename_i m u hm hu
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have h1 := Nat.le_of_ble_eq_true h1
    have h2 := Nat.eq_of_beq_eq_true h2
    have h3 : m < 2 ^ wb w := Nat.le_of_ble_eq_true h3
    have hb := ubd_sound I ρ w a u hu
    rw [num_sound I ρ hm, D.bv_ofBv]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h3]
    have hm : m = 2 ^ Nat.log2 (m + 1) - 1 := by omega
    rw [hm, Nat.and_two_pow_sub_one_eq_mod]
    apply Nat.mod_eq_of_lt
    omega
  · contradiction

/-- operations the kernel can evaluate on constants (division is sealed) -/
def foldable : IBinOp → Bool
  | .divS | .divU | .remS | .remU => false
  | _ => true

def comm : IBinOp → Bool
  | .and | .or | .xor | .mul => true
  | _ => false

def divable : IBinOp → Bool
  | .divU | .remU => true
  | _ => false

def shift : IBinOp → Bool
  | .shl | .shrS | .shrU | .rotl | .rotr => true
  | _ => false

/-- `l & 1`, where `l` may be `¬x` written as an exclusive or -/
def andOne (l r : Tm) : Tm :=
  match l with
  | .node (.bin .w32 .xor) n a k z =>
    bif isBool a && decide (num .w32 k = some (2 ^ 32 - 1)) then mkNot a
    else .node (.bin .w32 .and) 0 (.node (.bin .w32 .xor) n a k z) r .nil
  | l => .node (.bin .w32 .and) 0 l r .nil

theorem eval_andOne (I : Interp σ) (ρ : Nat → D σ) (l r : Tm) (hr : num .w32 r = some 1) :
    eval I ρ (andOne l r) = D.ofBv .w32 (binT .w32 .and ((eval I ρ l).bv .w32) ((eval I ρ r).bv .w32)) := by
  unfold andOne
  split
  · rename_i n a k z
    cases h : (isBool a && decide (num .w32 k = some (2 ^ 32 - 1))) with
    | false => rfl
    | true =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      simp only [Bool.cond_true, eval_mkNot, eval, evalNode, D.bv_ofBv, num_sound I ρ h.2, num_sound I ρ hr]
      have e := isBool_sound I ρ h.1
      have e2 : (eval I ρ a).bv .w32 = I32.ofBool (eval I ρ a).tb := by
        have := congrArg (D.bv .w32) e; rw [D.bv_b] at this; exact this
      rw [e2]
      cases (eval I ρ a).tb <;> rfl
  · rfl

/-- `t` is a multiple of a power of two above `n` -/
def disj (w : Width) (t : Tm) (n : Nat) : Bool :=
  isSum w t && match cS w t with
    | some c => Nat.beq (c % gcdS w t) 0 && Nat.blt n (gcdS w t) && Nat.beq (gcdS w t) (2 ^ Nat.log2 (gcdS w t))
    | none => false

theorem disj_sound (I : Interp σ) (ρ : Nat → D σ) {w : Width} {t : Tm} {n : Nat} (h : disj w t n = true) :
    (eval I ρ t).bv w ||| BitVec.ofNat _ n = (eval I ρ t).bv w + BitVec.ofNat _ n := by
  simp only [disj, Bool.and_eq_true] at h
  obtain ⟨_, h⟩ := h
  split at h
  · rename_i c hc
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have h1 := Nat.eq_of_beq_eq_true h1
    have h2 : n < gcdS w t := Nat.le_of_ble_eq_true h2
    have h3 := Nat.eq_of_beq_eq_true h3
    have hd := gcdS_dvd w t
    have hm := cS_mod I ρ w _ hd t c hc (Nat.dvd_refl _)
    rw [h1] at hm
    generalize gcdS w t = z at *
    generalize (eval I ρ t).bv w = x at *
    have hzM : z ≤ 2 ^ wb w := Nat.le_of_dvd (Nat.pos_of_ne_zero (by cases w <;> decide)) hd
    have hn : n < 2 ^ wb w := Nat.lt_of_lt_of_le h2 hzM
    have hx : x.toNat = 2 ^ Nat.log2 z * (x.toNat / z) := by
      rw [← h3]; exact (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hm)).symm
    have ho : x.toNat ||| n = x.toNat + n := by
      rw [hx]; exact (Nat.two_pow_add_eq_or_of_lt (by rw [← h3]; exact h2) _).symm
    apply BitVec.eq_of_toNat_eq
    have hl := (x ||| BitVec.ofNat (wb w) n).isLt
    rw [BitVec.toNat_or, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, ho] at hl
    rw [BitVec.toNat_or, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, ho, Nat.mod_eq_of_lt hl]
  · contradiction

def andBase (w : Width) (l r : Tm) (n : Nat) : Tm :=
  bif Nat.beq n 0 then cst w 0
  else bif Nat.beq n 1 && decide (w = .w32) then andOne l r
  else .node (.bin w .and) 0 l r .nil

/-- `l & r`, where `r` is the constant `n` and a mask of low bits -/
def andLow (w : Width) (l r : Tm) (n : Nat) : Tm :=
  bif small w l r then guard w l else
  let l := strip w (n + 1) l
  bif small w l r then guard w l else andBase w l r n

/-- `2 ^ w - n` is a power of two -/
def hiMask (w : Width) (n : Nat) : Bool :=
  let k := 2 ^ wb w - n
  Nat.blt n (2 ^ wb w) && lowMask w (k - 1) && Nat.blt 1 k && Nat.blt k (2 ^ (wb w - 1))

/-- `l & r`, where `r` is the constant `n` -/
def mkAnd (w : Width) (l r : Tm) (n : Nat) : Tm :=
  bif lowMask w n then andLow w l r n
  else bif small w l r then guard w l
  else bif hiMask w n then
    let k := 2 ^ wb w - n
    mkSub w l (andLow w l (cst w (k - 1)) (k - 1))
  else andBase w l r n

theorem eval_andBase (I : Interp σ) (ρ : Nat → D σ) (w : Width) (l r : Tm) (n : Nat) (hn : num w r = some n) :
    eval I ρ (andBase w l r n) = D.ofBv w ((eval I ρ l).bv w &&& (eval I ρ r).bv w) := by
  unfold andBase
  have hr := num_sound I ρ hn
  cases h0 : Nat.beq n 0 with
  | true =>
    have h0 := Nat.eq_of_beq_eq_true h0
    subst h0
    simp only [Bool.cond_true, eval_cst]
    rw [hr, D.bv_ofBv]
    congr 1; simp
  | false =>
    simp only [Bool.cond_false]
    cases h1 : (Nat.beq n 1 && decide (w = .w32)) with
    | true =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
      obtain ⟨h1, h2⟩ := h1
      have h1 := Nat.eq_of_beq_eq_true h1
      subst h1; subst h2
      simp only [Bool.cond_true]
      rw [← binT_and]
      exact eval_andOne I ρ l r hn
    | false => rw [← binT_and]; rfl

theorem eval_andLow (I : Interp σ) (ρ : Nat → D σ) (w : Width) (l r : Tm) (n : Nat) (hn : num w r = some n)
    (hm : lowMask w n = true) :
    eval I ρ (andLow w l r n) = D.ofBv w ((eval I ρ l).bv w &&& (eval I ρ r).bv w) := by
  unfold andLow
  cases h : small w l r with
  | true => simp only [Bool.cond_true, eval_guard, small_sound I ρ w l r h]
  | false =>
    simp only [Bool.cond_false]
    have e : (eval I ρ (strip w (n + 1) l)).bv w &&& (eval I ρ r).bv w = (eval I ρ l).bv w &&& (eval I ρ r).bv w := by
      apply BitVec.eq_of_toNat_eq
      rw [num_sound I ρ hn, D.bv_ofBv, and_low hm, and_low hm, strip_mod I ρ w _ (lowMask_dvd hm).1]
    cases h2 : small w (strip w (n + 1) l) r with
    | true => simp only [Bool.cond_true, eval_guard]; rw [← e, small_sound I ρ w _ r h2]
    | false => simp only [Bool.cond_false]; rw [eval_andBase I ρ w _ r n hn, e]

theorem and_not_sub {W : Nat} (x m : BitVec W) : x &&& ~~~m = x - (x &&& m) := by
  have h : (x &&& ~~~m) + (x &&& m) = x := by
    rw [BitVec.add_eq_or_of_and_eq_zero]
    · apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
      cases x.getLsbD i <;> cases m.getLsbD i <;> rfl
    · apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and, BitVec.getLsbD_zero]
      cases x.getLsbD i <;> cases m.getLsbD i <;> rfl
  have := congrArg (· - (x &&& m)) h
  simpa only [BitVec.add_sub_cancel] using this

theorem and_hi {w : Width} {n : Nat} (h : hiMask w n = true) (x : BitVec (wb w)) :
    x &&& BitVec.ofNat _ n = x - (x &&& BitVec.ofNat _ (2 ^ wb w - n - 1)) := by
  rw [← and_not_sub]
  congr 1
  simp only [hiMask, Bool.and_eq_true] at h
  have h1 : n < 2 ^ wb w := Nat.le_of_ble_eq_true h.1.1.1
  have h2 : 1 < 2 ^ wb w - n := Nat.le_of_ble_eq_true h.1.2
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_not, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt (by omega)]
  omega

theorem num_cst {w : Width} {n : Nat} (h : n < 2 ^ wb w) : num w (cst w n) = some n := by
  simp only [cst, num, ↓reduceIte, Nat.mod_eq_of_lt h]

theorem eval_mkAnd (I : Interp σ) (ρ : Nat → D σ) (w : Width) (l r : Tm) (n : Nat) (hn : num w r = some n) :
    eval I ρ (mkAnd w l r n) = D.ofBv w ((eval I ρ l).bv w &&& (eval I ρ r).bv w) := by
  unfold mkAnd
  cases h : lowMask w n with
  | true => exact eval_andLow I ρ w l r n hn h
  | false =>
    simp only [Bool.cond_false]
    cases h1 : small w l r with
    | true => simp only [Bool.cond_true, eval_guard, small_sound I ρ w l r h1]
    | false =>
      simp only [Bool.cond_false]
      cases h2 : hiMask w n with
      | false => exact eval_andBase I ρ w l r n hn
      | true =>
        have h3 : lowMask w (2 ^ wb w - n - 1) = true := by
          simp only [hiMask, Bool.and_eq_true] at h2; exact h2.1.1.2
        have h4 := (lowMask_dvd h3).2
        simp only [Bool.cond_true, eval_mkSub]
        rw [eval_andLow I ρ w l _ _ (num_cst (by omega)) h3, D.bv_ofBv, eval_cst, D.bv_ofBv, num_sound I ρ hn,
          D.bv_ofBv, and_hi h2]

/-! ### products of sums -/

/-- a product of two atoms, in the order of `cmp` -/
def mulA (w : Width) (x y : Tm) : Tm :=
  bif Nat.beq (Tm.cmp x y) 2 then .node (.bin w .mul) 0 y x .nil else .node (.bin w .mul) 0 x y .nil

/-- the same as a sum -/
def mulU (w : Width) (x y : Tm) : Tm := .node (.sum w) 1 (mulA w x y) (.leaf (.con w) 0) .nil

/-- a factor times a sum -/
def mulS (w : Width) (x : Tm) : Tm → Tm
  | .node h k y r z =>
    bif decide (h = .sum w) then addS w big (scaleS w k (mulU w x y)) (mulS w x r) else mulU w x (.node h k y r z)
  | .leaf h n => bif decide (h = .con w) then scaleS w n (toSum w x) else mulU w x (.leaf h n)

/-- a sum times a sum -/
def mul2 (w : Width) (b : Tm) : Tm → Tm
  | .node h k x r z =>
    bif decide (h = .sum w) then addS w big (scaleS w k (mulS w x b)) (mul2 w b r) else mulS w (.node h k x r z) b
  | .leaf h n => bif decide (h = .con w) then scaleS w n b else mulS w (.leaf h n) b

/-- the number of terms of a sum -/
def widthS (w : Width) : Tm → Nat
  | .node h _ _ r _ => bif decide (h = .sum w) then widthS w r + 1 else 0
  | .leaf h n => bif decide (h = .con w) && !Nat.beq n 0 then 1 else 0

def width (w : Width) (t : Tm) : Nat := match widthS w t with | 0 => 1 | n => n

/-- a product; short sums are multiplied out -/
def mkMul (w : Width) (l r : Tm) : Tm :=
  bif Nat.ble (width w l * width w r) 4 && Nat.blt 2 (width w l + width w r) then
    close w (mul2 w (toSum w r) (toSum w l))
  else .node (.bin w .mul) 0 l r .nil

theorem bv_mulN (I : Interp σ) (ρ : Nat → D σ) (w : Width) (a b : Tm) :
    (eval I ρ (.node (.bin w .mul) 0 a b .nil)).bv w = (eval I ρ a).bv w * (eval I ρ b).bv w := by
  simp only [eval, evalNode, D.bv_ofBv, binT_mul]

theorem bv_mulU (I : Interp σ) (ρ : Nat → D σ) (w : Width) (x y : Tm) :
    (eval I ρ (mulU w x y)).bv w = (eval I ρ x).bv w * (eval I ρ y).bv w := by
  have h : (eval I ρ (mulA w x y)).bv w = (eval I ρ x).bv w * (eval I ρ y).bv w := by
    unfold mulA
    cases Nat.beq (Tm.cmp x y) 2 with
    | true => simp only [Bool.cond_true, bv_mulN]; exact BitVec.mul_comm _ _
    | false => simp only [Bool.cond_false, bv_mulN]
  unfold mulU
  rw [bv_sum, h]
  simp [eval, evalLeaf]

theorem bv_mulS (I : Interp σ) (ρ : Nat → D σ) (w : Width) (x : Tm) : ∀ t : Tm,
    (eval I ρ (mulS w x t)).bv w = (eval I ρ x).bv w * (eval I ρ t).bv w
  | .node h k y r z => by
    unfold mulS
    cases hh : decide (h = .sum w) with
    | true =>
      have h1 := of_decide_eq_true hh
      subst h1
      simp only [Bool.cond_true, bv_addS, bv_scaleS, bv_mulU, bv_mulS I ρ w x r, bv_sum, BitVec.mul_add]
      congr 1
      rw [← BitVec.mul_assoc, ← BitVec.mul_assoc, BitVec.mul_comm (BitVec.ofNat _ k)]
    | false => simp only [Bool.cond_false, bv_mulU]
  | .leaf h n => by
    unfold mulS
    cases hh : decide (h = .con w) with
    | true =>
      have h1 := of_decide_eq_true hh
      subst h1
      simp only [Bool.cond_true, bv_scaleS, bv_toSum]
      simp only [eval, evalLeaf, D.bv_ofBv]
      exact BitVec.mul_comm _ _
    | false => simp only [Bool.cond_false, bv_mulU]

theorem bv_mul2 (I : Interp σ) (ρ : Nat → D σ) (w : Width) (b : Tm) : ∀ t : Tm,
    (eval I ρ (mul2 w b t)).bv w = (eval I ρ t).bv w * (eval I ρ b).bv w
  | .node h k x r z => by
    unfold mul2
    cases hh : decide (h = .sum w) with
    | true =>
      have h1 := of_decide_eq_true hh
      subst h1
      simp only [Bool.cond_true, bv_addS, bv_scaleS, bv_mulS, bv_mul2 I ρ w b r, bv_sum, BitVec.add_mul]
      congr 1
      rw [BitVec.mul_assoc]
    | false => simp only [Bool.cond_false, bv_mulS]
  | .leaf h n => by
    unfold mul2
    cases hh : decide (h = .con w) with
    | true =>
      have h1 := of_decide_eq_true hh
      subst h1
      simp only [Bool.cond_true, bv_scaleS]
      simp only [eval, evalLeaf, D.bv_ofBv]
    | false => simp only [Bool.cond_false, bv_mulS]

theorem eval_mkMul (I : Interp σ) (ρ : Nat → D σ) (w : Width) (l r : Tm) :
    eval I ρ (mkMul w l r) = D.ofBv w (binT w .mul ((eval I ρ l).bv w) ((eval I ρ r).bv w)) := by
  unfold mkMul
  cases (Nat.ble (width w l * width w r) 4 && Nat.blt 2 (width w l + width w r)) with
  | true => simp only [Bool.cond_true, eval_close, bv_mul2, bv_toSum, binT_mul]
  | false => rfl

/-- a commutative operation, its constant last -/
def mkComm (w : Width) (op : IBinOp) (l r : Tm) : Tm :=
  match num w r with
  | none =>
    match op with
    | .mul => mkMul w l r
    | op => .node (.bin w op) 0 l r .nil
  | some n =>
    match op with
    | .and => mkAnd w l r n
    | .or => bif Nat.beq n 1 && decide (w = .w32) && isBool l then cst .w32 1 else
      bif Nat.beq n 0 then guard w l else bif disj w l n then mkAdd w l r else .node (.bin w .or) 0 l r .nil
    | .xor =>
      bif Nat.beq n 0 then guard w l
      else bif Nat.beq n 1 && decide (w = .w32) && isBool l then mkNot l
      else .node (.bin w .xor) 0 l r .nil
    | .mul => mkScale w n l
    | op => .node (.bin w op) 0 l r .nil

/-- a shift to the left by a constant is a multiple -/
def mkShl (w : Width) (op : IBinOp) (a b : Tm) : Tm :=
  match op, num w b with
  | .shl, some y => bif Nat.blt y (wb w) then mkScale w (2 ^ y) a else .node (.bin w .shl) 0 a b .nil
  | op, _ => .node (.bin w op) 0 a b .nil

theorem eval_mkShl (I : Interp σ) (ρ : Nat → D σ) (w : Width) (op : IBinOp) (a b : Tm) :
    eval I ρ (mkShl w op a b) = D.ofBv w (binT w op ((eval I ρ a).bv w) ((eval I ρ b).bv w)) := by
  unfold mkShl
  split
  · rename_i y hy
    cases h : Nat.blt y (wb w) with
    | false => rfl
    | true =>
      simp only [Bool.cond_true, eval_mkScale]
      rw [num_sound I ρ hy, D.bv_ofBv, binT_shl w _ y (Nat.le_of_ble_eq_true h)]
  · rfl

def mkBin0 (w : Width) (op : IBinOp) (a b : Tm) : Tm :=
  match op with
  | .add => mkAdd w a b
  | .sub => mkSub w a b
  | op =>
    match num w a, num w b with
    | some x, some y =>
      bif foldable op then cst w (binT w op (BitVec.ofNat _ x) (BitVec.ofNat _ y)).toNat
      else bif divable op && (Nat.blt 0 y && Nat.blt y (2 ^ wb w) && Nat.blt x (2 ^ wb w)) then
        cst w (match op with | .divU => x / y | _ => x % y)
      else .node (.bin w op) 0 a b .nil
    | xa, xb =>
      bif comm op then
        -- a constant goes last, other operands in the order of `cmp`
        bif xa.isSome || (xb.isNone && Nat.beq (Tm.cmp a b) 2) then mkComm w op b a else mkComm w op a b
      else bif shift op && decide (xb = some 0) then guard w a
      else mkShl w op a b

theorem binT_comm (w : Width) (op : IBinOp) (h : comm op = true) (a b : BitVec (wb w)) :
    binT w op a b = binT w op b a := by
  cases op <;> simp only [comm, Bool.false_eq_true] at h <;> cases w <;>
    simp only [binT, I32.binopK, I64.binopK, id] <;>
    first | exact BitVec.and_comm _ _ | exact BitVec.or_comm _ _ | exact BitVec.xor_comm _ _ | exact BitVec.mul_comm _ _

theorem eval_mkComm (I : Interp σ) (ρ : Nat → D σ) (w : Width) (op : IBinOp) (l r : Tm) :
    eval I ρ (mkComm w op l r) = D.ofBv w (binT w op ((eval I ρ l).bv w) ((eval I ρ r).bv w)) := by
  unfold mkComm
  split
  · split
    · exact eval_mkMul I ρ w l r
    · rfl
  · rename_i n hn
    have hr := num_sound I ρ hn
    split
    · rw [eval_mkAnd I ρ w l r n hn, binT_and]
    · cases ho : (Nat.beq n 1 && decide (w = .w32) && isBool l) with
      | true =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at ho
        obtain ⟨⟨h1, h2⟩, h3⟩ := ho
        have h1 := Nat.eq_of_beq_eq_true h1
        subst h1; subst h2
        have e2 : (eval I ρ l).bv .w32 = I32.ofBool (eval I ρ l).tb := by
          have := congrArg (D.bv .w32) (isBool_sound I ρ h3); rw [D.bv_b] at this; exact this
        simp only [Bool.cond_true, eval_cst]
        rw [e2, hr, D.bv_ofBv]
        cases (eval I ρ l).tb <;> rfl
      | false =>
      simp only [Bool.cond_false]
      cases h0 : Nat.beq n 0 with
      | true =>
        have h0 := Nat.eq_of_beq_eq_true h0
        subst h0
        simp only [Bool.cond_true, eval_guard]
        rw [hr, D.bv_ofBv, binT_or]
        congr 1; simp
      | false =>
        simp only [Bool.cond_false]
        cases hd : disj w l n with
        | false => rfl
        | true =>
          simp only [Bool.cond_true, eval_mkAdd]
          rw [hr, D.bv_ofBv, binT_or, disj_sound I ρ hd]
    · cases h0 : Nat.beq n 0 with
      | true =>
        have h0 := Nat.eq_of_beq_eq_true h0
        subst h0
        simp only [Bool.cond_true, eval_guard]
        rw [hr, D.bv_ofBv, binT_xor]
        congr 1; simp
      | false =>
        simp only [Bool.cond_false]
        cases h1 : (Nat.beq n 1 && decide (w = .w32) && isBool l) with
        | true =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
          obtain ⟨⟨h1, h2⟩, h3⟩ := h1
          have h1 := Nat.eq_of_beq_eq_true h1
          subst h1; subst h2
          simp only [Bool.cond_true, eval_mkNot]
          have e2 : (eval I ρ l).bv .w32 = I32.ofBool (eval I ρ l).tb := by
            have := congrArg (D.bv .w32) (isBool_sound I ρ h3); rw [D.bv_b] at this; exact this
          rw [e2, hr, D.bv_ofBv]
          cases (eval I ρ l).tb <;> rfl
        | false => rfl
    · rw [eval_mkScale, hr, D.bv_ofBv, binT_mul, BitVec.mul_comm]
    · rfl

theorem shift_zero (w : Width) (op : IBinOp) (h : shift op = true) (a : BitVec (wb w)) :
    binT w op a (BitVec.ofNat _ 0) = a := by
  cases op <;> simp only [shift, Bool.false_eq_true] at h <;> cases w <;>
    simp [binT, I32.binopK, I64.binopK, I32.shl, I32.shrS, I32.shrU, I32.rotl, I32.rotr,
      I64.shl, I64.shrS, I64.shrU, I64.rotl, I64.rotr, wb] <;>
    (apply BitVec.eq_of_toNat_eq; simp [BitVec.rotateLeft, BitVec.rotateRight, BitVec.rotateLeftAux, BitVec.rotateRightAux])

theorem eval_mkBin0 (I : Interp σ) (ρ : Nat → D σ) (w : Width) (op : IBinOp) (a b : Tm) :
    eval I ρ (mkBin0 w op a b) = D.ofBv w (binT w op ((eval I ρ a).bv w) ((eval I ρ b).bv w)) := by
  unfold mkBin0
  split
  · rw [eval_mkAdd, binT_add]
  · rw [eval_mkSub, binT_sub]
  · split
    · rename_i x y hx hy
      cases foldable op with
      | true =>
        simp only [Bool.cond_true, eval_cst]
        rw [num_sound I ρ hx, num_sound I ρ hy, D.bv_ofBv, D.bv_ofBv]
        congr 1
        apply BitVec.eq_of_toNat_eq; simp
      | false =>
        simp only [Bool.cond_false]
        cases hd : (divable op && (Nat.blt 0 y && Nat.blt y (2 ^ wb w) && Nat.blt x (2 ^ wb w))) with
        | false => rfl
        | true =>
          simp only [Bool.and_eq_true] at hd
          obtain ⟨hd, ⟨h1, h2⟩, h3⟩ := hd
          have h1 : 0 < y := Nat.le_of_ble_eq_true h1
          have h2 := Nat.le_of_ble_eq_true h2
          have h3 := Nat.le_of_ble_eq_true h3
          have ex : (BitVec.ofNat (wb w) x).toNat = x := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h3
          have ey : (BitVec.ofNat (wb w) y).toNat = y := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h2
          simp only [Bool.cond_true, eval_cst]
          rw [num_sound I ρ hx, num_sound I ρ hy, D.bv_ofBv, D.bv_ofBv]
          congr 1
          cases op <;> simp only [divable, Bool.false_eq_true] at hd
          · rw [binT_divU _ _ _ (by omega)]
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_udiv, ex, ey, BitVec.toNat_ofNat]
            exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) h3)
          · rw [binT_remU _ _ _ (by omega)]
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_umod, ex, ey, BitVec.toNat_ofNat]
            exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le _ _) h3)
    · cases hc : comm op with
      | true =>
        simp only [Bool.cond_true]
        cases ((num w a).isSome || ((num w b).isNone && Nat.beq (Tm.cmp a b) 2)) with
        | true => simp only [Bool.cond_true, eval_mkComm]; rw [binT_comm w op hc]
        | false => simp only [Bool.cond_false, eval_mkComm]
      | false =>
        simp only [Bool.cond_false]
        cases hs : (shift op && decide (num w b = some 0)) with
        | false => exact eval_mkShl I ρ w op a b
        | true =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
          simp only [Bool.cond_true, eval_guard]
          rw [num_sound I ρ hs.2, D.bv_ofBv, shift_zero w op hs.1]

/-- a load without its sign, where a mask removes the sign -/
def unmask (w : Width) (a : Tm) (k : Option Nat) : Option Tm :=
  match a with
  | .node (.ld op) n m b c =>
    bif decide (lty op = wty w) && Nat.blt 0 (loadMask op) && decide (k = some (loadMask op)) then
      some (.node (.ld (unsigned op)) n m b c) else none
  | _ => none

def mkBin1 (w : Width) (op : IBinOp) (a b : Tm) : Tm :=
  match op with
  | .and => match unmask w a (num w b) with
    | some t => t
    | none => mkBin0 w .and a b
  | .shrU =>
    bif decide (w = .w32) && decide (num w b = some 31) && (num w a).isNone then mkRel .w32 .ltS a (cst .w32 0)
    else mkBin0 w .shrU a b
  | op => mkBin0 w op a b

theorem low_bits {W : Nat} (k : Nat) (x : BitVec W) (h : k ≤ W) :
    x &&& BitVec.ofNat W (2 ^ k - 1) = (x.setWidth k).setWidth W := by
  apply BitVec.eq_of_toNat_eq
  have hk : 2 ^ k ≤ 2 ^ W := Nat.pow_le_pow_right (by decide) h
  have hp : 0 < 2 ^ k := Nat.pow_pos (by decide)
  rw [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show 2 ^ k - 1 < 2 ^ W by omega), Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ hp) hk)]

theorem mask_s {W : Nat} (k : Nat) (x : BitVec k) (h : k ≤ W) :
    x.signExtend W &&& BitVec.ofNat W (2 ^ k - 1) = x.setWidth W := by
  rw [low_bits k _ h, cut_s x h]

theorem unmask_sound (I : Interp σ) (ρ : Nat → D σ) {w : Width} {a t : Tm} {k : Nat} (h : unmask w a (some k) = some t) :
    eval I ρ t = D.ofBv w ((eval I ρ a).bv w &&& BitVec.ofNat _ k) := by
  unfold unmask at h
  split at h
  · rename_i op n m b c
    cases hc : (decide (lty op = wty w) && Nat.blt 0 (loadMask op) && decide (some k = some (loadMask op))) with
    | false => rw [hc] at h; simp at h
    | true =>
      rw [hc] at h
      simp only [Bool.cond_true, Option.some.injEq] at h
      subst h
      simp only [Bool.and_eq_true, decide_eq_true_eq, Option.some.injEq] at hc
      obtain ⟨⟨h1, h2⟩, h3⟩ := hc
      subst h3
      simp only [eval, evalNode]
      cases op <;> (try exact absurd h2 (by decide)) <;> cases w <;> (try exact absurd h1 (by decide)) <;>
        simp only [unsigned, rd, D.bv, D.ofBv, loadMask] <;> congr 2
      · exact (mask_s 8 _ (by decide)).symm
      · exact (mask_s 16 _ (by decide)).symm
      · exact (mask_s 8 _ (by decide)).symm
      · exact (mask_s 16 _ (by decide)).symm
      · exact (mask_s 32 _ (by decide)).symm
  · contradiction

theorem shr31 (x : BitVec 32) : I32.ofBool (x.slt 0#32) = x >>> 31 := by
  apply BitVec.eq_of_toNat_eq
  have hx := x.isLt
  have hs : x.slt 0#32 = decide (2 ^ 31 ≤ x.toNat) := by
    simp only [BitVec.slt, BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat]
    apply decide_eq_decide.mpr
    split <;> omega
  rw [hs, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  by_cases h : 2 ^ 31 ≤ x.toNat
  · rw [decide_eq_true h]
    show 1 = _
    omega
  · rw [decide_eq_false h]
    show 0 = _
    omega

theorem eval_mkBin1 (I : Interp σ) (ρ : Nat → D σ) (w : Width) (op : IBinOp) (a b : Tm) :
    eval I ρ (mkBin1 w op a b) = D.ofBv w (binT w op ((eval I ρ a).bv w) ((eval I ρ b).bv w)) := by
  unfold mkBin1
  split
  · split
    · rename_i t ht
      cases hk : num w b with
      | none =>
        rw [hk] at ht
        unfold unmask at ht
        split at ht
        · simp at ht
        · contradiction
      | some k =>
        rw [hk] at ht
        rw [unmask_sound I ρ ht, binT_and, num_sound I ρ hk, D.bv_ofBv]
    · exact eval_mkBin0 I ρ w _ a b
  · cases hc : (decide (w = .w32) && decide (num w b = some 31) && (num w a).isNone) with
    | false => simp only [Bool.cond_false]; exact eval_mkBin0 I ρ w _ a b
    | true =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨h1, h2⟩, _⟩ := hc
      subst h1
      simp only [Bool.cond_true, eval_mkRel, eval_cst, D.bv_ofBv, num_sound I ρ h2]
      exact congrArg (fun z => D.v (.i32 z)) (shr31 _)
  · exact eval_mkBin0 I ρ w _ a b

/-- a sign extension is a shift to the left and back, by this many bits -/
def extK : Width → IUnOp → Nat
  | .w32, .ext8s => 24 | .w32, .ext16s => 16
  | .w64, .ext8s => 56 | .w64, .ext16s => 48 | .w64, .ext32s => 32
  | _, _ => 0

theorem shr_toInt32 (x : BitVec 32) (k : Nat) : (x.sshiftRight k).toInt = x.toInt / 2 ^ k := by
  rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]; norm_cast
theorem shr_toInt64 (x : BitVec 64) (k : Nat) : (x.sshiftRight k).toInt = x.toInt / 2 ^ k := by
  rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]; norm_cast

theorem ext8_32 (x : BitVec 32) : (x.setWidth 8).signExtend 32 = (16777216#32 * x).sshiftRight 24 := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le (by decide), shr_toInt32]
  simp only [BitVec.toInt_eq_toNat_cond, BitVec.toNat_setWidth, BitVec.toNat_mul, BitVec.toNat_ofNat]
  split <;> split <;> omega
theorem ext16_32 (x : BitVec 32) : (x.setWidth 16).signExtend 32 = (65536#32 * x).sshiftRight 16 := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le (by decide), shr_toInt32]
  simp only [BitVec.toInt_eq_toNat_cond, BitVec.toNat_setWidth, BitVec.toNat_mul, BitVec.toNat_ofNat]
  split <;> split <;> omega
theorem ext8_64 (x : BitVec 64) : (x.setWidth 8).signExtend 64 = (72057594037927936#64 * x).sshiftRight 56 := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le (by decide), shr_toInt64]
  simp only [BitVec.toInt_eq_toNat_cond, BitVec.toNat_setWidth, BitVec.toNat_mul, BitVec.toNat_ofNat]
  split <;> split <;> omega
theorem ext16_64 (x : BitVec 64) : (x.setWidth 16).signExtend 64 = (281474976710656#64 * x).sshiftRight 48 := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le (by decide), shr_toInt64]
  simp only [BitVec.toInt_eq_toNat_cond, BitVec.toNat_setWidth, BitVec.toNat_mul, BitVec.toNat_ofNat]
  split <;> split <;> omega
theorem ext32_64 (x : BitVec 64) : (x.setWidth 32).signExtend 64 = (4294967296#64 * x).sshiftRight 32 := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le (by decide), shr_toInt64]
  simp only [BitVec.toInt_eq_toNat_cond, BitVec.toNat_setWidth, BitVec.toNat_mul, BitVec.toNat_ofNat]
  split <;> split <;> omega

theorem unT_ext (w : Width) (op : IUnOp) (x : BitVec (wb w)) (h : Nat.beq (extK w op) 0 = false) :
    unT w op x = binT w .shrS (BitVec.ofNat _ (2 ^ extK w op) * x) (BitVec.ofNat _ (extK w op)) := by
  cases w <;> cases op <;> first | (exact absurd h (by decide)) | skip
  · exact ext8_32 x
  · exact ext16_32 x
  · exact ext8_64 x
  · exact ext16_64 x
  · exact ext32_64 x

def mkUn0 (w : Width) (op : IUnOp) (a : Tm) : Tm :=
  match num w a with
  | some n => cst w (unT w op (BitVec.ofNat _ n)).toNat
  | none =>
    bif Nat.beq (extK w op) 0 then .node (.un w op) 0 a .nil .nil
    else mkBin1 w .shrS (mkScale w (2 ^ extK w op) a) (cst w (extK w op))

theorem eval_mkUn0 (I : Interp σ) (ρ : Nat → D σ) (w : Width) (op : IUnOp) (a : Tm) :
    eval I ρ (mkUn0 w op a) = D.ofBv w (unT w op ((eval I ρ a).bv w)) := by
  unfold mkUn0
  split
  · rename_i n hn
    rw [eval_cst, num_sound I ρ hn, D.bv_ofBv]
    congr 1
    apply BitVec.eq_of_toNat_eq; simp
  · cases h : Nat.beq (extK w op) 0 with
    | true => rfl
    | false =>
      simp only [Bool.cond_false]
      rw [eval_mkBin1, eval_mkScale, eval_cst, D.bv_ofBv, D.bv_ofBv, unT_ext w op _ h]

/-- does the sign extension `op` see just what the load reads? -/
def extOf (w : Width) (op : IUnOp) (l : LoadOp) : Bool :=
  match w, op, l with
  | .w32, .ext8s, .i32_8s => true | .w32, .ext8s, .i32_8u => true
  | .w32, .ext16s, .i32_16s => true | .w32, .ext16s, .i32_16u => true
  | .w64, .ext8s, .i64_8s => true | .w64, .ext8s, .i64_8u => true
  | .w64, .ext16s, .i64_16s => true | .w64, .ext16s, .i64_16u => true
  | .w64, .ext32s, .i64_32s => true | .w64, .ext32s, .i64_32u => true
  | _, _, _ => false

def mkUn (w : Width) (op : IUnOp) (a : Tm) : Tm :=
  match a with
  | .node (.ld l) n m b c => bif extOf w op l then .node (.ld (signedL l)) n m b c else mkUn0 w op a
  | a => mkUn0 w op a

theorem eval_mkUn (I : Interp σ) (ρ : Nat → D σ) (w : Width) (op : IUnOp) (a : Tm) :
    eval I ρ (mkUn w op a) = D.ofBv w (unT w op ((eval I ρ a).bv w)) := by
  unfold mkUn
  split
  · rename_i l n m b c
    cases h : extOf w op l with
    | false => simp only [Bool.cond_false]; exact eval_mkUn0 I ρ w op _
    | true =>
      simp only [Bool.cond_true, eval, evalNode]
      unfold extOf at h
      split at h <;> (try contradiction) <;>
        simp only [signedL, rd, D.bv, D.ofBv, unT, I32.unop, I64.unop, I32.ext8s, I32.ext16s, I64.ext8s, I64.ext16s, I64.ext32s] <;>
        first
          | rw [cut_z _ (by decide)]
          | rw [cut_s _ (by decide)]
  · exact eval_mkUn0 I ρ w op _

/-- the sign extension that shifts by `y` bits to the left and back -/
def extBy (w : Width) (y : Nat) : Option IUnOp :=
  match w with
  | .w32 => bif Nat.beq y 24 then some .ext8s else bif Nat.beq y 16 then some .ext16s else none
  | .w64 => bif Nat.beq y 56 then some .ext8s else bif Nat.beq y 48 then some .ext16s else
      bif Nat.beq y 32 then some .ext32s else none

theorem extBy_sound {w : Width} {y : Nat} {o : IUnOp} (h : extBy w y = some o) : extK w o = y ∧ Nat.beq (extK w o) 0 = false := by
  unfold extBy at h
  cases w <;> simp only [] at h
  · cases h1 : Nat.beq y 24 with
    | true => rw [h1] at h; cases h; exact ⟨(Nat.eq_of_beq_eq_true h1).symm, rfl⟩
    | false =>
      cases h2 : Nat.beq y 16 with
      | true => rw [h1, h2] at h; cases h; exact ⟨(Nat.eq_of_beq_eq_true h2).symm, rfl⟩
      | false => rw [h1, h2] at h; contradiction
  · cases h1 : Nat.beq y 56 with
    | true => rw [h1] at h; cases h; exact ⟨(Nat.eq_of_beq_eq_true h1).symm, rfl⟩
    | false =>
      cases h2 : Nat.beq y 48 with
      | true => rw [h1, h2] at h; cases h; exact ⟨(Nat.eq_of_beq_eq_true h2).symm, rfl⟩
      | false =>
        cases h3 : Nat.beq y 32 with
        | true => rw [h1, h2, h3] at h; cases h; exact ⟨(Nat.eq_of_beq_eq_true h3).symm, rfl⟩
        | false => rw [h1, h2, h3] at h; contradiction

/-- a load shifted to the left and back is the load with a sign -/
def shiftLd (w : Width) (a : Tm) (y : Option Nat) : Option Tm :=
  match a, y with
  | .node (.sum w') c (.node (.ld l) n m p z) r _, some y =>
    match extBy w y with
    | some o =>
      bif decide (w' = w) && Nat.beq c (2 ^ y) && decide (num w r = some 0) && extOf w o l then
        some (.node (.ld (signedL l)) n m p z) else none
    | none => none
  | _, _ => none

theorem shiftLd_sound (I : Interp σ) (ρ : Nat → D σ) {w : Width} {a t : Tm} {y : Nat} (h : shiftLd w a (some y) = some t) :
    eval I ρ t = D.ofBv w (binT w .shrS ((eval I ρ a).bv w) (BitVec.ofNat _ y)) := by
  unfold shiftLd at h
  split at h
  · rename_i w' c l n m p z r z2 y' e
    cases e
    split at h
    · rename_i o ho
      obtain ⟨e1, e2⟩ := extBy_sound ho
      cases hc : (decide (w' = w) && Nat.beq c (2 ^ y) && decide (num w r = some 0) && extOf w o l) with
      | false => rw [hc] at h; simp at h
      | true =>
        rw [hc] at h
        simp only [Bool.cond_true, Option.some.injEq] at h
        subst h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hc
        subst h1
        have h2 := Nat.eq_of_beq_eq_true h2
        subst h2
        have u := eval_mkUn I ρ w' o (.node (.ld l) n m p z)
        simp only [mkUn, h4, Bool.cond_true] at u
        have e3 : eval I ρ (.node (.ld (signedL l)) n m p .nil) = eval I ρ (.node (.ld (signedL l)) n m p z) := rfl
        rw [u, unT_ext w' o _ e2, e1, bv_sum, num_sound I ρ h3, D.bv_ofBv]
        congr 2
        simp
    · contradiction
  · contradiction

/-- the exponent, if `b` is a constant power of two -/
def pow2 (w : Width) (a b : Tm) : Option Nat :=
  match num w a, num w b with
  | none, some y => bif Nat.blt y (2 ^ wb w) && Nat.beq y (2 ^ Nat.log2 y) then some (Nat.log2 y) else none
  | _, _ => none

theorem pow2_sound (I : Interp σ) (ρ : Nat → D σ) {w : Width} {a b : Tm} {k : Nat} (h : pow2 w a b = some k) :
    k < wb w ∧ ((eval I ρ b).bv w).toNat = 2 ^ k := by
  unfold pow2 at h
  split at h
  · rename_i y _ hy
    cases hc : (Nat.blt y (2 ^ wb w) && Nat.beq y (2 ^ Nat.log2 y)) with
    | false => rw [hc] at h; simp at h
    | true =>
      rw [hc] at h
      simp only [Bool.cond_true, Option.some.injEq] at h
      subst h
      simp only [Bool.and_eq_true] at hc
      have h1 : y < 2 ^ wb w := Nat.le_of_ble_eq_true hc.1
      have h2 := Nat.eq_of_beq_eq_true hc.2
      refine ⟨?_, ?_⟩
      · rw [h2] at h1
        exact (Nat.pow_lt_pow_iff_right (by decide)).mp h1
      · rw [num_sound I ρ hy, D.bv_ofBv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1]; exact h2
  · contradiction

/-- is `b` a positive constant, as a number with a sign, and `a` not a constant? -/
def byConst (w : Width) (a b : Tm) : Bool :=
  match num w a, num w b with
  | none, some y => Nat.blt 0 y && Nat.blt y (2 ^ (wb w - 1))
  | _, _ => false
def constOf (w : Width) (b : Tm) : Nat := match num w b with | some y => y | none => 0

theorem byConst_sound (I : Interp σ) (ρ : Nat → D σ) {w : Width} {a b : Tm} (h : byConst w a b = true) :
    BitVec.ofNat _ (constOf w b) = (eval I ρ b).bv w ∧ 0 < ((eval I ρ b).bv w).toNat ∧
      ((eval I ρ b).bv w).toNat < 2 ^ (wb w - 1) := by
  unfold byConst at h
  split at h
  · rename_i y _ hy
    simp only [Bool.and_eq_true] at h
    have h1 : 0 < y := Nat.le_of_ble_eq_true h.1
    have h2 : y < 2 ^ (wb w - 1) := Nat.le_of_ble_eq_true h.2
    have h3 : y < 2 ^ wb w := by cases w <;> simp only [wb] at h2 ⊢ <;> omega
    simp only [constOf, hy]
    rw [num_sound I ρ hy, D.bv_ofBv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h3]
    exact ⟨rfl, h1, h2⟩
  · contradiction

theorem remU_div (w : Width) (a b : BitVec (wb w)) (h : 0 < b.toNat) :
    binT w .remU a b = a - b * binT w .divU a b := by
  rw [binT_remU _ _ _ (by omega), binT_divU _ _ _ (by omega)]
  apply BitVec.eq_of_toNat_eq
  have ha := a.isLt
  have e := Nat.div_add_mod a.toNat b.toNat
  have l : b.toNat * (a.toNat / b.toNat) ≤ a.toNat := Nat.mul_div_le _ _
  rw [BitVec.toNat_umod, BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_udiv,
    Nat.mod_eq_of_lt (show b.toNat * (a.toNat / b.toNat) < 2 ^ wb w by omega)]
  generalize b.toNat * (a.toNat / b.toNat) = q at *
  generalize a.toNat % b.toNat = r at *
  have : 2 ^ wb w - q + a.toNat = r + 2 ^ wb w := by omega
  rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem srem_sdiv {w : Nat} (a b : BitVec w) : a.srem b = a - b * a.sdiv b := by
  have h1 : a.srem b = BitVec.ofInt w (a.toInt.tmod b.toInt) := by
    apply BitVec.eq_of_toInt_eq
    rw [BitVec.toInt_ofInt, ← BitVec.toInt_srem, BitVec.toInt_bmod_cancel]
  have h2 : a.sdiv b = BitVec.ofInt w (a.toInt.tdiv b.toInt) := by
    apply BitVec.eq_of_toInt_eq
    rw [BitVec.toInt_ofInt, BitVec.toInt_sdiv]
  have ha : BitVec.ofInt w a.toInt = a := BitVec.ofInt_toInt
  have hb : BitVec.ofInt w b.toInt = b := BitVec.ofInt_toInt
  rw [h1, h2, Int.tmod_def]
  conv => rhs; rw [← ha]; lhs; rfl
  rw [BitVec.eq_sub_iff_add_eq]
  conv => lhs; rhs; lhs; rw [← hb]
  rw [← BitVec.ofInt_mul, ← BitVec.ofInt_add]
  congr 1
  rw [ha]; omega

theorem remS_div (w : Width) (a b : BitVec (wb w)) (h : 0 < b.toNat) (h2 : b.toNat < 2 ^ (wb w - 1)) :
    binT w .remS a b = a - b * binT w .divS a b := by
  cases w
  · have z : I32.isZero b = false := isZero32_false (by omega)
    have o : I32.divSOvf a b = false := by
      rw [I32.divSOvf_eq, Bool.and_eq_false_iff]; right
      apply beq_eq_false_iff_ne.mpr; intro e; rw [e] at h2; exact absurd h2 (by decide)
    have e1 : binT .w32 .remS a b = a.srem b := by simp only [binT, I32.binopK, z, Bool.cond_false, id]
    have e2 : binT .w32 .divS a b = a.sdiv b := by simp only [binT, I32.binopK, z, o, Bool.cond_false, id]
    rw [e1, e2]; exact srem_sdiv a b
  · have z : I64.isZero b = false := isZero64_false (by omega)
    have o : I64.divSOvf a b = false := by
      rw [I64.divSOvf_eq, Bool.and_eq_false_iff]; right
      apply beq_eq_false_iff_ne.mpr; intro e; rw [e] at h2; exact absurd h2 (by decide)
    have e1 : binT .w64 .remS a b = a.srem b := by simp only [binT, I64.binopK, z, Bool.cond_false, id]
    have e2 : binT .w64 .divS a b = a.sdiv b := by simp only [binT, I64.binopK, z, o, Bool.cond_false, id]
    rw [e1, e2]; exact srem_sdiv a b

/-- two constants that are not negative, the second not zero -/
def posC (w : Width) (a b : Tm) : Option (Nat × Nat) :=
  match num w a, num w b with
  | some x, some y =>
    bif Nat.blt x (2 ^ (wb w - 1)) && Nat.blt 0 y && Nat.blt y (2 ^ (wb w - 1)) then some (x, y) else none
  | _, _ => none

theorem posC_sound (I : Interp σ) (ρ : Nat → D σ) {w : Width} {a b : Tm} {x y : Nat} (h : posC w a b = some (x, y)) :
    BitVec.ofNat _ (x / y) = binT w .divS ((eval I ρ a).bv w) ((eval I ρ b).bv w) ∧
    BitVec.ofNat _ (x % y) = binT w .remS ((eval I ρ a).bv w) ((eval I ρ b).bv w) := by
  unfold posC at h
  split at h
  · rename_i x' y' hx hy
    cases hc : (Nat.blt x' (2 ^ (wb w - 1)) && Nat.blt 0 y' && Nat.blt y' (2 ^ (wb w - 1))) with
    | false => rw [hc] at h; simp at h
    | true =>
      rw [hc] at h
      simp only [Bool.cond_true, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨e1, e2⟩ := h
      subst e1; subst e2
      simp only [Bool.and_eq_true] at hc
      obtain ⟨⟨h1, h2⟩, h3⟩ := hc
      have h1 : x' < 2 ^ (wb w - 1) := Nat.le_of_ble_eq_true h1
      have h2 : 0 < y' := Nat.le_of_ble_eq_true h2
      have h3 : y' < 2 ^ (wb w - 1) := Nat.le_of_ble_eq_true h3
      have e : 2 ^ wb w = 2 * 2 ^ (wb w - 1) := by cases w <;> rfl
      rw [num_sound I ρ hx, num_sound I ρ hy, D.bv_ofBv, D.bv_ofBv]
      have tx : (BitVec.ofNat (wb w) x').toNat = x' := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
      have ty : (BitVec.ofNat (wb w) y').toNat = y' := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
      have mx : (BitVec.ofNat (wb w) x').msb = false := by rw [BitVec.msb_eq_decide, tx]; exact decide_eq_false (by omega)
      have my : (BitVec.ofNat (wb w) y').msb = false := by rw [BitVec.msb_eq_decide, ty]; exact decide_eq_false (by omega)
      have hd : BitVec.ofNat (wb w) (x' / y') = (BitVec.ofNat (wb w) x').sdiv (BitVec.ofNat (wb w) y') := by
        rw [BitVec.sdiv_eq, mx, my]
        apply BitVec.eq_of_toNat_eq
        show _ = (BitVec.ofNat (wb w) x' / BitVec.ofNat (wb w) y').toNat
        rw [BitVec.toNat_udiv, tx, ty, BitVec.toNat_ofNat]
        exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))
      have hr : BitVec.ofNat (wb w) (x' % y') = (BitVec.ofNat (wb w) x').srem (BitVec.ofNat (wb w) y') := by
        rw [BitVec.srem_eq, mx, my]
        apply BitVec.eq_of_toNat_eq
        show _ = (BitVec.ofNat (wb w) x' % BitVec.ofNat (wb w) y').toNat
        rw [BitVec.toNat_umod, tx, ty, BitVec.toNat_ofNat]
        exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by omega))
      rw [hd, hr]
      generalize BitVec.ofNat (wb w) x' = X at *
      generalize BitVec.ofNat (wb w) y' = Y at *
      cases w
      · have z : I32.isZero Y = false := isZero32_false (by omega)
        have o : I32.divSOvf X Y = false := by
          rw [I32.divSOvf_eq, Bool.and_eq_false_iff]; right
          apply beq_eq_false_iff_ne.mpr; intro e; rw [e] at my; exact absurd my (by decide)
        exact ⟨by simp only [binT, I32.binopK, z, o, Bool.cond_false, id], by simp only [binT, I32.binopK, z, Bool.cond_false, id]⟩
      · have z : I64.isZero Y = false := isZero64_false (by omega)
        have o : I64.divSOvf X Y = false := by
          rw [I64.divSOvf_eq, Bool.and_eq_false_iff]; right
          apply beq_eq_false_iff_ne.mpr; intro e; rw [e] at my; exact absurd my (by decide)
        exact ⟨by simp only [binT, I64.binopK, z, o, Bool.cond_false, id], by simp only [binT, I64.binopK, z, Bool.cond_false, id]⟩
  · contradiction

/-- does the signed division overflow? Never by a constant other than -1. -/
def mkOvf (w : Width) (a b : Tm) : Tm :=
  match num w b with
  | some c => bif Nat.beq (c % 2 ^ wb w) (2 ^ wb w - 1) then .node (.ovf w) 0 a b .nil else cst .w32 0
  | none => .node (.ovf w) 0 a b .nil

theorem eval_mkOvf (I : Interp σ) (ρ : Nat → D σ) (w : Width) (a b : Tm) :
    eval I ρ (mkOvf w a b) = D.b (ovfT w ((eval I ρ a).bv w) ((eval I ρ b).bv w)) := by
  unfold mkOvf
  split
  · rename_i c hc
    cases h : Nat.beq (c % 2 ^ wb w) (2 ^ wb w - 1) with
    | true => rfl
    | false =>
      have hn : ¬ c % 2 ^ wb w = 2 ^ wb w - 1 := by
        intro e; rw [e] at h; simp at h
      have key : ovfT w ((eval I ρ a).bv w) ((eval I ρ b).bv w) = false := by
        rw [num_sound I ρ hc, D.bv_ofBv]
        cases w <;> simp only [ovfT, I32.divSOvf_eq, I64.divSOvf_eq, Bool.and_eq_false_iff] <;> right <;>
          apply beq_eq_false_iff_ne.mpr <;> intro e <;> apply hn <;> exact congrArg BitVec.toNat e
      rw [key]
      simp only [Bool.cond_false, eval_cst]; rfl
  · rfl

/-- a shift amount without a mask that the shift does itself -/
def amount (w : Width) (b : Tm) : Tm :=
  match b with
  | .node (.bin w' .and) _ x c _ =>
    bif decide (w' = w) && decide (num w c = some (wb w - 1)) && decide (ty x = some (wty w)) then x else b
  | .node (.cvt .extendI32U) _ (.node (.bin .w32 .and) _ x c _) _ _ =>
    bif decide (w = .w64) && decide (num .w32 c = some 63) && decide (ty x = some .i32) then .node (.cvt .extendI32U) 0 x .nil .nil
    else b
  | _ => b

theorem mask_twice {n : Nat} (x m : BitVec n) : x &&& m &&& m = x &&& m := by
  rw [BitVec.and_assoc, BitVec.and_self]

theorem neg_mask32 (y : BitVec 32) : (0#32 - (y &&& 31#32)) &&& 31#32 = (0#32 - y) &&& 31#32 := by
  apply BitVec.eq_of_toNat_eq
  have e : ∀ z : BitVec 32, (z &&& 31#32).toNat = z.toNat % 32 := fun z => by
    rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 5
  rw [e, e, BitVec.toNat_sub, BitVec.toNat_sub, e]
  have := y.isLt
  simp only [BitVec.toNat_ofNat]
  omega
theorem neg_mask64 (y : BitVec 64) : (0#64 - (y &&& 63#64)) &&& 63#64 = (0#64 - y) &&& 63#64 := by
  apply BitVec.eq_of_toNat_eq
  have e : ∀ z : BitVec 64, (z &&& 63#64).toNat = z.toNat % 64 := fun z => by
    rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 6
  rw [e, e, BitVec.toNat_sub, BitVec.toNat_sub, e]
  have := y.isLt
  simp only [BitVec.toNat_ofNat]
  omega

theorem amount_sound (I : Interp σ) (ρ : Nat → D σ) (w : Width) (op : IBinOp) (h : shift op = true) (a : BitVec (wb w)) (b : Tm) :
    binT w op a ((eval I ρ (amount w b)).bv w) = binT w op a ((eval I ρ b).bv w) := by
  have key : ∀ y : BitVec (wb w), binT w op a (y &&& BitVec.ofNat _ (wb w - 1)) = binT w op a y := by
    intro y
    cases op <;> simp only [shift, Bool.false_eq_true] at h <;> cases w <;>
      simp only [binT, I32.binopK, I64.binopK, id, I32.shl, I32.shrS, I32.shrU, I32.rotl, I32.rotr,
        I64.shl, I64.shrS, I64.shrU, I64.rotl, I64.rotr] <;>
      first
        | rw [show BitVec.ofNat (wb .w32) (wb .w32 - 1) = 31#32 from rfl, neg_mask32, mask_twice]
        | rw [show BitVec.ofNat (wb .w64) (wb .w64 - 1) = 63#64 from rfl, neg_mask64, mask_twice]
        | rw [show BitVec.ofNat (wb .w32) (wb .w32 - 1) = 31#32 from rfl, mask_twice]
        | rw [show BitVec.ofNat (wb .w64) (wb .w64 - 1) = 63#64 from rfl, mask_twice]
  unfold amount
  split
  · rename_i w' _ x c _
    cases hb : (decide (w' = w) && decide (num w c = some (wb w - 1)) && decide (ty x = some (wty w))) with
    | false => rfl
    | true =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
      obtain ⟨⟨h1, h2⟩, _⟩ := hb
      subst h1
      simp only [Bool.cond_true, eval, evalNode, D.bv_ofBv]
      rw [num_sound I ρ h2, D.bv_ofBv, binT_and, key]
  · rename_i _ _ x c _ _ _
    cases hb : (decide (w = .w64) && decide (num .w32 c = some 63) && decide (ty x = some .i32)) with
    | false => rfl
    | true =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
      obtain ⟨⟨h1, h2⟩, _⟩ := hb
      subst h1
      simp only [Bool.cond_true]
      rw [← key, ← key ((eval I ρ (.node (.cvt .extendI32U) _ (.node (.bin .w32 .and) _ x c _) _ _)).bv .w64)]
      congr 1
      simp only [eval, evalNode, cvtT, D.bv_ofBv]
      rw [num_sound I ρ h2, D.bv_ofBv, binT_and]
      show (BitVec.setWidth 64 ((eval I ρ x).bv .w32)) &&& 63#64 = (BitVec.setWidth 64 ((eval I ρ x).bv .w32 &&& 63#32)) &&& 63#64
      rw [BitVec.setWidth_and, BitVec.and_assoc]
      rfl
  · rfl

def mkBin2 (w : Width) (op : IBinOp) (a b : Tm) : Tm :=
  match op with
  | .shrS => match shiftLd w a (num w b) with
    | some t => t
    | none => mkBin1 w .shrS a b
  | .divU => match pow2 w a b with
    | some k => mkBin1 w .shrU a (cst w k)
    | none => mkBin1 w .divU a b
  | .remU => match pow2 w a b with
    | some k => mkBin1 w .and a (cst w (2 ^ k - 1))
    | none => bif byConst w a b then mkSub w a (mkScale w (constOf w b) (mkBin1 w .divU a b)) else mkBin1 w .remU a b
  | .divS => match posC w a b with
    | some (x, y) => cst w (x / y)
    | none => mkBin1 w .divS a b
  | .remS => match posC w a b with
    | some (x, y) => cst w (x % y)
    | none => bif byConst w a b then mkSub w a (mkScale w (constOf w b) (mkBin1 w .divS a b)) else mkBin1 w .remS a b
  | op => mkBin1 w op a b

theorem eval_mkBin2 (I : Interp σ) (ρ : Nat → D σ) (w : Width) (op : IBinOp) (a b : Tm) :
    eval I ρ (mkBin2 w op a b) = D.ofBv w (binT w op ((eval I ρ a).bv w) ((eval I ρ b).bv w)) := by
  unfold mkBin2
  split
  · split
    · rename_i t ht
      cases hk : num w b with
      | none =>
        rw [hk] at ht
        unfold shiftLd at ht
        split at ht
        · contradiction
        · contradiction
      | some k =>
        rw [hk] at ht
        rw [shiftLd_sound I ρ ht, num_sound I ρ hk, D.bv_ofBv]
    · exact eval_mkBin1 I ρ w _ a b
  · split
    · rename_i k hk
      obtain ⟨h1, h2⟩ := pow2_sound I ρ hk
      rw [eval_mkBin1, eval_cst, D.bv_ofBv, binT_divU _ _ _ (by rw [h2]; exact Nat.ne_of_gt (Nat.pow_pos (by decide)))]
      congr 1
      apply BitVec.eq_of_toNat_eq
      rw [shrU_nat w _ k h1, BitVec.toNat_udiv, h2]
    · exact eval_mkBin1 I ρ w _ a b
  · split
    · rename_i k hk
      obtain ⟨h1, h2⟩ := pow2_sound I ρ hk
      rw [eval_mkBin1, eval_cst, D.bv_ofBv, binT_and, binT_remU _ _ _ (by rw [h2]; exact Nat.ne_of_gt (Nat.pow_pos (by decide)))]
      congr 1
      have h3 : 2 ^ k < 2 ^ wb w := Nat.pow_lt_pow_right (by decide) h1
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 2 ^ k - 1 < 2 ^ wb w by omega),
        Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_umod, h2]
    · cases hc : byConst w a b with
      | false => simp only [Bool.cond_false]; exact eval_mkBin1 I ρ w _ a b
      | true =>
        obtain ⟨h1, h2, _⟩ := byConst_sound I ρ hc
        simp only [Bool.cond_true]
        rw [eval_mkSub, eval_mkScale, eval_mkBin1, D.bv_ofBv, D.bv_ofBv, h1, remU_div w _ _ h2]
  · split
    · rename_i x y h
      rw [eval_cst, (posC_sound I ρ h).1]
    · exact eval_mkBin1 I ρ w _ a b
  · split
    · rename_i x y h
      rw [eval_cst, (posC_sound I ρ h).2]
    cases hc : byConst w a b with
    | false => simp only [Bool.cond_false]; exact eval_mkBin1 I ρ w _ a b
    | true =>
      obtain ⟨h1, h2, h3⟩ := byConst_sound I ρ hc
      simp only [Bool.cond_true]
      rw [eval_mkSub, eval_mkScale, eval_mkBin1, D.bv_ofBv, D.bv_ofBv, h1, remS_div w _ _ h2 h3]
  · exact eval_mkBin1 I ρ w _ a b

def mkBin (w : Width) (op : IBinOp) (a b : Tm) : Tm := mkBin2 w op a (bif shift op then amount w b else b)

theorem eval_mkBin (I : Interp σ) (ρ : Nat → D σ) (w : Width) (op : IBinOp) (a b : Tm) :
    eval I ρ (mkBin w op a b) = D.ofBv w (binT w op ((eval I ρ a).bv w) ((eval I ρ b).bv w)) := by
  unfold mkBin
  rw [eval_mkBin2]
  cases h : shift op with
  | false => rfl
  | true => simp only [Bool.cond_true]; rw [amount_sound I ρ w op h]

/-- `x`, if `t` is the lower half of `x` shifted to the left and back by `k` bits -/
def halfExt (k : Nat) (t : Tm) : Option Tm :=
  match t with
  | .node (.sum .w32) c (.node (.cvt .wrapI64) _ x _ _) r _ =>
    bif Nat.beq c (2 ^ k) && decide (num .w32 r = some 0) then some x else none
  | _ => none

theorem halfExt_sound (I : Interp σ) (ρ : Nat → D σ) {k : Nat} {t x : Tm} (h : halfExt k t = some x) :
    (eval I ρ t).bv .w32 = BitVec.ofNat 32 (2 ^ k) * ((eval I ρ x).bv .w64).setWidth 32 := by
  unfold halfExt at h
  split at h
  · rename_i c _ y _ _ r _
    cases hc : (Nat.beq c (2 ^ k) && decide (num .w32 r = some 0)) with
    | false => rw [hc] at h; simp at h
    | true =>
      rw [hc] at h
      simp only [Bool.cond_true, Option.some.injEq] at h
      subst h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      have h1 := Nat.eq_of_beq_eq_true hc.1
      subst h1
      rw [bv_sum, num_sound I ρ hc.2, D.bv_ofBv]
      show _ + 0#32 = _
      rw [BitVec.add_zero]
      rfl
  · contradiction

theorem half16 (x : BitVec 64) : ((65536#32 * x.setWidth 32).sshiftRight 16).signExtend 64 =
    (281474976710656#64 * x).sshiftRight 48 := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le (by decide), shr_toInt32, shr_toInt64]
  simp only [BitVec.toInt_eq_toNat_cond, BitVec.toNat_setWidth, BitVec.toNat_mul, BitVec.toNat_ofNat]
  split <;> split <;> omega
theorem half24 (x : BitVec 64) : ((16777216#32 * x.setWidth 32).sshiftRight 24).signExtend 64 =
    (72057594037927936#64 * x).sshiftRight 56 := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le (by decide), shr_toInt32, shr_toInt64]
  simp only [BitVec.toInt_eq_toNat_cond, BitVec.toNat_setWidth, BitVec.toNat_mul, BitVec.toNat_ofNat]
  split <;> split <;> omega

/-- sign extension to 64 bits, past a cut to 32 bits -/
def mkExt (a : Tm) : Tm :=
  match a with
  | .node (.cvt .wrapI64) _ x _ _ => mkUn .w64 .ext32s x
  | .node (.bin .w32 .shrS) _ s k _ =>
    match num .w32 k with
    | some 16 => match halfExt 16 s with
      | some x => mkBin .w64 .shrS (mkScale .w64 (2 ^ 48) x) (cst .w64 48)
      | none => .node (.cvt .extendI32S) 0 a .nil .nil
    | some 24 => match halfExt 24 s with
      | some x => mkBin .w64 .shrS (mkScale .w64 (2 ^ 56) x) (cst .w64 56)
      | none => .node (.cvt .extendI32S) 0 a .nil .nil
    | _ => .node (.cvt .extendI32S) 0 a .nil .nil
  | a => .node (.cvt .extendI32S) 0 a .nil .nil

theorem eval_mkExt (I : Interp σ) (ρ : Nat → D σ) (a : Tm) :
    eval I ρ (mkExt a) = .v (cvtT .extendI32S (eval I ρ a)) := by
  unfold mkExt
  split
  · rw [eval_mkUn]; rfl
  · rename_i _ s k _
    split
    · rename_i hk
      split
      · rename_i x hx
        rw [eval_mkBin, eval_mkScale, eval_cst, D.bv_ofBv, D.bv_ofBv]
        simp only [eval, evalNode]
        rw [halfExt_sound I ρ hx, num_sound I ρ hk, D.bv_ofBv]
        exact congrArg (fun y => D.v (.i64 y)) (half16 _).symm
      · rfl
    · rename_i hk
      split
      · rename_i x hx
        rw [eval_mkBin, eval_mkScale, eval_cst, D.bv_ofBv, D.bv_ofBv]
        simp only [eval, evalNode]
        rw [halfExt_sound I ρ hx, num_sound I ρ hk, D.bv_ofBv]
        exact congrArg (fun y => D.v (.i64 y)) (half24 _).symm
      · rfl
    · rfl
  · rfl

def mkCvt0 (op : CvtOp) (a : Tm) : Tm :=
  match op, a with
  | .wrapI64, .leaf (.con .w64) n => cst .w32 n
  | .extendI32U, .leaf (.con .w32) n => cst .w64 (n % 2 ^ 32)
  | .extendI32S, a => mkExt a
  | op, a => .node (.cvt op) 0 a .nil .nil

theorem eval_mkCvt0 (I : Interp σ) (ρ : Nat → D σ) (op : CvtOp) (a : Tm) :
    eval I ρ (mkCvt0 op a) = .v (cvtT op (eval I ρ a)) := by
  unfold mkCvt0
  split
  · rename_i n
    rw [eval_cst]
    show D.v (.i32 (BitVec.ofNat 32 n)) = D.v (.i32 ((BitVec.ofNat 64 n).setWidth 32))
    congr 2
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  · rename_i n
    rw [eval_cst]
    show D.v (.i64 (BitVec.ofNat 64 (n % 2 ^ 32))) = D.v (.i64 ((BitVec.ofNat 32 n).setWidth 64))
    congr 2
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  · exact eval_mkExt I ρ _
  · rfl

/-- a load that gives the converted value at once -/
def cvtLd : CvtOp → LoadOp → Option LoadOp
  | .extendI32U, .i32_8u => some .i64_8u | .extendI32U, .i32_16u => some .i64_16u | .extendI32U, .i32 => some .i64_32u
  | .extendI32S, .i32_8s => some .i64_8s | .extendI32S, .i32_16s => some .i64_16s | .extendI32S, .i32 => some .i64_32s
  | .extendI32S, .i32_8u => some .i64_8u | .extendI32S, .i32_16u => some .i64_16u
  | .wrapI64, .i64_8u => some .i32_8u | .wrapI64, .i64_16u => some .i32_16u | .wrapI64, .i64_32u => some .i32
  | .wrapI64, .i64_8s => some .i32_8s | .wrapI64, .i64_16s => some .i32_16s | .wrapI64, .i64_32s => some .i32
  | _, _ => none

theorem cvtLd_sound {op : CvtOp} {l l' : LoadOp} (h : cvtLd op l = some l') (m : Mem) (ea : Nat) :
    rd l' m ea = cvtT op (.v (rd l m ea) : D σ) := by
  unfold cvtLd at h
  split at h <;> (try contradiction) <;> cases h <;> simp only [rd, cvtT, D.bv] <;> congr 1 <;>
    first
      | rfl
      | (exact (zz _ (by decide)).symm)
      | (exact (ss _ (by decide) (by decide)).symm)
      | (exact (zs _ (by decide) (by decide)).symm)
      | (exact (sw _ (by decide)).symm)
      | (exact (cut_z _ (by decide)).symm)
      | (exact (cut_s _ (by decide)).symm)

def mkCvt1 (op : CvtOp) (a : Tm) : Tm :=
  match a with
  | .node (.ld l) n m b c => match cvtLd op l with
    | some l' => .node (.ld l') n m b c
    | none => mkCvt0 op a
  | .node (.cvt o) _ x _ _ =>
    match op, o with
    | .wrapI64, .extendI32U => bif decide (ty x = some .i32) then x else mkCvt0 op a
    | .wrapI64, .extendI32S => bif decide (ty x = some .i32) then x else mkCvt0 op a
    | _, _ => mkCvt0 op a
  | a => mkCvt0 op a

theorem eval_mkCvt1 (I : Interp σ) (ρ : Nat → D σ) (op : CvtOp) (a : Tm) :
    eval I ρ (mkCvt1 op a) = .v (cvtT op (eval I ρ a)) := by
  unfold mkCvt1
  split
  · split
    · rename_i l' hl
      simp only [eval, evalNode]
      rw [cvtLd_sound hl]
    · exact eval_mkCvt0 I ρ _ _
  · rename_i o _ x _ _
    split
    · cases h : decide (ty x = some .i32) with
      | false => simp only [Bool.cond_false]; exact eval_mkCvt0 I ρ _ _
      | true =>
        have := eval_int I ρ .w32 x (of_decide_eq_true h)
        simp only [Bool.cond_true, eval, evalNode]
        rw [this]
        exact congrArg (fun z => D.v (.i32 z)) (cut_z _ (by decide)).symm
    · cases h : decide (ty x = some .i32) with
      | false => simp only [Bool.cond_false]; exact eval_mkCvt0 I ρ _ _
      | true =>
        have := eval_int I ρ .w32 x (of_decide_eq_true h)
        simp only [Bool.cond_true, eval, evalNode]
        rw [this]
        exact congrArg (fun z => D.v (.i32 z)) (cut_s _ (by decide)).symm
    · exact eval_mkCvt0 I ρ _ _
  · exact eval_mkCvt0 I ρ _ _

/-- the low half of a product or of a bitwise operation is that operation on the low halves -/
def lowOp : IBinOp → Bool
  | .and | .or | .xor | .mul => true
  | _ => false

def mkWrap : Tm → Tm
  | .node (.bin .w64 op) n a b c =>
    bif lowOp op then mkBin .w32 op (mkWrap a) (mkWrap b) else mkCvt1 .wrapI64 (.node (.bin .w64 op) n a b c)
  | a => mkCvt1 .wrapI64 a

theorem low_bin {op : IBinOp} (h : lowOp op = true) (x y : BitVec 64) :
    binT .w32 op (x.setWidth 32) (y.setWidth 32) = (binT .w64 op x y).setWidth 32 := by
  cases op <;> first | (simp [lowOp] at h; done) | skip
  · show x.setWidth 32 * y.setWidth 32 = (x * y).setWidth 32
    exact (BitVec.setWidth_mul x y (by decide)).symm
  · exact BitVec.setWidth_and.symm
  · exact BitVec.setWidth_or.symm
  · exact BitVec.setWidth_xor.symm

theorem eval_mkWrap (I : Interp σ) (ρ : Nat → D σ) : ∀ a : Tm, eval I ρ (mkWrap a) = .v (cvtT .wrapI64 (eval I ρ a))
  | .leaf _ _ => by unfold mkWrap; exact eval_mkCvt1 I ρ _ _
  | .node h k x y z => by
    unfold mkWrap
    split
    · rename_i op n a b c e
      cases h' : lowOp op with
      | false => simp only [Bool.cond_false]; rw [e]; exact eval_mkCvt1 I ρ _ _
      | true =>
        simp only [Bool.cond_true]
        cases e
        rw [eval_mkBin, eval_mkWrap I ρ x, eval_mkWrap I ρ y]
        exact congrArg (fun z => D.v (.i32 z)) (low_bin h' _ _)
    · exact eval_mkCvt1 I ρ _ _

def mkCvt (op : CvtOp) (a : Tm) : Tm :=
  match op with
  | .wrapI64 => mkWrap a
  | op => mkCvt1 op a

theorem eval_mkCvt (I : Interp σ) (ρ : Nat → D σ) (op : CvtOp) (a : Tm) :
    eval I ρ (mkCvt op a) = .v (cvtT op (eval I ρ a)) := by
  unfold mkCvt
  split
  · exact eval_mkWrap I ρ a
  · exact eval_mkCvt1 I ρ _ _

/-- `select` on a condition that is not negated -/
def selN (c a b : Tm) : Tm :=
  match c with
  | .node .not _ c' _ _ => .node .sel 0 c' b a
  | c => .node .sel 0 c a b

theorem eval_sel (I : Interp σ) (ρ : Nat → D σ) (c a b : Tm) :
    eval I ρ (.node .sel 0 c a b) = bif (eval I ρ c).tb then eval I ρ a else eval I ρ b := by
  have h : (eval I ρ c).tb = !((eval I ρ c).bv .w32 == 0#32) := rfl
  rw [h]
  simp only [eval, evalNode]
  cases ((eval I ρ c).bv .w32 == 0#32) <;> rfl

theorem eval_selN (I : Interp σ) (ρ : Nat → D σ) (c a b : Tm) :
    eval I ρ (selN c a b) = bif (eval I ρ c).tb then eval I ρ a else eval I ρ b := by
  unfold selN
  split
  · rename_i c' _ _
    rw [eval_sel, not_node, tb_b]
    cases (eval I ρ c').tb <;> rfl
  · exact eval_sel I ρ _ _ _

/-- `select`: `a` if `c` is not zero, else `b` -/
def mkSel (c a b : Tm) : Tm :=
  match num .w32 c with
  | some n => bif Nat.beq (n % 2 ^ 32) 0 then b else a
  | none =>
    bif Tm.beq a b then a
    else bif decide (num .w32 a = some 1) && decide (num .w32 b = some 0) then mkNz c
    else bif decide (num .w32 a = some 0) && decide (num .w32 b = some 1) then mkNot c
    else selN (mkNz c) a b

theorem eval_mkSel (I : Interp σ) (ρ : Nat → D σ) (c a b : Tm) :
    eval I ρ (mkSel c a b) = bif (eval I ρ c).tb then eval I ρ a else eval I ρ b := by
  unfold mkSel
  split
  · rename_i n hn
    have e : (eval I ρ c).tb = !(BitVec.ofNat 32 n == 0#32) := by rw [num_sound I ρ hn]; rfl
    rw [e]
    cases h : Nat.beq (n % 2 ^ 32) 0 with
    | true =>
      have h0 : BitVec.ofNat 32 n = 0#32 := by
        apply BitVec.eq_of_toNat_eq
        have := Nat.eq_of_beq_eq_true h
        simpa using this
      rw [h0]; rfl
    | false =>
      have h0 : (BitVec.ofNat 32 n == 0#32) = false := by
        apply beq_eq_false_iff_ne.mpr
        intro e
        have := congrArg BitVec.toNat e
        simp only [BitVec.toNat_ofNat] at this
        rw [this] at h
        simp at h
      rw [h0]; rfl
  · cases h1 : Tm.beq a b with
    | true =>
      have := Tm.eq_of_beq h1
      subst this
      cases (eval I ρ c).tb <;> rfl
    | false =>
      simp only [Bool.cond_false]
      cases h2 : (decide (num .w32 a = some 1) && decide (num .w32 b = some 0)) with
      | true =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
        simp only [Bool.cond_true, eval_mkNz, num_sound I ρ h2.1, num_sound I ρ h2.2]
        cases (eval I ρ c).tb <;> rfl
      | false =>
        simp only [Bool.cond_false]
        cases h3 : (decide (num .w32 a = some 0) && decide (num .w32 b = some 1)) with
        | true =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h3
          simp only [Bool.cond_true, eval_mkNot, num_sound I ρ h3.1, num_sound I ρ h3.2]
          cases (eval I ρ c).tb <;> rfl
        | false =>
          simp only [Bool.cond_false, eval_selN, eval_mkNz, tb_b]

/-! ### memory -/

/-- the memory whose size decides a bounds check: stores do not change the size -/
def base : Tm → Tm
  | .node (.sto _) _ m _ _ => base m
  | .node .ov _ m _ _ => base m
  | .node .os _ m _ _ => base m
  | t => t

theorem size_base (I : Interp σ) (ρ : Nat → D σ) : ∀ t : Tm,
    (eval I ρ (base t)).mem.size = (eval I ρ t).mem.size ∧ (eval I ρ (base t)).mem.pages = (eval I ρ t).mem.pages ∧
    (eval I ρ (base t)).mem.maxPages = (eval I ρ t).mem.maxPages
  | .leaf _ _ => ⟨rfl, rfl, rfl⟩
  | .node h n m b c => by
    cases h
    case sto op =>
      have ih := size_base I ρ m
      simp only [base, eval, evalNode, D.mem, size_wr, pages_wr, maxPages_wr]
      exact ih
    case ov =>
      have ih := size_base I ρ m
      simp only [base, eval, evalNode, D.mem, size_over, pages_over, maxPages_over]
      exact ih
    case os =>
      have ih := size_base I ρ m
      simp only [base, eval, evalNode, D.mem, size_over, pages_over, maxPages_over]
      exact ih
    all_goals exact ⟨rfl, rfl, rfl⟩

def mkInb (m a : Tm) (k : Nat) : Tm := .node .inb k (base m) a .nil
def mkMsz (m : Tm) : Tm := .node .msz 0 (base m) .nil .nil
def mkInbn (m a n : Tm) : Tm := .node .inbn 0 (base m) a n
def mkGrok (m n : Tm) : Tm := .node .grok 0 (base m) n .nil

theorem eval_mkInb (I : Interp σ) (ρ : Nat → D σ) (m a : Tm) (k : Nat) :
    eval I ρ (mkInb m a k) = D.b (decide (((eval I ρ a).bv .w32).toNat + k ≤ (eval I ρ m).mem.size)) := by
  simp only [mkInb, eval, evalNode, (size_base I ρ m).1]
theorem eval_mkInbn (I : Interp σ) (ρ : Nat → D σ) (m a n : Tm) :
    eval I ρ (mkInbn m a n) =
      D.b (decide (((eval I ρ a).bv .w32).toNat + ((eval I ρ n).bv .w32).toNat ≤ (eval I ρ m).mem.size)) := by
  simp only [mkInbn, eval, evalNode, (size_base I ρ m).1]
theorem eval_mkMsz (I : Interp σ) (ρ : Nat → D σ) (m : Tm) :
    eval I ρ (mkMsz m) = .v (.i32 (BitVec.ofNat 32 (eval I ρ m).mem.pages)) := by
  simp only [mkMsz, eval, evalNode, (size_base I ρ m).2.1]
theorem eval_mkGrok (I : Interp σ) (ρ : Nat → D σ) (m n : Tm) :
    eval I ρ (mkGrok m n) =
      D.b (decide ((eval I ρ m).mem.pages + ((eval I ρ n).bv .w32).toNat ≤ (eval I ρ m).mem.maxPages)) := by
  simp only [mkGrok, eval, evalNode, (size_base I ρ m).2.1, (size_base I ρ m).2.2]

/-- address and offset; a constant address takes the offset in -/
def place (a : Tm) (off : Nat) : Tm × Nat :=
  match num .w32 a with
  | some c => bif Nat.blt (c + off) (2 ^ 32) then (cst .w32 (c + off), 0) else (a, off)
  | none => (a, off)

theorem place_sound (I : Interp σ) (ρ : Nat → D σ) (a : Tm) (off : Nat) :
    ((eval I ρ (place a off).1).bv .w32).toNat + (place a off).2 = ((eval I ρ a).bv .w32).toNat + off := by
  unfold place
  split
  · rename_i c hc
    cases h : Nat.blt (c + off) (2 ^ 32) with
    | false => rfl
    | true =>
      have h : c + off < 2 ^ 32 := Nat.le_of_ble_eq_true h
      simp only [Bool.cond_true, eval_cst, D.bv_ofBv, num_sound I ρ hc, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h)]
      rfl
  · rfl

/-- the ranges `a+o` (length `n`) and `b+p` (length `m`) do not meet, whatever the variables are -/
def apart (a : Tm) (o n : Nat) (b : Tm) (p m : Nat) : Bool :=
  match num .w32 a, num .w32 b with
  | some x, some y =>
    Nat.blt x (2 ^ 32) && Nat.blt y (2 ^ 32) && (Nat.ble (x + o + n) (y + p) || Nat.ble (y + p + m) (x + o))
  | _, _ =>
    bif Tm.beq a b then Nat.ble (o + n) p || Nat.ble (p + m) o
    else match num .w32 (mkSub .w32 a b) with
      | some c =>
        let c := c % 2 ^ 32
        let d := 2 ^ 32 - c
        (Nat.ble (p + m) (c + o) || Nat.ble (c + o + n) p) && (Nat.ble (o + n) (d + p) || Nat.ble (d + p + m) o)
      | none => false

theorem apart_sound (I : Interp σ) (ρ : Nat → D σ) {a b : Tm} {o n p m : Nat} (h : apart a o n b p m = true) :
    ((eval I ρ a).bv .w32).toNat + o + n ≤ ((eval I ρ b).bv .w32).toNat + p ∨
    ((eval I ρ b).bv .w32).toNat + p + m ≤ ((eval I ρ a).bv .w32).toNat + o := by
  unfold apart at h
  split at h
  · rename_i x y hx hy
    simp only [Bool.and_eq_true, Bool.or_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have h1 : x < 2 ^ 32 := Nat.le_of_ble_eq_true h1
    have h2 : y < 2 ^ 32 := Nat.le_of_ble_eq_true h2
    rw [num_sound I ρ hx, num_sound I ρ hy, D.bv_ofBv, D.bv_ofBv, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]
    exact h3.imp Nat.le_of_ble_eq_true Nat.le_of_ble_eq_true
  · cases hb : Tm.beq a b with
    | true =>
      rw [hb] at h
      simp only [Bool.cond_true, Bool.or_eq_true] at h
      rw [Tm.eq_of_beq hb]
      rcases h with h | h <;> have h := Nat.le_of_ble_eq_true h
      · left; omega
      · right; omega
    | false =>
      rw [hb] at h
      simp only [Bool.cond_false] at h
      split at h
      · rename_i c hc
        have e := congrArg (D.bv .w32) (num_sound I ρ hc)
        rw [eval_mkSub, D.bv_ofBv, D.bv_ofBv] at e
        have e := congrArg BitVec.toNat e
        rw [BitVec.toNat_ofNat] at e
        have e : ((eval I ρ a).bv .w32 - (eval I ρ b).bv .w32).toNat = c % 2 ^ 32 := e
        rw [BitVec.toNat_sub] at e
        have ha : ((eval I ρ a).bv .w32).toNat < 2 ^ 32 := ((eval I ρ a).bv .w32).isLt
        have hb : ((eval I ρ b).bv .w32).toNat < 2 ^ 32 := ((eval I ρ b).bv .w32).isLt
        have e : (2 ^ 32 - ((eval I ρ b).bv .w32).toNat + ((eval I ρ a).bv .w32).toNat) % 2 ^ 32 = c % 2 ^ 32 := e
        generalize ((eval I ρ a).bv .w32).toNat = x at *
        generalize ((eval I ρ b).bv .w32).toNat = y at *
        generalize c % 2 ^ 32 = c' at *
        simp only [Bool.and_eq_true, Bool.or_eq_true] at h
        have h1 := h.1.imp Nat.le_of_ble_eq_true Nat.le_of_ble_eq_true
        have h2 := h.2.imp Nat.le_of_ble_eq_true Nat.le_of_ble_eq_true
        omega
      · contradiction

/-- a load, past the stores that cannot meet it -/
def skip (op : LoadOp) (off : Nat) (a : Tm) : Tm → Tm
  | .node (.sto sop) p m b v =>
    bif apart a off (lsz op) b p (ssz sop) then skip op off a m
    else .node (.ld op) off (.node (.sto sop) p m b v) a .nil
  | m => .node (.ld op) off m a .nil

theorem eval_skip (I : Interp σ) (ρ : Nat → D σ) (op : LoadOp) (off : Nat) (a : Tm) : ∀ m : Tm,
    eval I ρ (skip op off a m) = .v (rd op (eval I ρ m).mem (((eval I ρ a).bv .w32).toNat + off))
  | .leaf _ _ => rfl
  | .node h p m b v => by
    cases h
    case sto sop =>
      simp only [skip]
      cases hc : apart a off (lsz op) b p (ssz sop) with
      | false => rfl
      | true =>
        simp only [Bool.cond_true]
        rw [eval_skip I ρ op off a m]
        simp only [eval, evalNode, D.mem]
        rw [rd_wr_disjoint op sop _ _ _ _ (apart_sound I ρ hc)]
    all_goals rfl

def mkLd (op : LoadOp) (off : Nat) (m a : Tm) : Tm := skip op (place a off).2 (place a off).1 m

theorem eval_mkLd (I : Interp σ) (ρ : Nat → D σ) (op : LoadOp) (off : Nat) (m a : Tm) :
    eval I ρ (mkLd op off m a) = .v (rd op (eval I ρ m).mem (((eval I ρ a).bv .w32).toNat + off)) := by
  rw [mkLd, eval_skip, place_sound]

/-- a narrow store: its width, its bits, the matching sign extension and signed load -/
def narrow : StoreOp → Option (Width × Nat × IUnOp × LoadOp)
  | .i32_8 => some (.w32, 8, .ext8s, .i32_8s) | .i32_16 => some (.w32, 16, .ext16s, .i32_16s)
  | .i64_8 => some (.w64, 8, .ext8s, .i64_8s) | .i64_16 => some (.w64, 16, .ext16s, .i64_16s)
  | .i64_32 => some (.w64, 32, .ext32s, .i64_32s)
  | _ => none

/-- `v` without a mask or a sign extension that the lower `k` bits do not show -/
def cutB (w : Width) (k : Nat) (o : IUnOp) (l : LoadOp) (v : Tm) : Tm :=
  match v with
  | .node h n x y z =>
    match h with
    | .bin w' .and => match num w y with
      | some m => bif decide (w' = w) && decide (ty x = some (wty w)) && Nat.beq (m % 2 ^ k) (2 ^ k - 1) then x else v
      | none => v
    | .bin w' .shrS => match x with
      | .node (.sum w'') c u r _ =>
        bif decide (w' = w) && decide (w'' = w) && decide (num w y = some (extK w o)) && Nat.beq c (2 ^ extK w o) &&
          decide (num w r = some 0) && decide (ty u = some (wty w)) then u else v
      | _ => v
    | .ld l' => bif decide (l' = l) then .node (.ld (unsigned l)) n x y z else v
    | _ => v
  | v => v

def cutV (op : StoreOp) (v : Tm) : Tm :=
  match narrow op with
  | some (w, k, o, l) => bif decide (ty v = some (wty w)) then cutB w k o l v else v
  | none => v

def mkSto (op : StoreOp) (off : Nat) (m a v : Tm) : Tm :=
  .node (.sto op) (place a off).2 m (place a off).1 (cutV op v)

theorem mask_low {W : Nat} (k m : Nat) (x : BitVec W) (hk : k ≤ W) (h : m % 2 ^ k = 2 ^ k - 1) :
    (x &&& BitVec.ofNat W m).setWidth k = x.setWidth k := by
  have hb : ∀ i, i < k → m.testBit i = true := by
    intro i hi
    have := congrArg (·.testBit i) h
    simp only [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one, hi, decide_true, Bool.true_and] at this
    exact this
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_and, BitVec.getLsbD_ofNat, hb i hi]
  simp [Nat.lt_of_lt_of_le hi hk]

theorem cutB_sound (I : Interp σ) (ρ : Nat → D σ) {op : StoreOp} {w : Width} {k : Nat} {o : IUnOp} {l : LoadOp}
    (hn : narrow op = some (w, k, o, l)) (v : Tm) (hv : ty v = some (wty w)) :
    ty (cutB w k o l v) = some (wty w) ∧
    ((eval I ρ (cutB w k o l v)).bv w).setWidth k = ((eval I ρ v).bv w).setWidth k := by
  unfold cutB
  split
  · rename_i h n x y z
    split
    · rename_i w'
      split
      · rename_i m hm
        cases hc : (decide (w' = w) && decide (ty x = some (wty w)) && Nat.beq (m % 2 ^ k) (2 ^ k - 1)) with
        | false => exact ⟨hv, rfl⟩
        | true =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          obtain ⟨⟨h1, h2⟩, h3⟩ := hc
          subst h1
          refine ⟨h2, ?_⟩
          simp only [Bool.cond_true, eval, evalNode, D.bv_ofBv]
          rw [num_sound I ρ hm, D.bv_ofBv, binT_and]
          refine (mask_low k m _ ?_ (Nat.eq_of_beq_eq_true h3)).symm
          cases op <;> simp only [narrow, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hn <;>
            obtain ⟨e1, e2, _⟩ := hn <;> subst e1 <;> subst e2 <;> decide
      · exact ⟨hv, rfl⟩
    · rename_i w'
      split
      · rename_i w'' c u r _
        cases hc : (decide (w' = w) && decide (w'' = w) && decide (num w y = some (extK w o)) &&
            Nat.beq c (2 ^ extK w o) && decide (num w r = some 0) && decide (ty u = some (wty w))) with
        | false => exact ⟨hv, rfl⟩
        | true =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hc
          subst h1; subst h2
          have h4 := Nat.eq_of_beq_eq_true h4
          subst h4
          refine ⟨h6, ?_⟩
          simp only [Bool.cond_true, eval, evalNode, D.bv_ofBv]
          rw [num_sound I ρ h3, num_sound I ρ h5, D.bv_ofBv, D.bv_ofBv]
          have hz : ∀ q : BitVec (wb w''), q + BitVec.ofNat _ 0 = q := by intro q; simp
          rw [hz, ← unT_ext w'' o _ (by
            cases op <;> simp only [narrow, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hn <;>
              obtain ⟨e1, e2, e3, _⟩ := hn <;> subst e1 <;> subst e3 <;> rfl)]
          cases op <;> simp only [narrow, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hn <;>
            obtain ⟨e1, e2, e3, _⟩ := hn <;> subst e1 <;> subst e2 <;> subst e3 <;>
            exact (cut_s _ (by decide)).symm
      · exact ⟨hv, rfl⟩
    · rename_i l'
      cases hc : decide (l' = l) with
      | false => exact ⟨hv, rfl⟩
      | true =>
        have := of_decide_eq_true hc
        subst this
        cases op <;> simp only [narrow, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hn <;>
          obtain ⟨e1, e2, e3, e4⟩ := hn <;> subst e1 <;> subst e2 <;> subst e4 <;>
          refine ⟨rfl, ?_⟩ <;> simp only [Bool.cond_true, eval, evalNode, unsigned, rd, D.bv] <;>
          rw [cut_z _ (by decide), cut_s _ (by decide)]
    · exact ⟨hv, rfl⟩
  · exact ⟨hv, rfl⟩

theorem wr_cutV (I : Interp σ) (ρ : Nat → D σ) (op : StoreOp) (v : Tm) (m : Mem) (ea : Nat) :
    wr op m ea (eval I ρ (cutV op v)).val = wr op m ea (eval I ρ v).val := by
  unfold cutV
  split
  · rename_i w k o l hn
    cases hv : decide (ty v = some (wty w)) with
    | false => rfl
    | true =>
      have hv := of_decide_eq_true hv
      obtain ⟨h1, h2⟩ := cutB_sound I ρ hn v hv
      simp only [Bool.cond_true]
      rw [eval_int I ρ w _ h1, eval_int I ρ w _ hv]
      cases op <;> simp only [narrow, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hn <;>
        obtain ⟨e1, e2, _⟩ := hn <;> subst e1 <;> subst e2 <;>
        simp only [D.ofBv, D.val, wr] <;> rw [h2]
  · rfl

theorem eval_mkSto (I : Interp σ) (ρ : Nat → D σ) (op : StoreOp) (off : Nat) (m a v : Tm) :
    eval I ρ (mkSto op off m a v) =
      .m (wr op (eval I ρ m).mem (((eval I ρ a).bv .w32).toNat + off) (eval I ρ v).val) := by
  simp only [mkSto, eval, evalNode, place_sound, wr_cutV]

def ofTy (T : ValType) (v : Tm) : Option Tm := bif decide (ty v = some T) then some v else none

theorem ofTy_some {T : ValType} {v r : Tm} (h : ofTy T v = some r) : r = v ∧ ty v = some T := by
  unfold ofTy at h
  cases hd : decide (ty v = some T) with
  | false => rw [hd] at h; simp at h
  | true => rw [hd] at h; simp only [Bool.cond_true, Option.some.injEq] at h; exact ⟨h.symm, of_decide_eq_true hd⟩

/-- what a load finds where `v` was just stored, if we can say it -/
def stored (op : LoadOp) (sop : StoreOp) (v : Tm) : Option Tm :=
  match op, sop with
  | .i32, .i32 => ofTy .i32 v
  | .i64, .i64 => ofTy .i64 v
  | .f32, .f32 => ofTy .f32 v
  | .f64, .f64 => ofTy .f64 v
  | .i32_8u, .i32_8 => (ofTy .i32 v).map fun v => mkBin .w32 .and v (cst .w32 255)
  | .i32, .i64_32 => (ofTy .i64 v).map (mkCvt .wrapI64)
  | .i64_32u, .i32 => (ofTy .i32 v).map (mkCvt .extendI32U)
  | .i64, .f64 => (ofTy .f64 v).map (mkCvt .i64ReinterpretF64)
  | .i64_32s, .i32 => (ofTy .i32 v).map (mkCvt .extendI32S)
  | .i32_8s, .i32_8 => (ofTy .i32 v).map (mkUn .w32 .ext8s)
  | .i32_16s, .i32_16 => (ofTy .i32 v).map (mkUn .w32 .ext16s)
  | .i64_8s, .i64_8 => (ofTy .i64 v).map (mkUn .w64 .ext8s)
  | .i64_16s, .i64_16 => (ofTy .i64 v).map (mkUn .w64 .ext16s)
  | .i64_32s, .i64_32 => (ofTy .i64 v).map (mkUn .w64 .ext32s)
  | .i32_16u, .i32_16 => (ofTy .i32 v).map fun v => mkBin .w32 .and v (cst .w32 65535)
  | .i64_8u, .i64_8 => (ofTy .i64 v).map fun v => mkBin .w64 .and v (cst .w64 255)
  | .i64_16u, .i64_16 => (ofTy .i64 v).map fun v => mkBin .w64 .and v (cst .w64 65535)
  | .i64_32u, .i64_32 => (ofTy .i64 v).map fun v => mkBin .w64 .and v (cst .w64 4294967295)
  | _, _ => none

theorem stored_sound (I : Interp σ) (ρ : Nat → D σ) {op : LoadOp} {sop : StoreOp} {v r : Tm} (m : Mem) (ea : Nat)
    (h : stored op sop v = some r) (hr : ea + lsz op ≤ m.size) :
    eval I ρ r = .v (rd op (wr sop m ea (eval I ρ v).val) ea) := by
  have mp : ∀ {T : ValType} {f : Tm → Tm}, (ofTy T v).map f = some r → r = f v ∧ ty v = some T := by
    intro T f h
    obtain ⟨v', ho, h⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨e1, e2⟩ := ofTy_some ho
    subst h; subst e1; exact ⟨rfl, e2⟩
  unfold stored at h
  split at h
  case h_19 => contradiction
  case h_1 | h_2 | h_3 | h_4 =>
    obtain ⟨e1, e2⟩ := ofTy_some h
    subst e1
    obtain ⟨x, e, hx⟩ := ty_sound I ρ r _ e2
    cases x <;> simp only [tyOf, reduceCtorEq] at hx
    rw [e]
    simp only [D.val, wr, rd]
    first
      | rw [Mem.read32_write32_same hr]
      | rw [Mem.read64_write64_same hr]
  case h_6 | h_7 | h_8 | h_9 =>
    obtain ⟨h, e2⟩ := mp h
    subst h
    obtain ⟨x, e, hx⟩ := ty_sound I ρ v _ e2
    cases x <;> simp only [tyOf, reduceCtorEq] at hx
    rw [eval_mkCvt, e]
    simp only [D.val, wr, rd]
    first
      | rw [Mem.read32_write32_same hr]; rfl
      | rw [Mem.read64_write64_same hr]; rfl
  case h_10 | h_11 | h_12 | h_13 | h_14 =>
    obtain ⟨h, e2⟩ := mp h
    subst h
    obtain ⟨x, e, hx⟩ := ty_sound I ρ v _ e2
    cases x <;> simp only [tyOf, reduceCtorEq] at hx
    rw [eval_mkUn, e]
    simp only [D.val, wr, rd]
    first
      | rw [Mem.read8_write8_same hr]; rfl
      | rw [Mem.read16_write16_same hr]; rfl
      | rw [Mem.read32_write32_same hr]; rfl
  all_goals
    obtain ⟨h, e2⟩ := mp h
    subst h
    obtain ⟨x, e, hx⟩ := ty_sound I ρ v _ e2
    cases x <;> simp only [tyOf, reduceCtorEq] at hx
    rename_i x
    rw [eval_mkBin, binT_and, eval_cst, e]
    simp only [D.val, wr, rd, D.bv_ofBv, D.bv]
    first
      | (rw [Mem.read8_write8_same hr]; exact congrArg (fun z => D.v (.i32 z)) (low_bits 8 x (by decide)))
      | (rw [Mem.read8_write8_same hr]; exact congrArg (fun z => D.v (.i64 z)) (low_bits 8 x (by decide)))
      | (rw [Mem.read16_write16_same hr]; exact congrArg (fun z => D.v (.i32 z)) (low_bits 16 x (by decide)))
      | (rw [Mem.read16_write16_same hr]; exact congrArg (fun z => D.v (.i64 z)) (low_bits 16 x (by decide)))
      | (rw [Mem.read32_write32_same hr]; exact congrArg (fun z => D.v (.i64 z)) (low_bits 32 x (by decide)))

/-- a load whose address is in range -/
def fwd (op : LoadOp) (off : Nat) (a : Tm) : Tm → Tm
  | .node (.sto sop) p m b v =>
    bif Tm.beq b a && Nat.beq p off then
      match stored op sop v with
      | some r => r
      | none => .node (.ld op) off (.node (.sto sop) p m b v) a .nil
    else bif apart a off (lsz op) b p (ssz sop) then fwd op off a m
    else .node (.ld op) off (.node (.sto sop) p m b v) a .nil
  | m => .node (.ld op) off m a .nil

theorem eval_fwd (I : Interp σ) (ρ : Nat → D σ) (op : LoadOp) (off : Nat) (a : Tm) : ∀ m : Tm,
    ((eval I ρ a).bv .w32).toNat + off + lsz op ≤ (eval I ρ m).mem.size →
    eval I ρ (fwd op off a m) = .v (rd op (eval I ρ m).mem (((eval I ρ a).bv .w32).toNat + off))
  | .leaf _ _, _ => rfl
  | .node h p m b v, hr => by
    cases h
    case sto sop =>
      simp only [fwd]
      cases hs : (Tm.beq b a && Nat.beq p off) with
      | true =>
        simp only [Bool.cond_true]
        simp only [Bool.and_eq_true] at hs
        have e1 := Tm.eq_of_beq hs.1
        have e2 := Nat.eq_of_beq_eq_true hs.2
        subst e1; subst e2
        split
        · rename_i r hst
          simp only [eval, evalNode, D.mem, size_wr] at hr ⊢
          exact stored_sound I ρ _ _ hst hr
        · rfl
      | false =>
        simp only [Bool.cond_false]
        cases hc : apart a off (lsz op) b p (ssz sop) with
        | false => rfl
        | true =>
          simp only [Bool.cond_true]
          simp only [eval, evalNode, D.mem, size_wr] at hr
          rw [eval_fwd I ρ op off a m hr]
          simp only [eval, evalNode, D.mem]
          rw [rd_wr_disjoint op sop _ _ _ _ (apart_sound I ρ hc)]
    all_goals rfl

def mkFwd (op : LoadOp) (off : Nat) (m a : Tm) : Tm := fwd op (place a off).2 (place a off).1 m

theorem eval_mkFwd (I : Interp σ) (ρ : Nat → D σ) (op : LoadOp) (off : Nat) (m a : Tm)
    (hr : ((eval I ρ a).bv .w32).toNat + off + lsz op ≤ (eval I ρ m).mem.size) :
    eval I ρ (mkFwd op off m a) = .v (rd op (eval I ρ m).mem (((eval I ρ a).bv .w32).toNat + off)) := by
  rw [mkFwd, eval_fwd I ρ _ _ _ _ (by rw [place_sound]; exact hr), place_sound]

/-! ### substitution -/

/-- `x & m`, where `m = 2^(w-1) - k` and `x` is not negative -/
def hiPos (w : Width) (x y : Tm) : Option Tm :=
  match x with
  | .node (.bin w' .and) _ a c _ =>
    match num w c with
    | some m =>
      let k := 2 ^ (wb w - 1) - m
      bif decide (w' = w) && Nat.blt m (2 ^ (wb w - 1)) && Nat.blt 1 k && lowMask w (k - 1) &&
          Tm.beq y (mkSub w a (andLow w a (cst w (k - 1)) (k - 1))) then some a else none
    | none => none
  | _ => none

theorem and_hiPos {w : Width} {m : Nat} (hm : m < 2 ^ (wb w - 1)) (hk : 1 < 2 ^ (wb w - 1) - m)
    (a : BitVec (wb w)) (ha : a.toNat < 2 ^ (wb w - 1)) :
    a &&& BitVec.ofNat _ m = a - (a &&& BitVec.ofNat _ (2 ^ (wb w - 1) - m - 1)) := by
  rw [← and_not_sub]
  apply BitVec.eq_of_toNat_eq
  have hw : 2 ^ wb w = 2 ^ (wb w - 1) + 2 ^ (wb w - 1) := by cases w <;> rfl
  have e : (~~~(BitVec.ofNat (wb w) (2 ^ (wb w - 1) - m - 1))).toNat = 2 ^ (wb w - 1) + m := by
    rw [BitVec.toNat_not, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  rw [BitVec.toNat_and, BitVec.toNat_and, e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_and]
  by_cases hi : i < wb w - 1
  · rw [Nat.testBit_two_pow_add_gt hi]
  · have : a.toNat.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hi)))
    rw [this, Bool.false_and, Bool.false_and]

theorem hiPos_sound (I : Interp σ) (ρ : Nat → D σ) {w : Width} {x y a : Tm} (h : hiPos w x y = some a)
    (ha : ((eval I ρ a).bv w).toNat < 2 ^ (wb w - 1)) : (eval I ρ x).bv w = (eval I ρ y).bv w := by
  unfold hiPos at h
  split at h
  · rename_i w' n a' c z
    split at h
    · rename_i m hm
      simp only [] at h
      revert h
      generalize hb : (decide (w' = w) && Nat.blt m (2 ^ (wb w - 1)) && Nat.blt 1 (2 ^ (wb w - 1) - m) &&
        lowMask w (2 ^ (wb w - 1) - m - 1) &&
        Tm.beq y (mkSub w a' (andLow w a' (cst w (2 ^ (wb w - 1) - m - 1)) (2 ^ (wb w - 1) - m - 1)))) = b
      intro h
      cases b with
      | false => simp at h
      | true =>
        simp only [Bool.cond_true, Option.some.injEq] at h
        subst h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
        obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hb
        subst h1
        have h2 : m < 2 ^ (wb w' - 1) := Nat.le_of_ble_eq_true h2
        have h3 : 1 < 2 ^ (wb w' - 1) - m := Nat.le_of_ble_eq_true h3
        have h6 := (lowMask_dvd h4).2
        rw [Tm.eq_of_beq h5, eval_mkSub, D.bv_ofBv, eval_andLow I ρ _ _ _ _ (num_cst (by omega)) h4, D.bv_ofBv,
          eval_cst, D.bv_ofBv]
        simp only [eval, evalNode, D.bv_ofBv]
        rw [num_sound I ρ hm, D.bv_ofBv, binT_and]
        exact and_hiPos h2 h3 _ ha
    · contradiction
  · contradiction

/-- rebuild a node with the simplifying constructors -/
def mk (h : Hd) (n : Nat) (a b c : Tm) : Tm :=
  match h with
  | .sum w => mkAdd w (mkScale w n a) b
  | .bin w op => mkBin w op a b
  | .rel w op => mkRel w op a b
  | .not => mkNot a
  | .cvt op => mkCvt op a
  | .sel => mkSel a b c
  | .inb => mkInb a b n
  | .inbn => mkInbn a b c
  | .msz => mkMsz a
  | .grok => mkGrok a b
  | .ovf w => mkOvf w a b
  | .un w op => mkUn w op a
  | .ld op => mkLd op n a b
  | .sto op => mkSto op n a b c
  | h => .node h n a b c

theorem eval_mk (I : Interp σ) (ρ : Nat → D σ) (h : Hd) (n : Nat) (a b c : Tm) :
    eval I ρ (mk h n a b c) = eval I ρ (.node h n a b c) := by
  cases h <;> simp only [mk, eval_mkAdd, eval_mkScale, eval_mkBin, eval_mkRel, eval_mkNot, eval_mkCvt, eval_mkSel,
    eval_mkInb, eval_mkInbn, eval_mkMsz, eval_mkGrok, eval_mkUn, eval_mkLd, eval_mkSto, eval_mkOvf, D.bv_ofBv] <;> (try rfl)
  · simp only [eval, evalNode, D.tb, Bool.not_not]
  · simp only [eval, evalNode, D.tb]
    cases ((eval I ρ a).bv .w32 == 0#32) <;> rfl

/-- is `t` a memory? -/
def isMem : Tm → Bool
  | .leaf .vmem _ => true
  | .node h _ _ _ _ => match h with
    | .sto _ | .fill | .copy | .grow | .rmem | .asm | .ov | .os => true
    | _ => false
  | _ => false

theorem isMem_sound (I : Interp σ) (ρ : Nat → D σ) {t : Tm} (h : isMem t = true) :
    eval I ρ t = .m (eval I ρ t).mem := by
  unfold isMem at h
  split at h
  · rfl
  · split at h <;> first
      | contradiction
      | rfl
      | (simp only [eval, evalNode]; split <;> rfl)
  · contradiction

/-- replace variables; a variable without a value stays -/
def inst (θ : List (Nat × Tm)) : Tm → Tm
  | .leaf h n =>
    match h with
    | .var t => match θ.lookup n with
      | some u => bif decide (ty u = some t) then u else .node (.as t) 0 u .nil .nil
      | none => .leaf h n
    | .vmem => match θ.lookup n with
      | some u => bif isMem u then u else .node .asm 0 u .nil .nil
      | none => .leaf h n
    | .vworld => match θ.lookup n with
      | some u => u
      | none => .leaf h n
    | h => .leaf h n
  | .node h n a b c => mk h n (inst θ a) (inst θ b) (inst θ c)

/-- put `y` for `x` -/
def repl (x y : Tm) : Tm → Tm
  | .leaf h n => bif Tm.beq (.leaf h n) x then y else .leaf h n
  | .node h n a b c => bif Tm.beq (.node h n a b c) x then y else mk h n (repl x y a) (repl x y b) (repl x y c)

theorem eval_repl (I : Interp σ) (ρ : Nat → D σ) {x y : Tm} (h : eval I ρ x = eval I ρ y) : ∀ t : Tm,
    eval I ρ (repl x y t) = eval I ρ t
  | .leaf k n => by
    unfold repl
    cases hb : Tm.beq (.leaf k n) x with
    | true => rw [Tm.eq_of_beq hb]; exact h.symm
    | false => rfl
  | .node k n a b c => by
    unfold repl
    cases hb : Tm.beq (.node k n a b c) x with
    | true => rw [Tm.eq_of_beq hb]; exact h.symm
    | false =>
      simp only [Bool.cond_false, eval_mk]
      simp only [eval, eval_repl I ρ h a, eval_repl I ρ h b, eval_repl I ρ h c]

/-- the values of the variables after the substitution -/
def under (I : Interp σ) (ρ : Nat → D σ) (θ : List (Nat × Tm)) (n : Nat) : D σ :=
  match θ.lookup n with
  | some u => eval I ρ u
  | none => ρ n

theorem eval_inst (I : Interp σ) (ρ : Nat → D σ) (θ : List (Nat × Tm)) : ∀ t : Tm,
    eval I ρ (inst θ t) = eval I (under I ρ θ) t
  | .node h n a b c => by
    simp only [inst, eval_mk]
    simp only [eval, eval_inst I ρ θ a, eval_inst I ρ θ b, eval_inst I ρ θ c]
  | .leaf h n => by
    cases h <;> (try rfl) <;> simp only [inst, eval, evalLeaf, under]
    case var t =>
      cases hl : θ.lookup n with
      | none => simp only [eval, evalLeaf]
      | some u =>
        simp only []
        cases ht : decide (ty u = some t) with
        | true =>
          obtain ⟨v, e, hv⟩ := ty_sound I ρ u t (of_decide_eq_true ht)
          simp only [Bool.cond_true, e, D.val, coerce_of t v hv]
        | false => simp only [Bool.cond_false, eval, evalNode]
    case vmem =>
      cases hl : θ.lookup n with
      | none => simp only [eval, evalLeaf]
      | some u =>
        simp only []
        cases ht : isMem u with
        | true => simp only [Bool.cond_true]; exact isMem_sound I ρ ht
        | false => simp only [Bool.cond_false, eval, evalNode]
    case vworld =>
      cases hl : θ.lookup n with
      | none => simp only [eval, evalLeaf]
      | some u => rfl

end Sim
end Wasm2Lean
