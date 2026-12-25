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
  | as (t : ValType) | asm
  deriving DecidableEq

/-- a number for ordering heads; only the canonical order of sums and operands depends on it -/
def Hd.rank : Hd → Nat
  | .nil => 0 | .con _ => 1 | .cf32 => 2 | .cf64 => 3 | .var _ => 4 | .vmem => 5 | .vworld => 6
  | .sum _ => 7 | .bin _ op => 100 + op.ctorIdx | .rel _ op => 120 + op.ctorIdx | .not => 8
  | .un _ op => 140 + op.ctorIdx | .cvt op => 150 + op.ctorIdx | .sel => 9 | .f1 _ => 10 | .f2 _ => 11
  | .fdom _ => 12 | .ovf _ => 13 | .ld op => 160 + op.ctorIdx | .inb => 14 | .inbn => 15
  | .sto op => 180 + op.ctorIdx | .fill => 16 | .copy => 17 | .msz => 18 | .grok => 19 | .grow => 20
  | .cons => 21 | .pair => 22 | .call => 23 | .host => 24 | .rval _ => 25 | .rmem => 26 | .rglob _ => 27 | .rworld => 28
  | .as _ => 29 | .asm => 30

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
  cases op <;> simp only [loadK, lsz, rd] <;> split <;> rename_i h <;>
    first
      | rw [Mem.load8_eq_some h]; rfl
      | rw [Mem.load16_eq_some h]; rfl
      | rw [Mem.load32_eq_some h]; rfl
      | rw [Mem.load64_eq_some h]; rfl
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
  cases op <;> cases v <;> simp only [tyOf, sty, reduceCtorEq] at hv <;> simp only [storeK, ssz, wr] <;>
    split <;> rename_i h <;>
    first
      | rw [Mem.store8_eq_some h]; rfl
      | rw [Mem.store16_eq_some h]; rfl
      | rw [Mem.store32_eq_some h]; rfl
      | rw [Mem.store64_eq_some h]; rfl
      | rw [Mem.store8_eq_none (by omega)]; rfl
      | rw [Mem.store16_eq_none (by omega)]; rfl
      | rw [Mem.store32_eq_none (by omega)]; rfl
      | rw [Mem.store64_eq_none (by omega)]; rfl

/-- a store changes nothing outside its range -/
theorem byte_wr (op : StoreOp) (m : Mem) (ea : Nat) (v : Value) (j : Nat) (h : j < ea ∨ ea + ssz op ≤ j) :
    (wr op m ea v).byte j = m.byte j := by
  cases op <;> cases v <;> simp only [wr, ssz] at h ⊢ <;>
    first
      | rfl
      | exact Mem.byte_write8_of_disjoint h
      | exact Mem.byte_write16_of_disjoint h
      | exact Mem.byte_write32_of_disjoint h
      | exact Mem.byte_write64_of_disjoint h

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

/-! ### evaluation -/

structure Interp (σ : Type) where
  /-- what a call of a function of the first module comes to -/
  call : Nat → List Value → Store σ → FRes σ
  host : Host σ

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
    simp only [h, cond_true, ← hk]
    simp
  | false => simp only [h, cond_false, eval, evalNode, D.bv_ofBv, hk]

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
    simp only [cond_false, eval, evalNode, evalLeaf, D.bv_ofBv]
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
        simp only [cond_true]
        cases he : Tm.beq t t' with
        | true =>
          have := Tm.eq_of_beq he
          subst this
          simp only [cond_true, bv_term, bv_addS I ρ _ f, bv_sum]
          have hk : BitVec.ofNat (wb wb') (k + k') = BitVec.ofNat _ k + BitVec.ofNat _ k' := by
            apply BitVec.eq_of_toNat_eq; simp [Nat.add_mod]
          rw [hk, BitVec.add_mul]
          ac_rfl
        | false =>
          simp only [cond_false]
          cases Nat.beq (Tm.cmp t t') 0 with
          | true => simp only [cond_true, bv_term, bv_addS I ρ _ f, bv_sum]; ac_rfl
          | false => simp only [cond_false, bv_term, bv_addS I ρ _ f, bv_sum]; ac_rfl
    · rename_i wa k t r za _
      cases hw : decide (wa = w) with
      | false => exact bv_plain I ρ w _ _
      | true =>
        have h1 := of_decide_eq_true hw
        subst h1
        simp only [cond_true, bv_term, bv_addS I ρ _ f, bv_sum]; ac_rfl
    · rename_i wb' k' t' r' zb _
      cases hw : decide (wb' = w) with
      | false => exact bv_plain I ρ w _ _
      | true =>
        have h1 := of_decide_eq_true hw
        subst h1
        simp only [cond_true, bv_term, bv_addS I ρ _ f, bv_sum]; ac_rfl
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
      simp only [cond_true, bv_term, bv_scaleS I ρ w c r, bv_sum, ofNat_mul', BitVec.mul_add]
      rw [BitVec.mul_assoc]
    | false =>
      simp only [cond_false]
      rw [bv_sum, ofNat_mod]
      simp [eval, evalLeaf]
  | .leaf h n => by
    unfold scaleS
    cases hh : decide (h = .con w) with
    | true =>
      have h1 := of_decide_eq_true hh
      subst h1
      simp only [cond_true, eval_cst, D.bv_ofBv, ofNat_mul']
      simp only [eval, evalLeaf, D.bv_ofBv]
    | false =>
      simp only [cond_false]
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
      simp only [cond_true]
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
    simp only [cond_false, eval, evalNode, evalLeaf, D.bv_ofBv]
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
    simp only [cond_true]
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
  | t => .node .not 0 t .nil .nil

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
      rw [h0]; simp only [cond_true, eval_cst]; rfl
    | false =>
      have h0 : (BitVec.ofNat 32 n == 0#32) = false := by
        apply beq_eq_false_iff_ne.mpr
        intro e
        have := congrArg BitVec.toNat e
        simp only [BitVec.toNat_ofNat] at this
        rw [this] at h
        simp at h
      rw [h0]; simp only [cond_false, eval_cst]; rfl
  · rename_i a _ _
    cases h : isBool a with
    | true =>
      simp only [cond_true, not_node, tb_b, Bool.not_not]
      exact isBool_sound I ρ h
    | false => exact not_node I ρ _ _ _ _
  · exact not_node I ρ _ _ _ _

/-- a 0/1 term that is true where `t` is not zero -/
def mkNz (t : Tm) : Tm := bif isBool t then t else mkNot (mkNot t)

theorem eval_mkNz (I : Interp σ) (ρ : Nat → D σ) (t : Tm) : eval I ρ (mkNz t) = D.b (eval I ρ t).tb := by
  unfold mkNz
  cases h : isBool t with
  | true => exact isBool_sound I ρ h
  | false => simp only [cond_false, eval_mkNot, tb_b, Bool.not_not]

/-! ### relations -/

/-- `t = 0`, where `t` is an integer term of width `w` -/
def mkEqz (w : Width) (t : Tm) : Tm :=
  match num w t with
  | some n => bif Nat.beq (n % 2 ^ wb w) 0 then cst .w32 1 else cst .w32 0
  | none =>
    bif isBool t && decide (w = .w32) then mkNot t
    else .node (.rel w .eq) 0 t (.leaf (.con w) 0) .nil

theorem relT_eq (w : Width) (a b : BitVec (wb w)) : relT w .eq a b = (a == b) := by cases w <;> rfl

theorem eval_mkEqz (I : Interp σ) (ρ : Nat → D σ) (w : Width) (t : Tm) :
    eval I ρ (mkEqz w t) = D.b ((eval I ρ t).bv w == 0#(wb w)) := by
  unfold mkEqz
  split
  · rename_i n hn
    rw [num_sound I ρ hn, D.bv_ofBv]
    cases h : Nat.beq (n % 2 ^ wb w) 0 with
    | true =>
      have h0 : BitVec.ofNat (wb w) n = 0#(wb w) := by
        apply BitVec.eq_of_toNat_eq
        have := Nat.eq_of_beq_eq_true h
        simpa using this
      rw [h0]; simp only [cond_true, eval_cst, beq_self_eq_true]; rfl
    | false =>
      have h0 : (BitVec.ofNat (wb w) n == 0#(wb w)) = false := by
        apply beq_eq_false_iff_ne.mpr
        intro e
        have := congrArg BitVec.toNat e
        simp only [BitVec.toNat_ofNat] at this
        rw [this] at h
        simp at h
      rw [h0]; simp only [cond_false, eval_cst]; rfl
  · cases h : (isBool t && decide (w = .w32)) with
    | true =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨_, hw⟩ := h
      subst hw
      simp only [cond_true, eval_mkNot, D.tb, Bool.not_not]
    | false =>
      simp only [cond_false, eval, evalNode, evalLeaf, D.bv_ofBv, relT_eq]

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
  cases Nat.ble (2 ^ (wb w - 1)) (lead w (mkSub w a b)) with
  | true =>
    simp only [cond_true, eval_mkEqz, eval_mkScale, eval_mkSub, D.bv_ofBv]
    rw [h, BitVec.neg_mul, BitVec.one_mul, neg_eq_zero', sub_eq_zero']
  | false => simp only [cond_false, eval_mkEqz, eval_mkSub, D.bv_ofBv, sub_eq_zero']

/-- a strict order test, folded on constants -/
def mkLt (w : Width) (op : IRelOp) (a b : Tm) : Tm :=
  match num w a, num w b with
  | some x, some y => bif relT w op (BitVec.ofNat _ x) (BitVec.ofNat _ y) then cst .w32 1 else cst .w32 0
  | _, _ => .node (.rel w op) 0 a b .nil

theorem eval_mkLt (I : Interp σ) (ρ : Nat → D σ) (w : Width) (op : IRelOp) (a b : Tm) :
    eval I ρ (mkLt w op a b) = D.b (relT w op ((eval I ρ a).bv w) ((eval I ρ b).bv w)) := by
  unfold mkLt
  split
  · rename_i x y hx hy
    rw [num_sound I ρ hx, num_sound I ρ hy, D.bv_ofBv, D.bv_ofBv]
    cases relT w op (BitVec.ofNat _ x) (BitVec.ofNat _ y) <;> simp only [cond_true, cond_false, eval_cst] <;> rfl
  · rfl

def mkRel (w : Width) (op : IRelOp) (a b : Tm) : Tm :=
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

theorem eval_mkRel (I : Interp σ) (ρ : Nat → D σ) (w : Width) (op : IRelOp) (a b : Tm) :
    eval I ρ (mkRel w op a b) = D.b (relT w op ((eval I ρ a).bv w) ((eval I ρ b).bv w)) := by
  cases op <;> simp only [mkRel, eval_mkEq, eval_mkNot, eval_mkLt, tb_b] <;> congr 1 <;>
    cases w <;> simp only [relT, I32.rel, I64.rel, sle_not_slt, ule_not_ult, bne]

/-! ### the other operations -/

/-- an upper bound of the unsigned value -/
def ubd (w : Width) : Tm → Option Nat
  | .leaf (.con w') n => if w' = w then some n else none
  | .node h n a b c =>
    bif isBool (.node h n a b c) && decide (w = .w32) then some 1 else
    match h with
    | .ld .i32_8u => if w = .w32 then some 255 else none
    | .ld .i64_8u => if w = .w64 then some 255 else none
    | .ld .i32_16u => if w = .w32 then some 65535 else none
    | .ld .i64_16u => if w = .w64 then some 65535 else none
    | .bin w' .and => if w' = w then num w b else none
    | _ => none
  | _ => none

theorem ubd_sound (I : Interp σ) (ρ : Nat → D σ) (w : Width) (t : Tm) (u : Nat) (h : ubd w t = some u) :
    ((eval I ρ t).bv w).toNat ≤ u := by
  unfold ubd at h
  split at h
  · split at h
    · rename_i n hw
      cases h; subst hw
      simp only [eval, evalLeaf, D.bv_ofBv, BitVec.toNat_ofNat]
      exact Nat.mod_le _ _
    · contradiction
  · rename_i h' n a b c
    cases hb : (isBool (.node h' n a b c) && decide (w = .w32)) with
    | true =>
      rw [hb] at h
      simp only [cond_true, Option.some.injEq] at h
      subst h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
      obtain ⟨h1, h2⟩ := hb
      subst h2
      rw [isBool_sound I ρ h1, D.bv_b]
      cases (eval I ρ (.node h' n a b c)).tb <;> decide
    | false =>
      rw [hb] at h
      simp only [cond_false] at h
      split at h <;> (try contradiction) <;> split at h <;> (try contradiction) <;> rename_i hw
      · cases h; subst hw
        simp only [eval, evalNode, rd, D.bv, BitVec.toNat_setWidth]
        have := (Mem.read8 (eval I ρ a).mem (((eval I ρ b).bv .w32).toNat + n)).isLt
        omega
      · cases h; subst hw
        simp only [eval, evalNode, rd, D.bv, BitVec.toNat_setWidth]
        have := (Mem.read8 (eval I ρ a).mem (((eval I ρ b).bv .w32).toNat + n)).isLt
        omega
      · cases h; subst hw
        simp only [eval, evalNode, rd, D.bv, BitVec.toNat_setWidth]
        have := (Mem.read16 (eval I ρ a).mem (((eval I ρ b).bv .w32).toNat + n)).isLt
        omega
      · cases h; subst hw
        simp only [eval, evalNode, rd, D.bv, BitVec.toNat_setWidth]
        have := (Mem.read16 (eval I ρ a).mem (((eval I ρ b).bv .w32).toNat + n)).isLt
        omega
      · subst hw
        have hn := num_sound I ρ h
        simp only [eval, evalNode, D.bv_ofBv, hn]
        rename_i w' _
        cases w' <;> simp only [binT, I32.binopK, I64.binopK, id, BitVec.toNat_and, BitVec.toNat_ofNat] <;>
          exact Nat.le_trans Nat.and_le_right (Nat.mod_le _ _)
  · contradiction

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

def mkBin (w : Width) (op : IBinOp) (a b : Tm) : Tm :=
  match op with
  | .add => mkAdd w a b
  | .sub => mkSub w a b
  | op =>
    match num w a, num w b with
    | some x, some y =>
      bif foldable op then cst w (binT w op (BitVec.ofNat _ x) (BitVec.ofNat _ y)).toNat
      else .node (.bin w op) 0 a b .nil
    | xa, xb =>
      bif comm op then
        -- a constant goes last, other operands in the order of `cmp`
        let swap := xa.isSome || (xb.isNone && Nat.beq (Tm.cmp a b) 2)
        let l := bif swap then b else a
        let r := bif swap then a else b
        bif (match op with | .and => small w l r | _ => false) then guard w l
        else .node (.bin w op) 0 l r .nil
      else .node (.bin w op) 0 a b .nil

theorem binT_add (w : Width) (a b : BitVec (wb w)) : binT w .add a b = a + b := by cases w <;> rfl
theorem binT_sub (w : Width) (a b : BitVec (wb w)) : binT w .sub a b = a - b := by cases w <;> rfl
theorem binT_and (w : Width) (a b : BitVec (wb w)) : binT w .and a b = a &&& b := by cases w <;> rfl

theorem binT_comm (w : Width) (op : IBinOp) (h : comm op = true) (a b : BitVec (wb w)) :
    binT w op a b = binT w op b a := by
  cases op <;> simp only [comm, Bool.false_eq_true] at h <;> cases w <;>
    simp only [binT, I32.binopK, I64.binopK, id] <;>
    first | exact BitVec.and_comm _ _ | exact BitVec.or_comm _ _ | exact BitVec.xor_comm _ _ | exact BitVec.mul_comm _ _

theorem eval_mkBin (I : Interp σ) (ρ : Nat → D σ) (w : Width) (op : IBinOp) (a b : Tm) :
    eval I ρ (mkBin w op a b) = D.ofBv w (binT w op ((eval I ρ a).bv w) ((eval I ρ b).bv w)) := by
  unfold mkBin
  split
  · rw [eval_mkAdd, binT_add]
  · rw [eval_mkSub, binT_sub]
  · split
    · rename_i x y hx hy
      cases foldable op with
      | true =>
        simp only [cond_true, eval_cst]
        rw [num_sound I ρ hx, num_sound I ρ hy, D.bv_ofBv, D.bv_ofBv]
        congr 1
        apply BitVec.eq_of_toNat_eq; simp
      | false => rfl
    · rename_i xa xb _
      cases hc : comm op with
      | false => rfl
      | true =>
        simp only [cond_true]
        have fin : ∀ l r : Tm, binT w op ((eval I ρ l).bv w) ((eval I ρ r).bv w) =
              binT w op ((eval I ρ a).bv w) ((eval I ρ b).bv w) →
            eval I ρ (bif (match op with | .and => small w l r | _ => false) then guard w l
              else .node (.bin w op) 0 l r .nil) =
            D.ofBv w (binT w op ((eval I ρ a).bv w) ((eval I ρ b).bv w)) := by
          intro l r e
          split
          · cases hs : small w l r with
            | true =>
              simp only [cond_true, eval_guard]
              rw [← e, binT_and, small_sound I ρ w l r hs]
            | false => simp only [cond_false, eval, evalNode, e]
          · simp only [cond_false, eval, evalNode, e]
        cases (xa.isSome || (xb.isNone && Nat.beq (Tm.cmp a b) 2)) with
        | true => exact fin b a (binT_comm w op hc _ _)
        | false => exact fin a b rfl

def mkUn (w : Width) (op : IUnOp) (a : Tm) : Tm := .node (.un w op) 0 a .nil .nil

def mkCvt (op : CvtOp) (a : Tm) : Tm :=
  match op, a with
  | .wrapI64, .leaf (.con .w64) n => cst .w32 n
  | .extendI32U, .leaf (.con .w32) n => cst .w64 (n % 2 ^ 32)
  | op, a => .node (.cvt op) 0 a .nil .nil

theorem eval_mkCvt (I : Interp σ) (ρ : Nat → D σ) (op : CvtOp) (a : Tm) :
    eval I ρ (mkCvt op a) = .v (cvtT op (eval I ρ a)) := by
  unfold mkCvt
  split
  · rename_i n
    rw [eval_cst]
    simp only [eval, evalLeaf, cvtT, D.bv_ofBv, D.ofBv]
    congr 2
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  · rename_i n
    rw [eval_cst]
    simp only [eval, evalLeaf, cvtT, D.bv_ofBv, D.ofBv]
    congr 2
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  · rfl

/-- `select`: `a` if `c` is not zero, else `b` -/
def mkSel (c a b : Tm) : Tm :=
  match num .w32 c with
  | some n => bif Nat.beq (n % 2 ^ 32) 0 then b else a
  | none =>
    bif Tm.beq a b then a
    else bif decide (num .w32 a = some 1) && decide (num .w32 b = some 0) then mkNz c
    else bif decide (num .w32 a = some 0) && decide (num .w32 b = some 1) then mkNot c
    else .node .sel 0 (mkNz c) a b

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
      simp only [cond_false]
      cases h2 : (decide (num .w32 a = some 1) && decide (num .w32 b = some 0)) with
      | true =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
        simp only [cond_true, eval_mkNz, num_sound I ρ h2.1, num_sound I ρ h2.2]
        cases (eval I ρ c).tb <;> rfl
      | false =>
        simp only [cond_false]
        cases h3 : (decide (num .w32 a = some 0) && decide (num .w32 b = some 1)) with
        | true =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h3
          simp only [cond_true, eval_mkNot, num_sound I ρ h3.1, num_sound I ρ h3.2]
          cases (eval I ρ c).tb <;> rfl
        | false =>
          have : ∀ x : Bool, ((D.b x : D σ).bv .w32 == 0#32) = !x := by intro x; cases x <;> rfl
          simp only [cond_false, eval, evalNode, eval_mkNz, this]
          cases (eval I ρ c).tb <;> rfl

/-! ### memory -/

/-- the memory whose size decides a bounds check: stores do not change the size -/
def base : Tm → Tm
  | .node (.sto _) _ m _ _ => base m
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

/-! ### substitution -/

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
  | h => .node h n a b c

theorem eval_mk (I : Interp σ) (ρ : Nat → D σ) (h : Hd) (n : Nat) (a b c : Tm) :
    eval I ρ (mk h n a b c) = eval I ρ (.node h n a b c) := by
  cases h <;> simp only [mk, eval_mkAdd, eval_mkScale, eval_mkBin, eval_mkRel, eval_mkNot, eval_mkCvt, eval_mkSel,
    eval_mkInb, eval_mkInbn, eval_mkMsz, eval_mkGrok, D.bv_ofBv] <;> (try rfl)
  · simp only [eval, evalNode, D.tb, Bool.not_not]
  · simp only [eval, evalNode, D.tb]
    cases ((eval I ρ a).bv .w32 == 0#32) <;> rfl

/-- is `t` a memory? -/
def isMem : Tm → Bool
  | .leaf .vmem _ => true
  | .node h _ _ _ _ => match h with
    | .sto _ | .fill | .copy | .grow | .rmem | .asm => true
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
          simp only [cond_true, e, D.val, coerce_of t v hv]
        | false => simp only [cond_false, eval, evalNode]
    case vmem =>
      cases hl : θ.lookup n with
      | none => simp only [eval, evalLeaf]
      | some u =>
        simp only []
        cases ht : isMem u with
        | true => simp only [cond_true]; exact isMem_sound I ρ ht
        | false => simp only [cond_false, eval, evalNode]
    case vworld =>
      cases hl : θ.lookup n with
      | none => simp only [eval, evalLeaf]
      | some u => rfl

end Sim
end Wasm2Lean
