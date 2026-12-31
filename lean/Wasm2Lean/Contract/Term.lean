/-
  Wasm2Lean.Contract.Term — symbolic values of the contract prover.

  A term denotes a natural number (`T.ev`) under an assignment of the inputs.  The smart
  constructors simplify while a function is executed; each has a theorem that it keeps the
  denotation.  Words are kept as lists of bytes wherever the code moves bytes around, so
  that loads, stores, masks and shifts by whole bytes disappear.
-/
import Wasm2Lean.Semantics
namespace Wasm2Lean.Contract

/-! ### total versions of the operators -/

def bin32 (op : IBinOp) (a b : BitVec 32) : BitVec 32 :=
  match op with
  | .add => a + b | .sub => a - b | .mul => a * b
  | .divS => a.sdiv b | .divU => a / b | .remS => a.srem b | .remU => a % b
  | .and => a &&& b | .or => a ||| b | .xor => a ^^^ b
  | .shl => I32.shl a b | .shrS => I32.shrS a b | .shrU => I32.shrU a b
  | .rotl => I32.rotl a b | .rotr => I32.rotr a b

def bin64 (op : IBinOp) (a b : BitVec 64) : BitVec 64 :=
  match op with
  | .add => a + b | .sub => a - b | .mul => a * b
  | .divS => a.sdiv b | .divU => a / b | .remS => a.srem b | .remU => a % b
  | .and => a &&& b | .or => a ||| b | .xor => a ^^^ b
  | .shl => I64.shl a b | .shrS => I64.shrS a b | .shrU => I64.shrU a b
  | .rotl => I64.rotl a b | .rotr => I64.rotr a b

def b2n (b : Bool) : Nat := bif b then 1 else 0

inductive T
  | c (n : Nat)
  /-- input `i`, a number of `w` bits -/
  | v (w i : Nat)
  | o32 (op : IBinOp) (a b : T)
  | o64 (op : IBinOp) (a b : T)
  | r32 (op : IRelOp) (a b : T)
  | r64 (op : IRelOp) (a b : T)
  | u32 (op : IUnOp) (a : T)
  | u64 (op : IUnOp) (a : T)
  /-- sign extension from `f` to `t` bits -/
  | sx (f t : Nat) (a : T)
  /-- byte `j` -/
  | by8 (j : Nat) (a : T)
  /-- the low 32 bits -/
  | tr (a : T)
  /-- low byte and the rest -/
  | cat (a r : T)
  | ite (c a b : T)
  /-- byte `a` of the constant `tbl` (a table of bytes, lowest first) -/
  | rd (a : T) (tbl : Nat)
  deriving Repr, Inhabited

/-- the variable that stands for the initial byte at offset `off` of space `sp`
    (0: the module's own memory, `k+1`: region `k`) -/
def bvar (sp off : Nat) : Nat := (off * 8 + sp) * 4
/-- scalar argument `i` -/
def svar (i : Nat) : Nat := i * 4 + 1
/-- address of region `k` -/
def pvar (k : Nat) : Nat := k * 4 + 2

namespace T

def ev (ρ : Nat → Nat) : T → Nat
  | c n => n
  | v w i => ρ i % 2 ^ w
  | o32 op a b => (bin32 op (.ofNat 32 (ev ρ a)) (.ofNat 32 (ev ρ b))).toNat
  | o64 op a b => (bin64 op (.ofNat 64 (ev ρ a)) (.ofNat 64 (ev ρ b))).toNat
  | r32 op a b => b2n (I32.rel op (.ofNat 32 (ev ρ a)) (.ofNat 32 (ev ρ b)))
  | r64 op a b => b2n (I64.rel op (.ofNat 64 (ev ρ a)) (.ofNat 64 (ev ρ b)))
  | u32 op a => (I32.unop op (.ofNat 32 (ev ρ a))).toNat
  | u64 op a => (I64.unop op (.ofNat 64 (ev ρ a))).toNat
  | sx f t a => ((BitVec.ofNat f (ev ρ a)).signExtend t).toNat
  | by8 j a => ev ρ a / 256 ^ j % 256
  | tr a => ev ρ a % 2 ^ 32
  | cat a r => ev ρ a % 256 + 256 * ev ρ r
  | ite q a b => if ev ρ q = 0 then ev ρ b else ev ρ a
  | rd a tbl => Nat.shiftRight tbl (8 * ev ρ a) % 256

/-- structural equality -/
def same : T → T → Bool
  | c n, c m => Nat.beq n m
  | v w i, v w' i' => Nat.beq i i' && Nat.beq w w'
  | o32 op a b, o32 op' a' b' => decide (op = op') && same a a' && same b b'
  | o64 op a b, o64 op' a' b' => decide (op = op') && same a a' && same b b'
  | r32 op a b, r32 op' a' b' => decide (op = op') && same a a' && same b b'
  | r64 op a b, r64 op' a' b' => decide (op = op') && same a a' && same b b'
  | u32 op a, u32 op' a' => decide (op = op') && same a a'
  | u64 op a, u64 op' a' => decide (op = op') && same a a'
  | sx f t a, sx f' t' a' => Nat.beq f f' && Nat.beq t t' && same a a'
  | by8 j a, by8 j' a' => Nat.beq j j' && same a a'
  | tr a, tr a' => same a a'
  | cat a r, cat a' r' => same a a' && same r r'
  | ite q a b, ite q' a' b' => same q q' && same a a' && same b b'
  | rd a o, rd a' o' => Nat.beq o o' && same a a'
  | _, _ => false

theorem beqN {a b : Nat} : (Nat.beq a b = true) = (a = b) :=
  propext ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ Nat.beq_refl a⟩

theorem same_eq : ∀ {a b : T}, same a b = true → a = b := by
  intro a
  induction a <;> intro b h <;> cases b <;>
    simp only [same, Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true, beqN] at h
  · rw [h]
  · rw [h.1, h.2]
  · rename_i ha hb _ _ _; rw [h.1.1, ha h.1.2, hb h.2]
  · rename_i ha hb _ _ _; rw [h.1.1, ha h.1.2, hb h.2]
  · rename_i ha hb _ _ _; rw [h.1.1, ha h.1.2, hb h.2]
  · rename_i ha hb _ _ _; rw [h.1.1, ha h.1.2, hb h.2]
  · rename_i ha _ _; rw [h.1, ha h.2]
  · rename_i ha _ _; rw [h.1, ha h.2]
  · rename_i ha _ _ _; rw [h.1.1, h.1.2, ha h.2]
  · rename_i ha _ _; rw [h.1, ha h.2]
  · rename_i ha _; rw [ha h]
  · rename_i ha hb _ _; rw [ha h.1, hb h.2]
  · rename_i hq ha hb _ _ _; rw [hq h.1.1, ha h.1.2, hb h.2]
  · rename_i ha _ _; rw [h.1, ha h.2]

/-- a bound on the number of bits -/
def wd : T → Nat
  | c n => bif Nat.beq n 0 then 0 else Nat.log2 n + 1
  | v w _ => w
  | o32 .and _ (c n) => bif Nat.ble n 0xFFFFFFFF then (bif Nat.beq n 0 then 0 else Nat.log2 n + 1) else 32
  | o32 .shrU a (c n) => bif Nat.ble n 31 then wd a - n else 32
  | o32 .divU a _ => wd a
  | o32 _ _ _ => 32
  | o64 .and _ (c n) => bif Nat.ble n 0xFFFFFFFFFFFFFFFF then (bif Nat.beq n 0 then 0 else Nat.log2 n + 1) else 64
  | o64 .shrU a (c n) => bif Nat.ble n 63 then wd a - n else 64
  | o64 .divU a _ => wd a
  | o64 _ _ _ => 64
  | r32 _ _ _ | r64 _ _ _ => 1
  | u32 _ _ => 32
  | u64 _ _ => 64
  | sx _ t _ => t
  | by8 _ _ => 8
  | tr _ => 32
  | cat _ r => 8 + wd r
  | ite _ a b => Nat.max (wd a) (wd b)
  | rd _ _ => 8

theorem b2n_lt (b : Bool) : b2n b < 2 := by cases b <;> decide

private theorem wdc (n : Nat) : n < 2 ^ (bif Nat.beq n 0 then 0 else Nat.log2 n + 1) := by
  by_cases h : n = 0
  · subst h; decide
  · have : Nat.beq n 0 = false := by
      cases hb : Nat.beq n 0
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true hb) h
    rw [this]; exact Nat.lt_log2_self

theorem ble_false {a b : Nat} (h : Nat.ble a b = false) : b < a := by
  refine Nat.lt_of_not_le fun h' => ?_
  rw [Nat.ble_eq_true_of_le h'] at h; cases h

theorem shrU32_toNat (a b : BitVec 32) : (I32.shrU a b).toNat = a.toNat / 2 ^ (b.toNat % 32) := by
  have : (b &&& 31#32).toNat = b.toNat % 32 := by
    rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod b.toNat 5
  simp only [I32.shrU, BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight, this, Nat.shiftRight_eq_div_pow]
theorem shrU64_toNat (a b : BitVec 64) : (I64.shrU a b).toNat = a.toNat / 2 ^ (b.toNat % 64) := by
  have : (b &&& 63#64).toNat = b.toNat % 64 := by
    rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod b.toNat 6
  simp only [I64.shrU, BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight, this, Nat.shiftRight_eq_div_pow]
theorem shl32_toNat (a b : BitVec 32) : (I32.shl a b).toNat = a.toNat * 2 ^ (b.toNat % 32) % 2 ^ 32 := by
  have : (b &&& 31#32).toNat = b.toNat % 32 := by
    rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod b.toNat 5
  simp only [I32.shl, BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, this, Nat.shiftLeft_eq]
theorem shl64_toNat (a b : BitVec 64) : (I64.shl a b).toNat = a.toNat * 2 ^ (b.toNat % 64) % 2 ^ 64 := by
  have : (b &&& 63#64).toNat = b.toNat % 64 := by
    rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod b.toNat 6
  simp only [I64.shl, BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, this, Nat.shiftLeft_eq]

private theorem div_lt_wd {x k w : Nat} (h : x < 2 ^ w) : x / 2 ^ k < 2 ^ (w - k) := by
  rcases Nat.lt_or_ge w k with hk | hk
  · have : x / 2 ^ k = 0 := Nat.div_eq_of_lt (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [this]; exact Nat.pow_pos (by decide)
  · rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide)), ← Nat.pow_add]
    simpa [Nat.sub_add_cancel hk] using h

theorem ev_lt (ρ : Nat → Nat) (t : T) : ev ρ t < 2 ^ wd t := by
  induction t with
  | c n => exact wdc n
  | v w i => exact Nat.mod_lt _ (Nat.pow_pos (by decide))
  | o32 op a b iha ihb =>
    have gen : ev ρ (o32 op a b) < 2 ^ 32 := BitVec.isLt _
    have dv : ev ρ (o32 .divU a b) < 2 ^ wd a := by
      simp only [ev, bin32, BitVec.toNat_udiv, BitVec.toNat_ofNat]
      exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.lt_of_le_of_lt (Nat.mod_le _ _) iha)
    cases op <;> cases b <;> first
      | exact gen
      | exact dv
      | (rename_i n
         simp only [wd]
         cases h : Nat.ble n 0xFFFFFFFF
         · exact gen
         · have hn : n ≤ 0xFFFFFFFF := Nat.le_of_ble_eq_true h
           simp only [Bool.cond_true, ev, bin32, BitVec.toNat_and, BitVec.toNat_ofNat]
           rw [Nat.mod_eq_of_lt (a := n) (by omega)]
           exact Nat.lt_of_le_of_lt Nat.and_le_right (wdc n))
      | (rename_i n
         simp only [wd]
         cases h : Nat.ble n 31
         · exact gen
         · have hn : n ≤ 31 := Nat.le_of_ble_eq_true h
           simp only [Bool.cond_true, ev, bin32, shrU32_toNat, BitVec.toNat_ofNat]
           rw [Nat.mod_eq_of_lt (a := n) (by omega), Nat.mod_eq_of_lt (a := n) (by omega)]
           exact div_lt_wd (Nat.lt_of_le_of_lt (Nat.mod_le _ _) iha))
  | o64 op a b iha ihb =>
    have gen : ev ρ (o64 op a b) < 2 ^ 64 := BitVec.isLt _
    have dv : ev ρ (o64 .divU a b) < 2 ^ wd a := by
      simp only [ev, bin64, BitVec.toNat_udiv, BitVec.toNat_ofNat]
      exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.lt_of_le_of_lt (Nat.mod_le _ _) iha)
    cases op <;> cases b <;> first
      | exact gen
      | exact dv
      | (rename_i n
         simp only [wd]
         cases h : Nat.ble n 0xFFFFFFFFFFFFFFFF
         · exact gen
         · have hn : n ≤ 0xFFFFFFFFFFFFFFFF := Nat.le_of_ble_eq_true h
           simp only [Bool.cond_true, ev, bin64, BitVec.toNat_and, BitVec.toNat_ofNat]
           rw [Nat.mod_eq_of_lt (a := n) (by omega)]
           exact Nat.lt_of_le_of_lt Nat.and_le_right (wdc n))
      | (rename_i n
         simp only [wd]
         cases h : Nat.ble n 63
         · exact gen
         · have hn : n ≤ 63 := Nat.le_of_ble_eq_true h
           simp only [Bool.cond_true, ev, bin64, shrU64_toNat, BitVec.toNat_ofNat]
           rw [Nat.mod_eq_of_lt (a := n) (by omega), Nat.mod_eq_of_lt (a := n) (by omega)]
           exact div_lt_wd (Nat.lt_of_le_of_lt (Nat.mod_le _ _) iha))
  | r32 _ _ _ _ _ => exact b2n_lt _
  | r64 _ _ _ _ _ => exact b2n_lt _
  | u32 _ _ _ => exact BitVec.isLt _
  | u64 _ _ _ => exact BitVec.isLt _
  | sx _ _ _ _ => exact BitVec.isLt _
  | by8 _ _ _ => exact Nat.mod_lt _ (by decide)
  | tr _ _ => exact Nat.mod_lt _ (by decide)
  | cat a r _ ih =>
    simp only [ev, wd]
    rw [Nat.pow_add]; have := Nat.mod_lt (ev ρ a) (show 0 < 256 by decide); omega
  | ite q a b _ iha ihb =>
    simp only [ev, wd]
    split
    · exact Nat.lt_of_lt_of_le ihb (Nat.pow_le_pow_right (by decide) (Nat.le_max_right _ _))
    · exact Nat.lt_of_lt_of_le iha (Nat.pow_le_pow_right (by decide) (Nat.le_max_left _ _))
  | rd _ _ _ => exact Nat.mod_lt _ (by decide)

theorem ev_lt_of_wd {ρ : Nat → Nat} {t : T} {k : Nat} (h : wd t ≤ k) : ev ρ t < 2 ^ k :=
  Nat.lt_of_lt_of_le (ev_lt ρ t) (Nat.pow_le_pow_right (by decide) h)

/-! ### words as lists of bytes -/

/-- the value of a list of bytes -/
def evs (ρ : Nat → Nat) : List T → Nat
  | [] => 0
  | b :: r => ev ρ b + 256 * evs ρ r

/-- byte `j` -/
def mkBy (j : Nat) (t : T) : T :=
  match t with
  | c n => c (Nat.mod (Nat.shiftRight n (Nat.mul 8 j)) 256)
  | t =>
    match j with
    | 0 => bif Nat.ble (wd t) 8 then t else
      match t with
      | tr a => by8 0 a
      | t => by8 0 t
    | j+1 => bif Nat.ble (wd t) (8 * (j+1)) then c 0 else
      match t with
      | tr a => bif Nat.ble 4 (j+1) then c 0 else by8 (j+1) a
      | t => by8 (j+1) t

theorem tr_by (x j : Nat) (h : j < 4) : x % 2 ^ 32 / 256 ^ j % 256 = x / 256 ^ j % 256 := by
  have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases this with h | h | h | h <;> subst h <;> omega

theorem ev_mkBy (ρ : Nat → Nat) (j : Nat) (t : T) : ev ρ (mkBy j t) = ev ρ t / 256 ^ j % 256 := by
  have h256 : ∀ j, (256 : Nat) ^ j = 2 ^ (8 * j) := fun j => by rw [Nat.pow_mul]
  unfold mkBy
  split
  · simp only [ev]
    show (_ >>> (8 * j)) % 256 = _
    rw [Nat.shiftRight_eq_div_pow, h256]
  · split
    · cases h : Nat.ble (wd t) 8
      · simp only [Bool.cond_false]
        split
        · simp only [ev]; exact (tr_by _ 0 (by decide)).symm
        · rfl
      · have : ev ρ t < 2 ^ 8 := ev_lt_of_wd (Nat.le_of_ble_eq_true h)
        simp only [Bool.cond_true, Nat.pow_zero, Nat.div_one]; omega
    · rename_i j
      cases h : Nat.ble (wd t) (8 * (j+1))
      · simp only [Bool.cond_false]
        split
        · cases h4 : Nat.ble 4 (j+1)
          · simp only [Bool.cond_false, ev]
            exact (tr_by _ _ (ble_false h4)).symm
          · simp only [Bool.cond_true, ev]
            have h4 : 4 ≤ j + 1 := Nat.le_of_ble_eq_true h4
            rw [h256, Nat.div_eq_of_lt]
            exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (Nat.pow_le_pow_right (by decide) (by omega))
        · rfl
      · have : ev ρ t < 2 ^ (8 * (j+1)) := ev_lt_of_wd (Nat.le_of_ble_eq_true h)
        simp only [Bool.cond_true, ev]
        rw [h256, Nat.div_eq_of_lt this]

/-- bytes `j`, …, `j+n-1` -/
def bysFrom : Nat → Nat → T → List T
  | 0, _, _ => []
  | n+1, j, t => mkBy j t :: bysFrom n (j+1) t

theorem evs_bysFrom (ρ : Nat → Nat) (t : T) : ∀ n j, evs ρ (bysFrom n j t) = ev ρ t / 256 ^ j % 256 ^ n
  | 0, j => by simp [bysFrom, evs, Nat.mod_one]
  | n+1, j => by
    simp only [bysFrom, evs, ev_mkBy, evs_bysFrom ρ t n (j+1)]
    rw [Nat.pow_succ 256 j, ← Nat.div_div_eq_div_mul, Nat.pow_succ' (n := n), Nat.mod_mul]

/-- the `n` low bytes of a word -/
def bys : Nat → T → List T
  | 0, _ => []
  | n+1, cat a r => mkBy 0 a :: bys n r
  | n+1, t => bysFrom (n+1) 0 t

theorem evs_bys (ρ : Nat → Nat) : ∀ n t, evs ρ (bys n t) = ev ρ t % 256 ^ n
  | 0, t => by simp [bys, evs, Nat.mod_one]
  | n+1, t => by
    by_cases h : ∃ a r, t = cat a r
    · obtain ⟨a, r, rfl⟩ := h
      simp only [bys, evs, ev_mkBy, evs_bys ρ n r, ev, Nat.pow_zero, Nat.div_one]
      rw [Nat.pow_succ' (n := n), Nat.mod_mul]
      have h1 : (ev ρ a % 256 + 256 * ev ρ r) / 256 = ev ρ r := by omega
      rw [h1]; omega
    · have : bys (n+1) t = bysFrom (n+1) 0 t := by
        cases t <;> first | rfl | exact absurd ⟨_, _, rfl⟩ h
      rw [this, evs_bysFrom]; simp

theorem length_bysFrom (t : T) : ∀ n j, (bysFrom n j t).length = n
  | 0, _ => rfl
  | n+1, j => by simp [bysFrom, length_bysFrom t n]
theorem length_bys : ∀ n t, (bys n t).length = n
  | 0, _ => by simp [bys]
  | n+1, t => by
    by_cases h : ∃ a r, t = cat a r
    · obtain ⟨a, r, rfl⟩ := h; simp [bys, length_bys n r]
    · have : bys (n+1) t = bysFrom (n+1) 0 t := by
        cases t <;> first | rfl | exact absurd ⟨_, _, rfl⟩ h
      rw [this, length_bysFrom]

/-- a list of bytes: every element is below 256 -/
def Bytes (ρ : Nat → Nat) (l : List T) : Prop := ∀ b ∈ l, ev ρ b < 256

theorem Bytes.nil {ρ : Nat → Nat} : Bytes ρ [] := fun _ h => by cases h
theorem Bytes.cons {ρ : Nat → Nat} {b : T} {l : List T} (h : ev ρ b < 256) (hl : Bytes ρ l) : Bytes ρ (b :: l) := by
  intro x hx; cases hx with | head => exact h | tail _ hx => exact hl _ hx
theorem mkBy_lt (ρ : Nat → Nat) (j : Nat) (t : T) : ev ρ (mkBy j t) < 256 := by
  rw [ev_mkBy]; exact Nat.mod_lt _ (by decide)
theorem bytes_bysFrom (ρ : Nat → Nat) (t : T) : ∀ n j, Bytes ρ (bysFrom n j t)
  | 0, _ => .nil
  | n+1, j => .cons (mkBy_lt ρ j t) (bytes_bysFrom ρ t n (j+1))
theorem bytes_bys (ρ : Nat → Nat) : ∀ n t, Bytes ρ (bys n t)
  | 0, _ => by simp only [bys]; exact .nil
  | n+1, t => by
    by_cases h : ∃ a r, t = cat a r
    · obtain ⟨a, r, rfl⟩ := h; simp only [bys]; exact .cons (mkBy_lt ρ 0 a) (bytes_bys ρ n r)
    · have : bys (n+1) t = bysFrom (n+1) 0 t := by
        cases t <;> first | rfl | exact absurd ⟨_, _, rfl⟩ h
      rw [this]; exact bytes_bysFrom ρ t _ _

/-- are these bytes `j`, `j+1`, … of `t`? -/
def runOf (t : T) : Nat → List T → Bool
  | _, [] => true
  | j, by8 i u :: r => Nat.beq i j && same u t && runOf t (j+1) r
  | _, _ :: _ => false

theorem evs_runOf (ρ : Nat → Nat) (t : T) : ∀ (l : List T) (j : Nat), runOf t j l = true →
    evs ρ l = ev ρ t / 256 ^ j % 256 ^ l.length
  | [], j, _ => by simp [evs, Nat.mod_one]
  | b :: r, j, h => by
    cases b with
    | by8 i u =>
      simp only [runOf, Bool.and_eq_true, beqN] at h
      obtain ⟨⟨rfl, hu⟩, hr⟩ := h
      rw [← same_eq hu]
      simp only [evs, ev, evs_runOf ρ t r (i+1) hr, List.length_cons]
      rw [← same_eq hu, Nat.pow_succ 256 i, ← Nat.div_div_eq_div_mul, Nat.pow_succ' (n := r.length), Nat.mod_mul]
    | _ => simp [runOf] at h

def mkCat (a r : T) : T :=
  match r with
  | c 0 => a
  | c m => match a with
    | c n => c (Nat.add n (Nat.mul 256 m))
    | a => cat a r
  | r => cat a r

theorem ev_mkCat {ρ : Nat → Nat} {a r : T} (h : ev ρ a < 256) : ev ρ (mkCat a r) = ev ρ a + 256 * ev ρ r := by
  unfold mkCat
  split
  · simp [ev]
  · split
    · simp only [ev]; rfl
    · simp only [ev]; rw [Nat.mod_eq_of_lt h]
  · simp only [ev]; rw [Nat.mod_eq_of_lt h]

def cats : List T → T
  | [] => c 0
  | b :: r => mkCat b (cats r)

theorem ev_cats {ρ : Nat → Nat} : ∀ {l : List T}, Bytes ρ l → ev ρ (cats l) = evs ρ l
  | [], _ => rfl
  | b :: r, h => by
    have hb := h b (List.mem_cons_self ..)
    have hr := ev_cats (l := r) fun x hx => h x (List.mem_cons_of_mem _ hx)
    simp only [cats, evs, ev_mkCat hb, hr]

/-- Put bytes together again. -/
def fuse (l : List T) : T :=
  match l with
  | by8 0 t :: r =>
    bif runOf t 1 r then
      match r with
      | [_, _, _] => bif Nat.ble (wd t) 32 then t else tr t
      | [_, _, _, _, _, _, _] => bif Nat.ble (wd t) 64 then t else cats l
      | _ => cats l
    else cats l
  | l => cats l

theorem ev_fuse {ρ : Nat → Nat} {l : List T} (h : Bytes ρ l) : ev ρ (fuse l) = evs ρ l := by
  unfold fuse
  split
  · rename_i t r
    cases hr : runOf t 1 r
    · simp only [Bool.cond_false]; exact ev_cats h
    · have hv := evs_runOf ρ t (by8 0 t :: r) 0 (by
        simp only [runOf, Bool.and_eq_true, beqN]
        refine ⟨⟨trivial, ?_⟩, hr⟩
        clear h hr
        induction t <;> simp_all [same])
      simp only [Bool.cond_true]
      split
      · cases hw : Nat.ble (wd t) 32
        · simp only [Bool.cond_false]; rw [hv]; simp [ev]
        · simp only [Bool.cond_true]; rw [hv]
          have : ev ρ t < 2 ^ 32 := ev_lt_of_wd (Nat.le_of_ble_eq_true hw)
          simp; omega
      · cases hw : Nat.ble (wd t) 64
        · simp only [Bool.cond_false]; exact ev_cats h
        · simp only [Bool.cond_true]; rw [hv]
          have : ev ρ t < 2 ^ 64 := ev_lt_of_wd (Nat.le_of_ble_eq_true hw)
          simp; omega
      · exact ev_cats h
  · exact ev_cats h

end T
end Wasm2Lean.Contract
