/-
  Wasm2Lean.Contract.Blocks — constant tables at an index of many bits.

  From ARM2Lean (Arm64/Prove/Blocks.lean).  A table of the module is one number (the bytes of its data segment from the table on), a read is a shift
  and a mask (`rdP`, `rdT`), and a truth table over many input bits is compared with the table block by block (`TV.blk`):
  inside a block of `2 ^ o` assignments the index runs through consecutive entries, so the block is a slice of the bit
  planes of the table.  Around it: bounds of numbers from the bounds of their parts, and comparisons that bounds decide.
-/
import Wasm2Lean.Contract.Truth
import Wasm2Lean.Contract.Norm
namespace Wasm2Lean.Contract.Truth

/-! ### Reads from a table as one number -/

theorem testBit_add_mul {b a i : Nat} (hb : b < 2 ^ i) (j : Nat) :
    (b + 2 ^ i * a).testBit j = if j < i then b.testBit j else a.testBit (j - i) := by
  rw [Nat.add_comm]; exact Nat.testBit_two_pow_mul_add a hb j

theorem and_dec_congr {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) (x : Bool) : (decide p && x) = (decide q && x) := by
  by_cases hp : p
  · rw [decide_eq_true hp, decide_eq_true (h.1 hp)]
  · rw [decide_eq_false hp, decide_eq_false (fun hq => hp (h.2 hq))]

theorem tshr (x i j : Nat) : (Nat.shiftRight x i).testBit j = x.testBit (i + j) := Nat.testBit_shiftRight x

/-- `n` bytes at byte `i` of a table. -/
def rdP (T i n : Nat) : Nat := Nat.land (Nat.shiftRight T (8 * i)) (2 ^ (8 * n) - 1)

theorem rdP_bit (T i n j : Nat) : (rdP T i n).testBit j = (decide (j < 8 * n) && T.testBit (8 * i + j)) := by
  show (Nat.land (Nat.shiftRight T (8 * i)) (2 ^ (8 * n) - 1)).testBit j = _
  rw [tland, tshr, Nat.testBit_two_pow_sub_one, Bool.and_comm]

theorem rdP_lt (T i n : Nat) : rdP T i n < 2 ^ (8 * n) := by
  show (T >>> (8 * i)) &&& (2 ^ (8 * n) - 1) < _
  rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem rdP_succ (T i n : Nat) : rdP T i (n + 1) = rdP T i 1 + 2 ^ 8 * rdP T (i + 1) n := by
  have hb : rdP T i 1 < 2 ^ 8 := rdP_lt T i 1
  apply Nat.eq_of_testBit_eq; intro j
  rw [testBit_add_mul hb, rdP_bit, rdP_bit, rdP_bit]
  by_cases h : j < 8
  · rw [ite_eq_left h]; exact and_dec_congr ⟨fun _ => by omega, fun _ => by omega⟩ _
  · rw [ite_eq_right h, show 8 * (i + 1) + (j - 8) = 8 * i + j by omega]
    exact and_dec_congr ⟨fun _ => by omega, fun _ => by omega⟩ _

/-- the first `len` bytes of the table `U` are the number `T` -/
def Packed (U len T : Nat) : Prop := ∀ i n, i + n ≤ len → rdP U i n = rdP T i n

theorem packed_of {U len T : Nat} (h : Nat.beq (Nat.land U (2 ^ (8 * len) - 1)) T = true) : Packed U len T := by
  intro i n hi
  rw [← Nat.eq_of_beq_eq_true h]
  apply Nat.eq_of_testBit_eq; intro j
  rw [rdP_bit, rdP_bit, tland, Nat.testBit_two_pow_sub_one]
  by_cases hj : j < 8 * n
  · rw [decide_eq_true (show 8 * i + j < 8 * len by omega), Bool.and_true]
  · rw [decide_eq_false hj]; rfl

/-- A read at index `i`: from the first bytes when they hold it, from the whole number otherwise.  Equal for every index, so a term
can be rewritten without side conditions. -/
def rdT (U len T n i : Nat) : Nat := bif Nat.ble (i + n) len then rdP T i n else rdP U i n
theorem rdT_eq {U len T : Nat} (h : Packed U len T) (n i : Nat) : rdP U i n = rdT U len T n i := by
  unfold rdT
  cases e : Nat.ble (i + n) len with
  | true => rw [Bool.cond_true]; exact h i n (Nat.le_of_ble_eq_true e)
  | false => rw [Bool.cond_false]

/-! a read of several bytes, as the executor writes it: byte by byte from the table and its rests -/
theorem rd_one (T i : Nat) : Nat.shiftRight T (8 * i) % 256 = rdP T i 1 := by
  show _ = (T >>> (8 * i)) &&& (2 ^ 8 - 1)
  rw [Nat.and_two_pow_sub_one_eq_mod]; rfl
theorem rd_mod {x m T i n : Nat} (k : Nat) (h : x = rdP T i n) (hm : Nat.beq m (2 ^ k) = true) (hk : Nat.ble (8 * n) k = true) : x % m = rdP T i n := by
  rw [Nat.eq_of_beq_eq_true hm, h]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (rdP_lt T i n) (Nat.pow_le_pow_right (by decide) (Nat.le_of_ble_eq_true hk)))
theorem rd_cat {x y T U i n : Nat} (hx : x = rdP T i 1) (hy : y = rdP U i n) (h : Nat.beq (Nat.shiftRight T 8) U = true) : x + 256 * y = rdP T i (n + 1) := by
  rw [hx, hy, rdP_succ T i n, ← Nat.eq_of_beq_eq_true h]
  have e : rdP (Nat.shiftRight T 8) i n = rdP T (i + 1) n := by
    apply Nat.eq_of_testBit_eq; intro j
    rw [rdP_bit, rdP_bit, tshr, show 8 + (8 * i + j) = 8 * (i + 1) + j by omega]
  rw [e]

/-- a mask of consecutive bits that does not begin at bit 0 -/
theorem and_mid {x m : Nat} (j k : Nat) (hm : Nat.beq m (2 ^ j * (2 ^ k - 1)) = true) : x &&& m = 2 ^ j * (x / 2 ^ j % 2 ^ k) := by
  rw [Nat.eq_of_beq_eq_true hm]
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases h : j ≤ i
  · rw [decide_eq_true h, show i - j + j = i by omega]; cases x.testBit i <;> simp
  · rw [decide_eq_false h]; simp

/-- All entries below entry `n` of a table are at most `B`; an entry lies at a multiple of `s`. -/
theorem table_le {U len T s n b B i : Nat} (h : Packed U len T) (hi : i < s * n) (hd : s ∣ i)
    (hB : ∀ e, e < n → Nat.ble (rdT U len T b (s * e)) B = true) : rdP U i b ≤ B := by
  obtain ⟨e, rfl⟩ := hd
  rw [rdT_eq h]
  exact Nat.le_of_ble_eq_true (hB e (Nat.lt_of_mul_lt_mul_left hi))

/-! ### Bit planes of a function of an index -/

/-- Bit `j` of the planes is the number `v`. -/
def eqBits (v j : Nat) : List Nat → Bool
  | [] => Nat.beq v 0
  | p :: ps => Nat.beq (Nat.land (Nat.shiftRight p j) 1) (v % 2) && eqBits (v / 2) j ps

theorem eqBits_val : ∀ (P : List Nat) (v j : Nat), eqBits v j P = true → val j P = v
  | [], v, j, h => by
    simp only [eqBits] at h
    have hv := Nat.eq_of_beq_eq_true h
    subst hv; rfl
  | p :: ps, v, j, h => by
    simp only [eqBits, Bool.and_eq_true] at h
    have h1 : (p >>> j) &&& 1 = v % 2 := Nat.eq_of_beq_eq_true h.1
    have h2 := eqBits_val ps _ _ h.2
    have h3 : (p.testBit j).toNat = v % 2 := by
      rw [Nat.toNat_testBit, ← h1, Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
    simp only [val, h2, h3]; omega

/-- The planes hold `F` on a stretch of indices. One stretch is one check of the kernel, so that what it keeps of the
numbers of one stretch is given back before the next. -/
theorem planes_part {F : Nat → Nat} {Pl : List Nat} {j0 m : Nat}
    (h : allB m (fun i => eqBits (F (j0 + i)) (j0 + i) Pl) = true) : ∀ i, i < m → val (j0 + i) Pl = F (j0 + i) :=
  fun i hi => eqBits_val Pl _ _ (allB_spec _ h i hi)

theorem upto_zero {Q : Nat → Prop} : ∀ j, j < 0 → Q j := fun _ h => absurd h (Nat.not_lt_zero _)
theorem upto_more {Q : Nat → Prop} {n m : Nat} (h : ∀ j, j < n → Q j) (h' : ∀ i, i < m → Q (n + i)) : ∀ j, j < n + m → Q j := by
  intro j hj
  by_cases hn : j < n
  · exact h j hn
  · have := h' (j - n) (by omega)
    rwa [show n + (j - n) = j by omega] at this
theorem part_of {p : Nat → Bool} {j0 m : Nat} (h : allB m (fun i => p (j0 + i)) = true) : ∀ i, i < m → p (j0 + i) = true :=
  fun i hi => allB_spec _ h i hi

/-! ### Blocks of a truth table -/

/-- `2 ^ o` bits of each table from bit `a` are the bits of the planes from bit `c`. `M` is `2 ^ 2 ^ o - 1`. -/
def eqSl (a c M : Nat) : List Nat → List Nat → Bool
  | z :: zs, p :: ps => Nat.beq (Nat.land (Nat.shiftRight z a) M) (Nat.land (Nat.shiftRight p c) M) && eqSl a c M zs ps
  | [], [] => true
  | _, _ => false

theorem eqSl_val {o : Nat} : ∀ (Z P : List Nat) (a c : Nat), eqSl a c (2 ^ 2 ^ o - 1) Z P = true →
    ∀ l, l < 2 ^ o → val (a + l) Z = val (c + l) P
  | [], [], _, _, _, _, _ => rfl
  | [], _ :: _, _, _, h, _, _ => by simp [eqSl] at h
  | _ :: _, [], _, _, h, _, _ => by simp [eqSl] at h
  | z :: zs, p :: ps, a, c, h, l, hl => by
    simp only [eqSl, Bool.and_eq_true] at h
    have h1 := Nat.eq_of_beq_eq_true h.1
    have h2 := eqSl_val zs ps a c h.2 l hl
    have h3 : z.testBit (a + l) = p.testBit (c + l) := by
      have := congrArg (fun x => Nat.testBit x l) h1
      simp only [tland, tshr, Nat.testBit_two_pow_sub_one, decide_eq_true hl, Bool.and_true] at this
      exact this
    simp only [val, h2, h3]

/-- Block `h` of the tables is the stretch of the planes that starts at `base h`, and that stretch is inside the planes. -/
def blkOk (o n : Nat) (base : Nat → Nat) (Z Pl : List Nat) (h : Nat) : Bool :=
  Nat.ble (base h + 2 ^ o) n && eqSl (h * 2 ^ o) (base h) (2 ^ 2 ^ o - 1) Z Pl

/-- Every table is below `2 ^ b`. -/
def allLtB (b : Nat) : List Nat → Bool
  | [] => true
  | z :: zs => Nat.blt z (2 ^ b) && allLtB b zs

theorem val_zero_of_lt {a b : Nat} (hab : b ≤ a) : ∀ Z, allLtB b Z = true → val a Z = 0
  | [], _ => rfl
  | z :: zs, h => by
    simp only [allLtB, Bool.and_eq_true, Nat.blt_eq] at h
    have hz : z.testBit a = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h.1 (Nat.pow_le_pow_right (by omega) hab))
    simp [val, hz, val_zero_of_lt hab zs h.2]

/-- The block rule. The only input `t` is the whole assignment. In the blocks below `H` the value is `F` at an index that
starts at `base` of the block and runs with the low `o` bits; the tables are checked block by block against the planes of
`F`. Above `H` the tables are 0. -/
theorem TV.blk {a N o H n t : Nat} {Z Pl : List Nat} {F base : Nat → Nat}
    (ha : a < 2 ^ N) (hat : a / 2 ^ 0 % 2 ^ N = t)
    (hPl : ∀ j, j < n → val j Pl = F j)
    (hB : ∀ h, h < H → blkOk o n base Z Pl h = true)
    (hZ : allLtB (H * 2 ^ o) Z = true) :
    TV a Z (if t / 2 ^ o < H then F (base (t / 2 ^ o) + t % 2 ^ o) else 0) := by
  have e : t = a := by rw [← hat, Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt ha]
  rw [e]
  show val a Z = _
  by_cases h : a / 2 ^ o < H
  · rw [ite_eq_left h]
    have hb := hB _ h
    simp only [blkOk, Bool.and_eq_true] at hb
    have h1 := Nat.le_of_ble_eq_true hb.1
    have hl : a % 2 ^ o < 2 ^ o := Nat.mod_lt _ (Nat.two_pow_pos o)
    have h2 := eqSl_val Z Pl _ _ hb.2 _ hl
    have e2 : a / 2 ^ o * 2 ^ o + a % 2 ^ o = a := by rw [Nat.mul_comm]; exact Nat.div_add_mod a (2 ^ o)
    rw [e2] at h2
    rw [h2]; exact hPl _ (by omega)
  · rw [ite_eq_right h]
    have h' : H ≤ a / 2 ^ o := Nat.le_of_not_lt h
    exact val_zero_of_lt (Nat.le_trans (Nat.mul_le_mul_right _ h') (Nat.div_mul_le_self a (2 ^ o))) Z hZ

theorem ite_pos' {c : Prop} [Decidable c] (h : c) (x y : Nat) : (if c then x else y) = x := by simp [h]

/-! ### Reading an input bound from a fact about its high part -/

theorem shr_le {w : Nat} {x : BitVec w} {c n : Nat} (h : (x >>> c).toNat ≤ n) : x.toNat / 2 ^ c ≤ n := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at h; exact h
theorem shr_lt {w : Nat} {x : BitVec w} {c n : Nat} (h : (x >>> c).toNat < n) : x.toNat / 2 ^ c < n := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at h; exact h

/-- A signed value as a number: negative values give 0. -/
theorem tn_toInt_toNat {w : Nat} (x : BitVec w) : x.toInt.toNat = if 2 * x.toNat < 2 ^ w then x.toNat else 0 := by
  rw [BitVec.toInt_eq_toNat_cond]
  have := x.isLt
  by_cases h : 2 * x.toNat < 2 ^ w
  · simp only [ite_eq_left h]; omega
  · simp only [ite_eq_right h]; omega

theorem shr_ge {w : Nat} {x : BitVec w} {c n : Nat} (h : n ≤ (x >>> c).toNat) : n ≤ x.toNat / 2 ^ c := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at h; exact h
theorem shr_gt {w : Nat} {x : BitVec w} {c n : Nat} (h : n < (x >>> c).toNat) : n < x.toNat / 2 ^ c := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at h; exact h

theorem shr_eq {w : Nat} {x v : BitVec w} {c : Nat} (h : x >>> c = v) : x.toNat / 2 ^ c = v.toNat := by
  rw [← h, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

/-! Linear arithmetic takes a conditional value as an unknown: its two cases as implications. -/
theorem ite_imp_pos {α : Type} {c : Prop} [Decidable c] (a b : α) : c → (if c then a else b) = a := fun h => by simp [h]
theorem ite_imp_neg {α : Type} {c : Prop} [Decidable c] (a b : α) : ¬ c → (if c then a else b) = b := fun h => by simp [h]
theorem eq_ite_pos {α : Type} {c : Prop} [Decidable c] {t a b : α} (h : t = if c then a else b) : c → t = a := fun hc => h.trans (by simp [hc])
theorem eq_ite_neg {α : Type} {c : Prop} [Decidable c] {t a b : α} (h : t = if c then a else b) : ¬ c → t = b := fun hc => h.trans (by simp [hc])

/-! ### A signed value against a literal: both moved by `2 ^ (w - 1)`, as numbers -/

theorem tint_lt_lit {w : Nat} (hw : w ≠ 0) (x : BitVec w) (c : Int) (n : Nat) (h : c + ((2 ^ (w - 1) : Nat) : Int) = (n : Int)) :
    (x.toInt < c) = ((x.toNat + 2 ^ (w - 1)) % 2 ^ w < n) := by
  have e := sext_int hw x
  generalize (x.toNat + 2 ^ (w - 1)) % 2 ^ w = a at *
  generalize 2 ^ (w - 1) = p at *
  apply propext; omega
theorem tint_le_lit {w : Nat} (hw : w ≠ 0) (x : BitVec w) (c : Int) (n : Nat) (h : c + ((2 ^ (w - 1) : Nat) : Int) = (n : Int)) :
    (x.toInt ≤ c) = ((x.toNat + 2 ^ (w - 1)) % 2 ^ w ≤ n) := by
  have e := sext_int hw x
  generalize (x.toNat + 2 ^ (w - 1)) % 2 ^ w = a at *
  generalize 2 ^ (w - 1) = p at *
  apply propext; omega
theorem lit_lt_tint {w : Nat} (hw : w ≠ 0) (x : BitVec w) (c : Int) (n : Nat) (h : c + ((2 ^ (w - 1) : Nat) : Int) = (n : Int)) :
    (c < x.toInt) = (n < (x.toNat + 2 ^ (w - 1)) % 2 ^ w) := by
  have e := sext_int hw x
  generalize (x.toNat + 2 ^ (w - 1)) % 2 ^ w = a at *
  generalize 2 ^ (w - 1) = p at *
  apply propext; omega
theorem lit_le_tint {w : Nat} (hw : w ≠ 0) (x : BitVec w) (c : Int) (n : Nat) (h : c + ((2 ^ (w - 1) : Nat) : Int) = (n : Int)) :
    (c ≤ x.toInt) = (n ≤ (x.toNat + 2 ^ (w - 1)) % 2 ^ w) := by
  have e := sext_int hw x
  generalize (x.toNat + 2 ^ (w - 1)) % 2 ^ w = a at *
  generalize 2 ^ (w - 1) = p at *
  apply propext; omega

/-! ### Comparisons with literals that a bound of the term decides -/

theorem le_of_lb {c L t : Nat} (hc : Nat.ble c L = true) (h : L ≤ t) : c ≤ t := Nat.le_trans (Nat.le_of_ble_eq_true hc) h
theorem lt_of_lb {c L t : Nat} (hc : Nat.ble (c + 1) L = true) (h : L ≤ t) : c < t := Nat.le_trans (Nat.le_of_ble_eq_true hc) h
theorem not_le_of_lb {c L t : Nat} (hc : Nat.ble (c + 1) L = true) (h : L ≤ t) : ¬ t ≤ c := Nat.not_le.2 (lt_of_lb hc h)
theorem not_lt_of_lb {c L t : Nat} (hc : Nat.ble c L = true) (h : L ≤ t) : ¬ t < c := Nat.not_lt.2 (le_of_lb hc h)
theorem le_of_ub {c U t : Nat} (hc : Nat.ble U c = true) (h : t ≤ U) : t ≤ c := Nat.le_trans h (Nat.le_of_ble_eq_true hc)
theorem lt_of_ub {c U t : Nat} (hc : Nat.ble (U + 1) c = true) (h : t ≤ U) : t < c :=
  Nat.lt_of_lt_of_le (Nat.lt_succ_of_le h) (Nat.le_of_ble_eq_true hc)
theorem not_le_of_ub {c U t : Nat} (hc : Nat.ble (U + 1) c = true) (h : t ≤ U) : ¬ c ≤ t := Nat.not_le.2 (lt_of_ub hc h)
theorem not_lt_of_ub {c U t : Nat} (hc : Nat.ble U c = true) (h : t ≤ U) : ¬ c < t := Nat.not_lt.2 (le_of_ub hc h)
theorem band_ff_l {x y : Bool} (h : x = false) : (x && y) = false := by subst h; rfl
theorem band_ff_r {x y : Bool} (h : y = false) : (x && y) = false := by subst h; cases x <;> rfl
theorem band_tt {x y : Bool} (hx : x = true) (hy : y = true) : (x && y) = true := by subst hx hy; rfl
theorem bor_tt_l {x y : Bool} (h : x = true) : (x || y) = true := by subst h; rfl
theorem bor_tt_r {x y : Bool} (h : y = true) : (x || y) = true := by subst h; cases x <;> rfl
theorem bor_ff {x y : Bool} (hx : x = false) (hy : y = false) : (x || y) = false := by subst hx hy; rfl
theorem bnot_tt {x : Bool} (h : x = false) : (!x) = true := by subst h; rfl
theorem bnot_ff {x : Bool} (h : x = true) : (!x) = false := by subst h; rfl
theorem dec_tt' {p : Prop} [Decidable p] (h : p) : decide p = true := decide_eq_true h
theorem dec_ff' {p : Prop} [Decidable p] (h : ¬ p) : decide p = false := decide_eq_false h

/-! Upper bounds of a number from the bounds of its parts: lemmas only, so that the kernel checks each step at once. -/
theorem ub_eq {a b n : Nat} (h : a = b) (hb : b ≤ n) : a ≤ n := h ▸ hb
theorem ub_add {a b n m : Nat} (ha : a ≤ n) (hb : b ≤ m) : a + b ≤ n + m := Nat.add_le_add ha hb
theorem ub_mul {a b n m : Nat} (ha : a ≤ n) (hb : b ≤ m) : a * b ≤ n * m := Nat.mul_le_mul ha hb
theorem ub_mod_fit {a b n : Nat} (ha : a ≤ n) : a % b ≤ n := Nat.le_trans (Nat.mod_le a b) ha
theorem ub_mod {a b : Nat} (hb : Nat.blt 0 b = true) : a % b ≤ b - 1 :=
  Nat.le_sub_one_of_lt (Nat.mod_lt a (by simpa using hb))
theorem ub_div {a b n : Nat} (ha : a ≤ n) : a / b ≤ n / b := Nat.div_le_div_right ha
theorem ub_and_l {a b n : Nat} (ha : a ≤ n) : a &&& b ≤ n := Nat.le_trans Nat.and_le_left ha
theorem ub_and_r {a b n : Nat} (hb : b ≤ n) : a &&& b ≤ n := Nat.le_trans Nat.and_le_right hb
theorem ub_sub {a b n : Nat} (ha : a ≤ n) : a - b ≤ n := Nat.le_trans (Nat.sub_le a b) ha
theorem ub_lt {a n m : Nat} (ha : a ≤ n) (h : Nat.blt n m = true) : a < m := Nat.lt_of_le_of_lt ha (by simpa using h)
theorem ub_of_lt {a n : Nat} (h : a < n) : a ≤ n - 1 := Nat.le_sub_one_of_lt h

/-! Upper bounds through a conditional value, as a sign extension is (from ARM2Lean, Arm64/Prove/Blocks.lean). -/
theorem ub_ite {c : Prop} [Decidable c] {a b n m : Nat} (ha : a ≤ n) (hb : b ≤ m) : (if c then a else b) ≤ max n m := by
  split
  · exact Nat.le_trans ha (Nat.le_max_left ..)
  · exact Nat.le_trans hb (Nat.le_max_right ..)
theorem ub_ite_no {c : Prop} [Decidable c] {a b n : Nat} (hc : ¬ c) (hb : b ≤ n) : (if c then a else b) ≤ n := by simp [hc, hb]
theorem no_and_l {p q : Prop} (h : ¬ p) : ¬ (p ∧ q) := fun x => h x.1
theorem no_and_r {p q : Prop} (h : ¬ q) : ¬ (p ∧ q) := fun x => h x.2

/-! An `or` of parts that share no bit is their sum: compilers write an index `piece * 64 + low` so. -/
theorem or_eq_sum {a b i : Nat} (ha : a % 2 ^ i = 0) (hb : b < 2 ^ i) : a ||| b = a + b := by
  have e : a = 2 ^ i * (a / 2 ^ i) := by have := Nat.div_add_mod a (2 ^ i); omega
  rw [e]; exact (Nat.two_pow_add_eq_or_of_lt hb _).symm
theorem or_eq_sum' {a b i : Nat} (ha : a < 2 ^ i) (hb : b % 2 ^ i = 0) : a ||| b = a + b := by
  rw [Nat.or_comm, Nat.add_comm]; exact or_eq_sum hb ha
theorem or_le_add (a : Nat) : ∀ b, a ||| b ≤ a + b := by
  induction a using Nat.strongRecOn with
  | _ a ih =>
    intro b
    by_cases h0 : a = 0
    · subst h0; simp
    · have h1 := ih (a / 2) (by omega) (b / 2)
      have h2 : (a ||| b) / 2 = a / 2 ||| b / 2 := Nat.or_div_two
      have h3 : (a ||| b) % 2 ≤ a % 2 + b % 2 := by
        have := @Nat.or_mod_two_eq_one a b
        omega
      omega
theorem ub_or {a b n m : Nat} (ha : a ≤ n) (hb : b ≤ m) : a ||| b ≤ n + m := Nat.le_trans (or_le_add a b) (Nat.add_le_add ha hb)

/-! Values of conditional terms, for the evaluation of a contract by bounds. -/
theorem ite_val_pos {α : Type} {c : Prop} [Decidable c] {a b v : α} (hc : c) (ha : a = v) : (if c then a else b) = v := by simp [hc, ha]
theorem ite_val_neg {α : Type} {c : Prop} [Decidable c] {a b v : α} (hc : ¬ c) (hb : b = v) : (if c then a else b) = v := by simp [hc, hb]
theorem ite_val_same {α : Type} {c : Prop} [Decidable c] {a b v : α} (ha : c → a = v) (hb : ¬ c → b = v) : (if c then a else b) = v := by
  by_cases h : c
  · simp [h, ha h]
  · simp [h, hb h]
theorem cond_val_tt {α : Type} {c : Bool} {a b v : α} (hc : c = true) (ha : a = v) : (bif c then a else b) = v := by subst hc ha; rfl
theorem cond_val_ff {α : Type} {c : Bool} {a b v : α} (hc : c = false) (hb : b = v) : (bif c then a else b) = v := by subst hc hb; rfl
theorem beq_val_tt {a b x y : Nat} (ha : a = x) (hb : b = y) (h : Nat.beq x y = true) : (a == b) = true := by
  subst ha hb; exact beq_iff_eq.2 (Nat.eq_of_beq_eq_true h)
theorem beq_val_ff {a b x y : Nat} (ha : a = x) (hb : b = y) (h : Nat.beq x y = false) : (a == b) = false := by
  subst ha hb; exact beq_eq_false_iff_ne.2 (fun e => by subst e; rw [Nat.beq_refl] at h; cases h)
theorem any_nil_val {α : Type} (f : α → Bool) : List.any [] f = false := rfl
theorem any_cons_val {α : Type} (f : α → Bool) (x : α) (xs : List α) : List.any (x :: xs) f = (f x || List.any xs f) := rfl



/-! what divides a number, from what divides its parts -/
theorem dv_self (a : Nat) : a ∣ a := Nat.dvd_refl a
theorem dv_one (a : Nat) : 1 ∣ a := Nat.one_dvd a
theorem dv_eq {a b s : Nat} (h : a = b) (hb : s ∣ b) : s ∣ a := h ▸ hb
theorem dv_less {a s t : Nat} (h : s ∣ a) (ht : Nat.beq (s % t) 0 = true) : t ∣ a := Nat.dvd_trans (Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true ht)) h
theorem dv_add {a b s : Nat} (ha : s ∣ a) (hb : s ∣ b) : s ∣ a + b := Nat.dvd_add ha hb
theorem dv_mul {a b s t : Nat} (ha : s ∣ a) (hb : t ∣ b) : s * t ∣ a * b := Nat.mul_dvd_mul ha hb
theorem dv_mod {a m s : Nat} (ha : s ∣ a) (hm : Nat.beq (m % s) 0 = true) : s ∣ a % m :=
  (Nat.dvd_mod_iff (Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hm))).2 ha
theorem dv_fit {a m s n : Nat} (ha : s ∣ a) (hn : a ≤ n) (h : Nat.blt n m = true) : s ∣ a % m := by
  rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hn (by simpa using h))]; exact ha

/-! a condition of the path on two words, one of them a literal, as a bound of a number -/
theorem pc_ltU_t {a b : Nat} (h : ¬ b2n (I32.rel .ltU (.ofNat 32 a) (.ofNat 32 b)) = 0) : a % 4294967296 < b % 4294967296 := by
  rw [b2n_ne', r32_ltU, decide_eq_true_eq] at h; exact h
theorem pc_ltU_f {a b : Nat} (h : b2n (I32.rel .ltU (.ofNat 32 a) (.ofNat 32 b)) = 0) : b % 4294967296 ≤ a % 4294967296 := by
  rw [b2n_eq, r32_ltU, decide_eq_false_iff_not] at h; omega
theorem pc_gtU_t {a b : Nat} (h : ¬ b2n (I32.rel .gtU (.ofNat 32 a) (.ofNat 32 b)) = 0) : b % 4294967296 < a % 4294967296 := by
  rw [b2n_ne', r32_gtU, decide_eq_true_eq] at h; exact h
theorem pc_gtU_f {a b : Nat} (h : b2n (I32.rel .gtU (.ofNat 32 a) (.ofNat 32 b)) = 0) : a % 4294967296 ≤ b % 4294967296 := by
  rw [b2n_eq, r32_gtU, decide_eq_false_iff_not] at h; omega
theorem pc_leU_t {a b : Nat} (h : ¬ b2n (I32.rel .leU (.ofNat 32 a) (.ofNat 32 b)) = 0) : a % 4294967296 ≤ b % 4294967296 := by
  rw [b2n_ne', r32_leU, decide_eq_true_eq] at h; exact h
theorem pc_leU_f {a b : Nat} (h : b2n (I32.rel .leU (.ofNat 32 a) (.ofNat 32 b)) = 0) : b % 4294967296 < a % 4294967296 := by
  rw [b2n_eq, r32_leU, decide_eq_false_iff_not] at h; omega
theorem pc_geU_t {a b : Nat} (h : ¬ b2n (I32.rel .geU (.ofNat 32 a) (.ofNat 32 b)) = 0) : b % 4294967296 ≤ a % 4294967296 := by
  rw [b2n_ne', r32_geU, decide_eq_true_eq] at h; exact h
theorem pc_geU_f {a b : Nat} (h : b2n (I32.rel .geU (.ofNat 32 a) (.ofNat 32 b)) = 0) : a % 4294967296 < b % 4294967296 := by
  rw [b2n_eq, r32_geU, decide_eq_false_iff_not] at h; omega
theorem mm_le {y m n : Nat} (h : y % m % m ≤ n) : y % m ≤ n := by rwa [Nat.mod_mod] at h
theorem mm_lt {y m n : Nat} (h : y % m % m < n) : y % m < n := by rwa [Nat.mod_mod] at h
theorem le_mm {y m n : Nat} (h : n ≤ y % m % m) : n ≤ y % m := by rwa [Nat.mod_mod] at h
theorem lt_mm {y m n : Nat} (h : n < y % m % m) : n < y % m := by rwa [Nat.mod_mod] at h
/-- a bound of a word is one of the narrower word that it was made from -/
theorem setw_le {v w n : Nat} (y : BitVec v) (hv : Nat.ble v w = true) (h : (y.setWidth w).toNat ≤ n) : y.toNat ≤ n := by
  have := Nat.le_of_ble_eq_true hv
  rwa [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le y.isLt (Nat.pow_le_pow_right (by decide) this))] at h
/-- the condition of a table read cannot fail -/
theorem guard_ok {x B U : Nat} (h : b2n (I32.rel .leU (.ofNat 32 x) (.ofNat 32 B)) = 0) (hx : x ≤ U) (hU : Nat.ble U (B % 4294967296) = true) : False := by
  have h1 := pc_leU_f h
  have h2 := Nat.le_of_ble_eq_true hU
  have h3 := Nat.mod_le x 4294967296
  omega

end Wasm2Lean.Contract.Truth
