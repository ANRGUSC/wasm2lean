/-
  Wasm2Lean.Contract.Names — names for computed values, and what a run with names needs.

  In a run with names (`LoopTac`, for loops that are followed round by round) every computed word gets a name `x`: a new
  number with the fact `Nm x v B`, "`x` is `v` and at most `B`", where `v` is one operation on names.  A round of a loop is
  then a short list of equations over the names of the round before, whatever came before that round; without names a term of
  round `k` holds the terms of round `k-1` several times.  `Nm` is a definition of its own, so linear arithmetic does not see
  these equations unless it is handed them.  The first part speaks about numbers only; the rules for instructions follow.
-/
import Wasm2Lean.Contract.Loop
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Wasm2Lean.Contract.Lp

/-! ### names, on numbers -/

/-- `x` is a name of `v`, and at most `B` -/
def Nm (x v B : Nat) : Prop := x = v ∧ x ≤ B
/-- a fact that is kept as it is -/
def Kept (p : Prop) : Prop := p

theorem named {G : Prop} (v B : Nat) (hb : v ≤ B) (h : ∀ x, Nm x v B → G) : G := h v ⟨rfl, hb⟩
theorem Nm.val {x v B : Nat} (h : Nm x v B) : x = v := h.1
theorem Nm.ub {x v B : Nat} (h : Nm x v B) : x ≤ B := h.2
/-- a word that is `v` up to the width is its name up to the width -/
theorem Nm.word {x v B r M : Nat} (h : Nm x v B) (e : r = v % M) : r = x % M := by rw [h.1]; exact e
theorem mod_twice {r u M : Nat} (e : r = u % M) : r = u % M % M := by rw [Nat.mod_mod]; exact e

theorem ub_mod {u M B : Nat} (h : M = B + 1) : u % M ≤ B := by subst h; exact Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _))
theorem ub_add {a b A B S : Nat} (ha : a ≤ A) (hb : b ≤ B) (h : A + B = S) : a + b ≤ S := h ▸ Nat.add_le_add ha hb
theorem ub_mul {a b A B S : Nat} (ha : a ≤ A) (hb : b ≤ B) (h : A * B = S) : a * b ≤ S := h ▸ Nat.mul_le_mul ha hb
theorem ub_lt {a b : Nat} (h : a < b) : a ≤ b - 1 := Nat.le_sub_one_of_lt h
theorem ub_not_le {a b : Nat} (h : ¬ b ≤ a) : a ≤ b - 1 := ub_lt (Nat.lt_of_not_le h)
theorem ub_div {a p A S : Nat} (ha : a ≤ A) (h : A / p = S) : a / p ≤ S := h ▸ Nat.div_le_div_right ha
theorem ub_and {a b A : Nat} (ha : a ≤ A) : a &&& b ≤ A := Nat.le_trans Nat.and_le_left ha
theorem ub_and' {a b B : Nat} (hb : b ≤ B) : a &&& b ≤ B := Nat.le_trans Nat.and_le_right hb
theorem ub_or {a b A B k S : Nat} (ha : a ≤ A) (hb : b ≤ B) (hA : A < 2 ^ k) (hB : B < 2 ^ k) (h : 2 ^ k = S + 1) : a ||| b ≤ S :=
  Nat.le_of_lt_succ (Nat.lt_of_lt_of_eq (Nat.or_lt_two_pow (Nat.lt_of_le_of_lt ha hA) (Nat.lt_of_le_of_lt hb hB)) h)
theorem ub_xor {a b A B k S : Nat} (ha : a ≤ A) (hb : b ≤ B) (hA : A < 2 ^ k) (hB : B < 2 ^ k) (h : 2 ^ k = S + 1) : a ^^^ b ≤ S :=
  Nat.le_of_lt_succ (Nat.lt_of_lt_of_eq (Nat.xor_lt_two_pow (Nat.lt_of_le_of_lt ha hA) (Nat.lt_of_le_of_lt hb hB)) h)
theorem ub_ite {p : Prop} [Decidable p] {a b S : Nat} (ha : a ≤ S) (hb : b ≤ S) : (if p then a else b) ≤ S := by split <;> assumption
theorem lt_of_ub {a A M : Nat} (ha : a ≤ A) (h : A < M) : a < M := Nat.lt_of_le_of_lt ha h

/-- the carry of an addition that is read off a comparison with one of the parts -/
theorem carry_left {a b s c M : Nat} (ha : a < M) (hb : b < M) (hs : s = (a + b) % M) (hc : c = if s < a then 1 else 0) :
    a + b = s + M * c := by
  have hd := Nat.div_add_mod (a + b) M
  have h1 : (a + b) / M < 2 := Nat.div_lt_of_lt_mul (by omega)
  have h2 : (a + b) / M = 0 ∨ (a + b) / M = 1 := Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.le_of_lt_succ h1)
  rcases h2 with h | h <;> rw [h] at hd <;> subst hs
  · rw [hc, if_neg (by omega)]; omega
  · rw [hc, if_pos (by omega)]; omega
theorem carry_right {a b s c M : Nat} (ha : a < M) (hb : b < M) (hs : s = (a + b) % M) (hc : c = if s < b then 1 else 0) :
    a + b = s + M * c := by rw [Nat.add_comm]; exact carry_left hb ha (by rw [Nat.add_comm]; exact hs) hc
/-- the carry read off a comparison with the complement, `a + b` itself never computed -/
theorem carry_not {a b s c K M : Nat} (ha : a < M) (hb : b < M) (hK : K + 1 = M) (hs : s = K - a) (hc : c = if s < b then 1 else 0) :
    a + b = (a + b) % M + M * c := by
  subst hK hs
  by_cases h : K - a < b
  · rw [hc, if_pos h, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  · rw [hc, if_neg h, Nat.mod_eq_of_lt (by omega)]; omega
/-- a value with a condition, as two cases -/
theorem ite_cases {p : Prop} [Decidable p] {x a b : Nat} (h : x = if p then a else b) : p ∧ x = a ∨ ¬ p ∧ x = b := by
  by_cases hp : p
  · exact .inl ⟨hp, by rw [h, if_pos hp]⟩
  · exact .inr ⟨hp, by rw [h, if_neg hp]⟩

/-- byte `i` of a table -/
def tab (tbl i : Nat) : Nat := Nat.shiftRight tbl (8 * i) % 256
theorem ub_tab (tbl i : Nat) : tab tbl i ≤ 255 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))

/-- a digit of a sum -/
theorem digit {x lo b hi p : Nat} (h : x = lo + p * (b + 256 * hi)) (hl : lo < p) (hb : b < 256) : x / p % 256 = b := by
  have h1 : x / p = b + 256 * hi := by
    rw [h, Nat.add_mul_div_left _ _ (Nat.lt_of_le_of_lt (Nat.zero_le _) hl), Nat.div_eq_of_lt hl, Nat.zero_add]
  rw [h1]; omega
/-- the bytes of a word that was read from four or eight bytes of an input -/
theorem digits4 {b0 b1 b2 b3 : BitVec 8} {x : Nat} (h : x = b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat) :
    x % 256 = b0.toNat ∧ x / 256 % 256 = b1.toNat ∧ x / 65536 % 256 = b2.toNat ∧ x / 16777216 % 256 = b3.toNat := by
  have h0 := b0.isLt; have h1 := b1.isLt; have h2 := b2.isLt; have h3 := b3.isLt
  refine ⟨by omega, digit (lo := b0.toNat) (hi := b2.toNat + 256 * b3.toNat) (by omega) (by omega) (by omega),
    digit (lo := b0.toNat + 256 * b1.toNat) (hi := b3.toNat) (by omega) (by omega) (by omega),
    digit (lo := b0.toNat + 256 * b1.toNat + 65536 * b2.toNat) (hi := 0) (by omega) (by omega) (by omega)⟩
theorem digits8 {b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8} {x : Nat} (h : x = b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat +
      4294967296 * b4.toNat + 1099511627776 * b5.toNat + 281474976710656 * b6.toNat + 72057594037927936 * b7.toNat) :
    x % 256 = b0.toNat ∧ x / 256 % 256 = b1.toNat ∧ x / 65536 % 256 = b2.toNat ∧ x / 16777216 % 256 = b3.toNat ∧ x / 4294967296 % 256 = b4.toNat ∧
      x / 1099511627776 % 256 = b5.toNat ∧ x / 281474976710656 % 256 = b6.toNat ∧ x / 72057594037927936 % 256 = b7.toNat := by
  have h0 := b0.isLt; have h1 := b1.isLt; have h2 := b2.isLt; have h3 := b3.isLt; have h4 := b4.isLt; have h5 := b5.isLt; have h6 := b6.isLt; have h7 := b7.isLt
  refine ⟨by omega, digit (lo := b0.toNat) (hi := b2.toNat + 256 * b3.toNat + 65536 * b4.toNat + 16777216 * b5.toNat + 4294967296 * b6.toNat + 1099511627776 * b7.toNat) (by omega) (by omega) (by omega),
    digit (lo := b0.toNat + 256 * b1.toNat) (hi := b3.toNat + 256 * b4.toNat + 65536 * b5.toNat + 16777216 * b6.toNat + 4294967296 * b7.toNat) (by omega) (by omega) (by omega),
    digit (lo := b0.toNat + 256 * b1.toNat + 65536 * b2.toNat) (hi := b4.toNat + 256 * b5.toNat + 65536 * b6.toNat + 16777216 * b7.toNat) (by omega) (by omega) (by omega),
    digit (lo := b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat) (hi := b5.toNat + 256 * b6.toNat + 65536 * b7.toNat) (by omega) (by omega) (by omega),
    digit (lo := b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat + 4294967296 * b4.toNat) (hi := b6.toNat + 256 * b7.toNat) (by omega) (by omega) (by omega),
    digit (lo := b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat + 4294967296 * b4.toNat + 1099511627776 * b5.toNat) (hi := b7.toNat) (by omega) (by omega) (by omega),
    digit (lo := b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat + 4294967296 * b4.toNat + 1099511627776 * b5.toNat + 281474976710656 * b6.toNat) (hi := 0) (by omega) (by omega) (by omega)⟩

/-- what is left of a sum without its low digits -/
theorem tail {x lo hi p : Nat} (h : x = lo + p * hi) (hl : lo < p) : x / p = hi := by
  rw [h, Nat.add_mul_div_left _ _ (Nat.lt_of_le_of_lt (Nat.zero_le _) hl), Nat.div_eq_of_lt hl, Nat.zero_add]
theorem tails4 {b0 b1 b2 b3 : BitVec 8} {x : Nat} (h : x = b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat) :
    x / 256 = b1.toNat + 256 * b2.toNat + 65536 * b3.toNat ∧ x / 65536 = b2.toNat + 256 * b3.toNat ∧ x / 16777216 = b3.toNat := by
  have h0 := b0.isLt; have h1 := b1.isLt; have h2 := b2.isLt; have h3 := b3.isLt
  exact ⟨tail (lo := b0.toNat) (by omega) (by omega),
    tail (lo := b0.toNat + 256 * b1.toNat) (by omega) (by omega),
    tail (lo := b0.toNat + 256 * b1.toNat + 65536 * b2.toNat) (by omega) (by omega)⟩
theorem tails8 {b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8} {x : Nat} (h : x = b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat + 4294967296 * b4.toNat + 1099511627776 * b5.toNat + 281474976710656 * b6.toNat + 72057594037927936 * b7.toNat) :
    x / 256 = b1.toNat + 256 * b2.toNat + 65536 * b3.toNat + 16777216 * b4.toNat + 4294967296 * b5.toNat + 1099511627776 * b6.toNat + 281474976710656 * b7.toNat ∧ x / 65536 = b2.toNat + 256 * b3.toNat + 65536 * b4.toNat + 16777216 * b5.toNat + 4294967296 * b6.toNat + 1099511627776 * b7.toNat ∧ x / 16777216 = b3.toNat + 256 * b4.toNat + 65536 * b5.toNat + 16777216 * b6.toNat + 4294967296 * b7.toNat ∧ x / 4294967296 = b4.toNat + 256 * b5.toNat + 65536 * b6.toNat + 16777216 * b7.toNat ∧ x / 1099511627776 = b5.toNat + 256 * b6.toNat + 65536 * b7.toNat ∧ x / 281474976710656 = b6.toNat + 256 * b7.toNat ∧ x / 72057594037927936 = b7.toNat := by
  have h0 := b0.isLt; have h1 := b1.isLt; have h2 := b2.isLt; have h3 := b3.isLt; have h4 := b4.isLt; have h5 := b5.isLt; have h6 := b6.isLt; have h7 := b7.isLt
  exact ⟨tail (lo := b0.toNat) (by omega) (by omega),
    tail (lo := b0.toNat + 256 * b1.toNat) (by omega) (by omega),
    tail (lo := b0.toNat + 256 * b1.toNat + 65536 * b2.toNat) (by omega) (by omega),
    tail (lo := b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat) (by omega) (by omega),
    tail (lo := b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat + 4294967296 * b4.toNat) (by omega) (by omega),
    tail (lo := b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat + 4294967296 * b4.toNat + 1099511627776 * b5.toNat) (by omega) (by omega),
    tail (lo := b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat + 4294967296 * b4.toNat + 1099511627776 * b5.toNat + 281474976710656 * b6.toNat) (by omega) (by omega)⟩

/-- `p 0`, …, `p (n-1)` -/
def allUnder (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => p n && allUnder p n
theorem allUnder_ok {p : Nat → Bool} : ∀ {n : Nat}, allUnder p n = true → ∀ i, i < n → p i = true
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n+1, h, i, hi => by
    simp only [allUnder, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h' | rfl
    · exact allUnder_ok h.2 i h'
    · exact h.1
/-- a statement about one number with few values, by computation -/
theorem few {p : Nat → Prop} [DecidablePred p] {B : Nat} (h : allUnder (fun i => decide (p i)) (B+1) = true) (x : Nat) (hx : x ≤ B) : p x :=
  of_decide_eq_true (allUnder_ok h x (Nat.lt_succ_of_le hx))

/-! ### the words of the machine -/

theorem and64_mask {a m k p : Nat} (hk : k ≤ 64) (hp : 2 ^ k = p) (hm : p = m + 1) :
    (bin64 .and (.ofNat 64 a) (.ofNat 64 m)).toNat = a % p % 18446744073709551616 := by
  subst hp
  have h1 : 2 ^ k ≤ 18446744073709551616 := Nat.pow_le_pow_right (by decide) hk
  have h2 : m = 2 ^ k - 1 := by omega
  rw [b64_and, Nat.mod_eq_of_lt (a := m) (by omega), h2, Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_eq_of_lt (a := a % 2 ^ k) (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos k)) h1)]
  exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hk)
theorem and32_mask {a m k p : Nat} (hk : k ≤ 32) (hp : 2 ^ k = p) (hm : p = m + 1) :
    (bin32 .and (.ofNat 32 a) (.ofNat 32 m)).toNat = a % p % 4294967296 := by
  subst hp
  have h1 : 2 ^ k ≤ 4294967296 := Nat.pow_le_pow_right (by decide) hk
  have h2 : m = 2 ^ k - 1 := by omega
  rw [b32_and, Nat.mod_eq_of_lt (a := m) (by omega), h2, Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_eq_of_lt (a := a % 2 ^ k) (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos k)) h1)]
  exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hk)

section
variable {a b : Nat}
theorem and64_n (ha : a < 18446744073709551616) (hb : b < 18446744073709551616) :
    (bin64 .and (.ofNat 64 a) (.ofNat 64 b)).toNat = (a &&& b) % 18446744073709551616 := by
  rw [b64_and, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt Nat.and_le_left ha)]
theorem and32_n (ha : a < 4294967296) (hb : b < 4294967296) :
    (bin32 .and (.ofNat 32 a) (.ofNat 32 b)).toNat = (a &&& b) % 4294967296 := by
  rw [b32_and, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt Nat.and_le_left ha)]
theorem or64_n (ha : a < 18446744073709551616) (hb : b < 18446744073709551616) :
    (bin64 .or (.ofNat 64 a) (.ofNat 64 b)).toNat = (a ||| b) % 18446744073709551616 := by
  rw [b64_or, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt (Nat.or_lt_two_pow (n := 64) ha hb)]
theorem or32_n (ha : a < 4294967296) (hb : b < 4294967296) :
    (bin32 .or (.ofNat 32 a) (.ofNat 32 b)).toNat = (a ||| b) % 4294967296 := by
  rw [b32_or, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt (Nat.or_lt_two_pow (n := 32) ha hb)]
theorem xor64_n (ha : a < 18446744073709551616) (hb : b < 18446744073709551616) :
    (bin64 .xor (.ofNat 64 a) (.ofNat 64 b)).toNat = (a ^^^ b) % 18446744073709551616 := by
  rw [b64_xor, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt (Nat.xor_lt_two_pow (n := 64) ha hb)]
theorem xor32_n (ha : a < 4294967296) (hb : b < 4294967296) :
    (bin32 .xor (.ofNat 32 a) (.ofNat 32 b)).toNat = (a ^^^ b) % 4294967296 := by
  rw [b32_xor, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt (Nat.xor_lt_two_pow (n := 32) ha hb)]
/-- a mask, run of bits by run of bits: what is below bit `j` and what is above -/
theorem and_split (a K j : Nat) : a &&& K = (a % 2 ^ j &&& K % 2 ^ j) + 2 ^ j * (a / 2 ^ j &&& K / 2 ^ j) := by
  rw [← Nat.and_mod_two_pow, ← Nat.and_div_two_pow]; exact (Nat.mod_add_div _ _).symm
theorem and_ones {a K p j : Nat} (hp : 2 ^ j = p) (hK : K = p - 1) : a &&& K = a % p := by
  subst hp hK; exact Nat.and_two_pow_sub_one_eq_mod a j
/-- the run at the bottom is ones -/
theorem and_run1 {a K H p j v : Nat} (hp : 2 ^ j = p) (hl : K % p = p - 1) (hh : K / p = H) (hv : a / p &&& H = v) : a &&& K = a % p + p * v := by
  subst hp hh hv
  rw [and_split a K j, hl, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod]
/-- the run at the bottom is zeros -/
theorem and_run0 {a K H p j v : Nat} (hp : 2 ^ j = p) (hl : K % p = 0) (hh : K / p = H) (hv : a / p &&& H = v) : a &&& K = p * v := by
  subst hp hh hv
  rw [and_split a K j, hl, Nat.and_zero, Nat.zero_add]
theorem ub_of_eq {u v B : Nat} (h : u = v) (hu : u ≤ B) : v ≤ B := h ▸ hu
/-- an `or` of two parts without a common bit is a sum -/
theorem or_sum {a b c p k : Nat} (hp : 2 ^ k = p) (ha : a = c * p) (hb : b < p) : a ||| b = a + b := by
  subst hp ha; rw [Nat.mul_comm]; exact (Nat.two_pow_add_eq_or_of_lt hb c).symm
theorem word_eq {r u v M : Nat} (e : r = u % M) (h : u = v) : r = v % M := h ▸ e
theorem shr64_n {k p : Nat} (ha : a < 18446744073709551616) (hk : b % 18446744073709551616 % 64 = k) (hp : 2 ^ k = p) :
    (bin64 .shrU (.ofNat 64 a) (.ofNat 64 b)).toNat = a / p % 18446744073709551616 := by
  rw [b64_shrU, hk, hp, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ha)]
theorem shr32_n {k p : Nat} (ha : a < 4294967296) (hk : b % 4294967296 % 32 = k) (hp : 2 ^ k = p) :
    (bin32 .shrU (.ofNat 32 a) (.ofNat 32 b)).toNat = a / p % 4294967296 := by
  rw [b32_shrU, hk, hp, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ha)]
theorem sub64_n (hb : b < 18446744073709551616) :
    (bin64 .sub (.ofNat 64 a) (.ofNat 64 b)).toNat = (a + (18446744073709551616 - b)) % 18446744073709551616 := by rw [b64_sub, Nat.mod_eq_of_lt hb]
theorem sub32_n (hb : b < 4294967296) :
    (bin32 .sub (.ofNat 32 a) (.ofNat 32 b)).toNat = (a + (4294967296 - b)) % 4294967296 := by rw [b32_sub, Nat.mod_eq_of_lt hb]
/-- the complement of a word -/
theorem xor64_ones (ha : a < 18446744073709551616) :
    (bin64 .xor (.ofNat 64 a) (.ofNat 64 18446744073709551615)).toNat = (18446744073709551615 - a) % 18446744073709551616 := by
  have h : bin64 .xor (.ofNat 64 a) (.ofNat 64 18446744073709551615) = ~~~ (BitVec.ofNat 64 a) := by
    show BitVec.ofNat 64 a ^^^ BitVec.ofNat 64 18446744073709551615 = _
    exact BitVec.xor_allOnes
  rw [h, BitVec.toNat_not, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (a := 18446744073709551615 - a) (by omega)]
theorem xor32_ones (ha : a < 4294967296) :
    (bin32 .xor (.ofNat 32 a) (.ofNat 32 4294967295)).toNat = (4294967295 - a) % 4294967296 := by
  have h : bin32 .xor (.ofNat 32 a) (.ofNat 32 4294967295) = ~~~ (BitVec.ofNat 32 a) := by
    show BitVec.ofNat 32 a ^^^ BitVec.ofNat 32 4294967295 = _
    exact BitVec.xor_allOnes
  rw [h, BitVec.toNat_not, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (a := 4294967295 - a) (by omega)]
theorem sub64_z (h : b = 0) : (bin64 .sub (.ofNat 64 a) (.ofNat 64 b)).toNat = a % 18446744073709551616 := by
  subst h; rw [b64_sub]; exact Nat.add_mod_right _ _
theorem sub32_z (h : b = 0) : (bin32 .sub (.ofNat 32 a) (.ofNat 32 b)).toNat = a % 4294967296 := by
  subst h; rw [b32_sub]; exact Nat.add_mod_right _ _
/-- a shift to the left loses the high bits first -/
theorem shl_low {r p q M : Nat} (e : r = a * p % M) (h : q * p = M) (hq : 0 < q) : r = a % q * p % M := by
  subst h
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simpa using e
  · rw [e, Nat.mul_mod_mul_right, Nat.mod_eq_of_lt (Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ hq) hp)]
theorem eqz_iff {M : Nat} (ha : a < M) : a % M = 0 ↔ a = 0 := by rw [Nat.mod_eq_of_lt ha]
theorem nz_iff {M : Nat} (ha : a < M) : ¬ a % M = 0 ↔ ¬ a = 0 := by rw [Nat.mod_eq_of_lt ha]
theorem shl64_n {k p : Nat} (hk : b % 18446744073709551616 % 64 = k) (hp : 2 ^ k = p) :
    (bin64 .shl (.ofNat 64 a) (.ofNat 64 b)).toNat = a * p % 18446744073709551616 := by rw [b64_shl, hk, hp]
theorem shl32_n {k p : Nat} (hk : b % 4294967296 % 32 = k) (hp : 2 ^ k = p) :
    (bin32 .shl (.ofNat 32 a) (.ofNat 32 b)).toNat = a * p % 4294967296 := by rw [b32_shl, hk, hp]
end

theorem ub32 (x : BitVec 32) : x.toNat ≤ 4294967295 := Nat.le_of_lt_succ x.isLt
theorem ub64 (x : BitVec 64) : x.toNat ≤ 18446744073709551615 := Nat.le_of_lt_succ x.isLt
/-- a condition as the machine's 0 or 1 -/
theorem small32 {a : Nat} (ha : a < 4294967296) : a % 4294967296 = a := Nat.mod_eq_of_lt ha

/-- a comparison of two numbers read as 64-bit words, unsigned -/
def relP64 (op : IRelOp) (a b : Nat) : Prop := match op with
  | .eq => a % 18446744073709551616 = b % 18446744073709551616
  | .ne => a % 18446744073709551616 ≠ b % 18446744073709551616
  | .ltU => a % 18446744073709551616 < b % 18446744073709551616
  | .gtU => b % 18446744073709551616 < a % 18446744073709551616
  | .leU => a % 18446744073709551616 ≤ b % 18446744073709551616
  | .geU => b % 18446744073709551616 ≤ a % 18446744073709551616
  | op => I64.rel op (.ofNat 64 a) (.ofNat 64 b) = true
theorem rel64_iff (op : IRelOp) (a b : Nat) : I64.rel op (.ofNat 64 a) (.ofNat 64 b) = true ↔ relP64 op a b := by
  cases op <;> first
    | (rw [r64_eq]; simp only [decide_eq_true_eq, relP64]; done)
    | (rw [r64_ne]; simp only [Bool.not_eq_true', decide_eq_false_iff_not, relP64, ne_eq]; done)
    | (rw [r64_ltU]; simp only [decide_eq_true_eq, relP64]; done)
    | (rw [r64_gtU]; simp only [decide_eq_true_eq, relP64]; done)
    | (rw [r64_leU]; simp only [decide_eq_true_eq, relP64]; done)
    | (rw [r64_geU]; simp only [decide_eq_true_eq, relP64]; done)
    | exact Iff.rfl

/-! comparisons of numbers below the width -/
section
variable {a b : Nat}
theorem rel64_eq (ha : a < 18446744073709551616) (hb : b < 18446744073709551616) : relP64 .eq a b ↔ a = b := by
  simp only [relP64, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
theorem rel64_ne (ha : a < 18446744073709551616) (hb : b < 18446744073709551616) : relP64 .ne a b ↔ ¬ a = b := by
  simp only [relP64, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, ne_eq]
theorem rel64_ltU (ha : a < 18446744073709551616) (hb : b < 18446744073709551616) : relP64 .ltU a b ↔ a < b := by
  simp only [relP64, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
theorem rel64_gtU (ha : a < 18446744073709551616) (hb : b < 18446744073709551616) : relP64 .gtU a b ↔ b < a := by
  simp only [relP64, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
theorem rel64_leU (ha : a < 18446744073709551616) (hb : b < 18446744073709551616) : relP64 .leU a b ↔ a ≤ b := by
  simp only [relP64, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
theorem rel64_geU (ha : a < 18446744073709551616) (hb : b < 18446744073709551616) : relP64 .geU a b ↔ b ≤ a := by
  simp only [relP64, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
theorem rel32_eq (ha : a < 4294967296) (hb : b < 4294967296) : relP32 .eq a b ↔ a = b := by
  simp only [relP32, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
theorem rel32_ne (ha : a < 4294967296) (hb : b < 4294967296) : relP32 .ne a b ↔ ¬ a = b := by
  simp only [relP32, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, ne_eq]
theorem rel32_ltU (ha : a < 4294967296) (hb : b < 4294967296) : relP32 .ltU a b ↔ a < b := by
  simp only [relP32, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
theorem rel32_gtU (ha : a < 4294967296) (hb : b < 4294967296) : relP32 .gtU a b ↔ b < a := by
  simp only [relP32, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
theorem rel32_leU (ha : a < 4294967296) (hb : b < 4294967296) : relP32 .leU a b ↔ a ≤ b := by
  simp only [relP32, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
theorem rel32_geU (ha : a < 4294967296) (hb : b < 4294967296) : relP32 .geU a b ↔ b ≤ a := by
  simp only [relP32, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
end

/-! the sign of a word -/
theorem rel32_neg {a : Nat} (ha : a < 4294967296) : relP32 .ltS a 0 ↔ 2147483648 ≤ a := by
  simp only [relP32, Nat.mod_eq_of_lt ha]; split <;> simp <;> omega
theorem rel32_pos {a : Nat} (ha : a < 4294967296) : relP32 .gtS a 4294967295 ↔ a < 2147483648 := by
  simp only [relP32, Nat.mod_eq_of_lt ha]; split <;> simp <;> omega
theorem rel32_geS0 {a : Nat} (ha : a < 4294967296) : relP32 .geS a 0 ↔ a < 2147483648 := by
  simp only [relP32, Nat.mod_eq_of_lt ha]; split <;> simp <;> omega
theorem rel32_leSm {a : Nat} (ha : a < 4294967296) : relP32 .leS a 4294967295 ↔ 2147483648 ≤ a := by
  simp only [relP32, Nat.mod_eq_of_lt ha]; split <;> simp <;> omega

variable {σ : Type} {C : Cx σ} {Q : Rs → Prop} {stk loc glo : List AV} {f : Nat → Nat}

theorem isZero64 (q : Nat) : I64.isZero (.ofNat 64 q) = decide (q % 18446744073709551616 = 0) := by
  rw [I64.isZero_eq]
  by_cases h : q % 18446744073709551616 = 0
  · have : BitVec.ofNat 64 q = 0#64 := BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_ofNat]; exact h)
    rw [this]; simp [h]
  · have : BitVec.ofNat 64 q ≠ 0#64 := fun e => h (by have := congrArg BitVec.toNat e; simpa only [BitVec.toNat_ofNat] using this)
    simp [h, this]
theorem WI.rel64 {op a b} {P : Prop} [Decidable P] (h : relP64 op a b ↔ P)
    (hQ : Q (.ok ⟨.i32 (if P then 1 else 0) :: stk, loc, glo, f⟩)) : WI C (.irelop .w64 op) ⟨.i64 b :: .i64 a :: stk, loc, glo, f⟩ Q := by
  refine WI.pure (s' := ⟨.i32 (if P then 1 else 0) :: stk, loc, glo, f⟩) rfl (fun fuel μ k => ?_) hQ
  simp only [execInstrK, plainStep, conc, List.map_cons, AV.con]
  rw [ofBool_ite ((rel64_iff op a b).trans h)]
theorem WI.eqz64 {a} {P : Prop} [Decidable P] (h : a % 18446744073709551616 = 0 ↔ P)
    (hQ : Q (.ok ⟨.i32 (if P then 1 else 0) :: stk, loc, glo, f⟩)) : WI C (.ieqz .w64) ⟨.i64 a :: stk, loc, glo, f⟩ Q := by
  refine WI.pure (s' := ⟨.i32 (if P then 1 else 0) :: stk, loc, glo, f⟩) rfl (fun fuel μ k => ?_) hQ
  simp only [execInstrK, plainStep, conc, List.map_cons, AV.con]
  rw [ofBool_ite (P := P)]
  rw [← I64.isZero_eq, isZero64, decide_eq_true_eq]; exact h
/-- a choice between two words stays one word, with a name -/
theorem WI.select_one {t q w} {x a b : Nat} {P : Prop} [Decidable P] (h : ¬ q % 4294967296 = 0 ↔ P) (hx : x = if P then a else b)
    (hQ : Q (.ok ⟨mkAV w x :: stk, loc, glo, f⟩)) : WI C (.select t) ⟨.i32 q :: mkAV w b :: mkAV w a :: stk, loc, glo, f⟩ Q := by
  subst hx
  have hk : (∃ m n, mkAV w a = .i32 m ∧ mkAV w b = .i32 n) ∨ (∃ m n, mkAV w a = .i64 m ∧ mkAV w b = .i64 n) := by
    cases w
    · exact .inl ⟨a, b, rfl, rfl⟩
    · exact .inr ⟨a, b, rfl, rfl⟩
  refine WI.select hk (fun h' => ?_) (fun h' => ?_)
  · rw [if_pos (h.mp h')] at hQ; exact hQ
  · rw [if_neg (fun p => h.mpr p h')] at hQ; exact hQ
/-- a store, with the memory afterwards in another form -/
theorem WI.store_to {op al off a n w A x} {vs : List Nat} {f' : Nat → Nat} (hk : stk' op = some (n, w)) (hA : a % 4294967296 + off = A) (hs : A + n ≤ C.sz)
    (hl : vs.length = n) (hv : BytesOf x vs) (hm : ups f A vs = f') (hQ : Q (.ok ⟨stk, loc, glo, f'⟩)) :
    WI C (.store op al off) ⟨mkAV w x :: .i32 a :: stk, loc, glo, f⟩ Q := WI.store hk hA hs hl hv (hm ▸ hQ)
theorem ups_same {f : Nat → Nat} {a : Nat} {vs ws : List Nat} (h : vs.length = ws.length) : ups (ups f a vs) a ws = ups f a ws := by
  funext x
  unfold ups
  rw [h]
  split
  · rfl
  · rfl

/-! ### words in memory -/

abbrev byt1 (x : Nat) : List Nat := [x % 256]
abbrev byt4 (x : Nat) : List Nat := [x % 256, x / 256 % 256, x / 65536 % 256, x / 16777216 % 256]
abbrev byt8 (x : Nat) : List Nat := [x % 256, x / 256 % 256, x / 65536 % 256, x / 16777216 % 256, x / 4294967296 % 256, x / 1099511627776 % 256,
  x / 281474976710656 % 256, x / 72057594037927936 % 256]
theorem bytes1 (x : Nat) : BytesOf x (byt1 x) := ⟨rfl, trivial⟩
theorem bytes4 (x : Nat) : BytesOf x (byt4 x) := by
  simp only [byt4, BytesOf, Nat.div_div_eq_div_mul, Nat.reduceMul, and_self]
theorem bytes8 (x : Nat) : BytesOf x (byt8 x) := by
  simp only [byt8, BytesOf, Nat.div_div_eq_div_mul, Nat.reduceMul, and_self]

theorem rd_back {f : Nat → Nat} {a n : Nat} {vs : List Nat} (hn : vs.length = n) :
    rdB (ups f a vs) a n = vs.foldr (fun v r => v + 256 * r) 0 := by
  have key : ∀ (vs : List Nat) (pre : List Nat), rdB (ups f a (pre ++ vs)) (a + pre.length) vs.length = vs.foldr (fun v r => v + 256 * r) 0 := by
    intro vs
    induction vs with
    | nil => intro _; rfl
    | cons v r ih =>
      intro pre
      have h1 : ups f a (pre ++ v :: r) (a + pre.length) = v := ups_in rfl (by simp)
      have h2 := ih (pre ++ [v])
      rw [List.append_assoc, List.length_append] at h2
      show ups f a (pre ++ v :: r) (a + pre.length) + 256 * rdB _ (a + pre.length + 1) r.length = _
      rw [h1]
      exact congrArg (fun t => v + 256 * t) h2
  have := key vs []
  subst hn; exact this
theorem rd_back1 {f : Nat → Nat} {a x : Nat} (hx : x < 256) : rdB (ups f a (byt1 x)) a 1 = x := by
  rw [rd_back (n := 1) rfl]; simp only [byt1, List.foldr]; omega
theorem rd_back4 {f : Nat → Nat} {a x : Nat} (hx : x < 4294967296) : rdB (ups f a (byt4 x)) a 4 = x := by
  rw [rd_back (n := 4) rfl]; simp only [byt4, List.foldr]; omega
theorem rd_back8 {f : Nat → Nat} {a x : Nat} (hx : x < 18446744073709551616) : rdB (ups f a (byt8 x)) a 8 = x := by
  rw [rd_back (n := 8) rfl]; simp only [byt8, List.foldr]; omega
theorem rd_skip {f : Nat → Nat} {a A k : Nat} {vs : List Nat} (hk : vs.length = k) : ∀ (n : Nat) (h : A + n ≤ a ∨ a + k ≤ A) {v : Nat}, rdB f A n = v →
    rdB (ups f a vs) A n = v := by
  intro n
  induction n generalizing A with
  | zero => intro _ v hv; exact hv
  | succ n ih =>
    intro h v hv
    show ups f a vs A + 256 * rdB (ups f a vs) (A+1) n = v
    rw [ups_out (f := f) hk (by omega) rfl, ih (by omega) rfl]; exact hv
theorem ub_rd {f : Nat → Nat} (hf : ∀ a, f a < 256) : ∀ (n a : Nat), rdB f a n < 256 ^ n
  | 0, _ => by simp only [rdB, Nat.pow_zero]; decide
  | n+1, a => by
    have h1 := hf a; have h2 := ub_rd hf n (a+1)
    simp only [rdB]; rw [Nat.pow_succ]; omega
theorem ub_read {f : Nat → Nat} (hf : ∀ a, f a < 256) {n a v B : Nat} (h : rdB f a n = v) (hB : 256 ^ n = B + 1) : v ≤ B :=
  Nat.le_of_lt_succ (Nat.lt_of_lt_of_eq (h ▸ ub_rd hf n a) hB)

/-! ### a byte of a constant table -/

def tabOk (rom : List (Nat × Nat × Nat)) (s tbl : Nat) : Nat → Bool
  | 0 => true
  | n+1 => (match romB rom (s + n) with | some b => Nat.beq b (tab tbl n) | none => false) && tabOk rom s tbl n
theorem at_tab {rom : List (Nat × Nat × Nat)} {f : Nat → Nat} (hd : ∀ a b, romB rom a = some b → f a = b) {s tbl : Nat} :
    ∀ {n : Nat}, tabOk rom s tbl n = true → ∀ {a i : Nat}, a = s + i → i < n → f a = tab tbl i
  | 0, _, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | n+1, hk, a, i, ha, hi => by
    simp only [tabOk, Bool.and_eq_true] at hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
    · exact at_tab hd hk.2 ha h
    · subst ha
      have := hk.1
      split at this
      · rename_i b hb; rw [hd _ _ hb]; exact Nat.eq_of_beq_eq_true this
      · cases this

end Wasm2Lean.Contract.Lp
