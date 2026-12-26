/-
  Wasm2Lean.Contract.Norm — the operators of symbolic values as arithmetic on numbers, for the
  proof obligations at the leaves; and small lemmas that the driver uses.
-/
import Wasm2Lean.Contract.Glue
set_option linter.deprecated false
set_option linter.unusedVariables false
namespace Wasm2Lean.Contract
open T

/-- `n` as a signed 32-bit / 64-bit number -/
def sg32 (n : Nat) : Int := if n < 2147483648 then (n : Int) else (n : Int) - 4294967296
def sg64 (n : Nat) : Int := if n < 9223372036854775808 then (n : Int) else (n : Int) - 18446744073709551616

theorem toInt32 (a : Nat) : (BitVec.ofNat 32 a).toInt = sg32 (a % 4294967296) := by
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat]; unfold sg32
  have : a % 2 ^ 32 = a % 4294967296 := rfl
  rw [this]; split <;> split <;> omega
theorem toInt64 (a : Nat) : (BitVec.ofNat 64 a).toInt = sg64 (a % 18446744073709551616) := by
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat]; unfold sg64
  have : a % 2 ^ 64 = a % 18446744073709551616 := rfl
  rw [this]; split <;> split <;> omega

theorem b2n_ne (b : Bool) : (b2n b ≠ 0) = (b = true) := by cases b <;> simp [b2n]
theorem b2n_ne' (b : Bool) : (¬ b2n b = 0) = (b = true) := by cases b <;> simp [b2n]
theorem b2n_eq (b : Bool) : (b2n b = 0) = (b = false) := by cases b <;> simp [b2n]
theorem b2n_ite (p : Prop) [Decidable p] : b2n (decide p) = if p then 1 else 0 := by by_cases h : p <;> simp [h, b2n]
theorem b2n_not_ite (p : Prop) [Decidable p] : b2n (!decide p) = if p then 0 else 1 := by by_cases h : p <;> simp [h, b2n]

section
variable (a b : Nat)
theorem r32_eq : I32.rel .eq (.ofNat 32 a) (.ofNat 32 b) = decide (a % 4294967296 = b % 4294967296) := by
  simp only [I32.rel, BEq.beq, ← BitVec.toNat_inj, BitVec.toNat_ofNat]
theorem r32_ne : I32.rel .ne (.ofNat 32 a) (.ofNat 32 b) = !decide (a % 4294967296 = b % 4294967296) := by
  simp only [I32.rel, bne, BEq.beq, ← BitVec.toNat_inj, BitVec.toNat_ofNat]
theorem r32_ltU : I32.rel .ltU (.ofNat 32 a) (.ofNat 32 b) = decide (a % 4294967296 < b % 4294967296) := by
  simp only [I32.rel, BitVec.ult, BitVec.toNat_ofNat]
theorem r32_gtU : I32.rel .gtU (.ofNat 32 a) (.ofNat 32 b) = decide (b % 4294967296 < a % 4294967296) := by
  simp only [I32.rel, BitVec.ult, BitVec.toNat_ofNat]
theorem r32_leU : I32.rel .leU (.ofNat 32 a) (.ofNat 32 b) = decide (a % 4294967296 ≤ b % 4294967296) := by
  simp only [I32.rel, BitVec.ule, BitVec.toNat_ofNat]
theorem r32_geU : I32.rel .geU (.ofNat 32 a) (.ofNat 32 b) = decide (b % 4294967296 ≤ a % 4294967296) := by
  simp only [I32.rel, BitVec.ule, BitVec.toNat_ofNat]
theorem r32_ltS : I32.rel .ltS (.ofNat 32 a) (.ofNat 32 b) = decide (sg32 (a % 4294967296) < sg32 (b % 4294967296)) := by
  simp only [I32.rel, BitVec.slt, toInt32]
theorem r32_gtS : I32.rel .gtS (.ofNat 32 a) (.ofNat 32 b) = decide (sg32 (b % 4294967296) < sg32 (a % 4294967296)) := by
  simp only [I32.rel, BitVec.slt, toInt32]
theorem r32_leS : I32.rel .leS (.ofNat 32 a) (.ofNat 32 b) = decide (sg32 (a % 4294967296) ≤ sg32 (b % 4294967296)) := by
  simp only [I32.rel, BitVec.sle, toInt32]
theorem r32_geS : I32.rel .geS (.ofNat 32 a) (.ofNat 32 b) = decide (sg32 (b % 4294967296) ≤ sg32 (a % 4294967296)) := by
  simp only [I32.rel, BitVec.sle, toInt32]
theorem r64_eq : I64.rel .eq (.ofNat 64 a) (.ofNat 64 b) = decide (a % 18446744073709551616 = b % 18446744073709551616) := by
  simp only [I64.rel, BEq.beq, ← BitVec.toNat_inj, BitVec.toNat_ofNat]
theorem r64_ne : I64.rel .ne (.ofNat 64 a) (.ofNat 64 b) = !decide (a % 18446744073709551616 = b % 18446744073709551616) := by
  simp only [I64.rel, bne, BEq.beq, ← BitVec.toNat_inj, BitVec.toNat_ofNat]
theorem r64_ltU : I64.rel .ltU (.ofNat 64 a) (.ofNat 64 b) = decide (a % 18446744073709551616 < b % 18446744073709551616) := by
  simp only [I64.rel, BitVec.ult, BitVec.toNat_ofNat]
theorem r64_gtU : I64.rel .gtU (.ofNat 64 a) (.ofNat 64 b) = decide (b % 18446744073709551616 < a % 18446744073709551616) := by
  simp only [I64.rel, BitVec.ult, BitVec.toNat_ofNat]
theorem r64_leU : I64.rel .leU (.ofNat 64 a) (.ofNat 64 b) = decide (a % 18446744073709551616 ≤ b % 18446744073709551616) := by
  simp only [I64.rel, BitVec.ule, BitVec.toNat_ofNat]
theorem r64_geU : I64.rel .geU (.ofNat 64 a) (.ofNat 64 b) = decide (b % 18446744073709551616 ≤ a % 18446744073709551616) := by
  simp only [I64.rel, BitVec.ule, BitVec.toNat_ofNat]
theorem r64_ltS : I64.rel .ltS (.ofNat 64 a) (.ofNat 64 b) = decide (sg64 (a % 18446744073709551616) < sg64 (b % 18446744073709551616)) := by
  simp only [I64.rel, BitVec.slt, toInt64]
theorem r64_gtS : I64.rel .gtS (.ofNat 64 a) (.ofNat 64 b) = decide (sg64 (b % 18446744073709551616) < sg64 (a % 18446744073709551616)) := by
  simp only [I64.rel, BitVec.slt, toInt64]
theorem r64_leS : I64.rel .leS (.ofNat 64 a) (.ofNat 64 b) = decide (sg64 (a % 18446744073709551616) ≤ sg64 (b % 18446744073709551616)) := by
  simp only [I64.rel, BitVec.sle, toInt64]
theorem r64_geS : I64.rel .geS (.ofNat 64 a) (.ofNat 64 b) = decide (sg64 (b % 18446744073709551616) ≤ sg64 (a % 18446744073709551616)) := by
  simp only [I64.rel, BitVec.sle, toInt64]

theorem b32_add : (bin32 .add (.ofNat 32 a) (.ofNat 32 b)).toNat = (a + b) % 4294967296 := sem_add false a b
theorem b64_add : (bin64 .add (.ofNat 64 a) (.ofNat 64 b)).toNat = (a + b) % 18446744073709551616 := sem_add true a b
theorem b32_sub : (bin32 .sub (.ofNat 32 a) (.ofNat 32 b)).toNat = (a + (4294967296 - b % 4294967296)) % 4294967296 := by
  simp only [bin32, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
theorem b64_sub : (bin64 .sub (.ofNat 64 a) (.ofNat 64 b)).toNat = (a + (18446744073709551616 - b % 18446744073709551616)) % 18446744073709551616 := by
  simp only [bin64, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
theorem b32_mul : (bin32 .mul (.ofNat 32 a) (.ofNat 32 b)).toNat = (a * b) % 4294967296 := by
  simp only [bin32, BitVec.toNat_mul, BitVec.toNat_ofNat, ← Nat.mul_mod]
theorem b64_mul : (bin64 .mul (.ofNat 64 a) (.ofNat 64 b)).toNat = (a * b) % 18446744073709551616 := by
  simp only [bin64, BitVec.toNat_mul, BitVec.toNat_ofNat, ← Nat.mul_mod]
theorem b32_divU : (bin32 .divU (.ofNat 32 a) (.ofNat 32 b)).toNat = a % 4294967296 / (b % 4294967296) := by
  simp only [bin32, BitVec.toNat_udiv, BitVec.toNat_ofNat]
theorem b64_divU : (bin64 .divU (.ofNat 64 a) (.ofNat 64 b)).toNat = a % 18446744073709551616 / (b % 18446744073709551616) := by
  simp only [bin64, BitVec.toNat_udiv, BitVec.toNat_ofNat]
theorem b32_remU : (bin32 .remU (.ofNat 32 a) (.ofNat 32 b)).toNat = a % 4294967296 % (b % 4294967296) := by
  simp only [bin32, BitVec.toNat_umod, BitVec.toNat_ofNat]
theorem b64_remU : (bin64 .remU (.ofNat 64 a) (.ofNat 64 b)).toNat = a % 18446744073709551616 % (b % 18446744073709551616) := by
  simp only [bin64, BitVec.toNat_umod, BitVec.toNat_ofNat]
theorem b32_shl : (bin32 .shl (.ofNat 32 a) (.ofNat 32 b)).toNat = a * 2 ^ (b % 4294967296 % 32) % 4294967296 := by
  simp only [bin32, shl32_toNat, BitVec.toNat_ofNat]
  show a % 4294967296 * _ % 4294967296 = _
  rw [Nat.mod_mul_mod]
theorem b64_shl : (bin64 .shl (.ofNat 64 a) (.ofNat 64 b)).toNat = a * 2 ^ (b % 18446744073709551616 % 64) % 18446744073709551616 := by
  simp only [bin64, shl64_toNat, BitVec.toNat_ofNat]
  show a % 18446744073709551616 * _ % 18446744073709551616 = _
  rw [Nat.mod_mul_mod]
theorem b32_shrU : (bin32 .shrU (.ofNat 32 a) (.ofNat 32 b)).toNat = a % 4294967296 / 2 ^ (b % 4294967296 % 32) := by
  simp only [bin32, shrU32_toNat, BitVec.toNat_ofNat]
theorem b64_shrU : (bin64 .shrU (.ofNat 64 a) (.ofNat 64 b)).toNat = a % 18446744073709551616 / 2 ^ (b % 18446744073709551616 % 64) := by
  simp only [bin64, shrU64_toNat, BitVec.toNat_ofNat]
theorem b32_and : (bin32 .and (.ofNat 32 a) (.ofNat 32 b)).toNat = (a % 4294967296) &&& (b % 4294967296) := by
  simp only [bin32, BitVec.toNat_and, BitVec.toNat_ofNat]
theorem b64_and : (bin64 .and (.ofNat 64 a) (.ofNat 64 b)).toNat = (a % 18446744073709551616) &&& (b % 18446744073709551616) := by
  simp only [bin64, BitVec.toNat_and, BitVec.toNat_ofNat]
theorem b32_or : (bin32 .or (.ofNat 32 a) (.ofNat 32 b)).toNat = (a % 4294967296) ||| (b % 4294967296) := by
  simp only [bin32, BitVec.toNat_or, BitVec.toNat_ofNat]
theorem b64_or : (bin64 .or (.ofNat 64 a) (.ofNat 64 b)).toNat = (a % 18446744073709551616) ||| (b % 18446744073709551616) := by
  simp only [bin64, BitVec.toNat_or, BitVec.toNat_ofNat]
theorem b32_xor : (bin32 .xor (.ofNat 32 a) (.ofNat 32 b)).toNat = (a % 4294967296) ^^^ (b % 4294967296) := by
  simp only [bin32, BitVec.toNat_xor, BitVec.toNat_ofNat]
theorem b64_xor : (bin64 .xor (.ofNat 64 a) (.ofNat 64 b)).toNat = (a % 18446744073709551616) ^^^ (b % 18446744073709551616) := by
  simp only [bin64, BitVec.toNat_xor, BitVec.toNat_ofNat]
end

theorem byte_eq (a : Nat) (b : BitVec 8) : (BitVec.ofNat 8 a = b) = (a % 256 = b.toNat) := by
  rw [← BitVec.toNat_inj, BitVec.toNat_ofNat]
theorem byte_eq' (a : Nat) (b : BitVec 8) : (b = BitVec.ofNat 8 a) = (b.toNat = a % 256) := by
  rw [← BitVec.toNat_inj, BitVec.toNat_ofNat]

theorem msk1 (x : Nat) : x &&& 1 = x % 2 := Nat.and_two_pow_sub_one_eq_mod x 1
theorem msk2 (x : Nat) : x &&& 3 = x % 4 := Nat.and_two_pow_sub_one_eq_mod x 2
theorem msk3 (x : Nat) : x &&& 7 = x % 8 := Nat.and_two_pow_sub_one_eq_mod x 3
theorem msk4 (x : Nat) : x &&& 15 = x % 16 := Nat.and_two_pow_sub_one_eq_mod x 4
theorem msk5 (x : Nat) : x &&& 31 = x % 32 := Nat.and_two_pow_sub_one_eq_mod x 5
theorem msk6 (x : Nat) : x &&& 63 = x % 64 := Nat.and_two_pow_sub_one_eq_mod x 6
theorem msk7 (x : Nat) : x &&& 127 = x % 128 := Nat.and_two_pow_sub_one_eq_mod x 7
theorem msk8 (x : Nat) : x &&& 255 = x % 256 := Nat.and_two_pow_sub_one_eq_mod x 8
theorem msk9 (x : Nat) : x &&& 511 = x % 512 := Nat.and_two_pow_sub_one_eq_mod x 9
theorem msk10 (x : Nat) : x &&& 1023 = x % 1024 := Nat.and_two_pow_sub_one_eq_mod x 10
theorem msk11 (x : Nat) : x &&& 2047 = x % 2048 := Nat.and_two_pow_sub_one_eq_mod x 11
theorem msk12 (x : Nat) : x &&& 4095 = x % 4096 := Nat.and_two_pow_sub_one_eq_mod x 12
theorem msk13 (x : Nat) : x &&& 8191 = x % 8192 := Nat.and_two_pow_sub_one_eq_mod x 13
theorem msk14 (x : Nat) : x &&& 16383 = x % 16384 := Nat.and_two_pow_sub_one_eq_mod x 14
theorem msk15 (x : Nat) : x &&& 32767 = x % 32768 := Nat.and_two_pow_sub_one_eq_mod x 15
theorem msk16 (x : Nat) : x &&& 65535 = x % 65536 := Nat.and_two_pow_sub_one_eq_mod x 16
theorem msk17 (x : Nat) : x &&& 131071 = x % 131072 := Nat.and_two_pow_sub_one_eq_mod x 17
theorem msk18 (x : Nat) : x &&& 262143 = x % 262144 := Nat.and_two_pow_sub_one_eq_mod x 18
theorem msk19 (x : Nat) : x &&& 524287 = x % 524288 := Nat.and_two_pow_sub_one_eq_mod x 19
theorem msk20 (x : Nat) : x &&& 1048575 = x % 1048576 := Nat.and_two_pow_sub_one_eq_mod x 20
theorem msk21 (x : Nat) : x &&& 2097151 = x % 2097152 := Nat.and_two_pow_sub_one_eq_mod x 21
theorem msk22 (x : Nat) : x &&& 4194303 = x % 4194304 := Nat.and_two_pow_sub_one_eq_mod x 22
theorem msk23 (x : Nat) : x &&& 8388607 = x % 8388608 := Nat.and_two_pow_sub_one_eq_mod x 23
theorem msk24 (x : Nat) : x &&& 16777215 = x % 16777216 := Nat.and_two_pow_sub_one_eq_mod x 24
theorem msk25 (x : Nat) : x &&& 33554431 = x % 33554432 := Nat.and_two_pow_sub_one_eq_mod x 25
theorem msk26 (x : Nat) : x &&& 67108863 = x % 67108864 := Nat.and_two_pow_sub_one_eq_mod x 26
theorem msk27 (x : Nat) : x &&& 134217727 = x % 134217728 := Nat.and_two_pow_sub_one_eq_mod x 27
theorem msk28 (x : Nat) : x &&& 268435455 = x % 268435456 := Nat.and_two_pow_sub_one_eq_mod x 28
theorem msk29 (x : Nat) : x &&& 536870911 = x % 536870912 := Nat.and_two_pow_sub_one_eq_mod x 29
theorem msk30 (x : Nat) : x &&& 1073741823 = x % 1073741824 := Nat.and_two_pow_sub_one_eq_mod x 30
theorem msk31 (x : Nat) : x &&& 2147483647 = x % 2147483648 := Nat.and_two_pow_sub_one_eq_mod x 31
theorem msk32 (x : Nat) : x &&& 4294967295 = x % 4294967296 := Nat.and_two_pow_sub_one_eq_mod x 32

/-! ### for the driver -/

/-- evaluating this brings the whole spine of a list to light in one step -/
def rev2 {α : Type} : List α → List α → List α
  | [], acc => acc
  | x :: r, acc => rev2 r (x :: acc)

theorem bv_eq {w : Nat} {x y : BitVec w} (h : x.toNat = y.toNat) : x = y := BitVec.eq_of_toNat_eq h


theorem cons_eq {α : Type} {x y : α} {r q : List α} (h : x = y) (h' : r = q) : x :: r = y :: q := by rw [h, h']


/-- comparison of trees by evaluation -/
def sames : List T → List T → Bool
  | [], [] => true
  | a :: r, b :: q => T.same a b && sames r q
  | _, _ => false
def samess : List (List T) → List (List T) → Bool
  | [], [] => true
  | a :: r, b :: q => sames a b && samess r q
  | _, _ => false
def sameN : List Nat → List Nat → Bool
  | [], [] => true
  | a :: r, b :: q => Nat.beq a b && sameN r q
  | _, _ => false
theorem sames_eq : ∀ {a b : List T}, sames a b = true → a = b
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [sames] at h
  | _ :: _, [], h => by simp [sames] at h
  | _ :: _, _ :: _, h => by simp only [sames, Bool.and_eq_true] at h; rw [T.same_eq h.1, sames_eq h.2]
theorem samess_eq : ∀ {a b : List (List T)}, samess a b = true → a = b
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [samess] at h
  | _ :: _, [], h => by simp [samess] at h
  | _ :: _, _ :: _, h => by simp only [samess, Bool.and_eq_true] at h; rw [sames_eq h.1, samess_eq h.2]
theorem sameN_eq : ∀ {a b : List Nat}, sameN a b = true → a = b
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [sameN] at h
  | _ :: _, [], h => by simp [sameN] at h
  | _ :: _, _ :: _, h => by simp only [sameN, Bool.and_eq_true] at h; rw [Nat.eq_of_beq_eq_true h.1, sameN_eq h.2]
def Tree.same : Tree Out → Tree Out → Bool
  | .done a, .done b => svSame a.res b.res && samess a.regs b.regs && svSame a.glo b.glo && sameN a.wr b.wr
  | .dead, .dead => true
  | .bad n t, .bad n' t' => Nat.beq n n' && T.same t t'
  | .br t l r, .br t' l' r' => T.same t t' && l.same l' && r.same r'
  | _, _ => false
theorem Tree.same_eq : ∀ {a b : Tree Out}, Tree.same a b = true → a = b
  | .done a, .done b, h => by
    obtain ⟨_, _, _, _⟩ := a
    obtain ⟨_, _, _, _⟩ := b
    simp only [Tree.same, Bool.and_eq_true] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    have h1 := svSame_eq h1; have h2 := samess_eq h2; have h3 := svSame_eq h3; have h4 := sameN_eq h4

    rw [h1, h2, h3, h4]
  | .dead, .dead, _ => rfl
  | .bad _ _, .bad _ _, h => by
    simp only [Tree.same, Bool.and_eq_true] at h
    rw [Nat.eq_of_beq_eq_true h.1, T.same_eq h.2]
  | .br _ _ _, .br _ _ _, h => by
    simp only [Tree.same, Bool.and_eq_true] at h
    rw [T.same_eq h.1.1, Tree.same_eq h.1.2, Tree.same_eq h.2]
  | .done _, .dead, h | .done _, .br _ _ _, h | .done _, .bad _ _, h | .dead, .done _, h | .dead, .br _ _ _, h | .dead, .bad _ _, h
  | .br _ _ _, .done _, h | .br _ _ _, .dead, h | .br _ _ _, .bad _ _, h | .bad _ _, .done _, h | .bad _ _, .dead, h
  | .bad _ _, .br _ _ _, h => by simp [Tree.same] at h

/-- kernel runs decide no branch by themselves -/
def noFeas : Nat → List (T × Bool) → T → Nat := fun _ _ _ => 3

def sub1 (own : List (Nat × Nat)) (r : Nat × Nat) : Bool := own.any fun q => Nat.ble q.1 r.1 && Nat.ble r.2 q.2
theorem Res.mono {m f hb A own own' pk ret post xs rs} (h : own.all (sub1 own') = true) (H : Res m f hb A own pk ret post xs rs) :
    Res m f hb A own' pk ret post xs rs := by
  intro σ host st ps h1 h2 h3
  obtain ⟨F, vs, st', r, rs', a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := H σ host st ps h1 h2 h3
  refine ⟨F, vs, st', r, rs', a1, a2, a3, a4, a5, a6, a7, a8, a9, fun a g1 g2 => a10 a g1 fun q hq => ?_⟩
  have := List.all_eq_true.mp h q hq
  simp only [sub1, List.any_eq_true, Bool.and_eq_true] at this
  obtain ⟨q', hq', l1, l2⟩ := this
  have l1 := Nat.le_of_ble_eq_true l1
  have l2 := Nat.le_of_ble_eq_true l2
  have := g2 q' hq'
  omega

theorem fix_nil {xs gs} : ∀ p ∈ ([] : List (Nat × Nat)), rhoF xs gs p.1 = some p.2 := fun _ h => by cases h
theorem fix_cons {xs gs i x r} (h : rhoF xs gs i = some x) (hr : ∀ p ∈ r, rhoF xs gs p.1 = some p.2) :
    ∀ p ∈ (i, x) :: r, rhoF xs gs p.1 = some p.2 := fun p hp => by
  cases hp with | head => exact h | tail _ hp => exact hr p hp

theorem typed_nil {xs} (h : Typed [] xs) : xs = [] := by cases xs with | nil => rfl | cons _ _ => exact h.elim
theorem typed_reg {r xs} (h : Typed (.reg :: r) xs) : Typed r xs := by cases xs <;> exact h
theorem typed_cons {w s r xs} (h : Typed (.sc w s :: r) xs) : ∃ x xs', xs = x :: xs' ∧ x.toNat < 2 ^ w ∧ Typed r xs' := by
  cases xs with | nil => exact h.elim | cons x xs => exact ⟨x, xs, rfl, h.1, h.2⟩

/-- split a bounded number into its values, from the top -/
theorem le_step {P : Prop} {v n : Nat} (h : v ≤ n + 1) (h1 : v = n + 1 → P) (h2 : v ≤ n → P) : P := by
  rcases Nat.lt_or_ge n v with h' | h'
  · exact h1 (by omega)
  · exact h2 h'
theorem le_zero {P : Prop} {v : Nat} (h : v ≤ 0) (h1 : v = 0 → P) : P := h1 (Nat.le_zero.mp h)
theorem bv_of_nat {w : Nat} {x : BitVec w} {n : Nat} (h : x.toNat = n) : x = BitVec.ofNat w n := by
  rw [← h]; exact (ofNat_self x).symm

/-! facts about every byte of a region -/
theorem mem_ofF (b : Nat → BitVec 8) : ∀ n j i, i < n → b (j + i) ∈ ofF b n j
  | n+1, j, 0, _ => List.mem_cons_self ..
  | n+1, j, i+1, h => List.mem_cons_of_mem _ (by
      have := mem_ofF b n (Nat.add j 1) i (by omega)
      rwa [show Nat.add j 1 + i = j + (i+1) by show j + 1 + i = _; omega] at this)
theorem all_ofF {b : Nat → BitVec 8} {n : Nat} {P : BitVec 8 → Prop} (h : ∀ x, x ∈ ofF b n 0 → P x) : ∀ i, i < n → P (b i) :=
  fun i hi => h _ (by have := mem_ofF b n 0 i hi; rwa [Nat.zero_add] at this)
theorem all_ofF' {b : Nat → BitVec 8} {n : Nat} {t : Bs} {P : BitVec 8 → Prop} (h : ∀ x, x ∈ ofF b n 0 ++ t → P x) : ∀ i, i < n → P (b i) :=
  all_ofF fun x hx => h x (List.mem_append_left _ hx)
/-- the first zero of a region of known length -/
theorem idx_ofF {b : Nat → BitVec 8} {a : BitVec 8} : ∀ {n j k : Nat}, List.idxOf a (ofF b n j) = k → ∀ i, i < k → b (j + i) ≠ a
  | 0, j, k, h, i, hi => by simp [ofF] at h; omega
  | n+1, j, k, h, i, hi => by
    simp only [ofF, List.idxOf_cons] at h
    by_cases e : b j = a
    · simp [e] at h; omega
    · have e' : (b j == a) = false := by simpa using e
      simp only [e', Bool.false_eq_true, if_false] at h
      cases i with
      | zero => simpa using e
      | succ i =>
        have := idx_ofF (j := Nat.add j 1) (k := k - 1) (by rw [← h]; rfl) i (by omega)
        rwa [show Nat.add j 1 + i = j + (i+1) by show j + 1 + i = _; omega] at this
theorem idx_ofF0 {b : Nat → BitVec 8} {a : BitVec 8} {n k : Nat} (h : List.idxOf a (ofF b n 0) = k) : ∀ i, i < k → b i ≠ a := fun i hi => by
  have := idx_ofF h i hi; rwa [Nat.zero_add] at this
theorem idx_ofF1 {b : Nat → BitVec 8} {a : BitVec 8} {n k : Nat} (h : List.idxOf a (ofF b n 0) = k) (hk : k < n) : b k = a := by
  subst h
  have hl : List.idxOf a (ofF b n 0) < (ofF b n 0).length := by rw [length_ofF]; exact hk
  have h1 := List.getElem_idxOf hl
  have h2 := getElem_ofF b n 0 _ hk
  rw [List.getElem?_eq_getElem hl, h1, Nat.zero_add] at h2
  exact (Option.some.inj h2).symm

end Wasm2Lean.Contract
