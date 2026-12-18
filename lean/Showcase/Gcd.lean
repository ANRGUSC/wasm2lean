/-
  A property proof on top of a lifted summary.

  `Showcase/GcdO2.lean` is the unmodified output of wasm2lean for
  `bench/src/c/gcd_lcm.c` compiled by `clang -O2` to WebAssembly.  From its
  kernel-checked equations we prove that the compiled `gcd` returns the
  mathematical gcd, never traps, and leaves memory and globals unchanged,
  whenever it is given more fuel than `b + 1`.
-/
import Showcase.GcdO2
open Wasm2Lean
namespace GcdO2

/-- The loop of the compiled function (node `f0.n2`). -/
theorem loop_correct {σ : Type} (host : Host σ) (fuel : Nat) (mem : Mem) (w : World σ) (g0 g1 : BitVec 32) :
    ∀ (lf : Nat) (l0 l1 l2 : BitVec 32), l1 ≠ 0#32 → l1.toNat < lf →
      f0.n2 host fuel lf mem w g0 g1 l0 l1 l2 =
        .ok [.i32 (BitVec.ofNat 32 (Nat.gcd l0.toNat l1.toNat))] ⟨mem, [.i32 g0, .i32 g1], w⟩ := by
  intro lf
  induction lf with
  | zero => intro l0 l1 l2 _ h; exact absurd h (Nat.not_lt_zero _)
  | succ lf ih =>
    intro l0 l1 l2 hne hlt
    have hz : I32.isZero l1 = false := (I32.isZero_false_iff l1).2 hne
    have hpos : 0 < l1.toNat := by
      rcases Nat.eq_zero_or_pos l1.toNat with h | h
      · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h)) hne
      · exact h
    have hr : (l0 % l1).toNat = l0.toNat % l1.toNat := BitVec.toNat_umod
    rw [f0.n2.eq_succ, hz, Bool.cond_false]
    by_cases h0 : l0 % l1 = 0#32
    · rw [(I32.isZero_true_iff _).2 h0, Bool.cond_true, f0.n3.eq]
      have hmod : l0.toNat % l1.toNat = 0 := by rw [← hr, h0]; rfl
      have hg : Nat.gcd l0.toNat l1.toNat = l1.toNat := by
        rw [Nat.gcd_comm, Nat.gcd_rec, hmod, Nat.gcd_zero_left]
      rw [hg]; simp
    · rw [(I32.isZero_false_iff _).2 h0, Bool.cond_false]
      rw [ih l1 (l0 % l1) l1 h0 (by rw [hr]; have := Nat.mod_lt l0.toNat hpos; omega)]
      have hg : Nat.gcd l1.toNat (l0 % l1).toNat = Nat.gcd l0.toNat l1.toNat := by
        rw [hr, Nat.gcd_comm l0.toNat, Nat.gcd_rec l1.toNat l0.toNat, Nat.gcd_comm]
      rw [hg]

/-- **Compiled `gcd` is correct.**  `f0` is wasm function 0 (`gcd`) of the module whose
    bytes are `GcdO2.bytes`; see `GcdO2.decode_eq`. -/
theorem gcd_correct {σ : Type} (host : Host σ) (fuel : Nat) (mem : Mem) (w : World σ) (g0 g1 a b : BitVec 32)
    (hfuel : b.toNat + 1 < fuel) :
    f0 host fuel mem w g0 g1 a b =
      .ok [.i32 (BitVec.ofNat 32 (Nat.gcd a.toNat b.toNat))] ⟨mem, [.i32 g0, .i32 g1], w⟩ := by
  obtain ⟨n, rfl⟩ : ∃ n, fuel = n + 1 := ⟨fuel - 1, by omega⟩
  rw [f0.eq_succ, f0.n0.eq]
  by_cases hb : b = 0#32
  · subst hb
    rw [(I32.isZero_true_iff _).2 rfl, Bool.cond_true]
    simp
  · rw [(I32.isZero_false_iff _).2 hb, Bool.cond_false, f0.n1.eq,
        loop_correct host n mem w g0 g1 n a b 0#32 hb (by omega)]

#print axioms gcd_correct

end GcdO2
