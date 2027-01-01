theorem carry_eq {x y a c M : Nat} (hx : x < M) (hy : y < M) (ha : a = (x + y) % M) (hc : c = if a < x then 1 else 0) : x + y = a + M * c := by
  have hd := Nat.div_add_mod (x + y) M
  subst ha
  have : (x+y)/M < 2 := Nat.div_lt_of_lt_mul (by omega)
  have h2 : (x+y)/M = 0 ∨ (x+y)/M = 1 := by omega
  rcases h2 with h | h
  · rw [h] at hd; rw [hc, if_neg (by omega)]; omega
  · rw [h] at hd; rw [hc, if_pos (by omega)]; omega
set_option maxHeartbeats 4000000
-- X, C inputs of the round
theorem lohi (X C x0 x1 p00 p10 p01 s c1 d sh lo c2 h1 o h2 h3 y c3 cc : Nat)
  (hX : X ≤ 18446744073709551615) (hC : C ≤ 18446744073709551615)
  (e0 : x0 = X % 4294967296) (e1 : x1 = X / 4294967296)
  (e2 : p00 = 1099912243 * x0) (e3 : p10 = 4283311325 * x0) (e4 : p01 = 1099912243 * x1)
  (e5 : s = (p10 + p01) % 18446744073709551616) (e6 : p10 + p01 = s + 18446744073709551616 * c1)
  (e7 : sh = s * 4294967296 % 18446744073709551616)
  (e8 : lo = (p00 + sh) % 18446744073709551616) (e9 : p00 + sh = lo + 18446744073709551616 * c2)
  (e10 : h1 = 4283311325 * x1) (ed : d = s / 4294967296) (eo : o = 4294967296 * c1 + d)
  (e11 : h2 = h1 + o) (e12 : h3 = h2 + c2)
  (e13 : y = (lo + C) % 18446744073709551616) (e14 : lo + C = y + 18446744073709551616 * c3) (e15 : cc = h3 + c3) :
  (18396682060561339443 * X + C) % 18446744073709551616 = y ∧ (18396682060561339443 * X + C) / 18446744073709551616 = cc := by
  constructor
  · omega
  · omega
