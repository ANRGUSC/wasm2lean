/-
  Wasm2Lean.Contract.Ops — smart constructors for the instructions, with their correctness.
  `l` says whether the operands are 64 bits (`true`) or 32 bits (`false`) wide.
-/
import Wasm2Lean.Contract.Term
namespace Wasm2Lean.Contract
namespace T

@[reducible] def W (l : Bool) : Nat := bif l then 64 else 32
@[reducible] def B (l : Bool) : Nat := bif l then 8 else 4
/-- `2 ^ W l` -/
def M (l : Bool) : Nat := bif l then 0x10000000000000000 else 0x100000000
theorem M_eq (l : Bool) : M l = 2 ^ W l := by cases l <;> rfl
theorem M_eqB (l : Bool) : M l = 256 ^ B l := by cases l <;> rfl
theorem M_pos (l : Bool) : 0 < M l := by cases l <;> decide

/-- the instruction on numbers -/
def sem (l : Bool) (op : IBinOp) (x y : Nat) : Nat :=
  match l with
  | false => (bin32 op (.ofNat 32 x) (.ofNat 32 y)).toNat
  | true => (bin64 op (.ofNat 64 x) (.ofNat 64 y)).toNat
def srel (l : Bool) (op : IRelOp) (x y : Nat) : Bool :=
  match l with
  | false => I32.rel op (.ofNat 32 x) (.ofNat 32 y)
  | true => I64.rel op (.ofNat 64 x) (.ofNat 64 y)

def nd (l : Bool) (op : IBinOp) (a b : T) : T :=
  match l with | false => o32 op a b | true => o64 op a b
def ndr (l : Bool) (op : IRelOp) (a b : T) : T :=
  match l with | false => r32 op a b | true => r64 op a b
theorem ev_nd (ρ l op a b) : ev ρ (nd l op a b) = sem l op (ev ρ a) (ev ρ b) := by cases l <;> rfl
theorem ev_ndr (ρ l op a b) : ev ρ (ndr l op a b) = b2n (srel l op (ev ρ a) (ev ρ b)) := by cases l <;> rfl

theorem sem_lt (l op x y) : sem l op x y < M l := by cases l <;> exact BitVec.isLt _

theorem sem_add (l x y) : sem l .add x y = (x + y) % M l := by
  cases l <;> simp only [sem, bin32, bin64, BitVec.toNat_add, BitVec.toNat_ofNat, M, Bool.cond_true, Bool.cond_false] <;> omega
theorem sem_sub {l x y} (h : y < M l) : sem l .sub x y = (x + (M l - y)) % M l := by
  cases l <;> simp only [M, Bool.cond_true, Bool.cond_false] at h <;>
    simp only [sem, bin32, bin64, BitVec.toNat_sub, BitVec.toNat_ofNat, M, Bool.cond_true, Bool.cond_false] <;> omega
theorem sem_and {l x y} (hx : x < M l) (hy : y < M l) : sem l .and x y = x &&& y := by
  cases l <;> simp only [M, Bool.cond_true, Bool.cond_false] at hx hy <;>
    simp only [sem, bin32, bin64, BitVec.toNat_and, BitVec.toNat_ofNat] <;>
    rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]
theorem sem_or {l x y} (hx : x < M l) (hy : y < M l) : sem l .or x y = x ||| y := by
  cases l <;> simp only [M, Bool.cond_true, Bool.cond_false] at hx hy <;>
    simp only [sem, bin32, bin64, BitVec.toNat_or, BitVec.toNat_ofNat] <;>
    rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]
theorem sem_xor {l x y} (hx : x < M l) (hy : y < M l) : sem l .xor x y = x ^^^ y := by
  cases l <;> simp only [M, Bool.cond_true, Bool.cond_false] at hx hy <;>
    simp only [sem, bin32, bin64, BitVec.toNat_xor, BitVec.toNat_ofNat] <;>
    rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]
theorem sem_shl {l x y} (hy : y < M l) : sem l .shl x y = x * 2 ^ (y % W l) % M l := by
  cases l <;> simp only [M, Bool.cond_true, Bool.cond_false] at hy <;>
    simp only [sem, bin32, bin64, shl32_toNat, shl64_toNat, BitVec.toNat_ofNat, W, M, Bool.cond_true, Bool.cond_false] <;>
    rw [Nat.mod_eq_of_lt (a := y) hy, Nat.mod_mul_mod]
theorem sem_shru {l x y} (hx : x < M l) (hy : y < M l) : sem l .shrU x y = x / 2 ^ (y % W l) := by
  cases l <;> simp only [M, Bool.cond_true, Bool.cond_false] at hx hy <;>
    simp only [sem, bin32, bin64, shrU32_toNat, shrU64_toNat, BitVec.toNat_ofNat, W, Bool.cond_true, Bool.cond_false] <;>
    rw [Nat.mod_eq_of_lt (a := y) hy, Nat.mod_eq_of_lt (a := x) hx]

/-! ### disjoint bytes -/

theorem or_byte {a b r s : Nat} (ha : a < 256) (hb : b < 256) :
    (a + 256 * r) ||| (b + 256 * s) = (a ||| b) + 256 * (r ||| s) := by
  apply Nat.eq_of_testBit_eq; intro i
  have h : ∀ x y, x < 256 → (x + 256 * y).testBit i = if i < 8 then x.testBit i else y.testBit (i - 8) := fun x y hx => by
    rw [Nat.add_comm]; exact Nat.testBit_two_pow_mul_add y (b := x) (i := 8) hx i
  have hab : a ||| b < 256 := Nat.or_lt_two_pow (n := 8) ha hb
  rw [Nat.testBit_or, h _ _ ha, h _ _ hb, h _ _ hab]
  split <;> simp only [Nat.testBit_or]
theorem and_byte {a b r s : Nat} (ha : a < 256) (hb : b < 256) :
    (a + 256 * r) &&& (b + 256 * s) = (a &&& b) + 256 * (r &&& s) := by
  apply Nat.eq_of_testBit_eq; intro i
  have h : ∀ x y, x < 256 → (x + 256 * y).testBit i = if i < 8 then x.testBit i else y.testBit (i - 8) := fun x y hx => by
    rw [Nat.add_comm]; exact Nat.testBit_two_pow_mul_add y (b := x) (i := 8) hx i
  have hab : a &&& b < 256 := Nat.lt_of_le_of_lt Nat.and_le_left ha
  rw [Nat.testBit_and, h _ _ ha, h _ _ hb, h _ _ hab]
  split <;> simp only [Nat.testBit_and]
theorem xor_byte {a b r s : Nat} (ha : a < 256) (hb : b < 256) :
    (a + 256 * r) ^^^ (b + 256 * s) = (a ^^^ b) + 256 * (r ^^^ s) := by
  apply Nat.eq_of_testBit_eq; intro i
  have h : ∀ x y, x < 256 → (x + 256 * y).testBit i = if i < 8 then x.testBit i else y.testBit (i - 8) := fun x y hx => by
    rw [Nat.add_comm]; exact Nat.testBit_two_pow_mul_add y (b := x) (i := 8) hx i
  have hab : a ^^^ b < 256 := Nat.xor_lt_two_pow (n := 8) ha hb
  rw [Nat.testBit_xor, h _ _ ha, h _ _ hb, h _ _ hab]
  split <;> simp only [Nat.testBit_xor]

def isZ : T → Bool
  | c 0 => true
  | _ => false
theorem isZ_eq {a : T} (h : isZ a = true) : a = c 0 := by
  unfold isZ at h; split at h <;> first | rfl | cases h

/-- merge two lists of bytes that are never both nonzero at one place -/
def disj : List T → List T → Option (List T)
  | x :: r, y :: s =>
    bif isZ x then (match disj r s with | some q => some (y :: q) | none => none)
    else bif isZ y then (match disj r s with | some q => some (x :: q) | none => none)
    else none
  | [], [] => some []
  | _, _ => none

theorem disj_ok {ρ : Nat → Nat} : ∀ {a b q : List T}, disj a b = some q → Bytes ρ a → Bytes ρ b →
    Bytes ρ q ∧ evs ρ q = evs ρ a + evs ρ b ∧ evs ρ q = (evs ρ a ||| evs ρ b) ∧ evs ρ q = (evs ρ a ^^^ evs ρ b)
  | [], [], q, h, _, _ => by
    simp only [disj, Option.some.injEq] at h; subst h; exact ⟨.nil, rfl, by simp [evs], by simp [evs]⟩
  | [], _ :: _, _, h, _, _ => by simp [disj] at h
  | _ :: _, [], _, h, _, _ => by simp [disj] at h
  | x :: r, y :: s, q, h, ha, hb => by
    have hx := ha x (List.mem_cons_self ..)
    have hy := hb y (List.mem_cons_self ..)
    have hr : Bytes ρ r := fun z hz => ha z (List.mem_cons_of_mem _ hz)
    have hs : Bytes ρ s := fun z hz => hb z (List.mem_cons_of_mem _ hz)
    simp only [disj] at h
    cases hzx : isZ x
    · cases hzy : isZ y
      · simp [hzx, hzy] at h
      · simp only [hzx, hzy, Bool.cond_true, Bool.cond_false] at h
        split at h
        · rename_i q' hq
          cases h
          obtain ⟨h0, h1, h2, h3⟩ := disj_ok hq hr hs
          have := isZ_eq hzy; subst this
          refine ⟨.cons hx h0, ?_, ?_, ?_⟩
          · simp only [evs, h1, ev]; omega
          · simp only [evs]; rw [or_byte hx hy, ← h2]; simp [ev]
          · simp only [evs]; rw [xor_byte hx hy, ← h3]; simp [ev]
        · cases h
    · simp only [hzx, Bool.cond_true] at h
      split at h
      · rename_i q' hq
        cases h
        obtain ⟨h0, h1, h2, h3⟩ := disj_ok hq hr hs
        have := isZ_eq hzx; subst this
        refine ⟨.cons hy h0, ?_, ?_, ?_⟩
        · simp only [evs, h1, ev]; omega
        · simp only [evs]; rw [or_byte hx hy, ← h2]; simp [ev]
        · simp only [evs]; rw [xor_byte hx hy, ← h3]; simp [ev]
      · cases h

/-- made of bytes -/
def isB : T → Bool
  | cat _ _ => true
  | t => Nat.ble (wd t) 8

def mrg (l : Bool) (a b : T) : Option T :=
  bif isB a && isB b then
    match disj (bys (B l) a) (bys (B l) b) with
    | some q => some (fuse q)
    | none => none
  else none

theorem evs_bys_of_lt {ρ l a} (h : ev ρ a < M l) : evs ρ (bys (B l) a) = ev ρ a := by
  rw [evs_bys, ← M_eqB, Nat.mod_eq_of_lt h]

theorem mrg_ok {ρ l a b t} (h : mrg l a b = some t) (ha : ev ρ a < M l) (hb : ev ρ b < M l) :
    ev ρ t = ev ρ a + ev ρ b ∧ ev ρ t = (ev ρ a ||| ev ρ b) ∧ ev ρ t = (ev ρ a ^^^ ev ρ b) := by
  unfold mrg at h
  cases hc : (isB a && isB b)
  · simp [hc] at h
  · simp only [hc, Bool.cond_true] at h
    split at h
    · rename_i q hq
      cases h
      have := disj_ok (ρ := ρ) hq (bytes_bys ρ _ _) (bytes_bys ρ _ _)
      rw [ev_fuse this.1]
      simpa only [evs_bys_of_lt ha, evs_bys_of_lt hb] using this.2
    · cases h

/-! ### addition and subtraction -/

/-- a term as base and constant -/
def base (l : Bool) (a : T) : T × Nat :=
  match l, a with
  | false, o32 .add a' (c z) => bif Nat.ble (wd a') 32 then (a', z) else (a, 0)
  | true, o64 .add a' (c z) => bif Nat.ble (wd a') 64 then (a', z) else (a, 0)
  | _, a => (a, 0)

theorem base_ok {ρ l a} (h : ev ρ a < M l) :
    ev ρ (base l a).1 < M l ∧ ev ρ a = (ev ρ (base l a).1 + (base l a).2) % M l := by
  have triv : ev ρ (a, 0).1 < M l ∧ ev ρ a = (ev ρ (a, 0).1 + (a, 0).2) % M l := ⟨h, by simp [Nat.mod_eq_of_lt h]⟩
  unfold base
  split
  · rename_i a' z
    cases hw : Nat.ble (wd a') 32
    · exact triv
    · refine ⟨ev_lt_of_wd (k := 32) (Nat.le_of_ble_eq_true hw), ?_⟩
      exact sem_add false _ _
  · rename_i a' z
    cases hw : Nat.ble (wd a') 64
    · exact triv
    · refine ⟨ev_lt_of_wd (k := 64) (Nat.le_of_ble_eq_true hw), ?_⟩
      exact sem_add true _ _
  · exact triv

def addc (l : Bool) (a : T) (y : Nat) : T :=
  match base l a with
  | (a', z) =>
    match Nat.mod (Nat.add z y) (M l) with
    | 0 => a'
    | s+1 => nd l .add a' (c (Nat.add s 1))

theorem ev_addc {ρ l a y} (h : ev ρ a < M l) : ev ρ (addc l a y) = (ev ρ a + y) % M l := by
  obtain ⟨h1, h2⟩ := base_ok h
  unfold addc
  generalize base l a = p at h1 h2
  obtain ⟨a', z⟩ := p
  simp only at h1 h2 ⊢
  have key : (ev ρ a + y) % M l = (ev ρ a' + (z + y) % M l) % M l := by
    rw [h2, Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  split
  · rename_i hs
    have hs : (z + y) % M l = 0 := hs
    rw [key, hs, Nat.add_zero, Nat.mod_eq_of_lt h1]
  · rename_i s hs
    have hs : (z + y) % M l = s + 1 := hs
    rw [ev_nd, sem_add, key, hs]; rfl

def mkAdd (l : Bool) (a b : T) : T :=
  match b with
  | c y => match a with
    | c x => c (Nat.mod (Nat.add x y) (M l))
    | a => addc l a y
  | b => match a with
    | c x => addc l b x
    | a => match mrg l a b with
      | some t => t
      | none => nd l .add a b

theorem ev_mkAdd {ρ l a b} (ha : ev ρ a < M l) (hb : ev ρ b < M l) :
    ev ρ (mkAdd l a b) = sem l .add (ev ρ a) (ev ρ b) := by
  rw [sem_add]; unfold mkAdd
  split
  · split
    · rfl
    · exact ev_addc ha
  · split
    · rw [ev_addc hb]; simp only [ev]; rw [Nat.add_comm]
    · split
      · rename_i t ht
        have h := (mrg_ok (ρ := ρ) ht ha hb)
        rw [Nat.mod_eq_of_lt, h.1]
        rw [← h.1, h.2.1]
        rw [M_eq] at *
        exact Nat.or_lt_two_pow ha hb
      · rw [ev_nd, sem_add]

def mkSub (l : Bool) (a b : T) : T :=
  match b with
  | c y => match a with
    | c x => c (Nat.mod (Nat.add x (Nat.sub (M l) (Nat.mod y (M l)))) (M l))
    | a => addc l a (Nat.sub (M l) (Nat.mod y (M l)))
  | b =>
    match base l a, base l b with
    | (a', x), (b', y) =>
      bif same a' b' then c (Nat.mod (Nat.add x (Nat.sub (M l) (Nat.mod y (M l)))) (M l)) else nd l .sub a b

theorem ev_mkSub {ρ l a b} (ha : ev ρ a < M l) (hb : ev ρ b < M l) :
    ev ρ (mkSub l a b) = sem l .sub (ev ρ a) (ev ρ b) := by
  unfold mkSub
  split
  · rename_i y
    simp only [ev] at hb
    show _ = sem l .sub (ev ρ a) y
    rw [sem_sub hb]
    have : Nat.mod y (M l) = y := Nat.mod_eq_of_lt hb
    split
    · rw [this]; rfl
    · rw [this, ev_addc ha]; rfl
  · obtain ⟨h1, h2⟩ := base_ok ha
    obtain ⟨h3, h4⟩ := base_ok hb
    generalize base l a = p at h1 h2
    generalize base l b = q at h3 h4
    obtain ⟨a', x⟩ := p
    obtain ⟨b', y⟩ := q
    simp only at h1 h2 h3 h4 ⊢
    cases hs : same a' b'
    · simp only [Bool.cond_false]; exact ev_nd ..
    · have := same_eq hs; subst this
      simp only [Bool.cond_true, ev]
      rw [sem_sub hb]
      show (x + (M l - y % M l)) % M l = _
      generalize hz : ev ρ a' = z at *
      have hM := M_pos l
      cases l <;> simp only [M, Bool.cond_true, Bool.cond_false] at * <;> omega

/-! ### bitwise operators -/

/-- and with a constant, byte by byte -/
def andB : List T → Nat → List T
  | [], _ => []
  | b :: r, m =>
    (match Nat.mod m 256 with
     | 0 => c 0
     | 255 => b
     | k+1 => match b with
       | c n => c (Nat.land n (Nat.add k 1))
       | b => o32 .and b (c (Nat.add k 1))) :: andB r (Nat.div m 256)

theorem andB_ok {ρ : Nat → Nat} : ∀ {l : List T} {m : Nat}, Bytes ρ l → Bytes ρ (andB l m) ∧ evs ρ (andB l m) = (evs ρ l &&& m)
  | [], m, _ => ⟨.nil, by simp [andB, evs]⟩
  | b :: r, m, h => by
    have hb := h b (List.mem_cons_self ..)
    obtain ⟨h1, h2⟩ := andB_ok (l := r) (m := m / 256) fun z hz => h z (List.mem_cons_of_mem _ hz)
    have hm : m = m % 256 + 256 * (m / 256) := by omega
    have key : ∀ t, ev ρ t = (ev ρ b &&& (m % 256)) →
        Bytes ρ (t :: andB r (m / 256)) ∧ evs ρ (t :: andB r (m / 256)) = (evs ρ (b :: r) &&& m) := by
      intro t ht
      have hlt : ev ρ t < 256 := by rw [ht]; exact Nat.lt_of_le_of_lt Nat.and_le_left hb
      refine ⟨.cons hlt h1, ?_⟩
      simp only [evs, h2, ht]
      conv => rhs; rw [hm]
      rw [and_byte hb (Nat.mod_lt _ (by decide))]
    simp only [andB]
    apply key
    split
    · rename_i h0
      have h0 : m % 256 = 0 := h0
      rw [h0]; simp [ev]
    · rename_i h0
      have h0 : m % 256 = 255 := h0
      rw [h0]
      exact (Nat.and_two_pow_sub_one_of_lt_two_pow (n := 8) hb).symm
    · rename_i k _ h0
      have h0 : m % 256 = k + 1 := h0
      have hk : k + 1 < 256 := by omega
      rw [h0]
      split
      · rfl
      · have : ev ρ (o32 .and b (c (Nat.add k 1))) = sem false .and (ev ρ b) (k+1) := rfl
        rw [this, sem_and (by simp [M]; omega) (by simp [M]; omega)]

/-- are all bytes of `m` 00 or ff? -/
def pure8 : Nat → Nat → Bool
  | 0, _ => true
  | n+1, m => (match Nat.mod m 256 with | 0 => true | 255 => true | _ => false) && pure8 n (Nat.div m 256)

def andc (l : Bool) (a : T) (m : Nat) : T :=
  match m with
  | 0 => c 0
  | k+1 =>
    let m := Nat.add k 1
    let f := Nat.sub (Nat.pow 2 (wd a)) 1
    bif Nat.beq (Nat.land f m) f then a
    else bif isB a || pure8 (B l) m then fuse (andB (bys (B l) a) m)
    else nd l .and a (c m)

theorem ev_andc {ρ l a m} (ha : ev ρ a < M l) (hm : m < M l) : ev ρ (andc l a m) = (ev ρ a &&& m) := by
  unfold andc
  split
  · simp [ev]
  · rename_i k
    simp only
    cases h : Nat.beq (Nat.land (Nat.sub (Nat.pow 2 (wd a)) 1) (Nat.add k 1)) (Nat.sub (Nat.pow 2 (wd a)) 1)
    · simp only [Bool.cond_false]
      cases isB a || pure8 (B l) (Nat.add k 1)
      · simp only [Bool.cond_false]; rw [ev_nd]; exact sem_and ha hm
      · simp only [Bool.cond_true]
        obtain ⟨h1, h2⟩ := andB_ok (ρ := ρ) (m := k+1) (bytes_bys ρ (B l) a)
        rw [ev_fuse h1]; rw [evs_bys_of_lt ha] at h2; exact h2
    · simp only [Bool.cond_true]
      have h : (2 ^ wd a - 1) &&& (k + 1) = 2 ^ wd a - 1 := Nat.eq_of_beq_eq_true h
      have h1 := Nat.and_two_pow_sub_one_of_lt_two_pow (ev_lt ρ a)
      conv => lhs; rw [← h1, ← h, ← Nat.and_assoc, h1]

def mkAnd (l : Bool) (a b : T) : T :=
  match b with
  | c y => match a with
    | c x => c (Nat.land x y)
    | a => andc l a y
  | b => match a with
    | c x => andc l b x
    | a => nd l .and a b
theorem ev_mkAnd {ρ l a b} (ha : ev ρ a < M l) (hb : ev ρ b < M l) :
    ev ρ (mkAnd l a b) = sem l .and (ev ρ a) (ev ρ b) := by
  rw [sem_and ha hb]; unfold mkAnd
  split
  · split
    · rfl
    · exact ev_andc ha hb
  · split
    · rename_i x; have ha' : x < M l := ha; show _ = x &&& ev ρ b; rw [ev_andc hb ha', Nat.and_comm]
    · rw [ev_nd, sem_and ha hb]

def mkOr (l : Bool) (a b : T) : T :=
  match a, b with
  | c x, c y => c (Nat.lor x y)
  | c 0, b => b
  | a, c 0 => a
  | a, b => match mrg l a b with
    | some t => t
    | none => nd l .or a b
theorem ev_mkOr {ρ l a b} (ha : ev ρ a < M l) (hb : ev ρ b < M l) :
    ev ρ (mkOr l a b) = sem l .or (ev ρ a) (ev ρ b) := by
  rw [sem_or ha hb]; unfold mkOr
  split
  · rfl
  · simp [ev]
  · simp [ev]
  · split
    · rename_i t ht; exact (mrg_ok ht ha hb).2.1
    · rw [ev_nd, sem_or ha hb]

def mkXor (l : Bool) (a b : T) : T :=
  match a, b with
  | c x, c y => c (Nat.xor x y)
  | c 0, b => b
  | a, c 0 => a
  | a, b => match mrg l a b with
    | some t => t
    | none => nd l .xor a b
theorem ev_mkXor {ρ l a b} (ha : ev ρ a < M l) (hb : ev ρ b < M l) :
    ev ρ (mkXor l a b) = sem l .xor (ev ρ a) (ev ρ b) := by
  rw [sem_xor ha hb]; unfold mkXor
  split
  · rfl
  · simp [ev]
  · simp [ev]
  · split
    · rename_i t ht; exact (mrg_ok ht ha hb).2.2
    · rw [ev_nd, sem_xor ha hb]

/-! ### shifts -/

def zeros : Nat → List T → List T
  | 0, l => l
  | n+1, l => c 0 :: zeros n l
theorem zeros_ok {ρ : Nat → Nat} {l : List T} (h : Bytes ρ l) : ∀ n, Bytes ρ (zeros n l) ∧ evs ρ (zeros n l) = 256 ^ n * evs ρ l
  | 0 => ⟨h, by simp [zeros]⟩
  | n+1 => by
    obtain ⟨h1, h2⟩ := zeros_ok h n
    refine ⟨.cons (by simp [ev]) h1, ?_⟩
    simp only [zeros, evs, h2, ev, Nat.pow_succ]; rw [Nat.zero_add, Nat.mul_comm (256 ^ n) 256, Nat.mul_assoc]
def dropB : Nat → List T → List T
  | 0, l => l
  | _, [] => []
  | n+1, _ :: r => dropB n r
theorem dropB_ok {ρ : Nat → Nat} : ∀ {l : List T} (n : Nat), Bytes ρ l → Bytes ρ (dropB n l) ∧ evs ρ (dropB n l) = evs ρ l / 256 ^ n
  | l, 0, h => ⟨by simpa [dropB] using h, by simp [dropB]⟩
  | [], n+1, h => ⟨h, by simp [dropB, evs]⟩
  | b :: r, n+1, h => by
    have hb := h b (List.mem_cons_self ..)
    obtain ⟨h1, h2⟩ := dropB_ok (l := r) n fun z hz => h z (List.mem_cons_of_mem _ hz)
    refine ⟨h1, ?_⟩
    simp only [dropB, h2, evs]
    rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul]; congr 1; omega
def padB (l : List T) (n : Nat) : List T := l ++ zeros n []
theorem evs_append {ρ : Nat → Nat} : ∀ (a b : List T), evs ρ (a ++ b) = evs ρ a + 256 ^ a.length * evs ρ b
  | [], b => by simp [evs]
  | x :: a, b => by
    simp only [List.cons_append, evs, evs_append a b, List.length_cons, Nat.pow_succ']
    rw [Nat.mul_add, ← Nat.mul_assoc]; omega
theorem padB_ok {ρ : Nat → Nat} {l : List T} (h : Bytes ρ l) (n : Nat) : Bytes ρ (padB l n) ∧ evs ρ (padB l n) = evs ρ l := by
  obtain ⟨h1, h2⟩ := zeros_ok (ρ := ρ) .nil n
  refine ⟨fun b hb => ?_, ?_⟩
  · rcases List.mem_append.mp hb with hb | hb
    · exact h _ hb
    · exact h1 _ hb
  · simp [padB, evs_append, h2, evs]

def mkShl (l : Bool) (a b : T) : T :=
  match b with
  | c y =>
    match a with
    | c x => c (Nat.mod (Nat.mul x (Nat.pow 2 (Nat.mod y (W l)))) (M l))
    | a => match Nat.mod y (W l) with
      | 0 => a
      | k+1 => match Nat.mod (Nat.add k 1) 8 with
        | 0 => fuse (zeros (Nat.div (Nat.add k 1) 8) (bys (Nat.sub (B l) (Nat.div (Nat.add k 1) 8)) a))
        | _ => nd l .shl a (c (Nat.add k 1))
  | b => nd l .shl a b
theorem ev_mkShl {ρ l a b} (ha : ev ρ a < M l) (hb : ev ρ b < M l) :
    ev ρ (mkShl l a b) = sem l .shl (ev ρ a) (ev ρ b) := by
  unfold mkShl
  split
  · rename_i y
    simp only [ev] at hb
    show _ = sem l .shl (ev ρ a) y
    rw [sem_shl hb]
    split
    · rfl
    · split
      · rename_i h
        have h : y % W l = 0 := h
        rw [h, Nat.pow_zero, Nat.mul_one, Nat.mod_eq_of_lt ha]
      · rename_i k h
        have h : y % W l = k + 1 := h
        have hk : k + 1 < W l := by rw [← h]; exact Nat.mod_lt _ (by cases l <;> decide)
        rw [h]
        split
        · rename_i h8
          have h8 : (k + 1) % 8 = 0 := h8
          obtain ⟨h1, h2⟩ := zeros_ok (bytes_bys ρ (B l - (k+1)/8) a) ((k+1)/8)
          show ev ρ (fuse (zeros ((k+1)/8) (bys (B l - (k+1)/8) a))) = _
          rw [ev_fuse h1, h2, evs_bys]
          have e1 : 2 ^ (k+1) = 256 ^ ((k+1)/8) := by
            rw [show (256:Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul]; congr 1; omega
          rw [e1, M_eqB, Nat.mul_comm (ev ρ a)]
          have e2 : 256 ^ B l = 256 ^ ((k+1)/8) * 256 ^ (B l - (k+1)/8) := by
            rw [← Nat.pow_add]; congr 1
            cases l <;> simp only [B, W, Bool.cond_true, Bool.cond_false] at * <;> omega
          rw [e2, Nat.mul_mod_mul_left]
        · rw [ev_nd]; show sem l .shl (ev ρ a) (k+1) = _
          have : k + 1 < M l := Nat.lt_trans hk (by cases l <;> decide)
          rw [sem_shl this, Nat.mod_eq_of_lt hk]
  · exact ev_nd ..

def mkShr (l : Bool) (a b : T) : T :=
  match b with
  | c y =>
    match a with
    | c x => c (Nat.div x (Nat.pow 2 (Nat.mod y (W l))))
    | a => match Nat.mod y (W l) with
      | 0 => a
      | k+1 => bif Nat.ble (wd a) (Nat.add k 1) then c 0 else
        match Nat.mod (Nat.add k 1) 8 with
        | 0 => fuse (padB (dropB (Nat.div (Nat.add k 1) 8) (bys (B l) a)) (Nat.div (Nat.add k 1) 8))
        | _ => nd l .shrU a (c (Nat.add k 1))
  | b => nd l .shrU a b
theorem ev_mkShr {ρ l a b} (ha : ev ρ a < M l) (hb : ev ρ b < M l) :
    ev ρ (mkShr l a b) = sem l .shrU (ev ρ a) (ev ρ b) := by
  unfold mkShr
  split
  · rename_i y
    simp only [ev] at hb
    show _ = sem l .shrU (ev ρ a) y
    rw [sem_shru ha hb]
    split
    · rfl
    · split
      · rename_i h
        have h : y % W l = 0 := h
        rw [h, Nat.pow_zero, Nat.div_one]
      · rename_i k h
        have h : y % W l = k + 1 := h
        have hk : k + 1 < W l := by rw [← h]; exact Nat.mod_lt _ (by cases l <;> decide)
        rw [h]
        cases hw : Nat.ble (wd a) (Nat.add k 1)
        · simp only [Bool.cond_false]
          split
          · rename_i h8
            have h8 : (k + 1) % 8 = 0 := h8
            obtain ⟨h1, h2⟩ := dropB_ok ((k+1)/8) (bytes_bys ρ (B l) a)
            obtain ⟨h3, h4⟩ := padB_ok h1 ((k+1)/8)
            show ev ρ (fuse (padB (dropB ((k+1)/8) (bys (B l) a)) ((k+1)/8))) = _
            rw [ev_fuse h3, h4, h2, evs_bys_of_lt ha]
            congr 1
            rw [show (256:Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul]; congr 1; omega
          · rw [ev_nd]; show sem l .shrU (ev ρ a) (k+1) = _
            have : k + 1 < M l := Nat.lt_trans hk (by cases l <;> decide)
            rw [sem_shru ha this, Nat.mod_eq_of_lt hk]
        · simp only [Bool.cond_true, ev]
          rw [Nat.div_eq_of_lt (ev_lt_of_wd (Nat.le_of_ble_eq_true hw))]
  · exact ev_nd ..

/-! ### all binary operators -/

def mkBin (l : Bool) (op : IBinOp) (a b : T) : T :=
  match op with
  | .add => mkAdd l a b
  | .sub => mkSub l a b
  | .and => mkAnd l a b
  | .or => mkOr l a b
  | .xor => mkXor l a b
  | .shl => mkShl l a b
  | .shrU => mkShr l a b
  | op => match a, b with
    | c x, c y => c (sem l op x y)
    | c x, b => (match op with | .mul => nd l .mul b (c x) | op => nd l op (c x) b)
    | a, b => nd l op a b

theorem sem_mul_comm (l x y) : sem l .mul x y = sem l .mul y x := by
  cases l <;> simp only [sem, bin32, bin64, BitVec.mul_comm]

theorem ev_mkBin {ρ l op a b} (ha : ev ρ a < M l) (hb : ev ρ b < M l) :
    ev ρ (mkBin l op a b) = sem l op (ev ρ a) (ev ρ b) := by
  unfold mkBin
  split
  · exact ev_mkAdd ha hb
  · exact ev_mkSub ha hb
  · exact ev_mkAnd ha hb
  · exact ev_mkOr ha hb
  · exact ev_mkXor ha hb
  · exact ev_mkShl ha hb
  · exact ev_mkShr ha hb
  · split
    · rfl
    · split
      · rw [ev_nd, sem_mul_comm]
      · exact ev_nd ..
    · exact ev_nd ..

/-! ### comparisons -/

def negRel : IRelOp → IRelOp
  | .eq => .ne | .ne => .eq
  | .ltS => .geS | .geS => .ltS | .gtS => .leS | .leS => .gtS
  | .ltU => .geU | .geU => .ltU | .gtU => .leU | .leU => .gtU
theorem negRel_ok (l op x y) : srel l (negRel op) x y = !srel l op x y := by
  have hs : ∀ {w} (a b : BitVec w), (!a.slt b) = b.sle a := fun a b => by
    simp only [BitVec.slt, BitVec.sle, ← decide_not, Int.not_lt]
  have hs' : ∀ {w} (a b : BitVec w), (!a.sle b) = b.slt a := fun a b => by
    simp only [BitVec.slt, BitVec.sle, ← decide_not, Int.not_le]
  have hu : ∀ {w} (a b : BitVec w), (!a.ult b) = b.ule a := fun a b => by
    simp only [BitVec.ult, BitVec.ule, ← decide_not, Nat.not_lt]
  have hu' : ∀ {w} (a b : BitVec w), (!a.ule b) = b.ult a := fun a b => by
    simp only [BitVec.ult, BitVec.ule, ← decide_not, Nat.not_le]
  cases l <;> cases op <;> simp only [negRel, srel, I32.rel, I64.rel, hs, hs', hu, hu', bne, Bool.not_not]

/-- `a op y` for a constant `y`: `some` when the width of `a` decides it -/
def relc (a : T) (op : IRelOp) (y : Nat) : Option Bool :=
  let p := Nat.pow 2 (wd a)
  match op with
  | .eq => bif Nat.ble p y then some false else none
  | .ne => bif Nat.ble p y then some true else none
  | .ltU => bif Nat.ble p y then some true else bif Nat.beq y 0 then some false else none
  | .geU => bif Nat.ble p y then some false else bif Nat.beq y 0 then some true else none
  | .leU => bif Nat.ble p (Nat.add y 1) then some true else none
  | .gtU => bif Nat.ble p (Nat.add y 1) then some false else none
  | _ => none
/-- a signed comparison with a small operand as an unsigned one -/
def unsig : IRelOp → IRelOp
  | .ltS => .ltU | .leS => .leU | .gtS => .gtU | .geS => .geU | op => op

theorem srel_u {l op x y} (hx : x < M l) (hy : y < M l) :
    (op = .eq → srel l op x y = decide (x = y)) ∧ (op = .ne → srel l op x y = !decide (x = y)) ∧
    (op = .ltU → srel l op x y = decide (x < y)) ∧ (op = .geU → srel l op x y = decide (y ≤ x)) ∧
    (op = .leU → srel l op x y = decide (x ≤ y)) ∧ (op = .gtU → srel l op x y = decide (y < x)) := by
  cases l <;> simp only [M, Bool.cond_true, Bool.cond_false] at hx hy <;>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> subst h <;>
    simp only [srel, I32.rel, I64.rel, BitVec.ult, BitVec.ule, BitVec.toNat_ofNat, bne, BEq.beq,
      Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy, ← BitVec.toNat_inj]

theorem relc_ok {ρ l a op y r} (h : relc a op y = some r) (ha : ev ρ a < M l) (hy : y < M l) :
    srel l op (ev ρ a) y = r := by
  have hw := ev_lt ρ a
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := srel_u (op := op) ha hy
  unfold relc at h
  simp only at h
  have tw : ∀ {u v : Nat} {b : Bool}, Nat.ble u v = b → b = true → u ≤ v := fun h hb => Nat.le_of_ble_eq_true (h.trans hb)
  split at h
  · cases hb : Nat.ble (Nat.pow 2 (wd a)) y <;> simp only [hb, Bool.cond_true, Bool.cond_false] at h <;> cases h
    have : 2 ^ wd a ≤ y := tw hb rfl
    rw [h1 rfl]; simp only [decide_eq_false_iff_not]; omega
  · cases hb : Nat.ble (Nat.pow 2 (wd a)) y <;> simp only [hb, Bool.cond_true, Bool.cond_false] at h <;> cases h
    have : 2 ^ wd a ≤ y := tw hb rfl
    rw [h2 rfl]; simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not]; omega
  · cases hb : Nat.ble (Nat.pow 2 (wd a)) y <;> simp only [hb, Bool.cond_true, Bool.cond_false] at h
    · cases h0 : Nat.beq y 0 <;> simp only [h0, Bool.cond_true, Bool.cond_false] at h <;> cases h
      have := Nat.eq_of_beq_eq_true h0; subst this
      rw [h3 rfl]; simp
    · cases h
      have : 2 ^ wd a ≤ y := tw hb rfl
      rw [h3 rfl]; simp only [decide_eq_true_eq]; omega
  · cases hb : Nat.ble (Nat.pow 2 (wd a)) y <;> simp only [hb, Bool.cond_true, Bool.cond_false] at h
    · cases h0 : Nat.beq y 0 <;> simp only [h0, Bool.cond_true, Bool.cond_false] at h <;> cases h
      have := Nat.eq_of_beq_eq_true h0; subst this
      rw [h4 rfl]; simp
    · cases h
      have : 2 ^ wd a ≤ y := tw hb rfl
      rw [h4 rfl]; simp only [decide_eq_false_iff_not]; omega
  · cases hb : Nat.ble (Nat.pow 2 (wd a)) (Nat.add y 1) <;> simp only [hb, Bool.cond_true, Bool.cond_false] at h <;> cases h
    have : 2 ^ wd a ≤ y + 1 := tw hb rfl
    rw [h5 rfl]; simp only [decide_eq_true_eq]; omega
  · cases hb : Nat.ble (Nat.pow 2 (wd a)) (Nat.add y 1) <;> simp only [hb, Bool.cond_true, Bool.cond_false] at h <;> cases h
    have : 2 ^ wd a ≤ y + 1 := tw hb rfl
    rw [h6 rfl]; simp only [decide_eq_false_iff_not]; omega
  · cases h

theorem unsig_ok {l op x y} (hx : x < 2 ^ (W l - 1)) (hy : y < 2 ^ (W l - 1)) :
    srel l (unsig op) x y = srel l op x y := by
  have key : ∀ {w} (a b : BitVec (w+1)), a.toNat < 2 ^ w → b.toNat < 2 ^ w → a.slt b = a.ult b ∧ a.sle b = a.ule b := by
    intro w a b ha hb
    have e : ∀ c : BitVec (w+1), c.toNat < 2 ^ w → c.toInt = (c.toNat : Int) := fun c hc =>
      BitVec.toInt_eq_toNat_of_lt (by rw [Nat.pow_succ]; omega)
    simp only [BitVec.slt, BitVec.sle, BitVec.ult, BitVec.ule, e a ha, e b hb, Int.ofNat_lt, Int.ofNat_le, and_self]
  cases l
  · simp only [W, Bool.cond_false] at hx hy
    have h1 : (BitVec.ofNat 32 x).toNat < 2 ^ 31 := by simp only [BitVec.toNat_ofNat]; omega
    have h2 : (BitVec.ofNat 32 y).toNat < 2 ^ 31 := by simp only [BitVec.toNat_ofNat]; omega
    have k1 := key (w := 31) _ _ h1 h2
    have k2 := key (w := 31) _ _ h2 h1
    cases op <;> simp only [unsig, srel, I32.rel, k1, k2]
  · simp only [W, Bool.cond_true] at hx hy
    have h1 : (BitVec.ofNat 64 x).toNat < 2 ^ 63 := by simp only [BitVec.toNat_ofNat]; omega
    have h2 : (BitVec.ofNat 64 y).toNat < 2 ^ 63 := by simp only [BitVec.toNat_ofNat]; omega
    have k1 := key (w := 63) _ _ h1 h2
    have k2 := key (w := 63) _ _ h2 h1
    cases op <;> simp only [unsig, srel, I64.rel, k1, k2]

def cb (b : Bool) : T := bif b then c 1 else c 0
theorem ev_cb (ρ b) : ev ρ (cb b) = b2n b := by cases b <;> rfl

/-- the negation of a truth value -/
def mkNot (t : T) : T :=
  match t with
  | c 0 => c 1
  | c _ => c 0
  | r32 op a b => r32 (negRel op) a b
  | r64 op a b => r64 (negRel op) a b
  | t => r32 .eq t (c 0)
theorem ev_mkNot {ρ t} (h : ev ρ t < 2 ^ 32) : ev ρ (mkNot t) = b2n (decide (ev ρ t = 0)) := by
  unfold mkNot
  split
  · rfl
  · rename_i n hn
    have : ev ρ (c n) ≠ 0 := fun h => hn h
    simp only [this, decide_false]; rfl
  · rename_i op a b
    show b2n (srel false _ _ _) = b2n (decide (b2n (srel false op (ev ρ a) (ev ρ b)) = 0))
    rw [negRel_ok]
    cases srel false op (ev ρ a) (ev ρ b) <;> rfl
  · rename_i op a b
    show b2n (srel true _ _ _) = b2n (decide (b2n (srel true op (ev ρ a) (ev ρ b)) = 0))
    rw [negRel_ok]
    cases srel true op (ev ρ a) (ev ρ b) <;> rfl
  · show b2n (srel false .eq _ 0) = _
    rw [(srel_u (l := false) h (by decide)).1 rfl]

def mkRel (l : Bool) (op : IRelOp) (a b : T) : T :=
  match b with
  | c y => match a with
    | c x => cb (srel l op x y)
    | a =>
      let op := bif Nat.blt (wd a) (W l) && Nat.blt y (bif l then 0x8000000000000000 else 0x80000000) then unsig op else op
      match relc a op y with
      | some r => cb r
      | none =>
        bif Nat.beq y 0 && Nat.ble (wd a) 1 then
          match op with
          | .eq => mkNot a
          | .ne => a
          | op => ndr l op a (c y)
        else ndr l op a (c y)
  | b => match base l a, base l b with
    | (a', x), (b', y) =>
      match op with
      | .eq => bif same a' b' then cb (Nat.beq (Nat.mod x (M l)) (Nat.mod y (M l))) else ndr l op a b
      | .ne => bif same a' b' then cb (!Nat.beq (Nat.mod x (M l)) (Nat.mod y (M l))) else ndr l op a b
      | op => ndr l op a b

theorem ev_mkRel {ρ l op a b} (ha : ev ρ a < M l) (hb : ev ρ b < M l) :
    ev ρ (mkRel l op a b) = b2n (srel l op (ev ρ a) (ev ρ b)) := by
  unfold mkRel
  split
  · rename_i y
    simp only [ev] at hb
    split
    · exact ev_cb ..
    · have hop : srel l (bif Nat.blt (wd a) (W l) && Nat.blt y (bif l then 0x8000000000000000 else 0x80000000) then unsig op else op)
          (ev ρ a) y = srel l op (ev ρ a) y := by
        cases hc : (Nat.blt (wd a) (W l) && Nat.blt y (bif l then 0x8000000000000000 else 0x80000000))
        · rfl
        · simp only [Bool.and_eq_true] at hc
          have h1 : wd a + 1 ≤ W l := Nat.le_of_ble_eq_true hc.1
          have h2 := Nat.le_of_ble_eq_true hc.2
          refine unsig_ok (ev_lt_of_wd (by omega)) ?_
          cases l <;> exact h2
      generalize (bif Nat.blt (wd a) (W l) && Nat.blt y (bif l then 0x8000000000000000 else 0x80000000) then unsig op else op) = op' at hop
      show _ = b2n (srel l op (ev ρ a) y)
      rw [← hop]
      dsimp only
      split
      · rename_i r hr; rw [relc_ok hr ha hb]; exact ev_cb ..
      · cases hz : (Nat.beq y 0 && Nat.ble (wd a) 1)
        · simp only [Bool.cond_false]; exact ev_ndr ..
        · simp only [Bool.cond_true]
          simp only [Bool.and_eq_true] at hz
          have hy := Nat.eq_of_beq_eq_true hz.1
          subst hy
          have hw : ev ρ a < 2 ^ 1 := ev_lt_of_wd (Nat.le_of_ble_eq_true hz.2)
          split
          · rw [ev_mkNot (by omega), (srel_u ha hb).1 rfl]
          · rw [(srel_u ha hb).2.1 rfl]
            have : ev ρ a = 0 ∨ ev ρ a = 1 := by omega
            rcases this with h | h <;> rw [h] <;> rfl
          · exact ev_ndr ..
  · obtain ⟨h1, h2⟩ := base_ok ha
    obtain ⟨h3, h4⟩ := base_ok hb
    generalize base l a = p at h1 h2
    generalize base l b = q at h3 h4
    obtain ⟨a', x⟩ := p
    obtain ⟨b', y⟩ := q
    simp only at h1 h2 h3 h4 ⊢
    have key : same a' b' = true → decide (ev ρ a = ev ρ b) = Nat.beq (Nat.mod x (M l)) (Nat.mod y (M l)) := by
      intro hs
      have := same_eq hs; subst this
      show _ = Nat.beq (x % M l) (y % M l)
      rw [Bool.eq_iff_iff, beqN, decide_eq_true_eq]
      generalize ev ρ a' = z at *
      have hM := M_pos l
      cases l <;> simp only [M, Bool.cond_true, Bool.cond_false] at * <;> omega
    split
    · cases hs : same a' b'
      · exact ev_ndr ..
      · simp only [Bool.cond_true]; rw [ev_cb, (srel_u ha hb).1 rfl, key hs]
    · cases hs : same a' b'
      · exact ev_ndr ..
      · simp only [Bool.cond_true]; rw [ev_cb, (srel_u ha hb).2.1 rfl, key hs]
    · exact ev_ndr ..

/-! ### unary operators and conversions -/

def mkUn (l : Bool) (op : IUnOp) (a : T) : T :=
  match l, a with
  | false, c n => c (I32.unop op (.ofNat 32 n)).toNat
  | true, c n => c (I64.unop op (.ofNat 64 n)).toNat
  | false, a => u32 op a
  | true, a => u64 op a
def semu (l : Bool) (op : IUnOp) (x : Nat) : Nat :=
  match l with
  | false => (I32.unop op (.ofNat 32 x)).toNat
  | true => (I64.unop op (.ofNat 64 x)).toNat
theorem ev_mkUn (ρ l op a) : ev ρ (mkUn l op a) = semu l op (ev ρ a) := by
  unfold mkUn; split <;> rfl

def mkTr (t : T) : T :=
  match t with
  | c n => c (Nat.mod n 0x100000000)
  | cat a r => fuse (bys 4 (cat a r))
  | sx 32 64 a => bif Nat.ble (wd a) 32 then a else tr (sx 32 64 a)
  | t => bif Nat.ble (wd t) 32 then t else tr t
theorem ev_mkTr (ρ t) : ev ρ (mkTr t) = ev ρ t % 2 ^ 32 := by
  unfold mkTr
  split
  · rfl
  · rw [ev_fuse (bytes_bys ρ _ _), evs_bys]
  · rename_i a
    cases h : Nat.ble (wd a) 32
    · rfl
    · have hw : ev ρ a < 2 ^ 32 := ev_lt_of_wd (Nat.le_of_ble_eq_true h)
      simp only [Bool.cond_true, ev]
      have key : ((BitVec.ofNat 32 (ev ρ a)).signExtend 64).setWidth 32 = BitVec.ofNat 32 (ev ρ a) := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend, hi, decide_true, Bool.true_and, ite_true]
        have : i < 64 := by omega
        simp [this]
      have h2 := congrArg BitVec.toNat key
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h2
      rw [h2, Nat.mod_eq_of_lt hw]
  · cases h : Nat.ble (wd t) 32
    · rfl
    · simp only [Bool.cond_true]; rw [Nat.mod_eq_of_lt (ev_lt_of_wd (Nat.le_of_ble_eq_true h))]

def mkSx (f t : Nat) (a : T) : T :=
  match a with
  | c n => c ((BitVec.ofNat f n).signExtend t).toNat
  | a => bif Nat.blt (wd a) f && Nat.ble f t then a else sx f t a
theorem ev_mkSx (ρ f t a) : ev ρ (mkSx f t a) = ((BitVec.ofNat f (ev ρ a)).signExtend t).toNat := by
  unfold mkSx
  split
  · rfl
  · cases h : (Nat.blt (wd a) f && Nat.ble f t)
    · rfl
    · simp only [Bool.cond_true]
      simp only [Bool.and_eq_true] at h
      have h1 : wd a + 1 ≤ f := Nat.le_of_ble_eq_true h.1
      have h2 : f ≤ t := Nat.le_of_ble_eq_true h.2
      have hw : ev ρ a < 2 ^ (f - 1) := ev_lt_of_wd (by omega)
      have hf : 2 ^ (f - 1) < 2 ^ f := Nat.pow_lt_pow_right (by decide) (by omega)
      have hft : 2 ^ f ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) h2
      have hm : (BitVec.ofNat f (ev ρ a)).msb = false := by
        rw [BitVec.msb_eq_false_iff_two_mul_lt]
        have : 2 * 2 ^ (f - 1) = 2 ^ f := by rw [← Nat.pow_succ']; congr 1; omega
        simp only [BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by omega)]; omega
      rw [BitVec.signExtend_eq_setWidth_of_msb_false hm]
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (a := ev ρ a) (by omega), Nat.mod_eq_of_lt (by omega)]

def mkIte (q a b : T) : T :=
  match q with
  | c 0 => b
  | c _ => a
  | q => bif same a b then a else ite q a b
theorem ev_mkIte (ρ q a b) : ev ρ (mkIte q a b) = if ev ρ q = 0 then ev ρ b else ev ρ a := by
  unfold mkIte
  split
  · simp [ev]
  · rename_i n hn
    have : ev ρ (c n) ≠ 0 := fun h => hn h
    simp only [this, ite_false]
  · cases h : same a b
    · rfl
    · have := same_eq h; subst this; simp

end T
/-! ### bounds, for the index of a table -/
namespace T
/-- no more than a word -/
def cap (n : Nat) : Nat := bif Nat.blt n 4294967296 then n else 4294967295
/-- all bits below the highest of two numbers -/
def fill (x y : Nat) : Nat := Nat.sub (Nat.pow 2 (Nat.add (Nat.log2 (Nat.lor x y)) 1)) 1
/-- an upper bound, from the form of the term alone -/
def ub : T → Nat
  | c n => n
  | o32 .add a b => cap (Nat.add (ub a) (ub b))
  | o32 .mul a b => cap (Nat.mul (ub a) (ub b))
  | o32 .shl a (c k) => bif Nat.blt k 32 then cap (Nat.mul (ub a) (Nat.pow 2 k)) else 4294967295
  | o32 .and _ (c n) => cap n
  | o32 .xor a b => cap (fill (ub a) (ub b))
  | o32 .or a b => cap (fill (ub a) (ub b))
  | t => Nat.sub (Nat.pow 2 (wd t)) 1
/-- an address without its constant part -/
def peel : T → T × Nat
  | o32 .add a (c k) => bif Nat.blt (Nat.add (ub a) k) 4294967296 then (a, k) else (o32 .add a (c k), 0)
  | t => (t, 0)

theorem le_cap {x n : Nat} (h : x ≤ n) (h' : x < 4294967296) : x ≤ cap n := by
  unfold cap; cases Nat.blt n 4294967296
  · show x ≤ 4294967295; omega
  · exact h
theorem fill_l {x a b : Nat} (h : x ≤ a) : x < 2 ^ (Nat.log2 (Nat.lor a b) + 1) :=
  Nat.lt_of_le_of_lt (Nat.le_trans h (Nat.left_le_or (n := a) (m := b))) Nat.lt_log2_self
theorem fill_r {y a b : Nat} (h : y ≤ b) : y < 2 ^ (Nat.log2 (Nat.lor a b) + 1) :=
  Nat.lt_of_le_of_lt (Nat.le_trans h (Nat.right_le_or (n := a) (m := b))) Nat.lt_log2_self
theorem ev_le_wd (ρ : Nat → Nat) (t : T) : ev ρ t ≤ Nat.sub (Nat.pow 2 (wd t)) 1 := by
  have := ev_lt ρ t
  show ev ρ t ≤ 2 ^ wd t - 1; omega

theorem ub_ok (ρ : Nat → Nat) (t : T) : ev ρ t ≤ ub t := by
  have L (x : BitVec 32) : x.toNat < 4294967296 := x.isLt
  fun_induction ub t with
  | case1 n => exact Nat.le_refl _
  | case2 a b ha hb =>
    refine le_cap ?_ (L _)
    show (BitVec.ofNat 32 (ev ρ a) + BitVec.ofNat 32 (ev ρ b)).toNat ≤ ub a + ub b
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    have h1 := Nat.mod_le (ev ρ a) (2 ^ 32)
    have h2 := Nat.mod_le (ev ρ b) (2 ^ 32)
    exact Nat.le_trans (Nat.mod_le _ _) (by omega)
  | case3 a b ha hb =>
    refine le_cap ?_ (L _)
    show (BitVec.ofNat 32 (ev ρ a) * BitVec.ofNat 32 (ev ρ b)).toNat ≤ ub a * ub b
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    exact Nat.le_trans (Nat.mod_le _ _) (Nat.mul_le_mul (Nat.le_trans (Nat.mod_le _ _) ha) (Nat.le_trans (Nat.mod_le _ _) hb))
  | case4 a k hk ha =>
    have hk : k < 32 := Nat.le_of_ble_eq_true hk
    refine le_cap ?_ (L _)
    show (I32.shl (.ofNat 32 (ev ρ a)) (.ofNat 32 k)).toNat ≤ ub a * 2 ^ k
    rw [shl32_toNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show k < 2 ^ 32 by omega), Nat.mod_eq_of_lt hk]
    exact Nat.le_trans (Nat.mod_le _ _) (Nat.mul_le_mul_right _ (Nat.le_trans (Nat.mod_le _ _) ha))
  | case5 a k hk =>
    have := L (bin32 .shl (.ofNat 32 (ev ρ a)) (.ofNat 32 k))
    show (bin32 .shl (.ofNat 32 (ev ρ a)) (.ofNat 32 k)).toNat ≤ 4294967295
    omega
  | case6 a n =>
    refine le_cap ?_ (L _)
    show (BitVec.ofNat 32 (ev ρ a) &&& BitVec.ofNat 32 n).toNat ≤ n
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    exact Nat.le_trans Nat.and_le_right (Nat.mod_le _ _)
  | case7 a b ha hb =>
    refine le_cap ?_ (L _)
    show (BitVec.ofNat 32 (ev ρ a) ^^^ BitVec.ofNat 32 (ev ρ b)).toNat ≤ _
    rw [BitVec.toNat_xor, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    exact Nat.le_pred_of_lt (Nat.xor_lt_two_pow (fill_l (Nat.le_trans (Nat.mod_le _ _) ha)) (fill_r (Nat.le_trans (Nat.mod_le _ _) hb)))
  | case8 a b ha hb =>
    refine le_cap ?_ (L _)
    show (BitVec.ofNat 32 (ev ρ a) ||| BitVec.ofNat 32 (ev ρ b)).toNat ≤ _
    rw [BitVec.toNat_or, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    exact Nat.le_pred_of_lt (Nat.or_lt_two_pow (fill_l (Nat.le_trans (Nat.mod_le _ _) ha)) (fill_r (Nat.le_trans (Nat.mod_le _ _) hb)))
  | case9 => exact ev_le_wd ρ _

theorem peel_ok (ρ : Nat → Nat) (t : T) (h : ev ρ t < 2 ^ 32) : ev ρ t = ev ρ (peel t).1 + (peel t).2 := by
  unfold peel
  split
  · rename_i a k
    cases hk : Nat.blt (Nat.add (ub a) k) 4294967296
    · exact (Nat.add_zero _).symm
    · have hk : ub a + k < 4294967296 := Nat.le_of_ble_eq_true hk
      have := ub_ok ρ a
      show (BitVec.ofNat 32 (ev ρ a) + BitVec.ofNat 32 k).toNat = ev ρ a + k
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  · exact (Nat.add_zero _).symm
end T
end Wasm2Lean.Contract
