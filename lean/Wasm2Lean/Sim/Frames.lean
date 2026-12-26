/-
  Wasm2Lean.Sim.Frames — certificates for two builds of which only the first keeps locals in memory.

  An unoptimised build stores its locals in a stack frame: some bytes below the stack pointer. An
  optimised build keeps them in registers. The two memories then differ in the frame, and the
  results are equal only outside it (class S3 of the protocol).

  The checker writes the memory of the first build as `over`: the bytes of one memory in the
  frame, those of the second build's memory everywhere else. Loads and stores at a constant
  distance below the stack pointer work on the first, so frame slots behave like registers.
  Every other access of the first build must be one that the second build made before.

  The theorem needs one premise that no certificate can give: **the program's own pointers do not
  point into the frame.** The second build has no frame, so all its accesses are the program's own,
  and `Apart` says it about them: nothing that the second build reads or writes in this
  invocation lies in the frame. Nothing here is trusted.
-/
import Wasm2Lean.Sim.Check
import Wasm2Lean.Sim.NoReturn
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace Wasm2Lean
namespace Sim

variable {σ : Type}

/-! ### what a run touches -/

/-- the ranges (start, length) that the next instruction reads or writes if they are in the memory -/
def touches (s : St σ) : List (Nat × Nat) :=
  match s.fr.code, s.fr.stack with
  | .cons (.load op _ off) _, .i32 a :: _ => [(a.toNat + off, lsz op)]
  | .cons (.store op _ off) _, _ :: .i32 a :: _ => [(a.toNat + off, ssz op)]
  | .cons .memoryFill _, .i32 n :: _ :: .i32 d :: _ => [(d.toNat, n.toNat)]
  | .cons .memoryCopy _, .i32 n :: .i32 s :: .i32 d :: _ => [(s.toNat, n.toNat), (d.toNat, n.toNat)]
  | _, _ => []

/-- the state after `n` steps, if the run gets that far -/
def reach (m : Module) (host : Host σ) : Nat → Out σ → Option (St σ)
  | _, .done _ => none
  | 0, .next s => some s
  | n+1, .next s => reach m host n (mstep m host s)

/-- the run from `o` reads and writes nothing at the addresses `lo ≤ a < hi` -/
def Quiet (m : Module) (host : Host σ) (lo hi : Nat) (o : Out σ) : Prop :=
  ∀ n s, reach m host n o = some s → ∀ r, r ∈ touches s → r.1 + r.2 ≤ s.store.mem.size →
    ∀ a, lo ≤ a → a < hi → ¬ (r.1 ≤ a ∧ a < r.1 + r.2)

/-- **The premise of separation.** No load, store, fill or copy that function `f` of `m` makes in
    this invocation, itself or in a function it calls, reads or writes an address `lo ≤ a < hi`. -/
def Apart (m : Module) (host : Host σ) (f : Nat) (args : List Value) (st : Store σ) (lo hi : Nat) : Prop :=
  ∀ fn ft, m.funcs[f - m.nImportedFuncs]? = some fn → m.funcType f = some ft →
    Quiet m host lo hi (.next (start fn ft.results args st))

theorem Quiet.step {m : Module} {host : Host σ} {lo hi : Nat} {s : St σ} (h : Quiet m host lo hi (.next s)) :
    Quiet m host lo hi (mstep m host s) := fun n s' hs => h (n+1) s' hs

/-- without a frame there is nothing to assume -/
theorem Apart.empty (m : Module) (host : Host σ) (f : Nat) (args : List Value) (st : Store σ) {lo hi : Nat}
    (h : hi ≤ lo) : Apart m host f args st lo hi :=
  fun _ _ _ _ _ _ _ _ _ _ a h1 h2 => absurd h2 (by omega)

/-! ### terms for the frame -/

section
variable (I : Interp σ) (ρ : Nat → D σ)

/-- the unsigned value of an address -/
def adr (t : Tm) : Nat := ((eval I ρ t).bv .w32).toNat

theorem adr_lt (t : Tm) : adr I ρ t < 2 ^ 32 := (((eval I ρ t).bv .w32)).isLt

/-- the lowest address of a frame of `K` bytes below `S` -/
def fp (K : Nat) (S : Tm) : Tm := mkSub .w32 S (cst .w32 K)

theorem adr_fp {K : Nat} {S : Tm} (h : K ≤ adr I ρ S) : adr I ρ (fp K S) = adr I ρ S - K := by
  have h1 := adr_lt I ρ S
  unfold adr at *
  rw [fp, eval_mkSub, D.bv_ofBv, eval_cst, D.bv_ofBv, BitVec.toNat_sub, BitVec.toNat_ofNat]
  simp only [wb] at *
  omega

/-- the position in the frame of an access of `sz` bytes at `a + off`, if `a` is a constant distance below `S` -/
def slot (K : Nat) (S a : Tm) (off sz : Nat) : Option Nat :=
  match num .w32 (mkSub .w32 a S) with
  | some n =>
    bif Nat.blt n (2 ^ 32) && Nat.ble (2 ^ 32 - n) K && Nat.ble (off + sz) (2 ^ 32 - n) then
      some (K - (2 ^ 32 - n) + off) else none
  | none => none

theorem slot_sound {K : Nat} {S a : Tm} {off sz p : Nat} (h : slot K S a off sz = some p) (hK : K ≤ adr I ρ S) :
    adr I ρ a + off = adr I ρ S - K + p ∧ p + sz ≤ K := by
  unfold slot at h
  split at h
  · rename_i n hn
    cases hc : (Nat.blt n (2 ^ 32) && Nat.ble (2 ^ 32 - n) K && Nat.ble (off + sz) (2 ^ 32 - n)) with
    | false => rw [hc] at h; simp at h
    | true =>
      rw [hc] at h
      simp only [Bool.cond_true, Option.some.injEq] at h
      simp only [Bool.and_eq_true] at hc
      obtain ⟨⟨h1, h2⟩, h3⟩ := hc
      have h1 : n < 2 ^ 32 := Nat.le_of_ble_eq_true h1
      have h2 := Nat.le_of_ble_eq_true h2
      have h3 := Nat.le_of_ble_eq_true h3
      have e := congrArg (D.bv .w32) (num_sound I ρ hn)
      rw [eval_mkSub, D.bv_ofBv, D.bv_ofBv] at e
      have e := congrArg BitVec.toNat e
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1] at e
      have l1 := adr_lt I ρ S
      have l2 := adr_lt I ρ a
      unfold adr at *
      simp only [wb] at *
      omega
  · contradiction

theorem mem_m (x : Mem) : (D.m x : D σ).mem = x := rfl

/-- the number that a store writes -/
def bitsOf : StoreOp → Value → Nat
  | .i32, .i32 x => x.toNat | .i64, .i64 x => x.toNat | .f32, .f32 x => x.toNat | .f64, .f64 x => x.toNat
  | .i32_8, .i32 x => (x.setWidth 8).toNat | .i32_16, .i32 x => (x.setWidth 16).toNat
  | .i64_8, .i64 x => (x.setWidth 8).toNat | .i64_16, .i64 x => (x.setWidth 16).toNat
  | .i64_32, .i64 x => (x.setWidth 32).toNat
  | _, _ => 0

/-- a store writes so many bytes, or nothing if the value has the wrong type -/
theorem wr_form (op : StoreOp) (v : Value) :
    (∃ x, ∀ (m : Mem) (ea : Nat), wr op m ea v = m.writeN ea (ssz op) x) ∨ (tyOf v ≠ sty op ∧ ∀ (m : Mem) (ea : Nat), wr op m ea v = m) := by
  by_cases h : tyOf v = sty op
  · left
    refine ⟨bitsOf op v, fun m ea => ?_⟩
    cases op <;> cases v <;> simp only [tyOf, sty, reduceCtorEq] at h <;>
      simp only [wr, bitsOf, ssz, Mem.write8, Mem.write16, Mem.write32, Mem.write64]
  · right
    refine ⟨h, fun m ea => ?_⟩
    cases op <;> cases v <;> first
      | exact absurd rfl h
      | simp only [wr]

theorem wr_wr_same (op : StoreOp) (m : Mem) (ea : Nat) (u v : Value) (hv : tyOf v = sty op) :
    wr op (wr op m ea u) ea v = wr op m ea v := by
  rcases wr_form op v with ⟨x, hx⟩ | ⟨h, _⟩
  · rcases wr_form op u with ⟨y, hy⟩ | ⟨_, hy⟩
    · rw [hx, hx, hy, Mem.writeN_writeN_same]
    · rw [hy]
  · exact absurd hv h

theorem wr_wr_comm (op op' : StoreOp) (m : Mem) (ea eb : Nat) (u v : Value)
    (h : ea + ssz op ≤ eb ∨ eb + ssz op' ≤ ea) : wr op (wr op' m eb u) ea v = wr op' (wr op m ea v) eb u := by
  rcases wr_form op v with ⟨x, hx⟩ | ⟨_, hx⟩ <;> rcases wr_form op' u with ⟨y, hy⟩ | ⟨_, hy⟩ <;> simp only [hx, hy]
  exact Mem.writeN_comm _ _ _ _ _ _ _ h.symm

/-- store into the frame, in place of the last store to the same slot -/
def putAt (op : StoreOp) (off : Nat) (a v : Tm) : Tm → Option Tm
  | .node (.sto op') n f b u =>
    bif decide (op' = op) && Tm.beq b a && Nat.beq n off then some (.node (.sto op) off f a (cutV op v))
    else bif apart a off (ssz op) b n (ssz op') then
      match putAt op off a v f with
      | some f' => some (.node (.sto op') n f' b u)
      | none => none
    else none
  | _ => none

theorem putAt_sound {op : StoreOp} {off : Nat} {a v : Tm} (hv : tyOf (eval I ρ v).val = sty op) : ∀ {f r : Tm},
    putAt op off a v f = some r → eval I ρ r = .m (wr op (eval I ρ f).mem (adr I ρ a + off) (eval I ρ v).val)
  | .leaf _ _, _, h => by simp [putAt] at h
  | .node hd n f b u, r, h => by
    unfold putAt at h
    split at h
    · rename_i op' n' f' b' u' e
      cases e
      revert h
      cases h1 : (decide (op' = op) && Tm.beq b a && Nat.beq n off) with
      | true =>
        intro h
        simp only [Bool.cond_true, Option.some.injEq] at h
        subst h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
        obtain ⟨⟨e1, e2⟩, e3⟩ := h1
        have e2 := Tm.eq_of_beq e2
        have e3 := Nat.eq_of_beq_eq_true e3
        subst e1; subst e2; subst e3
        show D.m (wr op' (eval I ρ f).mem (adr I ρ b + n) (eval I ρ (cutV op' v)).val) =
          D.m (wr op' (wr op' (eval I ρ f).mem (adr I ρ b + n) (eval I ρ u).val) (adr I ρ b + n) (eval I ρ v).val)
        rw [wr_cutV, wr_wr_same _ _ _ _ _ hv]
      | false =>
        simp only [Bool.cond_false]
        cases h2 : apart a off (ssz op) b n (ssz op') with
        | false => intro h; simp at h
        | true =>
          simp only [Bool.cond_true]
          intro h
          split at h
          · rename_i f2 hf
            cases h
            have ih := putAt_sound hv hf
            show D.m (wr op' (eval I ρ f2).mem (adr I ρ b + n) (eval I ρ u).val) =
              D.m (wr op (wr op' (eval I ρ f).mem (adr I ρ b + n) (eval I ρ u).val) (adr I ρ a + off) (eval I ρ v).val)
            have h3 : adr I ρ a + off + ssz op ≤ adr I ρ b + n ∨ adr I ρ b + n + ssz op' ≤ adr I ρ a + off := apart_sound I ρ h2
            rw [ih, mem_m, wr_wr_comm op op' _ _ _ _ _ h3]
          · contradiction
    · contradiction

/-- does the range `b+n` (length `m`) lie inside `a+off` (length `sz`), whatever the variables are? -/
def covers (a : Tm) (off sz : Nat) (b : Tm) (n m : Nat) : Bool :=
  (Tm.beq a b && Nat.ble off n && Nat.ble (n + m) (off + sz)) ||
  match num .w32 a, num .w32 b with
  | some x, some y => Nat.blt x (2 ^ 32) && Nat.blt y (2 ^ 32) && Nat.ble (x + off) (y + n) && Nat.ble (y + n + m) (x + off + sz)
  | _, _ => false

theorem covers_sound {a b : Tm} {off sz n m : Nat} (h : covers a off sz b n m = true) :
    adr I ρ a + off ≤ adr I ρ b + n ∧ adr I ρ b + n + m ≤ adr I ρ a + off + sz := by
  simp only [covers, Bool.or_eq_true] at h
  rcases h with h | h
  · simp only [Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have h1 := Tm.eq_of_beq h1
    have h2 := Nat.le_of_ble_eq_true h2
    have h3 := Nat.le_of_ble_eq_true h3
    subst h1; omega
  · split at h
    · rename_i x y hx hy
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
      have h1 : x < 2 ^ 32 := Nat.le_of_ble_eq_true h1
      have h2 : y < 2 ^ 32 := Nat.le_of_ble_eq_true h2
      have h3 := Nat.le_of_ble_eq_true h3
      have h4 := Nat.le_of_ble_eq_true h4
      have e1 : adr I ρ a = x := by
        rw [adr, num_sound I ρ hx, D.bv_ofBv, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h1
      have e2 : adr I ρ b = y := by
        rw [adr, num_sound I ρ hy, D.bv_ofBv, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h2
      omega
    · contradiction

/-- the memory without the stores that a store of `sz` bytes at `a + off` covers -/
def dropC (a : Tm) (off sz : Nat) : Tm → Tm
  | .node (.sto op) n f b u =>
    bif covers a off sz b n (ssz op) then dropC a off sz f else .node (.sto op) n (dropC a off sz f) b u
  | t => t

theorem bytes_eq {m m' : Mem} (h : m.size = m'.size) (h' : m.maxPages = m'.maxPages) {ea n : Nat}
    (hb : ∀ j, j < ea ∨ ea + n ≤ j → m.byte j = m'.byte j) {op : StoreOp} {v : Value} (hn : ssz op = n) (hv : tyOf v = sty op) :
    wr op m ea v = wr op m' ea v := by
  apply Mem.ext_of_bytes (by rw [size_wr, size_wr, h]) (by rw [maxPages_wr, maxPages_wr, h'])
  intro j hj
  rw [size_wr] at hj
  rcases wr_form op v with ⟨x, hx⟩ | ⟨hn, _⟩
  · rw [hx, hx, Mem.byte_writeN, Mem.byte_writeN]
    by_cases hr : ea ≤ j ∧ j < ea + ssz op ∧ j < m.size
    · rw [if_pos hr, if_pos (by omega)]
    · rw [if_neg hr, if_neg (by omega)]
      exact hb j (by omega)
  · exact absurd hv hn

theorem dropC_sound (a : Tm) (off sz : Nat) : ∀ f : Tm,
    (eval I ρ (dropC a off sz f)).mem.size = (eval I ρ f).mem.size ∧
    (eval I ρ (dropC a off sz f)).mem.maxPages = (eval I ρ f).mem.maxPages ∧
    ∀ j, j < adr I ρ a + off ∨ adr I ρ a + off + sz ≤ j →
      (eval I ρ (dropC a off sz f)).mem.byte j = (eval I ρ f).mem.byte j
  | .leaf _ _ => ⟨rfl, rfl, fun _ _ => rfl⟩
  | .node h n f b u => by
    cases h
    case sto op =>
      obtain ⟨h1, h2, h3⟩ := dropC_sound a off sz f
      have e : eval I ρ (.node (.sto op) n f b u) =
          .m (wr op (eval I ρ f).mem (adr I ρ b + n) (eval I ρ u).val) := rfl
      have e' : eval I ρ (.node (.sto op) n (dropC a off sz f) b u) =
          .m (wr op (eval I ρ (dropC a off sz f)).mem (adr I ρ b + n) (eval I ρ u).val) := rfl
      simp only [dropC]
      cases hc : covers a off sz b n (ssz op) with
      | true =>
        obtain ⟨c1, c2⟩ := covers_sound I ρ hc
        simp only [Bool.cond_true]
        rw [e, mem_m, size_wr, maxPages_wr]
        refine ⟨h1, h2, fun j hj => ?_⟩
        rw [byte_wr _ _ _ _ _ (by omega)]
        exact h3 j hj
      | false =>
        simp only [Bool.cond_false]
        rw [e, e', mem_m, mem_m, size_wr, maxPages_wr, size_wr, maxPages_wr]
        refine ⟨h1, h2, fun j hj => ?_⟩
        rcases wr_form op (eval I ρ u).val with ⟨x, hx⟩ | ⟨_, hx⟩
        · rw [hx, hx, Mem.byte_writeN, Mem.byte_writeN, h1, h3 j hj]
        · rw [hx, hx]; exact h3 j hj
    all_goals exact ⟨rfl, rfl, fun _ _ => rfl⟩

/-- store into the frame; stores that are covered go -/
def put (op : StoreOp) (off : Nat) (a v f : Tm) : Tm :=
  match putAt op (place a off).2 (place a off).1 v f with
  | some r => r
  | none => mkSto op off (dropC (place a off).1 (place a off).2 (ssz op) f) a v

theorem put_sound {op : StoreOp} {off : Nat} {a v f : Tm} (hv : tyOf (eval I ρ v).val = sty op) :
    eval I ρ (put op off a v f) = .m (wr op (eval I ρ f).mem (adr I ρ a + off) (eval I ρ v).val) := by
  unfold put
  split
  · rename_i r hr
    rw [putAt_sound I ρ hv hr]
    simp only [adr, place_sound]
  · rw [eval_mkSto]
    obtain ⟨h1, h2, h3⟩ := dropC_sound I ρ (place a off).1 (place a off).2 (ssz op) f
    have hp := place_sound I ρ a off
    exact congrArg D.m (bytes_eq h1 h2 (fun j hj => h3 j (by unfold adr; rw [hp]; exact hj)) rfl hv)

/-- the frame at entry: each slot holds what the memory has there -/
def layS (a : Tm) : List (StoreOp × Nat) → Tm
  | [] => vM
  | (op, p) :: l => mkSto op p (layS a l) a (mkLd (back op) p vM a)

theorem layS_sound (a : Tm) : ∀ l, eval I ρ (layS a l) = eval I ρ vM
  | [] => rfl
  | (op, p) :: l => by
    rw [layS, eval_mkSto, layS_sound a l, eval_mkLd, D.val, wr_back]
    rfl
end

/-! ### steps -/

/-- an access that the second build made: `sz` bytes at `a + off`, while its memory had the size of `m` -/
structure Acc where
  m : Tm
  a : Tm
  off : Nat
  sz : Nat

def AccOK (I : Interp σ) (ρ : Nat → D σ) (lo hi : Nat) (q : Acc) : Prop :=
  adr I ρ q.a + q.off + q.sz ≤ (eval I ρ q.m).mem.size →
    adr I ρ q.a + q.off + q.sz ≤ lo ∨ hi ≤ adr I ρ q.a + q.off ∨ hi ≤ lo

def acc (m a : Tm) (off sz : Nat) : Acc := ⟨base m, (place a off).1, (place a off).2, sz⟩

/-- the access that the second build is about to make; none may be a slot of the frame -/
def accs (K : Nat) (S : Tm) (s : SSt) : Option (List Acc) :=
  let go := fun a off sz => bif isTy a .i32 then
    (bif (slot K S a off 1).isSome then none else some [acc s.mem a off sz]) else some []
  match s.fr.code, s.fr.stack with
  | .cons (.load op _ off) _, a :: _ => go a off (lsz op)
  | .cons (.store op _ off) _, _ :: a :: _ => go a off (ssz op)
  | _, _ => some []

/-- is this access of the first build inside one of the second build, and in range? -/
def accOk (F : Facts) (Q : List Acc) (m a : Tm) (off sz : Nat) : Bool :=
  let a' := (place a off).1
  let o := (place a off).2
  (Q.any fun q => Tm.beq q.a a' && Nat.ble q.off o && Nat.ble (o + sz) (q.off + q.sz) &&
    decide (known F (mkInb q.m q.a (q.off + q.sz)) = some true)) && decide (known F (mkInb m a' (o + sz)) = some true)

/-- the frame lies in the memory -/
def frameOk (F : Facts) (S m j : Tm) : Bool :=
  decide (known F (mkInb m S 0) = some true) && decide (known F (mkInb j S 0) = some true)

/-- a step of the first build, whose memory is split -/
def fstep (A : Module) (priv : Bool) (K : Nat) (S : Tm) (F : Facts) (Q : List Acc) (s : SSt) : SOut :=
  match s with
  | ⟨⟨.cons (.load op al off) is, a :: stk, cs, ls, rts⟩, up, .node .ov n m j T, gs, w⟩ =>
    bif isTy a .i32 && Nat.beq n K && Tm.beq T S then
      match slot K S a off (lsz op) with
      | some p =>
        bif frameOk F S m j then .next ⟨⟨is, mkFwd op p j (fp K S) :: stk, cs, ls, rts⟩, up, .node .ov n m j T, gs, w⟩
        else .bad
      | none =>
        bif accOk F Q m a off (lsz op) then
          .next ⟨⟨is, mkFwd op off m a :: stk, cs, ls, rts⟩, up, .node .ov n m j T, gs, w⟩
        else sstep A priv s
    else sstep A priv s
  | ⟨⟨.cons (.store op al off) is, v :: a :: stk, cs, ls, rts⟩, up, .node .ov n m j T, gs, w⟩ =>
    bif isTy a .i32 && isTy v (sty op) && Nat.beq n K && Tm.beq T S then
      match slot K S a off (ssz op) with
      | some p =>
        bif frameOk F S m j then
          .next ⟨⟨is, stk, cs, ls, rts⟩, up, .node .ov n m (put op p (fp K S) v j) T, gs, w⟩
        else .bad
      | none =>
        bif accOk F Q m a off (ssz op) then
          .next ⟨⟨is, stk, cs, ls, rts⟩, up, .node .ov n (mkSto op off m a v) j T, gs, w⟩
        else sstep A priv s
    else sstep A priv s
  | s => sstep A priv s

section
variable (I : Interp σ) (ρ : Nat → D σ) (A : Module)

theorem accOk_sound {F : Facts} {Q : List Acc} {m a : Tm} {off sz lo hi : Nat} (hF : Holds I ρ F)
    (hQ : ∀ q, q ∈ Q → AccOK I ρ lo hi q) (h : accOk F Q m a off sz = true) :
    adr I ρ a + off + sz ≤ (eval I ρ m).mem.size ∧ (adr I ρ a + off + sz ≤ lo ∨ hi ≤ adr I ρ a + off ∨ hi ≤ lo) := by
  simp only [accOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  have hp := place_sound I ρ a off
  have h2 := known_sound I ρ hF h2
  rw [eval_mkInb, tb_b] at h2
  have h2 := of_decide_eq_true h2
  obtain ⟨q, hq, h1⟩ := List.any_eq_true.mp h1
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
  obtain ⟨⟨⟨e, l1⟩, l2⟩, h3⟩ := h1
  have e := Tm.eq_of_beq e
  have l1 := Nat.le_of_ble_eq_true l1
  have l2 := Nat.le_of_ble_eq_true l2
  have h3 := known_sound I ρ hF h3
  rw [eval_mkInb, tb_b] at h3
  have h3 := of_decide_eq_true h3
  have h4 := hQ q hq
  unfold AccOK at h4
  unfold adr at *
  rw [e] at h4 h3
  have h4 := h4 (by omega)
  constructor
  · omega
  · omega

/-- other terms with the same values describe the same state -/
theorem den_top {is : Instrs} {t t' : Tm} {stk ls gs : List Tm} {cs : List SCtl} {rts : List ValType}
    {up : List SFr} {mem mem' w : Tm} {c : St σ} (h : Den I ρ ⟨⟨is, t :: stk, cs, ls, rts⟩, up, mem, gs, w⟩ c)
    (e : eval I ρ t = eval I ρ t') : Den I ρ ⟨⟨is, t' :: stk, cs, ls, rts⟩, up, mem, gs, w⟩ c := by
  refine ⟨?_, h.2⟩
  rw [h.1]
  simp only [dFr, vls_cons, vl, e]

theorem den_mem {fr : SFr} {gs : List Tm} {up : List SFr} {mem mem' w : Tm} {c : St σ}
    (h : Den I ρ ⟨fr, up, mem, gs, w⟩ c) (e : eval I ρ mem = eval I ρ mem') : Den I ρ ⟨fr, up, mem', gs, w⟩ c :=
  ⟨h.1, h.2.1, by have := h.2.2.1; rw [e] at this; exact this, h.2.2.2⟩

/-- **The machine does what the step with a split memory says.** -/
theorem fstep_sound {priv : Bool} {K hi : Nat} {S : Tm} {F : Facts} {Q : List Acc} {s : SSt} {c : St σ}
    (hd : Den I ρ s c) (hp : priv = true → I.host.indirect = none) (hF : Holds I ρ F) (hS : adr I ρ S = hi)
    (hK : K ≤ hi) (hQ : ∀ q, q ∈ Q → AccOK I ρ (hi - K) hi q) :
    DOut I ρ (fstep A priv K S F Q s) (mstep A I.host c) := by
  have gen := sstep_sound I ρ A hd hp
  unfold fstep
  split
  · rename_i op al off is a stk cs ls rts up n m j T gs w
    cases h : (isTy a .i32 && Nat.beq n K && Tm.beq T S) with
    | false => exact gen
    | true =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨ht, hn⟩, hT⟩ := h
      have hn := Nat.eq_of_beq_eq_true hn
      have hT := Tm.eq_of_beq hT
      subst hn; subst hT
      have em : eval I ρ (.node .ov n m j T) = .m (over (hi - n) hi (eval I ρ m).mem (eval I ρ j).mem) := by
        simp only [eval, evalNode, ← hS]; rfl
      -- the plain step, once the address is known to be in range
      have key : ∀ t, adr I ρ a + off + lsz op ≤ (eval I ρ m).mem.size →
          eval I ρ t = .v (rd op (over (hi - n) hi (eval I ρ m).mem (eval I ρ j).mem) (adr I ρ a + off)) →
          DOut I ρ (.next ⟨⟨is, t :: stk, cs, ls, rts⟩, up, .node .ov n m j T, gs, w⟩) (mstep A I.host c) := by
        intro t hr ev
        have g := gen
        simp only [sstep, plainS, ht, Bool.cond_true, DOut, eval_mkInb, tb_b, em, mem_m, size_over] at g
        rw [decide_eq_true (by unfold adr at hr; omega)] at g
        simp only [Bool.cond_true, Ctx.k, DOut] at g
        obtain ⟨c', e1, e2⟩ := g
        refine ⟨c', e1, den_top I ρ (mem' := .nil) e2 ?_⟩
        rw [eval_mkFwd I ρ _ _ _ _ (by rw [em]; simp only [mem_m, size_over]; unfold adr at hr; omega), ev, em]
        rfl
      simp only [Bool.cond_true]
      split
      · rename_i p hs
        cases hf : frameOk F T m j with
        | false => trivial
        | true =>
          simp only [frameOk, Bool.and_eq_true, decide_eq_true_eq] at hf
          obtain ⟨f1, f2⟩ := hf
          have f1 := known_sound I ρ hF f1
          have f2 := known_sound I ρ hF f2
          rw [eval_mkInb, tb_b] at f1 f2
          have f1 := of_decide_eq_true f1
          have f2 := of_decide_eq_true f2
          obtain ⟨p1, p2⟩ := slot_sound I ρ hs (by rw [hS]; exact hK)
          have p3 := adr_fp I ρ (K := n) (S := T) (by rw [hS]; exact hK)
          have hS' := hS
          unfold adr at hS'
          rw [hS'] at f1 f2
          rw [hS] at p1 p3
          simp only [Bool.cond_true]
          apply key _ (by omega)
          rw [eval_mkFwd I ρ _ _ _ _ (by unfold adr at p3; omega)]
          rw [rd_over_in _ _ _ _ _ _ (by omega) (by omega) (by omega)]
          unfold adr at p3 p1
          rw [p3, ← p1]; rfl
      · cases ha : accOk F Q m a off (lsz op) with
        | false => exact gen
        | true =>
          obtain ⟨r1, r2⟩ := accOk_sound I ρ hF hQ ha
          simp only [Bool.cond_true]
          apply key _ r1
          rw [eval_mkFwd I ρ _ _ _ _ (by unfold adr at r1; omega), rd_over_out _ _ _ _ _ _ r2]
          rfl
  · rename_i op al off is v a stk cs ls rts up n m j T gs w
    cases h : (isTy a .i32 && isTy v (sty op) && Nat.beq n K && Tm.beq T S) with
    | false => exact gen
    | true =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨ht, hv⟩, hn⟩, hT⟩ := h
      have hn := Nat.eq_of_beq_eq_true hn
      have hT := Tm.eq_of_beq hT
      subst hn; subst hT
      have hty : tyOf (eval I ρ v).val = sty op := vl_ty I ρ (of_decide_eq_true hv)
      have em : ∀ m' j', eval I ρ (.node .ov n m' j' T) = .m (over (hi - n) hi (eval I ρ m').mem (eval I ρ j').mem) := by
        intro m' j'
        simp only [eval, evalNode, ← hS]; rfl
      have key : ∀ t, adr I ρ a + off + ssz op ≤ (eval I ρ m).mem.size →
          eval I ρ t = .m (wr op (over (hi - n) hi (eval I ρ m).mem (eval I ρ j).mem) (adr I ρ a + off) (eval I ρ v).val) →
          DOut I ρ (.next ⟨⟨is, stk, cs, ls, rts⟩, up, t, gs, w⟩) (mstep A I.host c) := by
        intro t hr ev
        have g := gen
        simp only [sstep, plainS, ht, hv, Bool.and_self, Bool.cond_true, DOut, eval_mkInb, tb_b, em, mem_m, size_over] at g
        rw [decide_eq_true (by unfold adr at hr; omega)] at g
        simp only [Bool.cond_true, Ctx.k, DOut] at g
        obtain ⟨c', e1, e2⟩ := g
        refine ⟨c', e1, den_mem I ρ e2 ?_⟩
        rw [eval_mkSto, ev, em]
        rfl
      simp only [Bool.cond_true]
      split
      · rename_i p hs
        cases hf : frameOk F T m j with
        | false => trivial
        | true =>
          simp only [frameOk, Bool.and_eq_true, decide_eq_true_eq] at hf
          obtain ⟨f1, f2⟩ := hf
          have f1 := known_sound I ρ hF f1
          have f2 := known_sound I ρ hF f2
          rw [eval_mkInb, tb_b] at f1 f2
          have f1 := of_decide_eq_true f1
          have f2 := of_decide_eq_true f2
          obtain ⟨p1, p2⟩ := slot_sound I ρ hs (by rw [hS]; exact hK)
          have p3 := adr_fp I ρ (K := n) (S := T) (by rw [hS]; exact hK)
          have hS' := hS
          unfold adr at hS'
          rw [hS'] at f1 f2
          rw [hS] at p1 p3
          simp only [Bool.cond_true]
          apply key _ (by omega)
          rw [em, put_sound I ρ hty, p3, ← p1]
          rw [wr_over_in _ _ _ _ _ _ _ hty (by omega) (by omega) (by omega) (by omega)]
          rfl
      · cases ha : accOk F Q m a off (ssz op) with
        | false => exact gen
        | true =>
          obtain ⟨r1, r2⟩ := accOk_sound I ρ hF hQ ha
          simp only [Bool.cond_true]
          apply key _ r1
          rw [em, eval_mkSto, wr_over_out _ _ _ _ _ _ _ hty r1 r2]
          rfl
  · exact gen

/-- what the second build touches next lies outside the frame -/
theorem accs_sound {host : Host σ} {B : Module} {K lo hi : Nat} {S : Tm} {s : SSt} {c : St σ} {Q : List Acc}
    (hd : Den I ρ s c) (hq : Quiet B host lo hi (.next c)) (h : accs K S s = some Q) :
    ∀ q, q ∈ Q → AccOK I ρ lo hi q := by
  obtain ⟨⟨code, stk, cs, ls, rts⟩, up, mem, gs, w⟩ := s
  obtain ⟨fr, u, st⟩ := c
  obtain ⟨h1, h2, hs⟩ := hd
  simp only at h1 h2 hs
  subst h1; subst h2
  have q0 := hq 0 _ rfl
  have go : ∀ (a : Tm) (off sz : Nat), 0 < sz →
      (isTy a .i32 = true → (adr I ρ a + off, sz) ∈ touches (⟨dFr I ρ ⟨code, stk, cs, ls, rts⟩, up.map (dFr I ρ), st⟩ : St σ)) →
      (bif isTy a .i32 then (bif (slot K S a off 1).isSome then none else some [acc mem a off sz]) else some []) = some Q →
      ∀ q, q ∈ Q → AccOK I ρ lo hi q := by
    intro a off sz h0 ht h q hq
    cases hc : isTy a .i32 with
    | false => rw [hc] at h; cases h; simp at hq
    | true =>
      rw [hc] at h
      simp only [Bool.cond_true] at h
      cases hs' : (slot K S a off 1).isSome with
      | true => rw [hs'] at h; simp at h
      | false =>
        rw [hs'] at h
        simp only [Bool.cond_false, Option.some.injEq] at h
        subst h
        simp only [List.mem_singleton] at hq
        subst hq
        have := q0 _ (ht hc)
        intro hr
        have hp := place_sound I ρ a off
        simp only [acc, (size_base I ρ mem).1, hs.1, mem_m] at hr ⊢
        unfold adr at *
        simp only at this
        rw [hp] at hr ⊢
        have h1 := this hr
        have h2 := h1 lo (Nat.le_refl _)
        have h3 := h1 ((D.bv .w32 (eval I ρ a)).toNat + off)
        omega
  unfold accs at h
  simp only at h
  split at h
  · rename_i op al off is a stk'
    refine go a off (lsz op) (by cases op <;> decide) ?_ h
    intro ht
    simp only [touches, dFr, vls_cons, isTy_i32 I ρ ht, List.mem_singleton, adr]
  · rename_i op al off is v a stk'
    refine go a off (ssz op) (by cases op <;> decide) ?_ h
    intro ht
    simp only [touches, dFr, vls_cons, isTy_i32 I ρ ht, List.mem_singleton, adr]
  · cases h; intro q hq; simp at hq
end

/-! ### certificates -/

inductive FPrf
  /-- run the first build `n` steps -/
  | a (n : Nat) (p : FPrf)
  | b (n : Nat) (p : FPrf)
  /-- a build forks: a script for each way -/
  | sa (p q : FPrf)
  | sb (p q : FPrf)
  /-- both builds are at cut point `k` -/
  | cut (k : Nat) (θ : List (Nat × Tm))
  /-- the facts say that `x` is `y`: put `y` for `x` -/
  | eq (x y : Tm) (p : FPrf)
  /-- the facts decide the 0/1 term `t`: put its value for it in both states -/
  | tv (t : Tm) (p : FPrf)
  | cs (t : Tm) (p q : FPrf)
  /-- the facts contradict each other -/
  | abs
  /-- both builds stop with the same outcome -/
  | fin
  /-- the first build traps (class S4 only) -/
  | tr
  /-- the first build is in a function that never returns (class S4 only) -/
  | nr
  /-- both builds call function pair `k` (only in `Sim/Stack.lean`) -/
  | call (k : Nat) (p : FPrf)

structure FCut where
  a : SSt
  b : SSt
  F : Facts
  /-- accesses that the second build made before -/
  Q : List Acc

structure FCert where
  /-- the modules, the globals at exit and the memory bound; no function pairs and no cut points -/
  base : Cert
  /-- globals at entry: those of `base`, or constants -/
  ea : List Tm
  eb : List Tm
  /-- the stack pointer at entry, and the global of the first build that holds it -/
  sp : Tm
  spi : Nat
  /-- bytes below the stack pointer that belong to frames -/
  K : Nat
  /-- the slots: a store that fills each, and its position from the bottom -/
  lay : List (StoreOp × Nat)
  /-- class S4: nothing is claimed when the first build traps -/
  dbg : Bool
  /-- functions of the first build that never return -/
  nr : List Nat
  f : Nat
  g : Nat
  script : FPrf
  cuts : List (FCut × FPrf)

def advF (A : Module) (priv : Bool) (K : Nat) (S : Tm) (F : Facts) (Q : List Acc) : Nat → SOut → Option SOut
  | 0, x => some x
  | n+1, x => match reduce F x with
    | .next s => advF A priv K S F Q n (fstep A priv K S F Q s)
    | _ => none

def advB (B : Module) (priv : Bool) (K : Nat) (S : Tm) (F : Facts) : Nat → List Acc → SOut → Option (List Acc × SOut)
  | 0, Q, y => some (Q, y)
  | n+1, Q, y => match reduce F y with
    | .next s => match accs K S s with
      | some q => advB B priv K S F n (q ++ Q) (sstep B priv s)
      | none => none
    | _ => none

def mapA (f : Tm → Tm) (q : Acc) : Acc := ⟨f q.m, f q.a, q.off, q.sz⟩

def beqA (p q : Acc) : Bool := Tm.beq p.m q.m && Tm.beq p.a q.a && Nat.beq p.off q.off && Nat.beq p.sz q.sz

/-- the stack pointer of a state with a split memory -/
def spOf (s : SSt) : Tm := match s.mem with
  | .node .ov _ _ _ S => S
  | t => t

/-- the globals of the first build at a trap: the stack pointer may still be that of an inner frame -/
def trapG (C : FCert) (S : Tm) (g : List Tm) : List Tm := g.set C.spi S

/-- replay a script; `S` is the stack pointer at entry -/
def fcheck (C : FCert) : FPrf → Tm → Facts → List Acc → SOut → SOut → Bool → Bool
  | .a n p, S, F, Q, x, y, pa => match advF C.base.A C.base.priv C.K S F Q n x with
    | some x => fcheck C p S F Q x y (pa || Nat.blt 0 n)
    | none => false
  | .b n p, S, F, Q, x, y, pa => match advB C.base.B C.base.priv C.K S F n Q y with
    | some (Q, y) => fcheck C p S F Q x y pa
    | none => false
  | .sa p q, S, F, Q, x, y, pa => match reduce F x with
    | .fork t x1 x2 => fcheck C p S (asm t true F) Q x1 y pa && fcheck C q S (asm t false F) Q x2 y pa
    | _ => false
  | .sb p q, S, F, Q, x, y, pa => match reduce F y with
    | .fork t y1 y2 => fcheck C p S (asm t true F) Q x y1 pa && fcheck C q S (asm t false F) Q x y2 pa
    | _ => false
  | .eq u v p, S, F, Q, x, y, pa =>
    same F u v && fcheck C p (repl u v S) (eqF u v F) (Q.map (mapA (repl u v))) (mapO (repl u v) x) (mapO (repl u v) y) pa
  | .tv t p, S, F, Q, x, y, pa => match known F t with
    | some b =>
      let u := cst .w32 (bif b then 1 else 0)
      isBool t && fcheck C p (repl t u S) F (Q.map (mapA (repl t u))) (mapO (repl t u) x) (mapO (repl t u) y) pa
    | none => false
  | .cs t p q, S, F, Q, x, y, pa => fcheck C p S (asm t true F) Q x y pa && fcheck C q S (asm t false F) Q x y pa
  | .abs, _, F, _, _, _, _ => absurdF F
  | .cut k θ, S, F, Q, x, y, pa => match C.cuts[k]?, reduce F x, reduce F y with
    | some (c, _), .next s, .next t =>
      let θ := θ ++ (bindS c.a s ++ bindS c.b t)
      pa && beqS (instS θ c.a) s && beqS (instS θ c.b) t && Tm.beq (inst θ (spOf c.a)) S &&
        (c.F.all fun p => decide (known F (inst θ p.1) = some p.2)) &&
        c.Q.all fun q => Q.any (beqA ⟨Sim.base (inst θ q.m), inst θ q.a, q.off, q.sz⟩)
    | _, _, _ => false
  | .fin, S, F, _, x, y, _ => match reduce F x, reduce F y with
    | .ok vs (.node .ov n m _ T) g w, .ok vs' m' g' w' =>
      Nat.beq n C.K && Tm.beq T S && beqL vs vs' && Tm.beq m m' && Tm.beq w w' && sameG C.base g g'
    | .trap (.node .ov n m _ T) g w, .trap m' g' w' =>
      Nat.beq n C.K && Tm.beq T S && Tm.beq m m' && Tm.beq w w' && sameG C.base (trapG C S g) g'
    | _, _ => false
  | .tr, _, F, _, x, _, _ => C.dbg && match reduce F x with
    | .trap _ _ _ => true
    | _ => false
  | .nr, _, F, _, x, _, _ => C.dbg && match reduce F x with
    | .next s => goodSt C.base.A.nImportedFuncs C.nr s
    | _ => false
  | .call _ _, _, _, _, _, _, _ => false

/-- the memory of the first build at entry, split -/
def FCert.mem0 (C : FCert) : Tm := .node .ov C.K vM (layS (fp C.K C.sp) C.lay) C.sp

def FCert.entryF (C : FCert) : Facts := (mkInb vM C.sp 0, true) :: C.base.entryF

def FCert.okEntry (C : FCert) : Bool :=
  match startS C.base.A C.f C.ea, startS C.base.B C.g C.eb with
  | some s, some t =>
    decide (C.base.A.funcType C.f = C.base.B.funcType C.g) &&
    (match C.base.A.funcType C.f with
      | some ft => Nat.ble ft.params.length 1000
      | none => false) &&
    fcheck C C.script C.sp C.entryF [] (.next { s with mem := C.mem0 }) (.next t) false
  | _, _ => false

/-- the globals at entry are those of `base` or constants; the stack pointer is one of them or a constant -/
def FCert.okG (C : FCert) : Bool :=
  C.base.okG && ((beqL C.ea C.base.ga && beqL C.eb C.base.gb) || (decide (varsG C.ea = some []) && decide (varsG C.eb = some []))) &&
  ((num .w32 C.sp).isSome || C.ea.any (Tm.beq C.sp)) && decide (ty C.sp = some .i32)

def FCert.okCut (C : FCert) (c : FCut × FPrf) : Bool :=
  fcheck C c.2 (spOf c.1.a) c.1.F c.1.Q (.next c.1.a) (.next c.1.b) false

def FCert.ok (C : FCert) : Bool := C.okG && nrOk C.base.A C.nr && C.okEntry && C.cuts.all C.okCut

/-! ### what a certificate proves -/

/-- The same outcome, except for the bytes at `lo ≤ a < hi`: both return the same values or both trap,
    with the same memory size, the same bytes outside the frame, the same world and matching globals.
    At a trap the stack pointer (global `i`) of the first build is not compared. -/
def FRel (C : Cert) (I : Interp σ) (i lo hi : Nat) : FRes σ → FRes σ → Prop
  | .ok vs st, .ok vs' st' =>
    vs = vs' ∧ Mem.EqOutside lo hi st.mem st'.mem ∧ st.world = st'.world ∧ GRel C I st.globals st'.globals
  | .trap st, .trap st' =>
    Mem.EqOutside lo hi st.mem st'.mem ∧ st.world = st'.world ∧ ∃ v, GRel C I (st.globals.set i v) st'.globals
  | .invalid, .invalid => True
  | _, _ => False

section
variable (C : FCert) (host : Host σ) (hi : Nat)
local notation "J" => itp C.base host
local notation "lo" => (hi - C.K)

/-- the runs of at most `n` steps of the first build have a matching run of the second -/
def FOK (n : Nat) (ox oy : Out σ) : Prop :=
  ∀ r, run C.base.A host n ox = some r → Quiet C.base.B host lo hi oy →
    (C.dbg = true ∧ Fails r) ∨ ∃ r', Ends C.base.B host oy r' ∧ FRel C.base J C.spi lo hi r r'

def FCutOK (n : Nat) : Prop := ∀ (k : Nat) (c : FCut) (p : FPrf), C.cuts[k]? = some (c, p) → ∀ ρ a b, Holds J ρ c.F →
  (∀ q, q ∈ c.Q → AccOK J ρ lo hi q) → adr J ρ (spOf c.a) = hi →
  Den J ρ c.a a → Den J ρ c.b b → FOK C host hi n (.next a) (.next b)

theorem advF_sound {F : Facts} {Q : List Acc} {S : Tm} {ρ : Nat → D σ} (hF : Holds J ρ F)
    (hp : C.base.priv = true → host.indirect = none) (hS : adr J ρ S = hi) (hK : C.K ≤ hi)
    (hQ : ∀ q, q ∈ Q → AccOK J ρ lo hi q) :
    ∀ (n : Nat) {x x' : SOut} {o : Out σ}, advF C.base.A C.base.priv C.K S F Q n x = some x' → DOut J ρ x o →
    ∃ o', DOut J ρ x' o' ∧ ∀ k r, run C.base.A host k o = some r → ∃ j, j + n ≤ k ∧ run C.base.A host j o' = some r
  | 0, x, x', o, h, hd => by
    simp only [advF, Option.some.injEq] at h; subst h
    exact ⟨o, hd, fun k r hr => ⟨k, by omega, hr⟩⟩
  | n+1, x, x', o, h, hd => by
    simp only [advF] at h
    split at h
    · rename_i s hs
      have h1 := reduce_sound J ρ hF hd
      rw [hs] at h1
      obtain ⟨c, hc, hden⟩ := h1
      subst hc
      obtain ⟨o', h2, h3⟩ := advF_sound hF hp hS hK hQ n h (fstep_sound J ρ C.base.A hden hp hF hS hK hQ)
      refine ⟨o', h2, ?_⟩
      intro k r hr
      cases k with
      | zero => simp [run] at hr
      | succ k =>
        obtain ⟨j, hj, hr'⟩ := h3 k r hr
        exact ⟨j, by omega, hr'⟩
    · contradiction

theorem advB_sound {F : Facts} {S : Tm} {ρ : Nat → D σ} (hF : Holds J ρ F)
    (hp : C.base.priv = true → host.indirect = none) :
    ∀ (n : Nat) {Q Q' : List Acc} {y y' : SOut} {o : Out σ}, advB C.base.B C.base.priv C.K S F n Q y = some (Q', y') →
      DOut J ρ y o → Quiet C.base.B host lo hi o → (∀ q, q ∈ Q → AccOK J ρ lo hi q) →
    ∃ o', DOut J ρ y' o' ∧ Quiet C.base.B host lo hi o' ∧ (∀ q, q ∈ Q' → AccOK J ρ lo hi q) ∧
      ∀ r, Ends C.base.B host o' r → Ends C.base.B host o r
  | 0, Q, Q', y, y', o, h, hd, hq, hQ => by
    simp only [advB, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    subst h1; subst h2
    exact ⟨o, hd, hq, hQ, fun r hr => hr⟩
  | n+1, Q, Q', y, y', o, h, hd, hq, hQ => by
    simp only [advB] at h
    split at h
    · rename_i s hs
      split at h
      · rename_i q ha
        have h1 := reduce_sound J ρ hF hd
        rw [hs] at h1
        obtain ⟨c, hc, hden⟩ := h1
        subst hc
        have hA := accs_sound J ρ hden hq ha
        obtain ⟨o', h2, h3, h4, h5⟩ := advB_sound hF hp n h (sstep_sound J ρ C.base.B hden hp) hq.step (by
          intro q' hq'
          rcases List.mem_append.mp hq' with h | h
          · exact hA q' h
          · exact hQ q' h)
        exact ⟨o', h2, h3, h4, fun r hr => Ends.step (h5 r hr)⟩
      · contradiction
    · contradiction

theorem beqA_eq {p q : Acc} (h : beqA p q = true) : p = q := by
  obtain ⟨m, a, o, s⟩ := p
  obtain ⟨m', a', o', s'⟩ := q
  simp only [beqA, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  rw [Tm.eq_of_beq h1, Tm.eq_of_beq h2, Nat.eq_of_beq_eq_true h3, Nat.eq_of_beq_eq_true h4]

theorem over_eval {ρ : Nat → D σ} {S m j : Tm} (hS : adr J ρ S = hi) :
    eval J ρ (.node .ov C.K m j S) = .m (over lo hi (eval J ρ m).mem (eval J ρ j).mem) := by
  subst hS; rfl

theorem fcheck_sound (hp : C.base.priv = true → host.indirect = none) (hK : C.K ≤ hi) (hV : nrOk C.base.A C.nr = true) (N : Nat)
    (hN : ∀ n, n < N → FCutOK C host hi n) :
    ∀ (p : FPrf) (S : Tm) (F : Facts) (Q : List Acc) (x y : SOut) (pa : Bool), fcheck C p S F Q x y pa = true →
    ∀ ρ, Holds J ρ F → (∀ q, q ∈ Q → AccOK J ρ lo hi q) → adr J ρ S = hi →
    ∀ ox oy, DOut J ρ x ox → DOut J ρ y oy → ∀ n, n ≤ N → (pa = true → n < N) → FOK C host hi n ox oy
  | .a k p, S, F, Q, x, y, pa, h, ρ, hF, hQ, hS, ox, oy, hx, hy, n, hn, hpa => by
    simp only [fcheck] at h
    split at h
    · rename_i x' hx'
      obtain ⟨o', h1, h2⟩ := advF_sound C host hi hF hp hS hK hQ k hx' hx
      intro r hr hq
      obtain ⟨j, hj, hr'⟩ := h2 n r hr
      refine fcheck_sound hp hK hV N hN p S F Q x' y _ h ρ hF hQ hS o' oy h1 hy j (by omega) ?_ r hr' hq
      intro he
      simp only [Bool.or_eq_true] at he
      rcases he with he | he
      · have := hpa he; omega
      · have : 0 < k := Nat.le_of_ble_eq_true he
        omega
    · contradiction
  | .b k p, S, F, Q, x, y, pa, h, ρ, hF, hQ, hS, ox, oy, hx, hy, n, hn, hpa => by
    simp only [fcheck] at h
    split at h
    · rename_i Q' y' hy'
      intro r hr hq
      obtain ⟨o', h1, h2, h3, h4⟩ := advB_sound C host hi hF hp k hy' hy hq hQ
      rcases fcheck_sound hp hK hV N hN p S F Q' x y' pa h ρ hF h3 hS ox o' hx h1 n hn hpa r hr h2 with h5 | ⟨r', h5, h6⟩
      · exact Or.inl h5
      · exact Or.inr ⟨r', h4 r' h5, h6⟩
    · contradiction
  | .sa p q, S, F, Q, x, y, pa, h, ρ, hF, hQ, hS, ox, oy, hx, hy, n, hn, hpa => by
    simp only [fcheck] at h
    split at h
    · rename_i t x1 x2 hr
      simp only [Bool.and_eq_true] at h
      have h1 := reduce_sound J ρ hF hx
      rw [hr] at h1
      simp only [DOut] at h1
      cases ht : (eval J ρ t).tb with
      | true =>
        rw [ht] at h1
        exact fcheck_sound hp hK hV N hN p S _ Q x1 y pa h.1 ρ (asm_sound J ρ hF ht) hQ hS ox oy h1 hy n hn hpa
      | false =>
        rw [ht] at h1
        exact fcheck_sound hp hK hV N hN q S _ Q x2 y pa h.2 ρ (asm_sound J ρ hF ht) hQ hS ox oy h1 hy n hn hpa
    · contradiction
  | .sb p q, S, F, Q, x, y, pa, h, ρ, hF, hQ, hS, ox, oy, hx, hy, n, hn, hpa => by
    simp only [fcheck] at h
    split at h
    · rename_i t y1 y2 hr
      simp only [Bool.and_eq_true] at h
      have h1 := reduce_sound J ρ hF hy
      rw [hr] at h1
      simp only [DOut] at h1
      cases ht : (eval J ρ t).tb with
      | true =>
        rw [ht] at h1
        exact fcheck_sound hp hK hV N hN p S _ Q x y1 pa h.1 ρ (asm_sound J ρ hF ht) hQ hS ox oy hx h1 n hn hpa
      | false =>
        rw [ht] at h1
        exact fcheck_sound hp hK hV N hN q S _ Q x y2 pa h.2 ρ (asm_sound J ρ hF ht) hQ hS ox oy hx h1 n hn hpa
    · contradiction
  | .eq u v p, S, F, Q, x, y, pa, h, ρ, hF, hQ, hS, ox, oy, hx, hy, n, hn, hpa => by
    simp only [fcheck, Bool.and_eq_true] at h
    have e := same_sound J ρ hF h.1
    refine fcheck_sound hp hK hV N hN p _ _ _ _ _ pa h.2 ρ (eqF_sound J ρ hF e) ?_ ?_ ox oy
      (mapO_sound J ρ (eval_repl J ρ e) hx) (mapO_sound J ρ (eval_repl J ρ e) hy) n hn hpa
    · intro q hq
      obtain ⟨q', h1, h2⟩ := List.mem_map.mp hq
      subst h2
      have := hQ q' h1
      simp only [AccOK, mapA, adr, eval_repl J ρ e] at this ⊢
      exact this
    · simp only [adr, eval_repl J ρ e]; exact hS
  | .tv t p, S, F, Q, x, y, pa, h, ρ, hF, hQ, hS, ox, oy, hx, hy, n, hn, hpa => by
    simp only [fcheck] at h
    split at h
    · rename_i b hb
      simp only [Bool.and_eq_true] at h
      have e : eval J ρ t = eval J ρ (cst .w32 (bif b then 1 else 0)) := by
        rw [isBool_sound J ρ h.1, known_sound J ρ hF hb, eval_cst]
        cases b <;> rfl
      refine fcheck_sound hp hK hV N hN p _ _ _ _ _ pa h.2 ρ hF ?_ ?_ ox oy
        (mapO_sound J ρ (eval_repl J ρ e) hx) (mapO_sound J ρ (eval_repl J ρ e) hy) n hn hpa
      · intro q hq
        obtain ⟨q', h1, h2⟩ := List.mem_map.mp hq
        subst h2
        have := hQ q' h1
        simp only [AccOK, mapA, adr, eval_repl J ρ e] at this ⊢
        exact this
      · simp only [adr, eval_repl J ρ e]; exact hS
    · contradiction
  | .cs t p q, S, F, Q, x, y, pa, h, ρ, hF, hQ, hS, ox, oy, hx, hy, n, hn, hpa => by
    simp only [fcheck, Bool.and_eq_true] at h
    cases ht : (eval J ρ t).tb with
    | true => exact fcheck_sound hp hK hV N hN p S _ Q x y pa h.1 ρ (asm_sound J ρ hF ht) hQ hS ox oy hx hy n hn hpa
    | false => exact fcheck_sound hp hK hV N hN q S _ Q x y pa h.2 ρ (asm_sound J ρ hF ht) hQ hS ox oy hx hy n hn hpa
  | .abs, S, F, Q, x, y, pa, h, ρ, hF, hQ, hS, ox, oy, hx, hy, n, hn, hpa => by
    simp only [fcheck] at h
    exact absurd hF (absurdF_sound J ρ h)
  | .cut k θ, S, F, Q, x, y, pa, h, ρ, hF, hQ, hS, ox, oy, hx, hy, n, hn, hpa => by
    simp only [fcheck] at h
    split at h
    · rename_i c p' s t hc hs ht
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h5⟩, h4⟩, h6⟩ := h
      have hx' := reduce_sound J ρ hF hx
      have hy' := reduce_sound J ρ hF hy
      rw [hs] at hx'
      rw [ht] at hy'
      obtain ⟨a, e1, d1⟩ := hx'
      obtain ⟨b, e2, d2⟩ := hy'
      subst e1; subst e2
      rw [← beqS_sound h2] at d1
      rw [← beqS_sound h3] at d2
      refine hN n (hpa h1) k c p' hc (under J ρ _) a b ?_ ?_ ?_ (den_inst J ρ _ d1) (den_inst J ρ _ d2)
      · intro q hq
        have := of_decide_eq_true (List.all_eq_true.mp h4 q hq)
        have := known_sound J ρ hF this
        rw [eval_inst] at this
        exact this
      · intro q hq
        obtain ⟨q', hq', e⟩ := List.any_eq_true.mp (List.all_eq_true.mp h6 q hq)
        have e := beqA_eq e
        have := hQ q' hq'
        rw [← e] at this
        simp only [AccOK, adr, (size_base J ρ _).1, eval_inst] at this
        exact this
      · rw [← Tm.eq_of_beq h5] at hS
        simp only [adr, eval_inst] at hS
        exact hS
    · contradiction
  | .tr, S, F, Q, x, y, pa, h, ρ, hF, hQ, hS, ox, oy, hx, hy, n, hn, hpa => by
    simp only [fcheck, Bool.and_eq_true] at h
    obtain ⟨hd, h⟩ := h
    split at h
    · rename_i m g w h1
      have hx' := reduce_sound J ρ hF hx
      rw [h1] at hx'
      obtain ⟨st, o1, _⟩ := hx'
      subst o1
      intro r hr _
      have : r = .trap st := by cases n <;> simpa [run] using hr.symm
      subst this
      exact Or.inl ⟨hd, fun _ _ h => by cases h⟩
    · contradiction
  | .nr, S, F, Q, x, y, pa, h, ρ, hF, hQ, hS, ox, oy, hx, hy, n, hn, hpa => by
    simp only [fcheck, Bool.and_eq_true] at h
    obtain ⟨hd, h⟩ := h
    split at h
    · rename_i s h1
      have hx' := reduce_sound J ρ hF hx
      rw [h1] at hx'
      obtain ⟨c, o1, hc⟩ := hx'
      subst o1
      intro r hr _
      exact Or.inl ⟨hd, never_ok C.base.A host hV n _ r (goodSt_sound J ρ h hc) hr⟩
    · contradiction
  | .call _ _, S, F, Q, x, y, pa, h, _, _, _, _, _, _, _, _, _, _, _ => by simp [fcheck] at h
  | .fin, S, F, Q, x, y, pa, h, ρ, hF, hQ, hS, ox, oy, hx, hy, n, hn, hpa => by
    simp only [fcheck] at h
    have hx' := reduce_sound J ρ hF hx
    have hy' := reduce_sound J ρ hF hy
    split at h
    · rename_i vs k m j T g w vs' m' g' w' h1 h2
      rw [h1] at hx'
      rw [h2] at hy'
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨⟨⟨ek, et⟩, e1⟩, e2⟩, e3⟩, e4⟩ := h
      have ek := Nat.eq_of_beq_eq_true ek
      have et := Tm.eq_of_beq et
      subst ek; subst et
      obtain ⟨st, o1, d1, d2, d3⟩ := hx'
      obtain ⟨st', o2, d1', d2', d3'⟩ := hy'
      subst o1; subst o2
      intro r hr _
      have : r = .ok (vls J ρ vs) st := by cases n <;> simpa [run] using hr.symm
      subst this
      refine Or.inr ⟨_, ⟨0, rfl⟩, by rw [beqL_sound e1], ?_, ?_, ?_⟩
      · rw [over_eval C host hi hS, Tm.eq_of_beq e2, d1'] at d1
        have := (D.m.inj d1).symm
        rw [this]; exact over_outside _ _ _ _
      · rw [← Tm.eq_of_beq e3, d3] at d3'; simpa using d3'
      · rw [d2, d2']; exact sameG_sound C.base e4
    · rename_i k m j T g w m' g' w' h1 h2
      rw [h1] at hx'
      rw [h2] at hy'
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨⟨ek, et⟩, e2⟩, e3⟩, e4⟩ := h
      have ek := Nat.eq_of_beq_eq_true ek
      have et := Tm.eq_of_beq et
      subst ek; subst et
      obtain ⟨st, o1, d1, d2, d3⟩ := hx'
      obtain ⟨st', o2, d1', d2', d3'⟩ := hy'
      subst o1; subst o2
      intro r hr _
      have : r = .trap st := by cases n <;> simpa [run] using hr.symm
      subst this
      refine Or.inr ⟨_, ⟨0, rfl⟩, ?_, ?_, vl J ρ T, ?_⟩
      · rw [over_eval C host hi hS, Tm.eq_of_beq e2, d1'] at d1
        have := (D.m.inj d1).symm
        rw [this]; exact over_outside _ _ _ _
      · rw [← Tm.eq_of_beq e3, d3] at d3'; simpa using d3'
      · have := sameG_sound C.base (I := J) (ρ := ρ) e4
        rw [d2, d2']
        have e : vls J ρ (trapG C T g) = (vls J ρ g).set C.spi (vl J ρ T) := List.map_set
        rw [← e]; exact this
    · contradiction

theorem all_cuts (hC : C.ok = true) (hp : C.base.priv = true → host.indirect = none) (hK : C.K ≤ hi) :
    ∀ n, FCutOK C host hi n := by
  simp only [FCert.ok, Bool.and_eq_true] at hC
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro k c p hk ρ a b hF hQ hS da db
    have := List.all_eq_true.mp hC.2 (c, p) (List.mem_of_getElem? hk)
    exact fcheck_sound C host hi hp hK hC.1.1.2 n ih p _ c.F c.Q _ _ false this ρ hF hQ hS _ _ ⟨a, rfl, da⟩ ⟨b, rfl, db⟩ n
      (Nat.le_refl _) (by simp)

/-- **What an accepted certificate proves.** Take arguments of the declared types and two stores with
    the same memory and world and with globals as in the certificate. Let `hi` be the stack pointer,
    at most the memory size and at least the size `K` of the frames. Suppose that the second build
    touches nothing in the frame (`Apart`). If both invocations finish, each within its own
    budget, then they have the same outcome outside the frame; or the certificate is of
    class S4 and the first build does not return. -/
theorem FCert.finished (hC : C.ok = true) (hp : C.base.priv = true → host.indirect = none) {ft : FuncType}
    (hft : C.base.A.funcType C.f = some ft) (args : List Value) (hty : args.map tyOf = ft.params) (st st' : Store σ)
    (sm : st.mem = st'.mem) (sw : st.world = st'.world) (ρg : Nat → D σ) (g1 : st.globals = vls J ρg C.ea)
    (g2 : st'.globals = vls J ρg C.eb) (hmin : C.base.min ≤ st.mem.size) (hS : adr J ρg C.sp = hi) (hK : C.K ≤ hi)
    (hM : hi ≤ st.mem.size) (sep : Apart C.base.B host C.g args st' lo hi) (l r : Nat)
    (ha : invoke host l C.base.A C.f args st ≠ .oof) (hb : invoke host r C.base.B C.g args st' ≠ .oof) :
    (C.dbg = true ∧ Fails (invoke host l C.base.A C.f args st)) ∨
      FRel C.base J C.spi lo hi (invoke host l C.base.A C.f args st) (invoke host r C.base.B C.g args st') := by
  have hok := hC
  simp only [FCert.ok, FCert.okG, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨hG, hE⟩, hSp⟩, hTy⟩, hV⟩, h0⟩, hcuts⟩ := hok
  obtain ⟨vA0, vB0⟩ := okG_var (σ := σ) C.base hG
  have vAB : VarOrConst σ C.ea ∧ VarOrConst σ C.eb := by
    rcases Bool.or_eq_true _ _ ▸ hE with h | h
    · simp only [Bool.and_eq_true] at h
      rw [beqL_sound h.1, beqL_sound h.2]; exact ⟨vA0, vB0⟩
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨consts_var h.1, consts_var h.2⟩
  obtain ⟨vA, vB⟩ := vAB
  have vS : VarOrConst σ [C.sp] := by
    intro t ht
    simp only [List.mem_singleton] at ht
    subst ht
    rcases Bool.or_eq_true _ _ ▸ hSp with h | h
    · right
      obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp h
      intro I ρ ρ'
      rw [num_sound I ρ hn, num_sound I ρ' hn]
    · obtain ⟨t, ht, e⟩ := List.any_eq_true.mp h
      have := vA t ht
      rw [← Tm.eq_of_beq e] at this
      exact this
  simp only [FCert.okEntry] at h0
  split at h0
  · rename_i s t hs ht
    simp only [hft, Bool.and_eq_true, decide_eq_true_eq] at h0
    obtain ⟨⟨hft', hlen⟩, hchk⟩ := h0
    have hft' := hft'.symm
    have hlen := Nat.le_of_ble_eq_true hlen
    obtain ⟨nf, fn, hfn⟩ := startS_defined hs
    obtain ⟨ng, gn, hgn⟩ := startS_defined ht
    obtain ⟨n, rA⟩ := invoke_run C.base.A host l C.f args st ft fn nf hft hfn ha
    have rB := invoke_run C.base.B host r C.g args st' ft gn ng hft' hgn hb
    have hargs : vls J (entryρ args st ρg) (argsS ft.params 0) = args := by
      apply argsS_vls J _ ft.params 0 args hty
      intro j v hj
      have hj2 : j < args.length := (List.getElem?_eq_some_iff.mp hj).1
      have hl2 : args.length = ft.params.length := by rw [← hty, List.length_map]
      simp only [entryρ, Nat.zero_add]
      rw [if_pos (by omega), hj]
    have dA := entry_store J args st ρg vA st rfl rfl g1
    have dB := entry_store J args st ρg vB st' sm.symm sw.symm g2
    have hS' : adr J (entryρ args st ρg) C.sp = hi := by
      have h1 := entry_glob J args st ρg vS
      simp only [vls, List.map_cons, List.map_nil, List.cons.injEq, and_true] at h1
      have h2 := vl_i32 J (entryρ args st ρg) (of_decide_eq_true hTy)
      have h3 := vl_i32 J ρg (of_decide_eq_true hTy)
      rw [h2, h3] at h1
      rw [← hS]
      exact congrArg BitVec.toNat (Value.i32.inj h1)
    have dA' : DStore J (entryρ args st ρg) C.mem0 C.ea vW st := by
      refine ⟨?_, dA.2⟩
      rw [FCert.mem0, over_eval C host hi hS', layS_sound, over_self, ← dA.1]
      rfl
    have hF : Holds J (entryρ args st ρg) C.entryF := by
      intro p hp
      simp only [FCert.entryF, List.mem_cons] at hp
      rcases hp with hp | hp
      · subst hp
        simp only [eval_mkInb, tb_b]
        apply decide_eq_true
        rw [dA.1, mem_m]
        unfold adr at hS'
        omega
      · unfold Cert.entryF at hp
        cases hz : Nat.beq C.base.min 0 with
        | true => rw [hz] at hp; simp at hp
        | false =>
          rw [hz] at hp
          simp only [Bool.cond_false, List.mem_singleton] at hp
          subst hp
          simp only [minF, eval_mkInb, tb_b]
          apply decide_eq_true
          rw [dA.1, eval_cst]
          simp only [D.bv_ofBv, BitVec.toNat_ofNat, mem_m, Nat.zero_mod]
          omega
    have sA := start_sound C.base.A C.f C.ea s fn ft st J _ args hargs hs hfn hft dA
    have sA' : Den J (entryρ args st ρg) { s with mem := C.mem0 } (start fn ft.results args st) :=
      ⟨sA.1, sA.2.1, dA'.1, sA.2.2.2⟩
    have sB := start_sound C.base.B C.g C.eb t gn ft st' J _ args hargs ht hgn hft' dB
    have quiet := sep gn ft hgn hft'
    rcases fcheck_sound C host hi hp hK hV n (fun k _ => all_cuts C host hi hC hp hK k) C.script C.sp C.entryF [] _ _ false
      hchk _ hF (by intro q hq; simp at hq) hS' _ _ ⟨_, rfl, sA'⟩ ⟨_, rfl, sB⟩ n (Nat.le_refl _) (by simp) _ rA quiet with
      h | ⟨r', e1, e2⟩
    · exact Or.inl h
    · right; rw [Ends.unique rB e1]; exact e2
  · contradiction
end

theorem FCert.sure (C : FCert) (host : Host σ) (hd : C.dbg = false) {P : Prop} {r : FRes σ}
    (h : (C.dbg = true ∧ Fails r) ∨ P) : P := by
  rcases h with ⟨h, _⟩ | h
  · rw [hd] at h; contradiction
  · exact h
theorem FCert.or_fails (C : FCert) (host : Host σ) {P : Prop} {r : FRes σ}
    (h : (C.dbg = true ∧ Fails r) ∨ P) : Fails r ∨ P := by
  rcases h with ⟨_, h⟩ | h
  · exact Or.inl h
  · exact Or.inr h

/-! ### the same with equal globals -/

/-- The same outcome outside the bytes `lo ≤ a < hi`: both return the same values or both trap, with the
    same bytes elsewhere, the same memory size, globals and world. At a trap, global `i` (the stack
    pointer) of the first build is not compared. -/
def SameOutside (i lo hi : Nat) : FRes σ → FRes σ → Prop
  | .ok vs st, .ok vs' st' =>
    vs = vs' ∧ Mem.EqOutside lo hi st.mem st'.mem ∧ st.world = st'.world ∧ st.globals = st'.globals
  | .trap st, .trap st' =>
    Mem.EqOutside lo hi st.mem st'.mem ∧ st.world = st'.world ∧ ∃ v, st.globals.set i v = st'.globals
  | .invalid, .invalid => True
  | _, _ => False

theorem FRel.same {C : Cert} {I : Interp σ} {i lo hi : Nat} (h : C.ga = C.gb) : ∀ {r r' : FRes σ},
    FRel C I i lo hi r r' → SameOutside i lo hi r r'
  | .ok vs st, .ok vs' st', ⟨e1, e2, e3, ρ, e4, e5⟩ => ⟨e1, e2, e3, by rw [e4, e5, h]⟩
  | .trap st, .trap st', ⟨e2, e3, v, ρ, e4, e5⟩ => ⟨e2, e3, v, by rw [e4, e5, h]⟩
  | .invalid, .invalid, _ => trivial
  | .ok _ _, .trap _, e => e.elim
  | .ok _ _, .exit _ _, e => e.elim
  | .ok _ _, .oof, e => e.elim
  | .ok _ _, .invalid, e => e.elim
  | .ok _ _, .unsupported, e => e.elim
  | .trap _, .ok _ _, e => e.elim
  | .trap _, .exit _ _, e => e.elim
  | .trap _, .oof, e => e.elim
  | .trap _, .invalid, e => e.elim
  | .trap _, .unsupported, e => e.elim
  | .invalid, .ok _ _, e => e.elim
  | .invalid, .trap _, e => e.elim
  | .invalid, .exit _ _, e => e.elim
  | .invalid, .oof, e => e.elim
  | .invalid, .unsupported, e => e.elim
  | .exit _ _, r, e => by cases r <;> exact e.elim
  | .oof, r, e => by cases r <;> exact e.elim
  | .unsupported, r, e => by cases r <;> exact e.elim

/-- without a frame, and with the stack pointer compared at traps too, this is the relation of class S2 -/
theorem FRel.rel {C : Cert} {I : Interp σ} {i : Nat} (hi : C.ga.length ≤ i) : ∀ {r r' : FRes σ},
    FRel C I i 0 0 r r' → RRel C I r r'
  | .ok vs st, .ok vs' st', ⟨e1, e2, e3, e4⟩ =>
    ⟨e1, (Mem.EqOn.eq (e2.mono fun _ _ => Or.inr (Nat.zero_le _))).symm, e3, e4⟩
  | .trap st, .trap st', ⟨e2, e3, v, ρ, e4, e5⟩ => by
    refine ⟨(Mem.EqOn.eq (e2.mono fun _ _ => Or.inr (Nat.zero_le _))).symm, e3, ρ, ?_, e5⟩
    have hl := congrArg List.length e4
    rw [List.length_set, vls, List.length_map] at hl
    rw [List.set_eq_of_length_le (by omega)] at e4
    exact e4
  | .invalid, .invalid, _ => trivial
  | .ok _ _, .trap _, e => e.elim
  | .ok _ _, .exit _ _, e => e.elim
  | .ok _ _, .oof, e => e.elim
  | .ok _ _, .invalid, e => e.elim
  | .ok _ _, .unsupported, e => e.elim
  | .trap _, .ok _ _, e => e.elim
  | .trap _, .exit _ _, e => e.elim
  | .trap _, .oof, e => e.elim
  | .trap _, .invalid, e => e.elim
  | .trap _, .unsupported, e => e.elim
  | .invalid, .ok _ _, e => e.elim
  | .invalid, .trap _, e => e.elim
  | .invalid, .exit _ _, e => e.elim
  | .invalid, .oof, e => e.elim
  | .invalid, .unsupported, e => e.elim
  | .exit _ _, r, e => by cases r <;> exact e.elim
  | .oof, r, e => by cases r <;> exact e.elim
  | .unsupported, r, e => by cases r <;> exact e.elim

/-- the values of the variables that stand for the globals of one store -/
def globρ (gs : List Value) (i : Nat) : D σ := match gs[i - 1100]? with | some v => .v v | none => .l []

theorem globρ_vls (I : Interp σ) (gts : List ValType) (gs : List Value) (h : gs.map tyOf = gts) :
    gs = vls I (globρ gs) (argsS gts 1100) := by
  symm
  apply argsS_vls I _ gts 1100 _ h
  intro j v hj
  simp only [globρ, Nat.add_sub_cancel_left, hj]

/-- **Class S3** for two builds with globals of the same types, started from the same store: `sp` is the
    value of the stack pointer, global `C.spi`. -/
theorem FCert.outside (C : FCert) (host : Host σ) (gts : List ValType) (hC : C.ok = true) (hd : C.dbg = false)
    (hp : C.base.priv = true → host.indirect = none) (h1 : C.ea = argsS gts 1100) (h2 : C.eb = argsS gts 1100)
    (h3 : C.base.ga = C.base.gb) (h4 : C.sp = .leaf (.var .i32) (1100 + C.spi)) (h5 : C.base.min = 0)
    {ft : FuncType} (hft : C.base.A.funcType C.f = some ft) (args : List Value) (hty : args.map tyOf = ft.params)
    (st : Store σ) (hg : st.globals.map tyOf = gts) (sp : BitVec 32) (hsp : st.globals[C.spi]? = some (.i32 sp))
    (hK : C.K ≤ sp.toNat) (hM : sp.toNat ≤ st.mem.size)
    (sep : Apart C.base.B host C.g args st (sp.toNat - C.K) sp.toNat) (l r : Nat)
    (ha : invoke host l C.base.A C.f args st ≠ .oof) (hb : invoke host r C.base.B C.g args st ≠ .oof) :
    SameOutside C.spi (sp.toNat - C.K) sp.toNat (invoke host l C.base.A C.f args st) (invoke host r C.base.B C.g args st) := by
  have e := globρ_vls (itp C.base host) gts st.globals hg
  have hS : adr (itp C.base host) (globρ st.globals) C.sp = sp.toNat := by
    rw [h4]
    simp only [adr, eval, evalLeaf, globρ, Nat.add_sub_cancel_left, hsp, D.val, coerce_of _ _ (rfl : tyOf (.i32 sp) = .i32)]
    rfl
  rcases FCert.finished C host sp.toNat hC hp hft args hty st st rfl rfl _ (by rw [h1]; exact e) (by rw [h2]; exact e)
    (by rw [h5]; exact Nat.zero_le _) hS hK hM sep l r ha hb with ⟨h, _⟩ | h
  · rw [hd] at h; contradiction
  · exact h.same h3

/-- **Class S4** in the same setting: nothing is said when the first build, the debug build, does not return. -/
theorem FCert.checked (C : FCert) (host : Host σ) (gts : List ValType) (hC : C.ok = true)
    (hp : C.base.priv = true → host.indirect = none) (h1 : C.ea = argsS gts 1100) (h2 : C.eb = argsS gts 1100)
    (h3 : C.base.ga = C.base.gb) (h4 : C.sp = .leaf (.var .i32) (1100 + C.spi)) (h5 : C.base.min = 0)
    {ft : FuncType} (hft : C.base.A.funcType C.f = some ft) (args : List Value) (hty : args.map tyOf = ft.params)
    (st : Store σ) (hg : st.globals.map tyOf = gts) (sp : BitVec 32) (hsp : st.globals[C.spi]? = some (.i32 sp))
    (hK : C.K ≤ sp.toNat) (hM : sp.toNat ≤ st.mem.size)
    (sep : Apart C.base.B host C.g args st (sp.toNat - C.K) sp.toNat) (l r : Nat)
    (ha : invoke host l C.base.A C.f args st ≠ .oof) (hb : invoke host r C.base.B C.g args st ≠ .oof) :
    Fails (invoke host l C.base.A C.f args st) ∨
      SameOutside C.spi (sp.toNat - C.K) sp.toNat (invoke host l C.base.A C.f args st) (invoke host r C.base.B C.g args st) := by
  have e := globρ_vls (itp C.base host) gts st.globals hg
  have hS : adr (itp C.base host) (globρ st.globals) C.sp = sp.toNat := by
    rw [h4]
    simp only [adr, eval, evalLeaf, globρ, Nat.add_sub_cancel_left, hsp, D.val, coerce_of _ _ (rfl : tyOf (.i32 sp) = .i32)]
    rfl
  rcases FCert.finished C host sp.toNat hC hp hft args hty st st rfl rfl _ (by rw [h1]; exact e) (by rw [h2]; exact e)
    (by rw [h5]; exact Nat.zero_le _) hS hK hM sep l r ha hb with ⟨_, h⟩ | h
  · exact Or.inl h
  · exact Or.inr (h.same h3)

/-- Without a frame: both results are equal, or (class S4 only) the debug build does not return. -/
theorem FCert.unless_trap (C : FCert) (host : Host σ) (gts : List ValType) (hC : C.ok = true)
    (hp : C.base.priv = true → host.indirect = none) (h1 : C.ea = argsS gts 1100) (h2 : C.eb = argsS gts 1100)
    (h3 : C.base.ga = C.base.gb) (h4 : C.sp = .leaf (.con .w32) 0) (h5 : C.base.min = 0) (h6 : C.K = 0)
    (h7 : C.base.ga.length ≤ C.spi)
    {ft : FuncType} (hft : C.base.A.funcType C.f = some ft) (args : List Value) (hty : args.map tyOf = ft.params)
    (st : Store σ) (hg : st.globals.map tyOf = gts) (l r : Nat)
    (ha : invoke host l C.base.A C.f args st ≠ .oof) (hb : invoke host r C.base.B C.g args st ≠ .oof) :
    (C.dbg = true ∧ Fails (invoke host l C.base.A C.f args st)) ∨
      invoke host l C.base.A C.f args st = invoke host r C.base.B C.g args st := by
  have e := globρ_vls (itp C.base host) gts st.globals hg
  have hS : adr (itp C.base host) (globρ st.globals) C.sp = 0 := by rw [h4]; rfl
  rcases FCert.finished C host 0 hC hp hft args hty st st rfl rfl _ (by rw [h1]; exact e) (by rw [h2]; exact e)
    (by rw [h5]; exact Nat.zero_le _) hS (by omega) (Nat.zero_le _) (Apart.empty _ _ _ _ _ (Nat.zero_le _)) l r ha hb with h | h
  · exact Or.inl h
  · right
    rw [h6] at h
    exact RRel.eq h3 (h.rel h7)

end Sim
end Wasm2Lean
