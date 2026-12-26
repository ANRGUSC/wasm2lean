/-
  Wasm2Lean.Sim.Check — the certificate checker, and what an accepted certificate proves.

  A certificate for two modules lists pairs of functions and cut points. A cut point is a pair of
  symbolic states with facts about their variables. Each has a script (`Prf`) that says how to
  run the two sides until they meet at a cut point again, make the same call, or both stop.
  `check` replays the scripts. `Cert.finished`: if every script passes, then two invocations of a
  listed pair that both finish have the same result, the same memory, the same world and
  matching globals. It holds for all budgets, arguments, memories, worlds and hosts.

  The proof is one induction on the number of machine steps of the first side, so loops,
  recursion and mutual recursion need nothing else. Nothing here is trusted.
-/
import Wasm2Lean.Sim.Step
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace Wasm2Lean
namespace Sim

variable {σ : Type}

/-! ### facts -/

abbrev Facts := List (Tm × Bool)

def Holds (I : Interp σ) (ρ : Nat → D σ) (F : Facts) : Prop := ∀ p, p ∈ F → (eval I ρ p.1).tb = p.2

/-- what one fact says about a bounds check -/
def viaInb (u : Tm) (b : Bool) (t : Tm) : Option Bool :=
  match u, t with
  | .node .inb k m a _, .node .inb k' m' a' _ =>
    bif Tm.beq m m' then
      bif Tm.beq a a' then
        bif b && Nat.ble k' k then some true else bif !b && Nat.ble k k' then some false else none
      else match num .w32 a, num .w32 a' with
        | some c, some c' => bif b && Nat.blt c (2 ^ 32) && Nat.ble (c' + k') (c + k) then some true else none
        | _, _ => none
    else none
  | _, _ => none

/-- `y` is at least `k`, so `y` is not `j < k` -/
def viaLt (u : Tm) (b : Bool) (t : Tm) : Option Bool :=
  match u, t with
  | .node (.rel w .ltU) _ y k _, .node (.rel w' .eq) _ a c _ =>
    bif !b && decide (w' = w) && decide (num w c = some 0) then
      match num w k with
      | some k =>
        match num w (mkSub w y a) with
        | some j => bif Nat.blt (j % 2 ^ wb w) (k % 2 ^ wb w) then some false else none
        | none =>
          match num w (mkAdd w y a) with
          | some j => bif Nat.blt (j % 2 ^ wb w) (k % 2 ^ wb w) then some false else none
          | none => none
      | none => none
    else none
  | _, _ => none

/-- two tests for equality with zero whose sides differ by a constant, or add up to one -/
def viaEq (u : Tm) (b : Bool) (t : Tm) : Option Bool :=
  match u, t with
  | .node (.rel w .eq) _ y k _, .node (.rel w' .eq) _ a c _ =>
    bif decide (w' = w) && decide (num w k = some 0) && decide (num w c = some 0) then
      match (match num w (mkSub w y a) with
        | some d => some d
        | none => num w (mkAdd w y a)) with
      | some d =>
        let z := Nat.beq (d % 2 ^ wb w) 0
        bif b || z then some (b && z) else none
      | none => none
    else none
  | _, _ => none

/-- `y` is at least `k` as a signed number, so `y` is not `j < k` -/
def viaS (u : Tm) (b : Bool) (t : Tm) : Option Bool :=
  match u, t with
  | .node (.rel w .ltS) _ y k _, .node (.rel w' .eq) _ a c _ =>
    bif !b && decide (w' = w) && decide (num w c = some 0) then
      match num w k with
      | some k =>
        let less := fun d => match num w d with
          | some j => relT w .ltS (BitVec.ofNat _ j) (BitVec.ofNat _ k)
          | none => false
        bif less (mkSub w y a) || less (mkAdd w y a) then some false else none
      | none => none
    else none
  | _, _ => none

/-- two bounds of one number -/
def viaB (u : Tm) (b : Bool) (t : Tm) : Option Bool :=
  match u, t with
  | .node (.rel w .ltU) _ y k _, .node (.rel w' .ltU) _ a c _ =>
    bif decide (w' = w) && Tm.beq y a then
      match num w k, num w c with
      | some k, some j =>
        bif Nat.blt k (2 ^ wb w) && Nat.blt j (2 ^ wb w) && (bif b then Nat.ble k j else Nat.ble j k) then some b else none
      | _, _ => none
    else none
  | _, _ => none

def via (u : Tm) (b : Bool) (t : Tm) : Option Bool :=
  match viaInb u b t with
  | some r => some r
  | none => match viaEq u b t with
    | some r => some r
    | none => match viaB u b t with
      | some r => some r
      | none => match viaS u b t with
        | some r => some r
        | none => viaLt u b t

def look (F : Facts) (t : Tm) : Option Bool :=
  match F with
  | [] => none
  | (u, b) :: F =>
    bif Tm.beq u t then some b else
    match via u b t with
    | some r => some r
    | none => look F t

/-- `a` is none of `0, …, k-1` -/
def noneOf (F : Facts) (w : Width) (a : Tm) : Nat → Bool
  | 0 => true
  | j+1 => noneOf F w a j && decide (look F (mkEq w a (cst w j)) = some false)

/-- every value of `y` below `k` other than the one that `t` names is excluded -/
def oneOf (F : Facts) (w : Width) (y t : Tm) : Nat → Bool
  | 0 => true
  | j+1 => oneOf F w y t j &&
      (Tm.beq (mkEq w y (cst w j)) t || decide (look F (mkEq w y (cst w j)) = some false))

/-- is `t` the one case left of a small range? -/
def only (F : Facts) (w : Width) (t : Tm) : Facts → Option Bool
  | [] => none
  | (.node (.rel w' .ltU) _ y k _, b) :: G =>
    match num w k with
    | some k =>
      bif b && decide (w' = w) && Nat.blt 0 k && Nat.ble k 16 && oneOf F w y t k then some true else only F w t G
    | none => only F w t G
  | _ :: G => only F w t G

/-- what the facts say about a 0/1 term, without the rules below -/
def known1 (F : Facts) (t : Tm) : Option Bool :=
  match num .w32 t with
  | some n => some (!Nat.beq (n % 2 ^ 32) 0)
  | none => match t with
    | .node .not _ a _ _ => (look F a).map (!·)
    | t => look F t

/-- `a = b`, tested as a difference in either direction -/
def eqK (F : Facts) (w : Width) (a b : Tm) : Option Bool :=
  match known1 F (mkEqz w (mkSub w a b)) with
  | some r => some r
  | none => known1 F (mkEqz w (mkSub w b a))

/-- `y ≠ b` is known: is `y < b`, because `y - k < b` and none of the values between is `b`? -/
def upTo (F : Facts) (w : Width) (op : IRelOp) (b : Tm) : Nat → Tm → Bool
  | 0, _ => false
  | n+1, y =>
    let y' := mkSub w y (cst w 1)
    decide (known1 F (mkLt w op y' b) = some true) || (decide (eqK F w y' b = some false) && upTo F w op b n y')

/-- is `a < y` false, because `a < y - k` is false and none of the values between is `a`? -/
def downTo (F : Facts) (w : Width) (op : IRelOp) (a : Tm) : Nat → Tm → Bool
  | 0, _ => false
  | n+1, y =>
    let y' := mkSub w y (cst w 1)
    decide (eqK F w a y' = some false) && (decide (known1 F (mkLt w op a y') = some false) || downTo F w op a n y')

/-- `a + 1` is not 0 and below `b` -/
def above (F : Facts) (w : Width) (a b : Tm) : Bool :=
  let y := mkAdd w a (cst w 1)
  decide (known1 F (mkEqz w y) = some false) && decide (known1 F (mkLt w .ltU y b) = some true)

/-- an order test from tests for equality along a counter -/
def chain (F : Facts) (w : Width) (op : IRelOp) (a b : Tm) : Option Bool :=
  match eqK F w a b with
  | some true => some false
  | r => bif decide (r = some false) && upTo F w op b 16 a then some true
    else bif downTo F w op a 16 b then some false
    else bif decide (op = .ltU) && above F w a b then some true else none

/-- comparisons with small constants, by cases -/
def extra0 (F : Facts) (t : Tm) : Option Bool :=
  match t with
  | .node (.rel w .ltU) _ a k _ =>
    match num w k with
    | some k => bif Nat.blt 1 k && Nat.ble k 16 && noneOf F w a k then some false else none
    | none => none
  | .node (.rel w .eq) _ _ c _ => bif decide (num w c = some 0) then only F w t F else none
  | _ => none

def extra (F : Facts) (t : Tm) : Option Bool :=
  match extra0 F t with
  | some r => some r
  | none => match t with
    | .node (.rel w .ltU) _ a b _ => chain F w .ltU a b
    | .node (.rel w .ltS) _ a b _ => chain F w .ltS a b
    | _ => none

def look2 (F : Facts) (t : Tm) : Option Bool :=
  match look F t with
  | some r => some r
  | none => extra F t

def known (F : Facts) (t : Tm) : Option Bool :=
  match num .w32 t with
  | some n => some (!Nat.beq (n % 2 ^ 32) 0)
  | none => match t with
    | .node .not _ a _ _ => (look2 F a).map (!·)
    | t => look2 F t

/-- add a fact -/
def asm (t : Tm) (b : Bool) (F : Facts) : Facts :=
  match t with
  | .node .not _ a _ _ => (a, !b) :: F
  | t => (t, b) :: F

section
variable (I : Interp σ) (ρ : Nat → D σ)

theorem viaInb_sound {u t : Tm} {b r : Bool} (hu : (eval I ρ u).tb = b) (h : viaInb u b t = some r) :
    (eval I ρ t).tb = r := by
  unfold viaInb at h
  split at h
  · rename_i k m a z k' m' a' z'
    cases hm : Tm.beq m m' with
    | false => rw [hm] at h; simp at h
    | true =>
      rw [hm] at h
      have := Tm.eq_of_beq hm
      subst this
      simp only [Bool.cond_true] at h
      simp only [eval, evalNode, tb_b] at hu ⊢
      cases ha : Tm.beq a a' with
      | true =>
        rw [ha] at h
        have := Tm.eq_of_beq ha
        subst this
        simp only [Bool.cond_true] at h
        cases b with
        | true =>
          simp only [Bool.true_and, Bool.not_true, Bool.false_and, Bool.cond_false] at h
          cases hk : Nat.ble k' k with
          | false => rw [hk] at h; simp at h
          | true =>
            rw [hk] at h; simp only [Bool.cond_true, Option.some.injEq] at h; subst h
            have := Nat.le_of_ble_eq_true hk
            have := of_decide_eq_true hu
            apply decide_eq_true; omega
        | false =>
          simp only [Bool.false_and, Bool.not_false, Bool.true_and, Bool.cond_false] at h
          cases hk : Nat.ble k k' with
          | false => rw [hk] at h; simp at h
          | true =>
            rw [hk] at h; simp only [Bool.cond_true, Option.some.injEq] at h; subst h
            have := Nat.le_of_ble_eq_true hk
            have := of_decide_eq_false hu
            apply decide_eq_false; omega
      | false =>
        rw [ha] at h
        simp only [Bool.cond_false] at h
        split at h
        · rename_i c c' hc hc'
          cases hb : (b && Nat.blt c (2 ^ 32) && Nat.ble (c' + k') (c + k)) with
          | false => rw [hb] at h; simp at h
          | true =>
            rw [hb] at h; simp only [Bool.cond_true, Option.some.injEq] at h; subst h
            simp only [Bool.and_eq_true] at hb
            obtain ⟨⟨h1, h2⟩, h3⟩ := hb
            subst h1
            have h2 : c < 2 ^ 32 := Nat.le_of_ble_eq_true h2
            have h3 := Nat.le_of_ble_eq_true h3
            have h4 := of_decide_eq_true hu
            rw [num_sound I ρ hc] at h4
            apply decide_eq_true
            rw [num_sound I ρ hc']
            simp only [D.bv_ofBv, BitVec.toNat_ofNat] at h4 ⊢
            rw [Nat.mod_eq_of_lt h2] at h4
            have := Nat.mod_le c' (2 ^ wb .w32)
            omega
        · contradiction
  · contradiction

theorem viaLt_sound {u t : Tm} {b r : Bool} (hu : (eval I ρ u).tb = b) (h : viaLt u b t = some r) :
    (eval I ρ t).tb = r := by
  unfold viaLt at h
  split at h
  · rename_i w n y k z w' n' a c z'
    revert h
    cases hb : (!b && decide (w' = w) && decide (num w c = some 0)) with
    | false => intro h; simp at h
    | true =>
      intro h
      simp only [Bool.cond_true] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hb
      obtain ⟨⟨h1, h2⟩, h3⟩ := hb
      subst h1; subst h2
      simp only [eval, evalNode, tb_b, relT_ltU] at hu
      have key : ∀ j : Nat, ∀ kk : Nat, num w' k = some kk → Nat.blt (j % 2 ^ wb w') (kk % 2 ^ wb w') = true →
          (eval I ρ y).bv w' ≠ BitVec.ofNat _ j := by
        intro j kk hk hlt e
        have hlt : j % 2 ^ wb w' < kk % 2 ^ wb w' := Nat.le_of_ble_eq_true hlt
        rw [num_sound I ρ hk, D.bv_ofBv, e, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at hu
        exact absurd hlt (of_decide_eq_false hu)
      have res : (eval I ρ a).bv w' ≠ 0#(wb w') → (eval I ρ (.node (.rel w' .eq) n' a c z')).tb = false := by
        intro hne
        simp only [eval, evalNode, tb_b, relT_eq]
        rw [num_sound I ρ h3, D.bv_ofBv]
        exact beq_eq_false_iff_ne.mpr hne
      split at h
      · rename_i kk hk
        split at h
        · rename_i j hj
          revert h
          cases hlt : Nat.blt (j % 2 ^ wb w') (kk % 2 ^ wb w') with
          | false => intro h; simp at h
          | true =>
            intro h
            simp only [Bool.cond_true, Option.some.injEq] at h
            subst h
            apply res
            intro e
            apply key j kk hk hlt
            have := congrArg (D.bv w') (num_sound I ρ hj)
            rw [eval_mkSub, D.bv_ofBv, D.bv_ofBv, e, BitVec.sub_zero] at this
            exact this
        · split at h
          · rename_i j hj
            revert h
            cases hlt : Nat.blt (j % 2 ^ wb w') (kk % 2 ^ wb w') with
            | false => intro h; simp at h
            | true =>
              intro h
              simp only [Bool.cond_true, Option.some.injEq] at h
              subst h
              apply res
              intro e
              apply key j kk hk hlt
              have := congrArg (D.bv w') (num_sound I ρ hj)
              rw [eval_mkAdd, D.bv_ofBv, D.bv_ofBv, e, BitVec.add_zero] at this
              exact this
          · contradiction
      · contradiction
  · contradiction

theorem viaEq_sound {u t : Tm} {b r : Bool} (hu : (eval I ρ u).tb = b) (h : viaEq u b t = some r) :
    (eval I ρ t).tb = r := by
  unfold viaEq at h
  split at h
  · rename_i w n y k z w' n' a c z'
    revert h
    cases hb : (decide (w' = w) && decide (num w k = some 0) && decide (num w c = some 0)) with
    | false => intro h; simp at h
    | true =>
      intro h
      simp only [Bool.cond_true] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
      obtain ⟨⟨h1, h2⟩, h3⟩ := hb
      subst h1
      simp only [eval, evalNode, tb_b, relT_eq, num_sound I ρ h2, num_sound I ρ h3, D.bv_ofBv] at hu ⊢
      split at h
      · rename_i d hd
        have key : ((eval I ρ a).bv w' == 0#_) = ((eval I ρ y).bv w' == BitVec.ofNat _ d) := by
          split at hd
          · rename_i d' hs
            cases hd
            have := congrArg (D.bv w') (num_sound I ρ hs)
            rw [eval_mkSub, D.bv_ofBv, D.bv_ofBv] at this
            rw [← this]
            apply Bool.eq_iff_iff.mpr
            simp only [beq_iff_eq]
            constructor
            · intro e; rw [e, BitVec.sub_zero]
            · intro e
              have := congrArg (· - (eval I ρ y).bv w') e
              simp only [BitVec.sub_self, BitVec.sub_eq_add_neg] at this
              rw [BitVec.add_assoc, BitVec.add_comm (-(eval I ρ a).bv w'), ← BitVec.add_assoc, BitVec.add_right_neg, BitVec.zero_add] at this
              have := congrArg (- ·) this
              simpa using this.symm
          · have := congrArg (D.bv w') (num_sound I ρ hd)
            rw [eval_mkAdd, D.bv_ofBv, D.bv_ofBv] at this
            rw [← this]
            apply Bool.eq_iff_iff.mpr
            simp only [beq_iff_eq]
            constructor
            · intro e; rw [e, BitVec.add_zero]
            · intro e
              have := congrArg (· - (eval I ρ y).bv w') e
              simp only [BitVec.sub_self, BitVec.add_comm ((eval I ρ y).bv w'), BitVec.add_sub_cancel] at this
              exact this.symm
        show ((eval I ρ a).bv w' == 0#_) = r
        rw [key]
        have hz : (BitVec.ofNat (wb w') d == 0#(wb w')) = Nat.beq (d % 2 ^ wb w') 0 := by
          apply Bool.eq_iff_iff.mpr
          rw [beq_iff_eq, Nat.beq_eq, ← BitVec.toNat_inj]
          simp
        cases b with
        | true =>
          simp only [Bool.true_or, Bool.true_and, Bool.cond_true, Option.some.injEq] at h
          have e := eq_of_beq hu
          rw [e, ← h, ← hz]
          show ((0#(wb w')) == _) = _
          exact Bool.eq_iff_iff.mpr (by simp only [beq_iff_eq]; exact eq_comm)
        | false =>
          simp only [Bool.false_or, Bool.false_and] at h
          cases hd0 : Nat.beq (d % 2 ^ wb w') 0 with
          | false => rw [hd0] at h; simp at h
          | true =>
            rw [hd0] at h hz
            simp only [Bool.cond_true, Option.some.injEq] at h
            subst h
            rw [eq_of_beq hz]; exact hu
      · contradiction
  · contradiction

theorem viaB_sound {u t : Tm} {b r : Bool} (hu : (eval I ρ u).tb = b) (h : viaB u b t = some r) :
    (eval I ρ t).tb = r := by
  unfold viaB at h
  split at h
  · rename_i w n y k z w' n' a c z'
    revert h
    cases hb : (decide (w' = w) && Tm.beq y a) with
    | false => intro h; simp at h
    | true =>
      intro h
      simp only [Bool.cond_true] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
      obtain ⟨h1, h2⟩ := hb
      subst h1
      have h2 := Tm.eq_of_beq h2
      subst h2
      split at h
      · rename_i k' j hk hj
        revert h
        cases hc : (Nat.blt k' (2 ^ wb w') && Nat.blt j (2 ^ wb w') && (bif b then Nat.ble k' j else Nat.ble j k')) with
        | false => intro h; simp at h
        | true =>
          intro h
          simp only [Bool.cond_true, Option.some.injEq] at h
          subst h
          simp only [Bool.and_eq_true] at hc
          obtain ⟨⟨h3, h4⟩, h5⟩ := hc
          have h3 : k' < _ := Nat.le_of_ble_eq_true h3
          have h4 : j < _ := Nat.le_of_ble_eq_true h4
          simp only [eval, evalNode, tb_b, relT_ltU, num_sound I ρ hk, num_sound I ρ hj, D.bv_ofBv, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt h3, Nat.mod_eq_of_lt h4] at hu ⊢
          cases b with
          | true =>
            have h5 := Nat.le_of_ble_eq_true h5
            have := of_decide_eq_true hu
            exact decide_eq_true (by omega)
          | false =>
            have h5 := Nat.le_of_ble_eq_true h5
            have := of_decide_eq_false hu
            exact decide_eq_false (by omega)
      · contradiction
  · contradiction

theorem viaS_sound {u t : Tm} {b r : Bool} (hu : (eval I ρ u).tb = b) (h : viaS u b t = some r) :
    (eval I ρ t).tb = r := by
  unfold viaS at h
  split at h
  · rename_i w n y k z w' n' a c z'
    revert h
    cases hb : (!b && decide (w' = w) && decide (num w c = some 0)) with
    | false => intro h; simp at h
    | true =>
      intro h
      simp only [Bool.cond_true] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hb
      obtain ⟨⟨h1, h2⟩, h3⟩ := hb
      subst h1; subst h2
      simp only [eval, evalNode, tb_b] at hu
      split at h
      · rename_i kk hk
        revert h
        generalize hc : ((match num w' (mkSub w' y a) with
          | some j => relT w' .ltS (BitVec.ofNat _ j) (BitVec.ofNat _ kk)
          | none => false) || (match num w' (mkAdd w' y a) with
          | some j => relT w' .ltS (BitVec.ofNat _ j) (BitVec.ofNat _ kk)
          | none => false)) = q
        cases q with
        | false => intro h; simp at h
        | true =>
          intro h
          simp only [Bool.cond_true, Option.some.injEq] at h
          subst h
          simp only [eval, evalNode, tb_b, relT_eq]
          rw [num_sound I ρ h3, D.bv_ofBv]
          apply beq_eq_false_iff_ne.mpr
          intro e
          have e : (eval I ρ a).bv w' = 0#(wb w') := e
          rw [num_sound I ρ hk, D.bv_ofBv] at hu
          rcases Bool.or_eq_true_iff.mp hc with hc | hc <;> split at hc
          · rename_i j hj
            have := congrArg (D.bv w') (num_sound I ρ hj)
            rw [eval_mkSub, D.bv_ofBv, D.bv_ofBv, e, BitVec.sub_zero] at this
            rw [this, hc] at hu
            exact absurd hu (by decide)
          · contradiction
          · rename_i j hj
            have := congrArg (D.bv w') (num_sound I ρ hj)
            rw [eval_mkAdd, D.bv_ofBv, D.bv_ofBv, e, BitVec.add_zero] at this
            rw [this, hc] at hu
            exact absurd hu (by decide)
          · contradiction
      · contradiction
  · contradiction

theorem via_sound {u t : Tm} {b r : Bool} (hu : (eval I ρ u).tb = b) (h : via u b t = some r) :
    (eval I ρ t).tb = r := by
  unfold via at h
  split at h
  · rename_i r' hr
    cases h
    exact viaInb_sound I ρ hu hr
  · split at h
    · rename_i r' hr
      cases h
      exact viaEq_sound I ρ hu hr
    · split at h
      · rename_i r' hr
        cases h
        exact viaB_sound I ρ hu hr
      · split at h
        · rename_i r' hr
          cases h
          exact viaS_sound I ρ hu hr
        · exact viaLt_sound I ρ hu h

theorem look_sound : ∀ {F : Facts} {t : Tm} {r : Bool}, Holds I ρ F → look F t = some r → (eval I ρ t).tb = r
  | [], _, _, _, h => by simp [look] at h
  | (u, b) :: F, t, r, hF, h => by
    have hu : (eval I ρ u).tb = b := hF (u, b) List.mem_cons_self
    simp only [look] at h
    cases hb : Tm.beq u t with
    | true =>
      rw [hb] at h
      simp only [Bool.cond_true, Option.some.injEq] at h
      rw [← Tm.eq_of_beq hb, hu, h]
    | false =>
      rw [hb] at h
      simp only [Bool.cond_false] at h
      split at h
      · rename_i r' hr
        cases h
        exact via_sound I ρ hu hr
      · exact look_sound (fun p hp => hF p (List.mem_cons_of_mem _ hp)) h

theorem eq_cst {w : Width} {a : Tm} {j : Nat} {r : Bool} (h : (eval I ρ (mkEq w a (cst w j))).tb = r) :
    ((eval I ρ a).bv w == BitVec.ofNat _ j) = r := by
  rw [eval_mkEq, tb_b, eval_cst, D.bv_ofBv] at h; exact h

theorem noneOf_sound {F : Facts} {w : Width} {a : Tm} (hF : Holds I ρ F) : ∀ {k : Nat}, noneOf F w a k = true →
    ∀ j, j < k → (eval I ρ a).bv w ≠ BitVec.ofNat _ j
  | 0, _, j, hj => absurd hj (Nat.not_lt_zero _)
  | k+1, h, j, hj => by
    simp only [noneOf, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hj
    · exact noneOf_sound hF h.1 j hj
    · subst hj
      exact beq_eq_false_iff_ne.mp (eq_cst I ρ (look_sound I ρ hF h.2))

theorem oneOf_sound {F : Facts} {w : Width} {y t : Tm} (hF : Holds I ρ F) (ht : (eval I ρ t).tb = false) :
    ∀ {k : Nat}, oneOf F w y t k = true → ∀ j, j < k → (eval I ρ y).bv w ≠ BitVec.ofNat _ j
  | 0, _, j, hj => absurd hj (Nat.not_lt_zero _)
  | k+1, h, j, hj => by
    simp only [oneOf, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hj
    · exact oneOf_sound hF ht h.1 j hj
    · subst hj
      apply beq_eq_false_iff_ne.mp
      rcases h.2 with h | h
      · rw [← Tm.eq_of_beq h] at ht; exact eq_cst I ρ ht
      · exact eq_cst I ρ (look_sound I ρ hF h)

theorem small_lt (w : Width) {k : Nat} (h : k ≤ 16) : k < 2 ^ wb w := by
  cases w
  · show k < 2 ^ 32; omega
  · show k < 2 ^ 64; omega

theorem below {w : Width} {x : BitVec (wb w)} {k : Nat} (h : ∀ j, j < k → x ≠ BitVec.ofNat _ j) : ¬ x.toNat < k := by
  intro hl
  apply h x.toNat hl
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt x.isLt]

theorem only_sound {F : Facts} {w : Width} {t : Tm} (hF : Holds I ρ F) : ∀ {G : Facts} {r : Bool}, Holds I ρ G →
    only F w t G = some r → (eval I ρ t).tb = r
  | [], _, _, h => by simp [only] at h
  | (u, b) :: G, r, hG, h => by
    have hu : (eval I ρ u).tb = b := hG (u, b) List.mem_cons_self
    have ih := fun (h : only F w t G = some r) => only_sound hF (fun p hp => hG p (List.mem_cons_of_mem _ hp)) h
    unfold only at h
    split at h
    · contradiction
    · rename_i w' _ y k _ b' G' e
      cases e
      split at h
      · rename_i kk hk
        revert h
        cases hc : (b && decide (w' = w) && Nat.blt 0 kk && Nat.ble kk 16 && oneOf F w y t kk) with
        | false => intro h; exact ih h
        | true =>
          intro h
          simp only [Bool.cond_true, Option.some.injEq] at h
          subst h
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          obtain ⟨⟨⟨⟨h1, h2⟩, _⟩, h4⟩, h5⟩ := hc
          subst h1; subst h2
          have h4 := Nat.le_of_ble_eq_true h4
          cases ht : (eval I ρ t).tb with
          | true => rfl
          | false =>
            exfalso
            apply below (oneOf_sound I ρ hF ht h5)
            simp only [eval, evalNode, tb_b, relT_ltU] at hu
            have hu := of_decide_eq_true hu
            rw [num_sound I ρ hk, D.bv_ofBv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (small_lt _ h4)] at hu
            exact hu
      · exact ih h
    · rename_i e
      cases e
      exact ih h

theorem known1_sound {F : Facts} {t : Tm} {r : Bool} (hF : Holds I ρ F) (h : known1 F t = some r) :
    (eval I ρ t).tb = r := by
  unfold known1 at h
  split at h
  · rename_i n hn
    cases h
    rw [num_sound I ρ hn]
    show (!(BitVec.ofNat 32 n == 0#32)) = _
    rfl
  · split at h
    · rename_i a _ _ _
      cases hl : look F a with
      | none => rw [hl] at h; simp at h
      | some b =>
        rw [hl] at h
        simp only [Option.map_some, Option.some.injEq] at h
        rw [not_node, tb_b, look_sound I ρ hF hl, h]
    · exact look_sound I ρ hF h

theorem eqK_sound {F : Facts} {w : Width} {a b : Tm} {r : Bool} (hF : Holds I ρ F) (h : eqK F w a b = some r) :
    ((eval I ρ a).bv w == (eval I ρ b).bv w) = r := by
  unfold eqK at h
  split at h
  · rename_i r' hr
    cases h
    have := known1_sound I ρ hF hr
    rw [eval_mkEqz, tb_b, eval_mkSub, D.bv_ofBv, sub_eq_zero'] at this
    exact this
  · have := known1_sound I ρ hF h
    rw [eval_mkEqz, tb_b, eval_mkSub, D.bv_ofBv, sub_eq_zero'] at this
    rw [← this]
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]
    exact eq_comm

/-- the two strict orders -/
def strict (op : IRelOp) : Prop := op = .ltU ∨ op = .ltS

theorem lt_step {w : Width} {op : IRelOp} (ho : strict op) {x b : BitVec (wb w)}
    (h : relT w op (x - BitVec.ofNat _ 1) b = true) (hn : x ≠ b) : relT w op x b = true := by
  have hn : x.toNat ≠ b.toNat := fun e => hn (BitVec.eq_of_toNat_eq e)
  have h1 := x.isLt
  have h2 := b.isLt
  rcases ho with ho | ho <;> subst ho <;> cases w <;>
    simp only [relT, I32.rel, I64.rel, BitVec.ult, BitVec.slt, BitVec.toInt_eq_toNat_cond, BitVec.toNat_sub, wb,
      BitVec.toNat_ofNat, decide_eq_true_eq] at h h1 h2 ⊢ <;>
    first
      | omega
      | (split at h <;> split at h <;> split <;> split <;> omega)

theorem ge_step {w : Width} {op : IRelOp} (ho : strict op) {a y : BitVec (wb w)}
    (h : relT w op a (y - BitVec.ofNat _ 1) = false) (hn : a ≠ y - BitVec.ofNat _ 1) : relT w op a y = false := by
  have hn : a.toNat ≠ (y - BitVec.ofNat _ 1).toNat := fun e => hn (BitVec.eq_of_toNat_eq e)
  have h1 := a.isLt
  have h2 := y.isLt
  rcases ho with ho | ho <;> subst ho <;> cases w <;>
    simp only [relT, I32.rel, I64.rel, BitVec.ult, BitVec.slt, BitVec.toInt_eq_toNat_cond, BitVec.toNat_sub, wb,
      BitVec.toNat_ofNat, decide_eq_false_iff_not] at h h1 h2 hn ⊢ <;>
    first
      | omega
      | (split at h <;> split at h <;> split <;> split <;> omega)

theorem upTo_sound {F : Facts} {w : Width} {op : IRelOp} {b : Tm} (hF : Holds I ρ F) (ho : strict op) :
    ∀ {n : Nat} {y : Tm}, upTo F w op b n y = true → (eval I ρ y).bv w ≠ (eval I ρ b).bv w →
      relT w op ((eval I ρ y).bv w) ((eval I ρ b).bv w) = true
  | 0, _, h, _ => by simp [upTo] at h
  | n+1, y, h, hn => by
    have e : (eval I ρ (mkSub w y (cst w 1))).bv w = (eval I ρ y).bv w - BitVec.ofNat _ 1 := by
      rw [eval_mkSub, D.bv_ofBv, eval_cst, D.bv_ofBv]
    simp only [upTo, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    apply lt_step ho _ hn
    rw [← e]
    rcases h with h | ⟨h1, h2⟩
    · have := known1_sound I ρ hF h
      rw [eval_mkLt, tb_b] at this; exact this
    · exact upTo_sound hF ho h2 (beq_eq_false_iff_ne.mp (eqK_sound I ρ hF h1))

theorem downTo_sound {F : Facts} {w : Width} {op : IRelOp} {a : Tm} (hF : Holds I ρ F) (ho : strict op) :
    ∀ {n : Nat} {y : Tm}, downTo F w op a n y = true → relT w op ((eval I ρ a).bv w) ((eval I ρ y).bv w) = false
  | 0, _, h => by simp [downTo] at h
  | n+1, y, h => by
    have e : (eval I ρ (mkSub w y (cst w 1))).bv w = (eval I ρ y).bv w - BitVec.ofNat _ 1 := by
      rw [eval_mkSub, D.bv_ofBv, eval_cst, D.bv_ofBv]
    simp only [downTo, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    have h1 := beq_eq_false_iff_ne.mp (eqK_sound I ρ hF h.1)
    rw [e] at h1
    apply ge_step ho _ h1
    rw [← e]
    rcases h.2 with h | h
    · have := known1_sound I ρ hF h
      rw [eval_mkLt, tb_b] at this; exact this
    · exact downTo_sound hF ho h

theorem above_sound {F : Facts} {w : Width} {a b : Tm} (hF : Holds I ρ F) (h : above F w a b = true) :
    relT w .ltU ((eval I ρ a).bv w) ((eval I ρ b).bv w) = true := by
  simp only [above, Bool.and_eq_true, decide_eq_true_eq] at h
  have h1 := known1_sound I ρ hF h.1
  have h2 := known1_sound I ρ hF h.2
  rw [eval_mkEqz, tb_b, eval_mkAdd, eval_cst, D.bv_ofBv, D.bv_ofBv] at h1
  rw [eval_mkLt, tb_b, relT_ltU, eval_mkAdd, eval_cst, D.bv_ofBv, D.bv_ofBv] at h2
  have h2 := of_decide_eq_true h2
  have h1 := beq_eq_false_iff_ne.mp h1
  rw [relT_ltU]
  apply decide_eq_true
  generalize (eval I ρ a).bv w = x at *
  generalize ((eval I ρ b).bv w).toNat = y at *
  have hx := x.isLt
  have e1 : (BitVec.ofNat (wb w) 1).toNat = 1 := by cases w <;> rfl
  have h3 : (x + BitVec.ofNat (wb w) 1).toNat ≠ 0 := by
    intro e; apply h1; apply BitVec.eq_of_toNat_eq; rw [e]; simp
  rw [BitVec.toNat_add, e1] at h2 h3
  rcases Nat.lt_or_ge (x.toNat + 1) (2 ^ wb w) with hl | hl
  · rw [Nat.mod_eq_of_lt hl] at h2; omega
  · have : x.toNat + 1 = 2 ^ wb w := by omega
    rw [this, Nat.mod_self] at h3
    exact absurd rfl h3

theorem chain_sound {F : Facts} {w : Width} {op : IRelOp} {a b : Tm} {r : Bool} (hF : Holds I ρ F) (ho : strict op)
    (h : chain F w op a b = some r) : relT w op ((eval I ρ a).bv w) ((eval I ρ b).bv w) = r := by
  unfold chain at h
  split at h
  · rename_i he
    cases h
    have := eq_of_beq (eqK_sound I ρ hF he)
    rw [this]
    rcases ho with ho | ho <;> subst ho <;> cases w <;> simp [relT, I32.rel, I64.rel, BitVec.ult, BitVec.slt]
  · revert h
    cases h1 : (decide (eqK F w a b = some false) && upTo F w op b 16 a) with
    | true =>
      intro h
      simp only [Bool.cond_true, Option.some.injEq] at h
      subst h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
      exact upTo_sound I ρ hF ho h1.2 (beq_eq_false_iff_ne.mp (eqK_sound I ρ hF h1.1))
    | false =>
      simp only [Bool.cond_false]
      cases h2 : downTo F w op a 16 b with
      | false =>
        simp only [Bool.cond_false]
        cases h3 : (decide (op = .ltU) && above F w a b) with
        | false => intro h; simp at h
        | true =>
          intro h
          simp only [Bool.cond_true, Option.some.injEq] at h
          subst h
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h3
          obtain ⟨h4, h5⟩ := h3
          subst h4
          exact above_sound I ρ hF h5
      | true =>
        intro h
        simp only [Bool.cond_true, Option.some.injEq] at h
        subst h
        exact downTo_sound I ρ hF ho h2

theorem extra0_sound {F : Facts} {t : Tm} {r : Bool} (hF : Holds I ρ F) (h : extra0 F t = some r) :
    (eval I ρ t).tb = r := by
  unfold extra0 at h
  split at h
  · rename_i w n a k z
    split at h
    · rename_i kk hk
      revert h
      cases hc : (Nat.blt 1 kk && Nat.ble kk 16 && noneOf F w a kk) with
      | false => intro h; simp at h
      | true =>
        intro h
        simp only [Bool.cond_true, Option.some.injEq] at h
        subst h
        simp only [Bool.and_eq_true] at hc
        have h4 := Nat.le_of_ble_eq_true hc.1.2
        simp only [eval, evalNode, tb_b, relT_ltU]
        rw [num_sound I ρ hk, D.bv_ofBv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (small_lt _ h4)]
        exact decide_eq_false (below (noneOf_sound I ρ hF hc.2))
    · contradiction
  · rename_i w n a k z
    revert h
    cases decide (num w k = some 0) with
    | true => intro h; exact only_sound I ρ hF hF h
    | false => intro h; simp at h
  · contradiction

theorem extra_sound {F : Facts} {t : Tm} {r : Bool} (hF : Holds I ρ F) (h : extra F t = some r) :
    (eval I ρ t).tb = r := by
  unfold extra at h
  split at h
  · rename_i r' hr
    cases h
    exact extra0_sound I ρ hF hr
  · split at h
    · simp only [eval, evalNode, tb_b]
      exact chain_sound I ρ hF (Or.inl rfl) h
    · simp only [eval, evalNode, tb_b]
      exact chain_sound I ρ hF (Or.inr rfl) h
    · contradiction

theorem look2_sound {F : Facts} {t : Tm} {r : Bool} (hF : Holds I ρ F) (h : look2 F t = some r) :
    (eval I ρ t).tb = r := by
  unfold look2 at h
  split at h
  · rename_i r' hr
    cases h
    exact look_sound I ρ hF hr
  · exact extra_sound I ρ hF h

theorem known_sound {F : Facts} {t : Tm} {r : Bool} (hF : Holds I ρ F) (h : known F t = some r) :
    (eval I ρ t).tb = r := by
  unfold known at h
  split at h
  · rename_i n hn
    cases h
    rw [num_sound I ρ hn]
    show (!(BitVec.ofNat 32 n == 0#32)) = _
    rfl
  · split at h
    · rename_i a _ _ _
      cases hl : look2 F a with
      | none => rw [hl] at h; simp at h
      | some b =>
        rw [hl] at h
        simp only [Option.map_some, Option.some.injEq] at h
        rw [not_node, tb_b, look2_sound I ρ hF hl, h]
    · exact look2_sound I ρ hF h

theorem asm_sound {F : Facts} {t : Tm} {b : Bool} (hF : Holds I ρ F) (h : (eval I ρ t).tb = b) :
    Holds I ρ (asm t b F) := by
  unfold asm
  split
  · rename_i a _ _
    intro p hp
    rcases List.mem_cons.mp hp with e | hp
    · subst e
      rw [not_node, tb_b] at h
      rw [← h, Bool.not_not]
    · exact hF p hp
  · intro p hp
    rcases List.mem_cons.mp hp with e | hp
    · subst e; exact h
    · exact hF p hp

/-- are these two values the same, by the facts? -/
def same (F : Facts) (x y : Tm) : Bool :=
  let go := fun w => decide (known F (mkEq w x y) = some true) || decide (eqK F w x y = some true) ||
    match hiPos w x y with
    | some a => F.any fun p => match p with
      | (.node (.rel w' .ltS) _ a' c _, false) =>
        decide (w' = w) && Tm.beq a' a && (match num w c with
          | some c => Nat.blt c (2 ^ (wb w - 1))
          | none => false)
      | _ => false
    | none => false
  match ty x, ty y with
  | some .i32, some .i32 => go .w32 || (isBool x && (match num .w32 y with
      | some n => Nat.ble n 1 && decide (known F x = some (Nat.beq n 1))
      | none => false))
  | some .i64, some .i64 => go .w64
  | _, _ => false

theorem nonneg {w : Width} {a c : BitVec (wb w)} (h : relT w .ltS a c = false) (hc : c.toNat < 2 ^ (wb w - 1)) :
    a.toNat < 2 ^ (wb w - 1) := by
  cases w
  · have h : a.slt c = false := h
    have hc : c.toNat < 2 ^ 31 := hc
    show a.toNat < 2 ^ 31
    simp only [BitVec.slt, decide_eq_false_iff_not, BitVec.toInt_eq_toNat_cond, wb] at h
    have : a.toNat < 2 ^ 32 := a.isLt
    split at h <;> split at h <;> omega
  · have h : a.slt c = false := h
    have hc : c.toNat < 2 ^ 63 := hc
    show a.toNat < 2 ^ 63
    simp only [BitVec.slt, decide_eq_false_iff_not, BitVec.toInt_eq_toNat_cond, wb] at h
    have : a.toNat < 2 ^ 64 := a.isLt
    split at h <;> split at h <;> omega

theorem same_sound {F : Facts} {x y : Tm} (hF : Holds I ρ F) (h : same F x y = true) : eval I ρ x = eval I ρ y := by
  have key : ∀ w : Width, ty x = some (wty w) → ty y = some (wty w) →
      (decide (known F (mkEq w x y) = some true) || decide (eqK F w x y = some true) ||
        match hiPos w x y with
        | some a => F.any fun p => match p with
          | (.node (.rel w' .ltS) _ a' c _, false) =>
            decide (w' = w) && Tm.beq a' a && (match num w c with
              | some c => Nat.blt c (2 ^ (wb w - 1))
              | none => false)
          | _ => false
        | none => false) = true → eval I ρ x = eval I ρ y := by
    intro w hx hy h
    rw [eval_int I ρ w x hx, eval_int I ρ w y hy]
    congr 1
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with (h | h) | h
    · have := known_sound I ρ hF h
      rw [eval_mkEq, tb_b] at this
      exact eq_of_beq this
    · exact eq_of_beq (eqK_sound I ρ hF h)
    · split at h
      · rename_i a ha
        obtain ⟨p, hp, h⟩ := List.any_eq_true.mp h
        have hu := hF p hp
        apply hiPos_sound I ρ ha
        split at h
        · rename_i w' n a' c z
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          obtain ⟨⟨h1, h2⟩, h3⟩ := h
          subst h1
          have h2 := Tm.eq_of_beq h2
          subst h2
          split at h3
          · rename_i cc hc
            have h3 : cc < 2 ^ (wb w' - 1) := Nat.le_of_ble_eq_true h3
            simp only [eval, evalNode, tb_b] at hu
            apply nonneg hu
            rw [num_sound I ρ hc, D.bv_ofBv, BitVec.toNat_ofNat]
            exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) h3
          · contradiction
        · contradiction
      · contradiction
  unfold same at h
  split at h
  · rename_i hx hy
    rcases Bool.or_eq_true _ _ ▸ h with h | h
    · exact key .w32 hx hy h
    · simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h⟩ := h
      split at h
      · rename_i n hn
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        have h2 := Nat.le_of_ble_eq_true h.1
        rw [isBool_sound I ρ h1, known_sound I ρ hF h.2, num_sound I ρ hn]
        have : n = 0 ∨ n = 1 := by omega
        rcases this with e | e <;> subst e <;> rfl
      · contradiction
  · rename_i hx hy; exact key .w64 hx hy h
  · contradiction

/-- the facts after `y` is put for `x`, and the bound of `x` if it is small -/
def eqF (x y : Tm) (F : Facts) : Facts :=
  let G := F.foldr (fun p G => asm (repl x y p.1) p.2 G) []
  match x with
  | .node (.bin w _) _ _ _ _ =>
    match ubd w x with
    | some u => bif Nat.blt u 16 then asm (mkLt w .ltU y (cst w (u + 1))) true G else G
    | none => G
  | _ => G

theorem eqF_sound {F : Facts} {x y : Tm} (hF : Holds I ρ F) (h : eval I ρ x = eval I ρ y) : Holds I ρ (eqF x y F) := by
  have hG : Holds I ρ (F.foldr (fun p G => asm (repl x y p.1) p.2 G) []) := by
    induction F with
    | nil => intro p hp; simp at hp
    | cons p F ih =>
      simp only [List.foldr_cons]
      apply asm_sound I ρ (ih fun q hq => hF q (List.mem_cons_of_mem _ hq))
      rw [eval_repl I ρ h]
      exact hF p List.mem_cons_self
  unfold eqF
  simp only []
  split
  · rename_i w op n a b c
    split
    · rename_i u hu
      cases hs : Nat.blt u 16 with
      | false => exact hG
      | true =>
        have hs : u < 16 := Nat.le_of_ble_eq_true hs
        apply asm_sound I ρ hG
        have := ubd_sound I ρ w _ u hu
        rw [eval_mkLt, tb_b, relT_ltU, ← h, eval_cst, D.bv_ofBv, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (small_lt w (by omega))]
        exact decide_eq_true (by omega)
    · exact hG
  · exact hG

/-- no values meet these facts -/
def absurdF (F : Facts) : Bool :=
  F.any (fun p => match num .w32 p.1 with
    | some n => decide ((!Nat.beq (n % 2 ^ 32) 0) ≠ p.2)
    | none => false) ||
  (match F with
  | p :: G => decide (known G p.1 = some (!p.2))
  | [] => false) ||
  F.any (fun p => decide (extra0 F p.1 = some (!p.2)))

theorem absurdF_sound {F : Facts} (h : absurdF F = true) : ¬ Holds I ρ F := by
  intro hF
  simp only [absurdF, Bool.or_eq_true] at h
  rcases h with (h | h) | h
  · obtain ⟨p, hp, h⟩ := List.any_eq_true.mp h
    split at h
    · rename_i n hn
      have h := of_decide_eq_true h
      apply h
      have k : known [] p.1 = some (!Nat.beq (n % 2 ^ 32) 0) := by simp only [known, hn]
      rw [← known_sound I ρ (F := []) (fun q hq => by simp at hq) k]
      exact hF p hp
    · contradiction
  · split at h
    · rename_i p G
      have := known_sound I ρ (fun q hq => hF q (List.mem_cons_of_mem _ hq)) (of_decide_eq_true h)
      rw [hF p List.mem_cons_self] at this
      revert this
      cases p.2 <;> simp
    · contradiction
  · obtain ⟨p, hp, h⟩ := List.any_eq_true.mp h
    have := extra0_sound I ρ hF (of_decide_eq_true h)
    rw [hF p hp] at this
    revert this
    cases p.2 <;> simp

/-! states with a term put for another -/

def mapC (f : Tm → Tm) : SCtl → SCtl
  | .blk n b r => .blk n (b.map f) r
  | .lp np nr b y r => .lp np nr (b.map f) y r
def mapF (f : Tm → Tm) (g : SFr) : SFr := ⟨g.code, g.stack.map f, g.ctls.map (mapC f), g.locals.map f, g.rts⟩
def mapO (f : Tm → Tm) : SOut → SOut
  | .next s => .next ⟨mapF f s.fr, s.up.map (mapF f), f s.mem, s.gs.map f, f s.w⟩
  | .ok vs m g w => .ok (vs.map f) (f m) (g.map f) (f w)
  | .trap m g w => .trap (f m) (g.map f) (f w)
  | .fork t y n => .fork (f t) (mapO f y) (mapO f n)
  | .bad => .bad

theorem mapO_sound {f : Tm → Tm} (hf : ∀ t, eval I ρ (f t) = eval I ρ t) : ∀ {x : SOut} {o : Out σ},
    DOut I ρ x o → DOut I ρ (mapO f x) o := by
  have hl : ∀ l : List Tm, vls I ρ (l.map f) = vls I ρ l := by
    intro l
    simp only [vls, List.map_map]
    apply List.map_congr_left
    intro t _
    simp only [Function.comp, vl, hf]
  have hc : ∀ c, dCtl I ρ (mapC f c) = dCtl I ρ c := by
    intro c; cases c <;> simp only [mapC, dCtl, hl]
  have hg : ∀ g, dFr I ρ (mapF f g) = dFr I ρ g := by
    intro g
    simp only [mapF, dFr, hl, List.map_map]
    congr 1
    apply List.map_congr_left
    intro c _
    exact hc c
  have hs : ∀ {m g w} {st : Store σ}, DStore I ρ m g w st → DStore I ρ (f m) (g.map f) (f w) st := by
    intro m g w st h
    exact ⟨by rw [hf]; exact h.1, by rw [hl]; exact h.2.1, by rw [hf]; exact h.2.2⟩
  intro x
  induction x with
  | next s =>
    intro o h
    obtain ⟨c, e, h1, h2, h3⟩ := h
    refine ⟨c, e, by rw [h1]; exact (hg _).symm, ?_, hs h3⟩
    rw [h2]
    simp only [List.map_map]
    apply List.map_congr_left
    intro g _
    exact (hg g).symm
  | ok vs m g w =>
    intro o h
    obtain ⟨st, e, h⟩ := h
    exact ⟨st, by rw [hl]; exact e, hs h⟩
  | trap m g w =>
    intro o h
    obtain ⟨st, e, h⟩ := h
    exact ⟨st, e, hs h⟩
  | fork t y n h1 h2 =>
    intro o h
    simp only [DOut, mapO, hf] at h ⊢
    cases ht : (eval I ρ t).tb <;> rw [ht] at h
    · exact h2 h
    · exact h1 h
  | bad => intro o h; exact h

/-- take the forks that the facts decide -/
def reduce (F : Facts) : SOut → SOut
  | .fork t y n =>
    match known F t with
    | some true => reduce F y
    | some false => reduce F n
    | none => .fork t y n
  | x => x

theorem reduce_sound {F : Facts} (hF : Holds I ρ F) : ∀ {x : SOut} {o : Out σ}, DOut I ρ x o → DOut I ρ (reduce F x) o
  | .fork t y n, o, h => by
    unfold reduce
    split
    · rename_i hk
      simp only [DOut, known_sound I ρ hF hk, Bool.cond_true] at h
      exact reduce_sound hF h
    · rename_i hk
      simp only [DOut, known_sound I ρ hF hk, Bool.cond_false] at h
      exact reduce_sound hF h
    · exact h
  | .next _, _, h => h
  | .ok _ _ _ _, _, h => h
  | .trap _ _ _, _, h => h
  | .bad, _, h => h
end

/-! ### runs of a callee inside its caller -/

def lastRts (fr : Fr) : List Fr → List ValType
  | [] => fr.rts
  | f :: up => lastRts f up

/-- the outcome of a run seen from the frames `up` below it, which wait for a result of types `rb` -/
def extO (gts rb : List ValType) (up : List Fr) : Out σ → Out σ
  | .next ⟨fr, u, st⟩ => .next ⟨fr, u ++ up, st⟩
  | .done r => resume gts r rb up

/-- the types that the bottom frame returns do not change -/
def KeepRts (rb : List ValType) : Out σ → Prop
  | .next ⟨fr, u, _⟩ => lastRts fr u = rb
  | .done _ => True

theorem lastRts_congr (f g : Fr) (h : f.rts = g.rts) : ∀ up, lastRts f up = lastRts g up
  | [] => h
  | _ :: _ => rfl

theorem resume_done {gts rts : List ValType} {r : FRes σ} (h : ∀ vs st, r ≠ .ok vs st) : ∀ up, resume gts r rts up = .done r
  | [] => rfl
  | c :: up => by
    cases r with
    | ok vs st => exact absurd rfl (h vs st)
    | _ => rfl

theorem dn {gts rb : List ValType} {up : List Fr} {r : FRes σ} (h : ∀ vs st, r ≠ .ok vs st) :
    (Out.done r : Out σ) = extO gts rb up (.done r) := (resume_done h up).symm

theorem keep {fr' fr : Fr} {u : List Fr} {st : Store σ} (h : fr'.rts = fr.rts) :
    KeepRts (lastRts fr u) (.next ⟨fr', u, st⟩) := lastRts_congr _ _ h u

section
variable (gts : List ValType) (up : List Fr)

theorem resume_ext (r : FRes σ) (fr : Fr) : ∀ u : List Fr,
    resume gts r fr.rts (u ++ up) = extO gts (lastRts fr u) up (resume gts r fr.rts u) ∧
      KeepRts (lastRts fr u) (resume gts r fr.rts u)
  | [] => ⟨rfl, trivial⟩
  | c :: u => by
    cases r with
    | ok vs st =>
      simp only [List.cons_append, resume]
      cases decodeTuple fr.rts vs <;> cases decodeTuple gts st.globals <;> simp only []
      · exact ⟨dn (by intros; simp), trivial⟩
      · exact ⟨dn (by intros; simp), trivial⟩
      · exact ⟨dn (by intros; simp), trivial⟩
      · exact ⟨rfl, keep (fr := c) (by rfl)⟩
    | _ => exact ⟨dn (by intros; simp), trivial⟩

theorem branch_ext (stk ls : List Value) (st : Store σ) (fr : Fr) (u : List Fr) : ∀ (l : Nat) (cs : List Ctl),
    branch gts stk ls st fr.rts (u ++ up) l cs = extO gts (lastRts fr u) up (branch gts stk ls st fr.rts u l cs) ∧
      KeepRts (lastRts fr u) (branch gts stk ls st fr.rts u l cs)
  | 0, [] => resume_ext gts up _ fr u
  | _+1, [] => ⟨dn (by intros; simp), trivial⟩
  | 0, .blk _ _ _ :: _ => ⟨rfl, keep (by rfl)⟩
  | 0, .lp _ _ _ _ _ :: _ => ⟨rfl, keep (by rfl)⟩
  | l+1, _ :: cs => branch_ext stk ls st fr u l cs

theorem fall_ext (stk ls : List Value) (st : Store σ) (fr : Fr) (u : List Fr) : ∀ (cs : List Ctl),
    fall gts stk ls st fr.rts (u ++ up) cs = extO gts (lastRts fr u) up (fall gts stk ls st fr.rts u cs) ∧
      KeepRts (lastRts fr u) (fall gts stk ls st fr.rts u cs)
  | [] => resume_ext gts up _ fr u
  | .blk _ _ _ :: _ => ⟨rfl, keep (by rfl)⟩
  | .lp _ _ _ _ _ :: _ => ⟨rfl, keep (by rfl)⟩

theorem after_ext (is : Instrs) (cs : List Ctl) (fr : Fr) (u : List Fr) (q : Res σ) :
    after gts is cs fr.rts (u ++ up) q = extO gts (lastRts fr u) up (after gts is cs fr.rts u q) ∧
      KeepRts (lastRts fr u) (after gts is cs fr.rts u q) := by
  cases q with
  | ok c => exact ⟨rfl, keep (by rfl)⟩
  | br l c => exact branch_ext gts up _ _ _ fr u l cs
  | ret c => exact resume_ext gts up _ fr u
  | _ => exact ⟨dn (by intros; simp), trivial⟩

theorem enter_ext (m : Module) (f : Nat) (is : Instrs) (stk ls : List Value) (cs : List Ctl) (fr : Fr)
    (u : List Fr) (st : Store σ) :
    enter m f is stk cs ls fr.rts (u ++ up) st = extO gts (lastRts fr u) up (enter m f is stk cs ls fr.rts u st) ∧
      KeepRts (lastRts fr u) (enter m f is stk cs ls fr.rts u st) := by
  unfold enter
  split
  · exact ⟨rfl, lastRts_congr ⟨is, _, cs, ls, fr.rts⟩ fr rfl u⟩
  · exact ⟨dn (by intros; simp), trivial⟩
end

theorem mstep_ext (m : Module) (host : Host σ) (up : List Fr) (fr : Fr) (u : List Fr) (st : Store σ) :
    mstep m host ⟨fr, u ++ up, st⟩ = extO m.globalTypes (lastRts fr u) up (mstep m host ⟨fr, u, st⟩) ∧
      KeepRts (lastRts fr u) (mstep m host ⟨fr, u, st⟩) := by
  obtain ⟨code, stk, cs, ls, rts⟩ := fr
  have bad : ∀ r : FRes σ, (∀ vs s, r ≠ .ok vs s) →
      Out.done r = extO m.globalTypes (lastRts ⟨code, stk, cs, ls, rts⟩ u) up (.done r) ∧
        KeepRts (lastRts ⟨code, stk, cs, ls, rts⟩ u) (.done r : Out σ) :=
    fun r h => ⟨(resume_done h up).symm, trivial⟩
  cases code with
  | nil => exact fall_ext m.globalTypes up stk ls st ⟨.nil, stk, cs, ls, rts⟩ u cs
  | cons i is =>
    have aft := fun q => after_ext m.globalTypes up is cs ⟨.cons i is, stk, cs, ls, rts⟩ u (σ := σ) q
    have gen := aft (step i (idle m host) ⟨stk, ls, st⟩)
    have ent := fun f s => enter_ext m.globalTypes up m f is s ls cs ⟨.cons i is, stk, cs, ls, rts⟩ u st
    cases i with
    | block bt b => exact ⟨rfl, keep (by rfl)⟩
    | loop bt b => exact ⟨rfl, keep (by rfl)⟩
    | ite bt t e =>
      simp only [mstep]
      rcases stk with _ | ⟨(v | _ | _ | _ | _ | _ | _), stk⟩ <;>
        first
          | exact bad _ (by intros; simp)
          | exact ⟨rfl, keep (by rfl)⟩
    | call f =>
      simp only [mstep]
      split
      · exact aft _
      · exact ent f stk
    | callIndirect t tb =>
      simp only [mstep]
      split
      · exact aft _
      · split
        · split
          · exact bad _ (by intros; simp)
          · split
            · exact bad _ (by intros; simp)
            · split
              · split
                · exact aft _
                · exact ent _ _
              · exact bad _ (by intros; simp)
        · exact bad _ (by intros; simp)
    | _ => exact gen

/-- a run splits where the frame on top of `up` returns -/
theorem run_split (m : Module) (host : Host σ) (up : List Fr) : ∀ (n : Nat) (fr : Fr) (u : List Fr) (st : Store σ)
    (r : FRes σ), run m host n (.next ⟨fr, u ++ up, st⟩) = some r →
    ∃ n1 n2 r1, n1 ≤ n ∧ n2 ≤ n ∧ run m host n1 (.next ⟨fr, u, st⟩) = some r1 ∧
      run m host n2 (resume m.globalTypes r1 (lastRts fr u) up) = some r
  | 0, _, _, _, _, h => by simp [run] at h
  | n+1, fr, u, st, r, h => by
    simp only [run] at h
    obtain ⟨e, hk⟩ := mstep_ext m host up fr u st
    rw [e] at h
    cases hs : mstep m host ⟨fr, u, st⟩ with
    | done r1 =>
      rw [hs] at h
      refine ⟨1, n, r1, by omega, by omega, ?_, h⟩
      simp only [run, hs]
    | next s =>
      obtain ⟨fr', u', st'⟩ := s
      rw [hs] at h hk
      obtain ⟨n1, n2, r1, h1, h2, h3, h4⟩ := run_split m host up n fr' u' st' r h
      refine ⟨n1+1, n2, r1, by omega, by omega, ?_, ?_⟩
      · simp only [run, hs]; exact h3
      · have : lastRts fr' u' = lastRts fr u := hk
        rw [← this]; exact h4

/-- and runs compose -/
theorem ends_join (m : Module) (host : Host σ) (up : List Fr) (r : FRes σ) : ∀ (n : Nat) (fr : Fr) (u : List Fr)
    (st : Store σ) (r1 : FRes σ), run m host n (.next ⟨fr, u, st⟩) = some r1 →
    Ends m host (resume m.globalTypes r1 (lastRts fr u) up) r → Ends m host (.next ⟨fr, u ++ up, st⟩) r
  | 0, _, _, _, _, h, _ => by simp [run] at h
  | n+1, fr, u, st, r1, h, hr => by
    apply Ends.step
    obtain ⟨e, hk⟩ := mstep_ext m host up fr u st
    rw [e]
    simp only [run] at h
    cases hs : mstep m host ⟨fr, u, st⟩ with
    | done r2 =>
      rw [hs] at h
      have : r2 = r1 := by cases n <;> simpa [run] using h
      subst this; exact hr
    | next s =>
      obtain ⟨fr', u', st'⟩ := s
      rw [hs] at h hk
      have e2 : lastRts fr' u' = lastRts fr u := hk
      exact ends_join m host up r n fr' u' st' r1 h (by rw [e2]; exact hr)

/-! ### certificates -/

inductive Prf
  /-- run the first side `n` steps -/
  | a (n : Nat) (p : Prf)
  | b (n : Nat) (p : Prf)
  /-- the first side forks: a script for each way -/
  | sa (p q : Prf)
  | sb (p q : Prf)
  /-- both sides are at cut point `k`; `θ` gives the variables that do not stand alone in its states -/
  | cut (k : Nat) (θ : List (Nat × Tm))
  /-- both sides call function pair `k` with the same arguments and state -/
  | call (k : Nat) (p : Prf)
  /-- the facts say that `x` is `y`: put `y` for `x` -/
  | eq (x y : Tm) (p : Prf)
  /-- a script where `t` holds and one where it does not -/
  | cs (t : Tm) (p q : Prf)
  /-- the facts contradict each other -/
  | abs
  /-- both sides stop with the same outcome -/
  | fin

structure Cut where
  a : SSt
  b : SSt
  F : Facts

structure Cert where
  A : Module
  B : Module
  /-- the table is the module's own -/
  priv : Bool
  /-- globals at entry, as terms over shared variables -/
  ga : List Tm
  gb : List Tm
  /-- lower bound of the memory size that is assumed at entry -/
  min : Nat
  pairs : List (Nat × Nat × Prf)
  cuts : List (Cut × Prf)

/-- variables of the memory and the world at entry -/
def vM : Tm := .leaf .vmem 1000
def vW : Tm := .leaf .vworld 1001

def minF (min : Nat) (m : Tm) : Tm := mkInb m (cst .w32 0) min

def argsS : List ValType → Nat → List Tm
  | [], _ => []
  | t :: ts, i => .leaf (.var t) i :: argsS ts (i+1)

/-- the symbolic state in which function `f` starts -/
def startS (m : Module) (f : Nat) (gs : List Tm) : Option SSt :=
  bif Nat.blt f m.nImportedFuncs then none else
  match m.funcs[f - m.nImportedFuncs]?, m.funcType f with
  | some fn, some ft => match zerosS fn.locals with
    | some z => some ⟨⟨fn.body, [], [], argsS ft.params 0 ++ z, ft.results⟩, [], vM, gs, vW⟩
    | none => none
  | _, _ => none

def adv (m : Module) (priv : Bool) (F : Facts) : Nat → SOut → Option SOut
  | 0, x => some x
  | n+1, x => match reduce F x with
    | .next s => adv m priv F n (sstep m priv s)
    | _ => none

def beqL : List Tm → List Tm → Bool
  | [], [] => true
  | a :: as, b :: bs => Tm.beq a b && beqL as bs
  | _, _ => false

def beqC : List SCtl → List SCtl → Bool
  | [], [] => true
  | .blk n b r :: cs, .blk n' b' r' :: cs' => Nat.beq n n' && beqL b b' && decide (r = r') && beqC cs cs'
  | .lp np nr b y r :: cs, .lp np' nr' b' y' r' :: cs' =>
    Nat.beq np np' && Nat.beq nr nr' && beqL b b' && decide (y = y') && decide (r = r') && beqC cs cs'
  | _, _ => false

def beqF (f g : SFr) : Bool :=
  decide (f.code = g.code) && beqL f.stack g.stack && beqC f.ctls g.ctls && beqL f.locals g.locals &&
    decide (f.rts = g.rts)

def beqFs : List SFr → List SFr → Bool
  | [], [] => true
  | f :: fs, g :: gs => beqF f g && beqFs fs gs
  | _, _ => false

def beqS (s t : SSt) : Bool :=
  beqF s.fr t.fr && beqFs s.up t.up && Tm.beq s.mem t.mem && beqL s.gs t.gs && Tm.beq s.w t.w

def instC (θ : List (Nat × Tm)) : SCtl → SCtl
  | .blk n b r => .blk n (b.map (inst θ)) r
  | .lp np nr b y r => .lp np nr (b.map (inst θ)) y r
def instF (θ : List (Nat × Tm)) (f : SFr) : SFr :=
  ⟨f.code, f.stack.map (inst θ), f.ctls.map (instC θ), f.locals.map (inst θ), f.rts⟩
def instS (θ : List (Nat × Tm)) (s : SSt) : SSt :=
  ⟨instF θ s.fr, s.up.map (instF θ), inst θ s.mem, s.gs.map (inst θ), inst θ s.w⟩

/-- the variables of the globals at entry, with their values in `gs` -/
def zipG : List Tm → List Tm → List (Nat × Tm)
  | .leaf (.var _) v :: ts, g :: gs => (v, g) :: zipG ts gs
  | _ :: ts, _ :: gs => zipG ts gs
  | _, _ => []

/-- do the globals match the way they do at entry? -/
def sameG (C : Cert) (ga gb : List Tm) : Bool :=
  let θ := zipG C.ga ga ++ zipG C.gb gb
  beqL (C.ga.map (inst θ)) ga && beqL (C.gb.map (inst θ)) gb

def varsG : List Tm → Option (List (Nat × ValType))
  | [] => some []
  | .leaf (.var t) v :: ts => (varsG ts).map ((v, t) :: ·)
  | .leaf (.con _) _ :: ts => varsG ts
  | .leaf .cf32 _ :: ts => varsG ts
  | .leaf .cf64 _ :: ts => varsG ts
  | _ => none

/-- the entry globals are well formed: constants and typed variables, those of the second module
    among those of the first -/
def Cert.okG (C : Cert) : Bool :=
  tysOk C.ga C.A.globalTypes && tysOk C.gb C.B.globalTypes &&
  match varsG C.ga, varsG C.gb with
  | some va, some vb => (va ++ vb).all fun p => decide (va.lookup p.1 = some p.2) && Nat.ble 1100 p.1
  | _, _ => false

def rvalsS (c : Tm) : Nat → List ValType → List Tm
  | _, [] => []
  | i, t :: ts => .node (.rval t) i c .nil .nil :: rvalsS c (i+1) ts

/-- the variables of the entry globals after the call `c` of the first side -/
def globS (c : Tm) : Nat → List Tm → List (Nat × Tm)
  | _, [] => []
  | i, .leaf (.var t) v :: ts => (v, .node (.rglob t) i c .nil .nil) :: globS c (i+1) ts
  | i, _ :: ts => globS c (i+1) ts

def listS : List Tm → Tm
  | [] => .nil
  | t :: ts => .node .cons 0 t (listS ts) .nil

/-- a state about to call function `f` of its module: arguments, and the state after the return -/
def atCall (m : Module) (f : Nat) (ft : FuncType) (s : SSt) : Option (List Tm × (List Tm → Tm → List Tm → Tm → SSt)) :=
  match s.fr.code with
  | .cons (.call g) is =>
    bif Nat.beq f g then
      some ((s.fr.stack.take ft.params.length).reverse, fun vs mem gs w =>
        ⟨⟨is, vs.reverse ++ s.fr.stack.drop ft.params.length, s.fr.ctls, s.fr.locals, s.fr.rts⟩, s.up, mem, gs, w⟩)
    else none
  | _ => none

/-- values for the variables that stand alone in a list of terms -/
def bindL : List Tm → List Tm → List (Nat × Tm)
  | .leaf h v :: ps, t :: ts => match h with
    | .var _ | .vmem | .vworld => (v, t) :: bindL ps ts
    | _ => bindL ps ts
  | _ :: ps, _ :: ts => bindL ps ts
  | _, _ => []

def bindC : List SCtl → List SCtl → List (Nat × Tm)
  | .blk _ b _ :: cs, .blk _ b' _ :: cs' => bindL b b' ++ bindC cs cs'
  | .lp _ _ b _ _ :: cs, .lp _ _ b' _ _ :: cs' => bindL b b' ++ bindC cs cs'
  | _, _ => []

def bindF (f g : SFr) : List (Nat × Tm) := bindL f.stack g.stack ++ (bindL f.locals g.locals ++ bindC f.ctls g.ctls)

def bindFs : List SFr → List SFr → List (Nat × Tm)
  | f :: fs, g :: gs => bindF f g ++ bindFs fs gs
  | _, _ => []

def bindS (s t : SSt) : List (Nat × Tm) :=
  bindL [s.mem, s.w] [t.mem, t.w] ++ (bindL s.gs t.gs ++ (bindF s.fr t.fr ++ bindFs s.up t.up))

/-- replay a script -/
def check (C : Cert) : Prf → Facts → SOut → SOut → Bool → Bool
  | .a n p, F, x, y, pa => match adv C.A C.priv F n x with
    | some x => check C p F x y (pa || Nat.blt 0 n)
    | none => false
  | .b n p, F, x, y, pa => match adv C.B C.priv F n y with
    | some y => check C p F x y pa
    | none => false
  | .sa p q, F, x, y, pa => match reduce F x with
    | .fork t x1 x2 => check C p (asm t true F) x1 y pa && check C q (asm t false F) x2 y pa
    | _ => false
  | .sb p q, F, x, y, pa => match reduce F y with
    | .fork t y1 y2 => check C p (asm t true F) x y1 pa && check C q (asm t false F) x y2 pa
    | _ => false
  | .eq u v p, F, x, y, pa =>
    same F u v && check C p (eqF u v F) (mapO (repl u v) x) (mapO (repl u v) y) pa
  | .cs t p q, F, x, y, pa => check C p (asm t true F) x y pa && check C q (asm t false F) x y pa
  | .abs, F, _, _, _ => absurdF F
  | .cut k θ, F, x, y, pa => match C.cuts[k]?, reduce F x, reduce F y with
    | some (c, _), .next s, .next t =>
      let θ := θ ++ (bindS c.a s ++ bindS c.b t)
      pa && beqS (instS θ c.a) s && beqS (instS θ c.b) t &&
        c.F.all fun p => decide (known F (inst θ p.1) = some p.2)
    | _, _, _ => false
  | .call k p, F, x, y, _ => match C.pairs[k]?, reduce F x, reduce F y with
    | some (f, g, _), .next s, .next t =>
      match C.A.funcType f, C.B.funcType g with
      | some ft, some ft' =>
        match atCall C.A f ft s, atCall C.B g ft t with
        | some (as, ra), some (bs, rb) =>
            let c : Tm := .node .call f (listS as) (.node .pair 0 s.mem (listS s.gs) .nil) s.w
            let θ := globS c 0 C.ga
            let vs := rvalsS c 0 ft.results
            decide (ft = ft') && !Nat.blt f C.A.nImportedFuncs && !Nat.blt g C.B.nImportedFuncs &&
            (C.A.funcs[f - C.A.nImportedFuncs]?).isSome && (C.B.funcs[g - C.B.nImportedFuncs]?).isSome &&
            tysOk as ft.params && beqL as bs && Tm.beq s.mem t.mem && isMem s.mem && Tm.beq s.w t.w &&
            sameG C s.gs t.gs &&
            (Nat.beq C.min 0 || decide (known F (minF C.min s.mem) = some true)) &&
            check C p F (.next (ra vs (.node .rmem 0 c .nil .nil) (C.ga.map (inst θ)) (.node .rworld 0 c .nil .nil)))
              (.next (rb vs (.node .rmem 0 c .nil .nil) (C.gb.map (inst θ)) (.node .rworld 0 c .nil .nil))) true
        | _, _ => false
      | _, _ => false
    | _, _, _ => false
  | .fin, F, x, y, _ => match reduce F x, reduce F y with
    | .ok vs m g w, .ok vs' m' g' w' => beqL vs vs' && Tm.beq m m' && Tm.beq w w' && sameG C g g'
    | .trap m g w, .trap m' g' w' => Tm.beq m m' && Tm.beq w w' && sameG C g g'
    | _, _ => false

def Cert.entryF (C : Cert) : Facts := bif Nat.beq C.min 0 then [] else [(minF C.min vM, true)]

/-- function pair `p`, entered with globals `ga` and `gb` -/
def Cert.okEntry (C : Cert) (ga gb : List Tm) (p : Nat × Nat × Prf) : Bool :=
  match startS C.A p.1 ga, startS C.B p.2.1 gb with
  | some s, some t =>
    decide (C.A.funcType p.1 = C.B.funcType p.2.1) &&
    (match C.A.funcType p.1 with
      | some ft => Nat.ble ft.params.length 1000
      | none => false) &&
    check C p.2.2 C.entryF (.next s) (.next t) false
  | _, _ => false

def Cert.okPair (C : Cert) (p : Nat × Nat × Prf) : Bool := C.okEntry C.ga C.gb p

/-- the same for a pair entered with constant globals `ea` and `eb`, as an instance starts -/
def Cert.okRoot (C : Cert) (ea eb : List Tm) (p : Nat × Nat × Prf) : Bool :=
  decide (varsG ea = some []) && decide (varsG eb = some []) && C.okEntry ea eb p

def Cert.okCut (C : Cert) (c : Cut × Prf) : Bool := check C c.2 c.1.F (.next c.1.a) (.next c.1.b) false

def Cert.ok (C : Cert) : Bool := C.okG && C.pairs.all C.okPair && C.cuts.all C.okCut

/-! ### places in the code, for certificates -/

def dropI : Nat → Instrs → Instrs
  | 0, c => c
  | n+1, .cons _ c => dropI n c
  | _+1, .nil => .nil

def armI : Instr → Nat → Instrs
  | .block _ b, _ => b
  | .loop _ b, _ => b
  | .ite _ t _, 0 => t
  | .ite _ _ e, _ => e
  | _, _ => .nil

def goI : List Nat → Instrs → Instrs
  | i :: a :: p, c => match dropI i c with
    | .cons x _ => goI p (armI x a)
    | .nil => .nil
  | [i], c => dropI i c
  | [], c => c

/-- the code of defined function `k` from a place: position and arm for each enclosing block, then the position -/
def codeAt (m : Module) (k : Nat) (p : List Nat) : Instrs :=
  match m.funcs[k]? with
  | some f => goI p f.body
  | none => .nil

/-! ### what a certificate proves -/

/-- globals that match as at entry: the same template for some values of its variables -/
def GRel (C : Cert) (I : Interp σ) (g g' : List Value) : Prop :=
  ∃ ρ : Nat → D σ, g = vls I ρ C.ga ∧ g' = vls I ρ C.gb

def SRel (C : Cert) (I : Interp σ) (st st' : Store σ) : Prop :=
  st.mem = st'.mem ∧ st.world = st'.world ∧ GRel C I st.globals st'.globals

/-- the same outcome -/
def RRel (C : Cert) (I : Interp σ) : FRes σ → FRes σ → Prop
  | .ok vs st, .ok vs' st' => vs = vs' ∧ SRel C I st st'
  | .trap st, .trap st' => SRel C I st st'
  | .invalid, .invalid => True
  | _, _ => False

open Classical in
/-- what a call of a function of `m` comes to: the end of its run, or `oof` if there is none -/
noncomputable def den (m : Module) (host : Host σ) (f : Nat) (args : List Value) (st : Store σ) : FRes σ :=
  match m.funcs[f - m.nImportedFuncs]?, m.funcType f with
  | some fn, some ft =>
    if h : ∃ r, Ends m host (.next (start fn ft.results args st)) r then Classical.choose h else .oof
  | _, _ => .oof

theorem den_eq {m : Module} {host : Host σ} {f : Nat} {args : List Value} {st : Store σ} {fn : Func} {ft : FuncType}
    {r : FRes σ} (h1 : m.funcs[f - m.nImportedFuncs]? = some fn) (h2 : m.funcType f = some ft)
    (h : Ends m host (.next (start fn ft.results args st)) r) : den m host f args st = r := by
  have hx : ∃ r, Ends m host (.next (start fn ft.results args st)) r := ⟨r, h⟩
  simp only [den, h1, h2, dif_pos hx]
  exact Ends.unique (Classical.choose_spec hx) h

section
variable (C : Cert) (host : Host σ)

/-- the interpretation of call terms -/
noncomputable def itp : Interp σ := ⟨den C.A host, host, 0, 0⟩
local notation "J" => itp C host

/-- the runs of at most `n` steps of the first side have a matching run of the second -/
def OK (n : Nat) (ox oy : Out σ) : Prop :=
  ∀ r, run C.A host n ox = some r → ∃ r', Ends C.B host oy r' ∧ RRel C J r r'

def CutOK (n : Nat) : Prop := ∀ (k : Nat) (c : Cut) (p : Prf), C.cuts[k]? = some (c, p) → ∀ ρ a b, Holds J ρ c.F →
  Den J ρ c.a a → Den J ρ c.b b → OK C host n (.next a) (.next b)

def PairOK (n : Nat) : Prop := ∀ (k f g : Nat) (p : Prf), C.pairs[k]? = some (f, g, p) → ∀ fn gn ft args st st',
  C.A.funcs[f - C.A.nImportedFuncs]? = some fn → C.B.funcs[g - C.B.nImportedFuncs]? = some gn →
  C.A.funcType f = some ft → C.B.funcType g = some ft → args.map tyOf = ft.params → SRel C J st st' →
  C.min ≤ st.mem.size →
  OK C host n (.next (start fn ft.results args st)) (.next (start gn ft.results args st'))

theorem beqL_sound : ∀ {a b : List Tm}, beqL a b = true → a = b
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    simp only [beqL, Bool.and_eq_true] at h
    rw [Tm.eq_of_beq h.1, beqL_sound h.2]
  | [], _ :: _, h => by simp [beqL] at h
  | _ :: _, [], h => by simp [beqL] at h

theorem beqC_sound : ∀ {a b : List SCtl}, beqC a b = true → a = b
  | [], [], _ => rfl
  | .blk n b r :: cs, .blk n' b' r' :: cs', h => by
    simp only [beqC, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [Nat.eq_of_beq_eq_true h.1.1.1, beqL_sound h.1.1.2, h.1.2, beqC_sound h.2]
  | .lp np nr b y r :: cs, .lp np' nr' b' y' r' :: cs', h => by
    simp only [beqC, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [Nat.eq_of_beq_eq_true h.1.1.1.1.1, Nat.eq_of_beq_eq_true h.1.1.1.1.2, beqL_sound h.1.1.1.2, h.1.1.2, h.1.2,
      beqC_sound h.2]
  | [], _ :: _, h => by simp [beqC] at h
  | _ :: _, [], h => by simp [beqC] at h
  | .blk _ _ _ :: _, .lp _ _ _ _ _ :: _, h => by simp [beqC] at h
  | .lp _ _ _ _ _ :: _, .blk _ _ _ :: _, h => by simp [beqC] at h

theorem beqF_sound {f g : SFr} (h : beqF f g = true) : f = g := by
  obtain ⟨c, s, t, l, r⟩ := f
  obtain ⟨c', s', t', l', r'⟩ := g
  simp only [beqF, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  subst h1; subst h5
  rw [beqL_sound h2, beqC_sound h3, beqL_sound h4]

theorem beqFs_sound : ∀ {a b : List SFr}, beqFs a b = true → a = b
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    simp only [beqFs, Bool.and_eq_true] at h
    rw [beqF_sound h.1, beqFs_sound h.2]
  | [], _ :: _, h => by simp [beqFs] at h
  | _ :: _, [], h => by simp [beqFs] at h

theorem beqS_sound {s t : SSt} (h : beqS s t = true) : s = t := by
  obtain ⟨f, u, m, g, w⟩ := s
  obtain ⟨f', u', m', g', w'⟩ := t
  simp only [beqS, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  rw [beqF_sound h1, beqFs_sound h2, Tm.eq_of_beq h3, beqL_sound h4, Tm.eq_of_beq h5]

section
variable (I : Interp σ) (ρ : Nat → D σ) (θ : List (Nat × Tm))

theorem vls_inst (l : List Tm) : vls I ρ (l.map (inst θ)) = vls I (under I ρ θ) l := by
  simp only [vls, List.map_map]
  apply List.map_congr_left
  intro t _
  simp only [Function.comp, vl, eval_inst]

theorem dCtl_inst (c : SCtl) : dCtl I ρ (instC θ c) = dCtl I (under I ρ θ) c := by
  cases c <;> simp only [instC, dCtl, vls_inst]

theorem dFr_inst (f : SFr) : dFr I ρ (instF θ f) = dFr I (under I ρ θ) f := by
  simp only [instF, dFr, vls_inst, List.map_map]
  congr 1
  apply List.map_congr_left
  intro c _
  exact dCtl_inst I ρ θ c

theorem den_inst {s : SSt} {c : St σ} (h : Den I ρ (instS θ s) c) : Den I (under I ρ θ) s c := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨by rw [h1]; exact dFr_inst I ρ θ _, ?_, ?_, ?_, ?_⟩
  · rw [h2]
    simp only [instS, List.map_map]
    apply List.map_congr_left
    intro f _
    exact dFr_inst I ρ θ f
  · rw [← eval_inst]; exact h3
  · rw [h4]; exact vls_inst I ρ θ _
  · rw [← eval_inst]; exact h5
end

theorem adv_a {F : Facts} {ρ : Nat → D σ} (hF : Holds J ρ F) (hp : C.priv = true → host.indirect = none) :
    ∀ (n : Nat) {x x' : SOut} {o : Out σ}, adv C.A C.priv F n x = some x' → DOut J ρ x o →
    ∃ o', DOut J ρ x' o' ∧ ∀ k r, run C.A host k o = some r → ∃ j, j + n ≤ k ∧ run C.A host j o' = some r
  | 0, x, x', o, h, hd => by
    simp only [adv, Option.some.injEq] at h; subst h
    exact ⟨o, hd, fun k r hr => ⟨k, by omega, hr⟩⟩
  | n+1, x, x', o, h, hd => by
    simp only [adv] at h
    split at h
    · rename_i s hs
      have h1 := reduce_sound J ρ hF hd
      rw [hs] at h1
      obtain ⟨c, hc, hden⟩ := h1
      subst hc
      obtain ⟨o', h2, h3⟩ := adv_a hF hp n h (sstep_sound J ρ C.A hden hp)
      refine ⟨o', h2, ?_⟩
      intro k r hr
      cases k with
      | zero => simp [run] at hr
      | succ k =>
        obtain ⟨j, hj, hr'⟩ := h3 k r hr
        exact ⟨j, by omega, hr'⟩
    · contradiction

theorem adv_b {F : Facts} {ρ : Nat → D σ} (hF : Holds J ρ F) (hp : C.priv = true → host.indirect = none) :
    ∀ (n : Nat) {x x' : SOut} {o : Out σ}, adv C.B C.priv F n x = some x' → DOut J ρ x o →
    ∃ o', DOut J ρ x' o' ∧ ∀ r, Ends C.B host o' r → Ends C.B host o r
  | 0, x, x', o, h, hd => by
    simp only [adv, Option.some.injEq] at h; subst h
    exact ⟨o, hd, fun r hr => hr⟩
  | n+1, x, x', o, h, hd => by
    simp only [adv] at h
    split at h
    · rename_i s hs
      have h1 := reduce_sound J ρ hF hd
      rw [hs] at h1
      obtain ⟨c, hc, hden⟩ := h1
      subst hc
      obtain ⟨o', h2, h3⟩ := adv_b hF hp n h (sstep_sound J ρ C.B hden hp)
      exact ⟨o', h2, fun r hr => Ends.step (h3 r hr)⟩
    · contradiction

theorem sameG_sound {I : Interp σ} {ρ : Nat → D σ} {ga gb : List Tm} (h : sameG C ga gb = true) :
    GRel C I (vls I ρ ga) (vls I ρ gb) := by
  simp only [sameG, Bool.and_eq_true] at h
  refine ⟨under I ρ (zipG C.ga ga ++ zipG C.gb gb), ?_, ?_⟩
  · rw [← vls_inst, beqL_sound h.1]
  · rw [← vls_inst, beqL_sound h.2]

theorem listS_eval {I : Interp σ} (ρ : Nat → D σ) : ∀ l : List Tm, eval I ρ (listS l) = .l (vls I ρ l)
  | [] => rfl
  | t :: ts => by simp only [listS, eval, evalNode, listS_eval ρ ts, D.list, vls_cons, vl]

theorem rvalsS_vls {I : Interp σ} (ρ : Nat → D σ) (c : Tm) (st : Store σ) (vs : List Value) (hc : eval I ρ c = .r (.ok vs st)) :
    ∀ (ts : List ValType) (pre l : List Value), vs = pre ++ l → l.map tyOf = ts →
      vls I ρ (rvalsS c pre.length ts) = l
  | [], pre, l, _, h => by
    have : l = [] := by simpa using h
    subst this; rfl
  | t :: ts, pre, [], _, h => by simp at h
  | t :: ts, pre, v :: l, e, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    simp only [rvalsS, vls_cons]
    have hv : vl I ρ (.node (.rval t) pre.length c .nil .nil) = v := by
      simp only [vl, eval, evalNode, hc, D.val, e]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
      exact coerce_of t v h.1
    have ih := rvalsS_vls ρ c st vs hc ts (pre ++ [v]) l (by simp [e]) h.2
    rw [List.length_append] at ih
    rw [hv]
    congr 1

theorem globS_lookup (c : Tm) : ∀ (ga : List Tm) (i v : Nat) (u : Tm), (globS c i ga).lookup v = some u →
    ∃ j t, ga[j]? = some (.leaf (.var t) v) ∧ u = .node (.rglob t) (i + j) c .nil .nil
  | [], _, _, _, h => by simp [globS] at h
  | g :: ga, i, v, u, h => by
    have skip : (globS c (i+1) ga).lookup v = some u →
        ∃ j t, (g :: ga)[j]? = some (.leaf (.var t) v) ∧ u = .node (.rglob t) (i + j) c .nil .nil := by
      intro h
      obtain ⟨j, t, h1, h2⟩ := globS_lookup c ga (i+1) v u h
      exact ⟨j+1, t, by simpa using h1, by rw [h2]; congr 1; omega⟩
    unfold globS at h
    split at h
    · contradiction
    · rename_i i' t v' ts e
      cases e
      rw [List.lookup_cons] at h
      cases hv : (v == v') with
      | true =>
        rw [hv] at h
        have := beq_iff_eq.mp hv
        subst this
        simp only [Option.some.injEq] at h
        exact ⟨0, t, rfl, by rw [← h]; rfl⟩
      | false => rw [hv] at h; exact skip h
    · rename_i i' g' ts hne e
      cases e
      exact skip h

theorem globS_none (c : Tm) (v : Nat) (t : ValType) : ∀ (ga : List Tm) (i : Nat), (globS c i ga).lookup v = none →
    .leaf (.var t) v ∉ ga
  | [], _, _ => by simp
  | g :: ga, i, h => by
    unfold globS at h
    split at h
    · contradiction
    · rename_i i' t' v' ts e
      cases e
      rw [List.lookup_cons] at h
      cases hv : (v == v') with
      | true => rw [hv] at h; simp at h
      | false =>
        rw [hv] at h
        intro hm
        rcases List.mem_cons.mp hm with e | hm
        · cases e; simp at hv
        · exact globS_none c v t _ _ h hm
    · rename_i i' g' ts hne e
      cases e
      intro hm
      rcases List.mem_cons.mp hm with e | hm
      · subst e; exact hne _ _ rfl
      · exact globS_none c v t _ _ h hm

theorem mem_of_lookup {β : Type} {v : Nat} {T : β} : ∀ {l : List (Nat × β)}, l.lookup v = some T → (v, T) ∈ l
  | [], h => by simp at h
  | (u, S) :: l, h => by
    rw [List.lookup_cons] at h
    cases hv : (v == u) with
    | true =>
      rw [hv] at h
      have := beq_iff_eq.mp hv
      subst this
      simp only [Option.some.injEq] at h
      subst h
      exact List.mem_cons_self
    | false => rw [hv] at h; exact List.mem_cons_of_mem _ (mem_of_lookup h)

theorem map_tyOf_enc : ∀ (ts : List ValType) (x : Tuple ts), (encodeTuple ts x).map tyOf = ts
  | [], _ => rfl
  | t :: ts, x => by
    simp only [encodeTuple, List.map_cons, map_tyOf_enc ts]
    congr 1
    cases t <;> rfl

theorem varsG_mem : ∀ {l : List Tm} {vs : List (Nat × ValType)}, varsG l = some vs → ∀ t, t ∈ l →
    (∃ T v, t = .leaf (.var T) v ∧ (v, T) ∈ vs) ∨ (∀ (I : Interp σ) ρ ρ', eval I ρ t = eval I ρ' t) := by
  intro l
  induction l with
  | nil => intro vs _ t ht; simp at ht
  | cons a l ih =>
    intro vs h t ht
    unfold varsG at h
    split at h
    · contradiction
    · rename_i T v ts e
      cases e
      cases hl : varsG l with
      | none => rw [hl] at h; simp at h
      | some vs' =>
        rw [hl] at h
        simp only [Option.map_some, Option.some.injEq] at h
        subst h
        rcases List.mem_cons.mp ht with e | ht
        · subst e; exact Or.inl ⟨T, v, rfl, List.mem_cons_self⟩
        · rcases ih hl t ht with ⟨T', v', e, h'⟩ | h'
          · exact Or.inl ⟨T', v', e, List.mem_cons_of_mem _ h'⟩
          · exact Or.inr h'
    all_goals first
      | contradiction
      | (rename_i e
         cases e
         rcases List.mem_cons.mp ht with e | ht
         · subst e; exact Or.inr (fun _ _ _ => rfl)
         · exact ih h t ht)

/-- the globals after a call, on either side, in terms of the first side's call -/
theorem varsG_var {t : ValType} {v : Nat} : ∀ {l : List Tm} {w : List (Nat × ValType)}, varsG l = some w →
    (Tm.leaf (.var t) v) ∈ l → (v, t) ∈ w
  | [], _, _, hm => by simp at hm
  | a :: l, w, h, hm => by
    rcases List.mem_cons.mp hm with e | hm2
    · subst e
      simp only [varsG] at h
      cases hl : varsG l with
      | none => rw [hl] at h; simp at h
      | some w' =>
        rw [hl] at h
        simp only [Option.map_some, Option.some.injEq] at h
        subst h
        exact List.mem_cons_self
    · unfold varsG at h
      split at h
      · contradiction
      · rename_i T' v' ts e
        cases e
        cases hl : varsG l with
        | none => rw [hl] at h; simp at h
        | some w' =>
          rw [hl] at h
          simp only [Option.map_some, Option.some.injEq] at h
          subst h
          exact List.mem_cons_of_mem _ (varsG_var hl hm2)
      all_goals first
        | contradiction
        | (rename_i e; cases e; exact varsG_var h hm2)

theorem globs_after {I : Interp σ} (hG : C.okG = true) {ρ ρ1 : Nat → D σ} {c : Tm} {vs : List Value} {st : Store σ}
    (hc : eval I ρ c = .r (.ok vs st)) (h1 : ∀ (j : Nat) (t : ValType) (v : Nat), C.ga[j]? = some (Tm.leaf (.var t) v) → st.globals[j]? = some (coerce t (ρ1 v).val)) :
    (∀ t, t ∈ C.ga → vl I (under I ρ (globS c 0 C.ga)) t = vl I ρ1 t) ∧
    (∀ t, t ∈ C.gb → vl I (under I ρ (globS c 0 C.ga)) t = vl I ρ1 t) := by
  simp only [Cert.okG, Bool.and_eq_true] at hG
  obtain ⟨_, hv⟩ := hG
  split at hv
  · rename_i va vb hva hvb
    have all : ∀ v T, (v, T) ∈ va ++ vb → va.lookup v = some T := by
      intro v T hm
      have := List.all_eq_true.mp hv (v, T) hm
      simp only [Bool.and_eq_true] at this
      exact of_decide_eq_true this.1
    have key : ∀ v T, va.lookup v = some T → (v, T) ∈ va →
        vl I (under I ρ (globS c 0 C.ga)) (.leaf (.var T) v) = vl I ρ1 (.leaf (.var T) v) := by
      intro v T hl hm
      simp only [vl, eval, evalLeaf, D.val, under]
      cases hg : (globS c 0 C.ga).lookup v with
      | none =>
        exfalso
        have hmem : ∀ (l : List Tm) (w : List (Nat × ValType)), varsG l = some w → (v, T) ∈ w → .leaf (.var T) v ∈ l := by
          intro l
          induction l with
          | nil => intro w h hm; simp only [varsG, Option.some.injEq] at h; subst h; simp at hm
          | cons a l ih =>
            intro w h hm
            unfold varsG at h
            split at h
            · contradiction
            · rename_i T' v' ts e
              cases e
              cases hl : varsG l with
              | none => rw [hl] at h; simp at h
              | some w' =>
                rw [hl] at h
                simp only [Option.map_some, Option.some.injEq] at h
                subst h
                rcases List.mem_cons.mp hm with e | hm
                · cases e; exact List.mem_cons_self
                · exact List.mem_cons_of_mem _ (ih w' hl hm)
            all_goals first
              | contradiction
              | (rename_i e; cases e; exact List.mem_cons_of_mem _ (ih w h hm))
        exact globS_none c v T C.ga 0 hg (hmem _ _ hva hm)
      | some u =>
        obtain ⟨j, t, hj, hu⟩ := globS_lookup c C.ga 0 v u hg
        subst hu
        have ht : t = T := by
          have := all v t (List.mem_append_left _ (varsG_var hva (List.mem_of_getElem? hj)))
          rw [hl] at this
          exact (Option.some.inj this).symm
        subst ht
        simp only [Nat.zero_add, eval, evalNode, hc, D.val]
        have hgj : st.globals.getD j (.i32 0#32) = coerce t (ρ1 v).val := by
          rw [List.getD_eq_getElem?_getD, h1 j t v hj, Option.getD_some]
        rw [hgj]
        rw [coerce_of t _ (tyOf_coerce _ _), coerce_of t _ (tyOf_coerce _ _)]
        rfl
    constructor
    · intro t ht
      rcases varsG_mem (σ := σ) hva t ht with ⟨T, v, e, hm⟩ | h
      · subst e
        exact key v T (all v T (List.mem_append_left _ hm)) hm
      · simp only [vl, h I _ ρ1]
    · intro t ht
      rcases varsG_mem (σ := σ) hvb t ht with ⟨T, v, e, hm⟩ | h
      · subst e
        have hl := all v T (List.mem_append_right _ hm)
        have hm' : (v, T) ∈ va := mem_of_lookup hl
        exact key v T hl hm'
      · simp only [vl, h I _ ρ1]
  · contradiction

theorem atCall_sound {I : Interp σ} {m : Module} {f : Nat} {ft : FuncType} {s : SSt} {as : List Tm}
    {ra : List Tm → Tm → List Tm → Tm → SSt} (h : atCall m f ft s = some (as, ra)) {ρ : Nat → D σ} {c : St σ}
    (hd : Den I ρ s c) {fn : Func} (hf : ¬ f < m.nImportedFuncs) (hfn : m.funcs[f - m.nImportedFuncs]? = some fn)
    (hft : m.funcType f = some ft) :
    ∃ caller : Fr, ∃ up : List Fr,
      mstep m host c = .next ⟨(start fn ft.results (vls I ρ as) c.store).fr, caller :: up, c.store⟩ ∧
      ∀ vs mem gs w (st : Store σ), DStore I ρ mem gs w st →
        Den I ρ (ra vs mem gs w) ⟨{ caller with stack := (vls I ρ vs).reverse ++ caller.stack }, up, st⟩ := by
  obtain ⟨fr, up, store⟩ := c
  obtain ⟨sfr, sup, smem, sgs, sw⟩ := s
  obtain ⟨code, stack, ctls, locals, rts⟩ := sfr
  obtain ⟨h1, h2, h3⟩ := hd
  simp only [] at h1 h2 h3
  subst h1; subst h2
  unfold atCall at h
  simp only [] at h
  split at h
  · rename_i g is
    cases hg : Nat.beq f g with
    | false => rw [hg] at h; simp at h
    | true =>
      rw [hg] at h
      have := Nat.eq_of_beq_eq_true hg
      subst this
      simp only [Bool.cond_true, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨h4, h5⟩ := h
      subst h4; subst h5
      refine ⟨⟨is, vls I ρ (stack.drop ft.params.length), ctls.map (dCtl I ρ), vls I ρ locals, rts⟩,
        sup.map (dFr I ρ), ?_, ?_⟩
      · simp only [mstep, dFr, hf, ↓reduceIte, enter, hfn, hft, start]
        congr 1
        simp only [vls_reverse, vls_take, vls_drop]
      · intro vs mem gs w st hs
        refine ⟨?_, rfl, hs⟩
        simp only [dFr, vls_append, vls_reverse]
  · contradiction

theorem check_sound (hG : C.okG = true) (hp : C.priv = true → host.indirect = none) (N : Nat)
    (hN : ∀ n, n < N → CutOK C host n ∧ PairOK C host n) :
    ∀ (p : Prf) (F : Facts) (x y : SOut) (pa : Bool), check C p F x y pa = true → ∀ ρ, Holds J ρ F →
    ∀ ox oy, DOut J ρ x ox → DOut J ρ y oy → ∀ n, n ≤ N → (pa = true → n < N) → OK C host n ox oy
  | .a k p, F, x, y, pa, h, ρ, hF, ox, oy, hx, hy, n, hn, hpa => by
    simp only [check] at h
    split at h
    · rename_i x' hx'
      obtain ⟨o', h1, h2⟩ := adv_a C host hF hp k hx' hx
      intro r hr
      obtain ⟨j, hj, hr'⟩ := h2 n r hr
      refine check_sound hG hp N hN p F x' y _ h ρ hF o' oy h1 hy j (by omega) ?_ r hr'
      intro he
      simp only [Bool.or_eq_true] at he
      rcases he with he | he
      · have := hpa he; omega
      · have : 0 < k := Nat.le_of_ble_eq_true he
        omega
    · contradiction
  | .b k p, F, x, y, pa, h, ρ, hF, ox, oy, hx, hy, n, hn, hpa => by
    simp only [check] at h
    split at h
    · rename_i y' hy'
      obtain ⟨o', h1, h2⟩ := adv_b C host hF hp k hy' hy
      intro r hr
      obtain ⟨r', h3, h4⟩ := check_sound hG hp N hN p F x y' pa h ρ hF ox o' hx h1 n hn hpa r hr
      exact ⟨r', h2 r' h3, h4⟩
    · contradiction
  | .sa p q, F, x, y, pa, h, ρ, hF, ox, oy, hx, hy, n, hn, hpa => by
    simp only [check] at h
    split at h
    · rename_i t x1 x2 hr
      simp only [Bool.and_eq_true] at h
      have h1 := reduce_sound J ρ hF hx
      rw [hr] at h1
      simp only [DOut] at h1
      cases ht : (eval J ρ t).tb with
      | true =>
        rw [ht] at h1
        exact check_sound hG hp N hN p _ x1 y pa h.1 ρ (asm_sound J ρ hF ht) ox oy h1 hy n hn hpa
      | false =>
        rw [ht] at h1
        exact check_sound hG hp N hN q _ x2 y pa h.2 ρ (asm_sound J ρ hF ht) ox oy h1 hy n hn hpa
    · contradiction
  | .sb p q, F, x, y, pa, h, ρ, hF, ox, oy, hx, hy, n, hn, hpa => by
    simp only [check] at h
    split at h
    · rename_i t y1 y2 hr
      simp only [Bool.and_eq_true] at h
      have h1 := reduce_sound J ρ hF hy
      rw [hr] at h1
      simp only [DOut] at h1
      cases ht : (eval J ρ t).tb with
      | true =>
        rw [ht] at h1
        exact check_sound hG hp N hN p _ x y1 pa h.1 ρ (asm_sound J ρ hF ht) ox oy hx h1 n hn hpa
      | false =>
        rw [ht] at h1
        exact check_sound hG hp N hN q _ x y2 pa h.2 ρ (asm_sound J ρ hF ht) ox oy hx h1 n hn hpa
    · contradiction
  | .eq u v p, F, x, y, pa, h, ρ, hF, ox, oy, hx, hy, n, hn, hpa => by
    simp only [check, Bool.and_eq_true] at h
    have e := same_sound J ρ hF h.1
    exact check_sound hG hp N hN p _ _ _ pa h.2 ρ (eqF_sound J ρ hF e) ox oy
      (mapO_sound J ρ (eval_repl J ρ e) hx) (mapO_sound J ρ (eval_repl J ρ e) hy) n hn hpa
  | .cs t p q, F, x, y, pa, h, ρ, hF, ox, oy, hx, hy, n, hn, hpa => by
    simp only [check, Bool.and_eq_true] at h
    cases ht : (eval J ρ t).tb with
    | true => exact check_sound hG hp N hN p _ x y pa h.1 ρ (asm_sound J ρ hF ht) ox oy hx hy n hn hpa
    | false => exact check_sound hG hp N hN q _ x y pa h.2 ρ (asm_sound J ρ hF ht) ox oy hx hy n hn hpa
  | .abs, F, x, y, pa, h, ρ, hF, ox, oy, hx, hy, n, hn, hpa => by
    simp only [check] at h
    exact absurd hF (absurdF_sound J ρ h)
  | .cut k θ, F, x, y, pa, h, ρ, hF, ox, oy, hx, hy, n, hn, hpa => by
    simp only [check] at h
    split at h
    · rename_i c p' s t hc hs ht
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
      have hx' := reduce_sound J ρ hF hx
      have hy' := reduce_sound J ρ hF hy
      rw [hs] at hx'
      rw [ht] at hy'
      obtain ⟨a, e1, d1⟩ := hx'
      obtain ⟨b, e2, d2⟩ := hy'
      subst e1; subst e2
      rw [← beqS_sound h2] at d1
      rw [← beqS_sound h3] at d2
      refine (hN n (hpa h1)).1 k c p' hc (under J ρ _) a b ?_ (den_inst J ρ _ d1) (den_inst J ρ _ d2)
      intro q hq
      have := of_decide_eq_true (List.all_eq_true.mp h4 q hq)
      have := known_sound J ρ hF this
      rw [eval_inst] at this
      exact this
    · contradiction
  | .fin, F, x, y, pa, h, ρ, hF, ox, oy, hx, hy, n, hn, hpa => by
    simp only [check] at h
    have hx' := reduce_sound J ρ hF hx
    have hy' := reduce_sound J ρ hF hy
    split at h
    · rename_i vs m g w vs' m' g' w' h1 h2
      rw [h1] at hx'
      rw [h2] at hy'
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨e1, e2⟩, e3⟩, e4⟩ := h
      obtain ⟨st, o1, d1, d2, d3⟩ := hx'
      obtain ⟨st', o2, d1', d2', d3'⟩ := hy'
      subst o1; subst o2
      intro r hr
      have : r = .ok (vls J ρ vs) st := by cases n <;> simpa [run] using hr.symm
      subst this
      refine ⟨_, ⟨0, rfl⟩, by rw [beqL_sound e1], ?_, ?_, ?_⟩
      · rw [← Tm.eq_of_beq e2, d1] at d1'; simpa using d1'
      · rw [← Tm.eq_of_beq e3, d3] at d3'; simpa using d3'
      · rw [d2, d2']; exact sameG_sound C e4
    · rename_i m g w m' g' w' h1 h2
      rw [h1] at hx'
      rw [h2] at hy'
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨e2, e3⟩, e4⟩ := h
      obtain ⟨st, o1, d1, d2, d3⟩ := hx'
      obtain ⟨st', o2, d1', d2', d3'⟩ := hy'
      subst o1; subst o2
      intro r hr
      have : r = .trap st := by cases n <;> simpa [run] using hr.symm
      subst this
      refine ⟨_, ⟨0, rfl⟩, ?_, ?_, ?_⟩
      · rw [← Tm.eq_of_beq e2, d1] at d1'; simpa using d1'
      · rw [← Tm.eq_of_beq e3, d3] at d3'; simpa using d3'
      · rw [d2, d2']; exact sameG_sound C e4
    · contradiction
  | .call k p, F, x, y, pa, h, ρ, hF, ox, oy, hx, hy, n, hn, hpa => by
    simp only [check] at h
    split at h <;> try contradiction
    rename_i f g p' s t hk hs ht
    split at h <;> try contradiction
    rename_i ft ft' hft hft'
    split at h <;> try contradiction
    rename_i as ra bs rb ha hb
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩ := h
    subst h1
    have hf : ¬ f < C.A.nImportedFuncs := by
      intro hlt
      have : Nat.blt f C.A.nImportedFuncs = true := Nat.ble_eq_true_of_le hlt
      rw [this] at h2; contradiction
    have hg : ¬ g < C.B.nImportedFuncs := by
      intro hlt
      have : Nat.blt g C.B.nImportedFuncs = true := Nat.ble_eq_true_of_le hlt
      rw [this] at h3; contradiction
    obtain ⟨fn, hfn⟩ := Option.isSome_iff_exists.mp h4
    obtain ⟨gn, hgn⟩ := Option.isSome_iff_exists.mp h5
    have hx' := reduce_sound J ρ hF hx
    have hy' := reduce_sound J ρ hF hy
    rw [hs] at hx'
    rw [ht] at hy'
    obtain ⟨a, e1, d1⟩ := hx'
    obtain ⟨b, e2, d2⟩ := hy'
    subst e1; subst e2
    obtain ⟨ca, ua, sa, ka⟩ := atCall_sound host ha d1 hf hfn hft
    obtain ⟨cb, ub, sb, kb⟩ := atCall_sound host hb d2 hg hgn hft'
    have hbs := beqL_sound h7
    subst hbs
    -- the two stores at the call
    have hst : SRel C J a.store b.store := by
      obtain ⟨m1, m2, m3⟩ := d1.2.2
      obtain ⟨m1', m2', m3'⟩ := d2.2.2
      refine ⟨?_, ?_, ?_⟩
      · rw [← Tm.eq_of_beq h8, m1] at m1'; simpa using m1'
      · rw [← Tm.eq_of_beq h10, m3] at m3'; simpa using m3'
      · rw [m2, m2']; exact sameG_sound C h11
    have hmin : C.min ≤ a.store.mem.size := by
      simp only [Bool.or_eq_true] at h12
      rcases h12 with h12 | h12
      · rw [Nat.eq_of_beq_eq_true h12]; exact Nat.zero_le _
      · have := known_sound J ρ hF (of_decide_eq_true h12)
        rw [minF, eval_mkInb, tb_b, d1.2.2.1] at this
        have := of_decide_eq_true this
        simp only [D.mem] at this
        omega
    intro r hr
    cases n with
    | zero => simp [run] at hr
    | succ n =>
      simp only [run] at hr
      rw [sa] at hr
      obtain ⟨n1, n2, r1, l1, l2, run1, run2⟩ := run_split C.A host (ca :: ua) n _ [] _ r hr
      have hty : (vls J ρ as).map tyOf = ft.params := tysOk_sound J ρ h6
      obtain ⟨r1', ends1, rel1⟩ := (hN n1 (by omega)).2 k f g p' hk fn gn ft (vls J ρ as) a.store b.store
        hfn hgn hft hft' hty hst hmin r1 run1
      obtain ⟨k1, run1'⟩ := ends1
      -- the second side runs the callee and goes on
      have join : ∀ r', Ends C.B host (resume C.B.globalTypes r1' ft.results (cb :: ub)) r' →
          Ends C.B host (.next b) r' := by
        intro r' he
        apply Ends.step
        rw [sb]
        exact ends_join C.B host (cb :: ub) r' k1 _ [] _ r1' run1' he
      have lr : lastRts (start fn ft.results (vls J ρ as) a.store).fr [] = ft.results := rfl
      rw [lr] at run2
      have hden : den C.A host f (vls J ρ as) a.store = r1 := den_eq hfn hft ⟨n1, run1⟩
      cases r1 with
      | ok vs st1 =>
        cases r1' with
        | ok vs' st1' =>
          obtain ⟨ev, sm, sw, ρ1, g1, g2⟩ := rel1
          subst ev
          have hgA : st1.globals.map tyOf = C.A.globalTypes := by
            simp only [Cert.okG, Bool.and_eq_true] at hG
            rw [g1]; exact tysOk_sound J ρ1 hG.1.1
          have hgB : st1'.globals.map tyOf = C.B.globalTypes := by
            simp only [Cert.okG, Bool.and_eq_true] at hG
            rw [g2]; exact tysOk_sound J ρ1 hG.1.2
          cases hvs : decide (vs.map tyOf = ft.results) with
          | true =>
            have hvs := of_decide_eq_true hvs
            rw [resume_ok _ _ _ _ _ _ hvs hgA] at run2
            have go := join
            rw [resume_ok _ _ _ _ _ _ hvs hgB] at go
            -- the term of the call
            generalize hcT : (Tm.node .call f (listS as) (.node .pair 0 s.mem (listS s.gs) .nil) s.w) = cT at h13
            have hc : eval J ρ cT = .r (.ok vs st1) := by
              subst hcT
              simp only [eval, evalNode, listS_eval, d1.2.2.1, d1.2.2.2.2]
              rw [← d1.2.2.2.1]
              exact congrArg D.r hden
            obtain ⟨ga1, gb1⟩ := globs_after C hG hc (fun j t v hj => by
              rw [g1, vls, List.getElem?_map, hj]; rfl)
            have hrv : vls J ρ (rvalsS cT 0 ft.results) = vs :=
              rvalsS_vls ρ cT st1 vs hc ft.results [] vs rfl hvs
            have eqv : ∀ l : List Tm, (∀ t, t ∈ l → vl J (under J ρ (globS cT 0 C.ga)) t = vl J ρ1 t) →
                vls J ρ1 l = vls J ρ (l.map (inst (globS cT 0 C.ga))) := by
              intro l hl
              rw [vls_inst]
              exact (List.map_congr_left hl).symm
            have hsA : DStore J ρ (.node .rmem 0 cT .nil .nil) (C.ga.map (inst (globS cT 0 C.ga)))
                (.node .rworld 0 cT .nil .nil) st1 := by
              refine ⟨by simp only [eval, evalNode, hc], ?_, by simp only [eval, evalNode, hc]⟩
              rw [g1]; exact eqv _ ga1
            have hsB : DStore J ρ (.node .rmem 0 cT .nil .nil) (C.gb.map (inst (globS cT 0 C.ga)))
                (.node .rworld 0 cT .nil .nil) st1' := by
              refine ⟨by simp only [eval, evalNode, hc, sm], ?_, by simp only [eval, evalNode, hc, sw]⟩
              rw [g2]; exact eqv _ gb1
            have dA := ka (rvalsS cT 0 ft.results) _ _ _ st1 hsA
            have dB := kb (rvalsS cT 0 ft.results) _ _ _ st1' hsB
            rw [hrv] at dA dB
            obtain ⟨r', e3, e4⟩ := check_sound hG hp N hN p F _ _ true h13 ρ hF _ _ ⟨_, rfl, dA⟩ ⟨_, rfl, dB⟩
              n2 (by omega) (fun _ => by omega) r run2
            exact ⟨r', go r' e3, e4⟩
          | false =>
            have hvs := of_decide_eq_false hvs
            have nd : decodeTuple ft.results vs = none := by
              cases hd : decodeTuple ft.results vs with
              | none => rfl
              | some z => exact absurd (by rw [← encodeTuple_dec _ _ _ hd]; exact map_tyOf_enc _ _) hvs
            have e1 : resume C.A.globalTypes (.ok vs st1) ft.results (ca :: ua) = .done .invalid := by
              simp only [resume, nd]
            have e2 : resume C.B.globalTypes (.ok vs st1') ft.results (cb :: ub) = .done .invalid := by
              simp only [resume, nd]
            rw [e1] at run2
            have : r = .invalid := by cases n2 <;> simpa [run] using run2.symm
            subst this
            refine ⟨.invalid, join _ ?_, trivial⟩
            rw [e2]; exact ⟨0, rfl⟩
        | _ => exact absurd rel1 (by simp [RRel])
      | trap st1 =>
        cases r1' with
        | trap st1' =>
          have : r = .trap st1 := by cases n2 <;> simpa [run, resume] using run2.symm
          subst this
          exact ⟨_, join _ ⟨0, rfl⟩, rel1⟩
        | _ => exact absurd rel1 (by simp [RRel])
      | invalid =>
        cases r1' with
        | invalid =>
          have : r = .invalid := by cases n2 <;> simpa [run, resume] using run2.symm
          subst this
          exact ⟨_, join _ ⟨0, rfl⟩, rel1⟩
        | _ => exact absurd rel1 (by simp [RRel])
      | _ => cases r1' <;> exact absurd rel1 (by simp [RRel])

theorem argsS_vls (I : Interp σ) (ρ : Nat → D σ) : ∀ (ts : List ValType) (i : Nat) (args : List Value),
    args.map tyOf = ts → (∀ j v, args[j]? = some v → ρ (i + j) = .v v) → vls I ρ (argsS ts i) = args
  | [], _, [], _, _ => rfl
  | [], _, _ :: _, h, _ => by simp at h
  | _ :: _, _, [], h, _ => by simp at h
  | t :: ts, i, v :: args, h, hρ => by
    simp only [List.map_cons, List.cons.injEq] at h
    simp only [argsS, vls_cons]
    have h0 : ρ i = .v v := hρ 0 v rfl
    congr 1
    · simp only [vl, eval, evalLeaf, h0, D.val]; exact coerce_of t v h.1
    · apply argsS_vls I ρ ts (i+1) args h.2
      intro j v' hj
      have := hρ (j+1) v' (by simpa using hj)
      rw [← this]; congr 1; omega

/-- each term is a typed variable or has a fixed value -/
def VarOrConst (σ : Type) (l : List Tm) : Prop :=
  ∀ t, t ∈ l → (∃ T v, t = .leaf (.var T) v ∧ 1100 ≤ v) ∨
    (∀ (I : Interp σ) (ρ ρ' : Nat → D σ), eval I ρ t = eval I ρ' t)

theorem okG_var (hG : C.okG = true) : VarOrConst σ C.ga ∧ VarOrConst σ C.gb := by
  simp only [Cert.okG, Bool.and_eq_true] at hG
  obtain ⟨_, hv⟩ := hG
  split at hv
  · rename_i va vb hva hvb
    have big : ∀ v T, (v, T) ∈ va ++ vb → 1100 ≤ v := by
      intro v T hm
      have := List.all_eq_true.mp hv (v, T) hm
      simp only [Bool.and_eq_true] at this
      exact Nat.le_of_ble_eq_true this.2
    constructor
    · intro t ht
      rcases varsG_mem (σ := σ) hva t ht with ⟨T, v, e, hm⟩ | h
      · exact Or.inl ⟨T, v, e, big v T (List.mem_append_left _ hm)⟩
      · exact Or.inr h
    · intro t ht
      rcases varsG_mem (σ := σ) hvb t ht with ⟨T, v, e, hm⟩ | h
      · exact Or.inl ⟨T, v, e, big v T (List.mem_append_right _ hm)⟩
      · exact Or.inr h
  · contradiction

/-- the values of the variables at the start of an invocation -/
def entryρ (args : List Value) (st : Store σ) (ρg : Nat → D σ) (i : Nat) : D σ :=
  if i < 1000 then (match args[i]? with | some v => .v v | none => .l [])
  else if i = 1000 then .m st.mem else if i = 1001 then .w st.world else ρg i

theorem entry_glob (I : Interp σ) (args : List Value) (st : Store σ) (ρg : Nat → D σ) {l : List Tm}
    (h : VarOrConst σ l) : vls I (entryρ args st ρg) l = vls I ρg l := by
  apply List.map_congr_left
  intro t ht
  rcases h t ht with ⟨T, v, e, hv⟩ | h
  · subst e
    simp only [vl, eval, evalLeaf, D.val, entryρ]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  · simp only [vl]; rw [h I _ ρg]

theorem entry_store (I : Interp σ) (args : List Value) (st : Store σ) (ρg : Nat → D σ) {gs : List Tm}
    (h : VarOrConst σ gs) (s : Store σ) (e1 : s.mem = st.mem) (e2 : s.world = st.world) (e3 : s.globals = vls I ρg gs) :
    DStore I (entryρ args st ρg) vM gs vW s := by
  refine ⟨?_, ?_, ?_⟩
  · show D.m (entryρ args st ρg 1000).mem = _
    rw [e1]; rfl
  · rw [e3, entry_glob I args st ρg h]
  · show entryρ args st ρg 1001 = _
    rw [e2]; rfl

theorem start_sound (m : Module) (f : Nat) (gs : List Tm) (s : SSt) (fn : Func) (ft : FuncType) (st1 : Store σ)
    (I : Interp σ) (ρ : Nat → D σ) (args : List Value) (hargs : vls I ρ (argsS ft.params 0) = args)
    (hs : startS m f gs = some s) (hfn : m.funcs[f - m.nImportedFuncs]? = some fn) (hft : m.funcType f = some ft)
    (hd : DStore I ρ vM gs vW st1) : Den I ρ s (start fn ft.results args st1) := by
  unfold startS at hs
  cases hb : Nat.blt f m.nImportedFuncs with
  | true => rw [hb] at hs; simp at hs
  | false =>
    rw [hb] at hs
    simp only [Bool.cond_false, hfn, hft] at hs
    split at hs
    · rename_i z hz
      cases hs
      refine ⟨?_, rfl, hd⟩
      simp only [start, dFr, vls_append, hargs, zerosS_sound I ρ hz]
      rfl
    · contradiction

theorem entry_ok (hG : C.okG = true) (hp : C.priv = true → host.indirect = none) (n : Nat)
    (ih : ∀ k, k < n → CutOK C host k ∧ PairOK C host k) {ga gb : List Tm} (vA : VarOrConst σ ga)
    (vB : VarOrConst σ gb) {f g : Nat} {p : Prf} (h : C.okEntry ga gb (f, g, p) = true) (fn gn : Func)
    (ft : FuncType) (args : List Value) (st st' : Store σ)
    (hfn : C.A.funcs[f - C.A.nImportedFuncs]? = some fn) (hgn : C.B.funcs[g - C.B.nImportedFuncs]? = some gn)
    (hft : C.A.funcType f = some ft) (hft' : C.B.funcType g = some ft) (hty : args.map tyOf = ft.params)
    (sm : st.mem = st'.mem) (sw : st.world = st'.world) (ρg : Nat → D σ) (g1 : st.globals = vls J ρg ga)
    (g2 : st'.globals = vls J ρg gb) (hmin : C.min ≤ st.mem.size) :
    OK C host n (.next (start fn ft.results args st)) (.next (start gn ft.results args st')) := by
  simp only [Cert.okEntry] at h
  split at h
  · rename_i s t hs ht
    simp only [hft, Bool.and_eq_true] at h
    obtain ⟨⟨_, hlen⟩, hchk⟩ := h
    have hlen := Nat.le_of_ble_eq_true hlen
    have hargs : vls J (entryρ args st ρg) (argsS ft.params 0) = args := by
      apply argsS_vls J _ ft.params 0 args hty
      intro j v hj
      have hj2 : j < args.length := (List.getElem?_eq_some_iff.mp hj).1
      have hl2 : args.length = ft.params.length := by rw [← hty, List.length_map]
      simp only [entryρ, Nat.zero_add]
      rw [if_pos (by omega), hj]
    have dA := entry_store J args st ρg vA st rfl rfl g1
    have dB := entry_store J args st ρg vB st' sm.symm sw.symm g2
    have hF : Holds J (entryρ args st ρg) C.entryF := by
      unfold Cert.entryF
      cases hz : Nat.beq C.min 0 with
      | true => intro p hp; simp at hp
      | false =>
        intro p hp
        simp only [Bool.cond_false, List.mem_singleton] at hp
        subst hp
        simp only [minF, eval_mkInb, tb_b]
        apply decide_eq_true
        rw [dA.1, eval_cst]
        simp only [D.bv_ofBv, BitVec.toNat_ofNat, D.mem, Nat.zero_mod]
        omega
    exact check_sound C host hG hp n ih p C.entryF _ _ false hchk _ hF _ _
      ⟨_, rfl, start_sound C.A f ga s fn ft st J _ args hargs hs hfn hft dA⟩
      ⟨_, rfl, start_sound C.B g gb t gn ft st' J _ args hargs ht hgn hft' dB⟩ n (Nat.le_refl _) (by simp)
  · contradiction

theorem all_ok (hC : C.ok = true) (hp : C.priv = true → host.indirect = none) :
    ∀ n, CutOK C host n ∧ PairOK C host n := by
  simp only [Cert.ok, Bool.and_eq_true] at hC
  obtain ⟨⟨hG, h1⟩, h2⟩ := hC
  obtain ⟨vA, vB⟩ := okG_var (σ := σ) C hG
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    constructor
    · intro k c p hk ρ a b hF da db
      have := List.all_eq_true.mp h2 (c, p) (List.mem_of_getElem? hk)
      exact check_sound C host hG hp n ih p c.F _ _ false this ρ hF _ _ ⟨a, rfl, da⟩ ⟨b, rfl, db⟩ n (Nat.le_refl _)
        (by simp)
    · intro k f g p hk fn gn ft args st st' hfn hgn hft hft' hty hst hmin
      obtain ⟨sm, sw, ρg, g1, g2⟩ := hst
      exact entry_ok C host hG hp n ih vA vB (List.all_eq_true.mp h1 (f, g, p) (List.mem_of_getElem? hk)) fn gn ft
        args st st' hfn hgn hft hft' hty sm sw ρg g1 g2 hmin

theorem startS_defined {m : Module} {f : Nat} {gs : List Tm} {s : SSt} (h : startS m f gs = some s) :
    ¬ f < m.nImportedFuncs ∧ ∃ fn, m.funcs[f - m.nImportedFuncs]? = some fn := by
  unfold startS at h
  cases hb : Nat.blt f m.nImportedFuncs with
  | true => rw [hb] at h; simp at h
  | false =>
    rw [hb] at h
    refine ⟨?_, ?_⟩
    · intro hlt
      have : Nat.blt f m.nImportedFuncs = true := Nat.ble_eq_true_of_le hlt
      rw [this] at hb; contradiction
    · simp only [Bool.cond_false] at h
      split at h
      · rename_i fn _ hfn _; exact ⟨fn, hfn⟩
      · contradiction

theorem finish_entry (hC : C.ok = true) (hp : C.priv = true → host.indirect = none) {ga gb : List Tm}
    (vA : VarOrConst σ ga) (vB : VarOrConst σ gb) {f g : Nat} {p : Prf} (h : C.okEntry ga gb (f, g, p) = true)
    {ft : FuncType} (hft : C.A.funcType f = some ft) (args : List Value) (hty : args.map tyOf = ft.params)
    (st st' : Store σ) (sm : st.mem = st'.mem) (sw : st.world = st'.world) (ρg : Nat → D σ)
    (g1 : st.globals = vls J ρg ga) (g2 : st'.globals = vls J ρg gb) (hmin : C.min ≤ st.mem.size)
    (lo hi : Nat) (ha : invoke host lo C.A f args st ≠ .oof) (hb : invoke host hi C.B g args st' ≠ .oof) :
    RRel C J (invoke host lo C.A f args st) (invoke host hi C.B g args st') := by
  have hG : C.okG = true := by
    have := hC
    simp only [Cert.ok, Bool.and_eq_true] at this
    exact this.1.1
  have h0 := h
  simp only [Cert.okEntry] at h0
  split at h0
  · rename_i s t hs ht
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h0
    have hft' : C.B.funcType g = some ft := by rw [← h0.1.1]; exact hft
    obtain ⟨nf, fn, hfn⟩ := startS_defined hs
    obtain ⟨ng, gn, hgn⟩ := startS_defined ht
    obtain ⟨n, rA⟩ := invoke_run C.A host lo f args st ft fn nf hft hfn ha
    have rB := invoke_run C.B host hi g args st' ft gn ng hft' hgn hb
    obtain ⟨r', e1, e2⟩ := entry_ok C host hG hp n (fun k _ => all_ok C host hC hp k) vA vB h fn gn ft args st st'
      hfn hgn hft hft' hty sm sw ρg g1 g2 hmin _ rA
    rw [Ends.unique rB e1]
    exact e2
  · contradiction

/-- **What an accepted certificate proves.** Take a listed pair of functions, arguments of the
    declared types, and two stores with the same memory and world and matching globals. If both
    invocations finish, each within its own budget, then they have the same outcome: the same
    values or both a trap, the same memory, the same world, and matching globals. -/
theorem Cert.finished (hC : C.ok = true) (hp : C.priv = true → host.indirect = none) {k f g : Nat} {p : Prf}
    (hk : C.pairs[k]? = some (f, g, p)) {ft : FuncType} (hft : C.A.funcType f = some ft) (args : List Value)
    (hty : args.map tyOf = ft.params) (st st' : Store σ) (hst : SRel C J st st') (hmin : C.min ≤ st.mem.size)
    (lo hi : Nat) (ha : invoke host lo C.A f args st ≠ .oof) (hb : invoke host hi C.B g args st' ≠ .oof) :
    RRel C J (invoke host lo C.A f args st) (invoke host hi C.B g args st') := by
  have hok := hC
  simp only [Cert.ok, Bool.and_eq_true] at hok
  obtain ⟨vA, vB⟩ := okG_var (σ := σ) C hok.1.1
  obtain ⟨sm, sw, ρg, g1, g2⟩ := hst
  exact finish_entry C host hC hp vA vB (List.all_eq_true.mp hok.1.2 (f, g, p) (List.mem_of_getElem? hk)) hft args
    hty st st' sm sw ρg g1 g2 hmin lo hi ha hb

theorem consts_var {l : List Tm} (h : varsG l = some []) : VarOrConst σ l := by
  intro t ht
  rcases varsG_mem (σ := σ) h t ht with ⟨_, _, _, hm⟩ | h
  · simp at hm
  · exact Or.inr h

/-- The same for a pair entered with constant globals, such as those of a fresh instance. -/
theorem Cert.finished_at (hC : C.ok = true) (hp : C.priv = true → host.indirect = none) {ea eb : List Tm}
    {f g : Nat} {p : Prf} (hr : C.okRoot ea eb (f, g, p) = true) {ft : FuncType} (hft : C.A.funcType f = some ft)
    (args : List Value) (hty : args.map tyOf = ft.params) (st st' : Store σ) (sm : st.mem = st'.mem)
    (sw : st.world = st'.world) (ρg : Nat → D σ) (g1 : st.globals = vls J ρg ea) (g2 : st'.globals = vls J ρg eb)
    (hmin : C.min ≤ st.mem.size) (lo hi : Nat) (ha : invoke host lo C.A f args st ≠ .oof)
    (hb : invoke host hi C.B g args st' ≠ .oof) :
    RRel C J (invoke host lo C.A f args st) (invoke host hi C.B g args st') := by
  simp only [Cert.okRoot, Bool.and_eq_true, decide_eq_true_eq] at hr
  exact finish_entry C host hC hp (consts_var hr.1.1) (consts_var hr.1.2) hr.2 hft args hty st st' sm sw ρg g1 g2
    hmin lo hi ha hb

/-- with one description of the globals for both modules, the same outcome is the same result -/
theorem RRel.eq {C : Cert} {I : Interp σ} (h : C.ga = C.gb) : ∀ {r r' : FRes σ}, RRel C I r r' → r = r'
  | .ok vs st, .ok vs' st', e => by
    obtain ⟨e1, e2, e3, ρ, e4, e5⟩ := e
    obtain ⟨m, g, w⟩ := st
    obtain ⟨m', g', w'⟩ := st'
    simp only [] at e2 e3 e4 e5
    rw [← h, ← e4] at e5
    rw [e1, e2, e3, e5]
  | .trap st, .trap st', e => by
    obtain ⟨e2, e3, ρ, e4, e5⟩ := e
    obtain ⟨m, g, w⟩ := st
    obtain ⟨m', g', w'⟩ := st'
    simp only [] at e2 e3 e4 e5
    rw [← h, ← e4] at e5
    rw [e2, e3, e5]
  | .invalid, .invalid, _ => rfl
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

/-- globals described by one variable each -/
theorem SRel.same {C : Cert} {I : Interp σ} {gts : List ValType} (h1 : C.ga = argsS gts 1100) (h2 : C.gb = argsS gts 1100)
    (st : Store σ) (h : st.globals.map tyOf = gts) : SRel C I st st := by
  refine ⟨rfl, rfl, fun i => match st.globals[i - 1100]? with | some v => .v v | none => .l [], ?_, ?_⟩
  · rw [h1]; symm
    apply argsS_vls I _ gts 1100 _ h
    intro j v hj
    simp only [Nat.add_sub_cancel_left, hj]
  · rw [h2]; symm
    apply argsS_vls I _ gts 1100 _ h
    intro j v hj
    simp only [Nat.add_sub_cancel_left, hj]

end
end Sim
end Wasm2Lean
