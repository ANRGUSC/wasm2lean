/-
  Wasm2Lean.Contract.Glue — one symbolic run, checked by the kernel, gives the contract for all
  inputs of one case (`res_of_run`).
-/
import Wasm2Lean.Contract.Statement
set_option linter.deprecated false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Wasm2Lean.Contract
open T

def nReg : List PK → Nat
  | [] => 0
  | .reg :: r => nReg r + 1
  | .sc _ _ :: r => nReg r
/-- the globals are constants that the executor knows -/
def gloChk (m : Module) : Bool := m.globals.all fun g => match g.init with
  | .cons (.i32Const _) .nil => true
  | .cons (.i64Const _) .nil => true
  | _ => false
/-- every segment is known to the executor or not active at a constant address -/
def layChk (m : Module) (hb : Nat) (pk : List PK) (lens : List Nat) : Bool :=
  gloChk m && Nat.beq (nReg pk) lens.length && Nat.blt lens.length 8 && pk.all fun p => match p with
    | .sc w _ => Nat.blt 0 w && Nat.ble w 64 && (Nat.ble w 32 || Nat.beq w 64)
    | .reg => true

/-- the value that a fixed variable has -/
def rhoF (xs : List (BitVec 64)) (gs : List Rg) (i : Nat) : Option Nat :=
  match Nat.mod i 4 with
  | 0 => match Nat.mod (Nat.div i 4) 8 with
    | 0 => none
    | k+1 => some (bfun gs k (Nat.div (Nat.div i 4) 8)).toNat
  | 1 => some (nthX xs (Nat.div i 4)).toNat
  | _ => none
theorem rhoF_ok {xs gs i x} (h : rhoF xs gs i = some x) (ps m0) : rho xs gs ps m0 i = x := by
  unfold rhoF at h; unfold rho
  split at h
  · split at h
    · cases h
    · rename_i h1 _ _ h2; simp only [h1, h2]; exact Option.some.inj h
  · rename_i h1; simp only [h1]; exact Option.some.inj h
  · cases h

theorem look_mem : ∀ {l : List (Nat × Nat)} {i x}, look l i = some x → (i, x) ∈ l
  | [], _, _, h => by simp [look] at h
  | (j, y) :: r, i, x, h => by
    simp only [look] at h
    cases hb : Nat.beq j i <;> simp only [hb, Bool.cond_true, Bool.cond_false] at h
    · exact List.mem_cons_of_mem _ (look_mem h)
    · cases h; rw [Nat.eq_of_beq_eq_true hb]; exact List.mem_cons_self ..

theorem shift_byte (b r j : Nat) (hb : b < 256) : (b + 256 * r) / 256 ^ (j+1) = r / 256 ^ j := by
  rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul]; congr 1; omega
theorem bigLE_get : ∀ (l : List Nat) (j b : Nat), l[j]? = some b → (∀ x ∈ l, x < 256) → bigLE l / 256 ^ j % 256 = b
  | [], _, _, h, _ => by simp at h
  | x :: r, 0, b, h, hb => by
    simp at h; subst h
    have := hb x (List.mem_cons_self ..)
    show (x + 256 * bigLE r) / 256 ^ 0 % 256 = x
    omega
  | x :: r, j+1, b, h, hb => by
    show (x + 256 * bigLE r) / 256 ^ (j+1) % 256 = b
    rw [shift_byte _ _ _ (hb x (List.mem_cons_self ..))]
    exact bigLE_get r j b (by simpa using h) fun y hy => hb y (List.mem_cons_of_mem _ hy)

theorem romB_ok {σ : Type} {m : Module} {hb : Nat} {A : Assume} {st : Store σ} (hA : A.dat = true) (R : Ready m hb A st) :
    ∀ (ds : List Data), (∀ d ∈ ds, d ∈ m.datas) → (ds.all fun d => d.bytes.all fun x => Nat.blt x 256) = true → ∀ a b,
      romB (ds.filterMap fun d => match d.mode with
        | .active _ (.cons (.i32Const o) .nil) => some (o.toNat, d.bytes.length, bigLE d.bytes)
        | _ => none) a = some b → (st.mem.byte a).toNat = b
  | [], _, _, a, b, h => by simp [romB] at h
  | d :: ds, hm, hv, a, b, h => by
    simp only [List.all_cons, Bool.and_eq_true] at hv
    have ih := romB_ok hA R ds (fun d hd => hm d (List.mem_cons_of_mem _ hd)) hv.2 a b
    simp only [List.filterMap_cons] at h
    split at h
    · exact ih h
    · rename_i q hq
      split at hq
      · rename_i i o hmode
        cases hq
        simp only [romB] at h
        cases hc : (Nat.ble o.toNat a && Nat.blt a (Nat.add o.toNat d.bytes.length)) <;>
          simp only [hc, Bool.cond_true, Bool.cond_false] at h
        · exact ih h
        · simp only [Bool.and_eq_true] at hc
          have h1 : o.toNat ≤ a := Nat.le_of_ble_eq_true hc.1
          have h2 : a + 1 ≤ o.toNat + d.bytes.length := Nat.le_of_ble_eq_true hc.2
          have h3 : a - o.toNat < d.bytes.length := by omega
          have hx : ∀ x ∈ d.bytes, x < 256 := fun x hx => Nat.le_of_ble_eq_true (List.all_eq_true.mp hv.1 x hx)
          have g := List.getElem?_eq_getElem h3
          have := R.data hA d (hm d (List.mem_cons_self ..)) i o hmode _ _ g
          rw [show o.toNat + (a - o.toNat) = a by omega] at this
          rw [this]
          have h : bigLE d.bytes >>> (8 * (a - o.toNat)) % 256 = b := Option.some.inj h
          rw [← h, Nat.shiftRight_eq_div_pow, Nat.pow_mul]
          rw [show (2:Nat) ^ 8 = 256 from rfl, bigLE_get _ _ _ g hx, Nat.mod_eq_of_lt (hx _ (List.getElem_mem h3))]
      · cases hq

section
variable {σ : Type} {m : Module} {hb : Nat} {pk : List PK} {xs : List (BitVec 64)} {gs : List Rg} {L : Lay} {A : Assume} {st : Store σ}
  {ps : List (BitVec 32)}

theorem getN_map (gs : List Rg) (k : Nat) : getN (gs.map Rg.n) k = ((gs[k]?).map Rg.n).getD 0 := by
  induction gs generalizing k with
  | nil => rfl
  | cons g r ih => cases k with
    | zero => rfl
    | succ k => simpa [getN] using ih k
theorem bfun_get (gs : List Rg) (k : Nat) (g : Rg) (h : gs[k]? = some g) : bfun gs k = g.b := by
  induction gs generalizing k with
  | nil => simp at h
  | cons x r ih => cases k with
    | zero => simp at h; subst h; rfl
    | succ k => exact ih k (by simpa using h)
theorem getD_l (gs : List Rg) (k : Nat) (g : Rg) (h : gs[k]? = some g) : (gs.map Rg.l).getD k [] = g.l := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, h]; rfl

/-- the number that a global holds -/
def gnat (vs : List Value) (i : Nat) : Nat := match vs[i]? with | some (.i32 x) => x.toNat | some (.i64 x) => x.toNat | _ => 0
/-- the unknowns of the module's own part: bytes of memory, then globals -/
def m0of (st : Store σ) (a : Nat) : Nat := if a < 8589934592 then (st.mem.byte a).toNat else gnat st.globals (a - 8589934592)
theorem m0of_byte {a : Nat} (h : a < 8589934592) : m0of st a = (st.mem.byte a).toNat := by unfold m0of; rw [if_pos h]
/-- the assignment for one run -/
def rhoOf (xs : List (BitVec 64)) (gs : List Rg) (ps : List (BitVec 32)) (st : Store σ) : Nat → Nat :=
  rho xs gs ps (m0of st)

theorem place_ok (hL : L.hb = hb) (hrom : L.rom = romA A m) (hdat : (m.datas.all fun d => d.bytes.all fun x => Nat.blt x 256) = true)
    (hlens : L.lens = gs.map Rg.n) (h8 : gs.length < 8)
    (hfix : ∀ p ∈ L.fix, rhoF xs gs p.1 = some p.2) (R : Ready m hb A st) (P : Placed hb st.mem ps (gs.map Rg.l)) :
    Place (rhoOf xs gs ps st) L st.mem := by
  have len : L.lens.length = gs.length := by rw [hlens, List.length_map]
  have bs : ∀ k, bas (rhoOf xs gs ps st) (k+1) = (ps.getD k 0).toNat := fun k => rho_p xs gs ps (m0of st) k
  have gk : ∀ k, k < gs.length → ∃ g, gs[k]? = some g ∧ L.len (k+1) = g.n ∧ (gs.map Rg.l).getD k [] = g.l := fun k hk => by
    refine ⟨gs[k], List.getElem?_eq_getElem hk, ?_, getD_l _ _ _ (List.getElem?_eq_getElem hk)⟩
    show getN L.lens k = _
    rw [hlens, getN_map, List.getElem?_eq_getElem hk]; rfl
  have low : ∀ k, k < gs.length → hb ≤ (ps.getD k 0).toNat := fun k hk => P.low k (by simpa using hk)
  have fit : ∀ k, k < gs.length → (ps.getD k 0).toNat + L.len (k+1) ≤ st.mem.size := fun k hk => by
    obtain ⟨g, _, h2, h3⟩ := gk k hk
    have := P.fit k (by simpa using hk)
    rw [h3, g.length] at this; omega
  have apart : ∀ j k, j < gs.length → k < gs.length → j ≠ k →
      (ps.getD j 0).toNat + L.len (j+1) ≤ (ps.getD k 0).toNat ∨ (ps.getD k 0).toNat + L.len (k+1) ≤ (ps.getD j 0).toNat := fun j k hj hk hne => by
    obtain ⟨g, _, h2, h3⟩ := gk j hj
    obtain ⟨g', _, h2', h3'⟩ := gk k hk
    have := P.apart j k (by simpa using hj) (by simpa using hk) hne
    rw [h3, h3', g.length, g'.length] at this; omega
  refine ⟨by rw [len]; exact h8, ?_, ?_, R.size, ?_, ?_⟩
  · intro k _
    cases k with
    | zero => show 0 < 2 ^ 32; decide
    | succ k => rw [bs]; exact BitVec.isLt _
  · intro sp hsp
    cases sp with
    | zero => show 0 + L.hb ≤ _; rw [hL, Nat.zero_add]; exact R.low
    | succ k => rw [bs]; exact fit k (by omega)
  · intro sp sp' off off' h1 h2 h3 h4 h5
    cases sp with
    | zero =>
      cases sp' with
      | zero => exact ⟨rfl, by simpa [bas] using h5⟩
      | succ k =>
        rw [bs] at h5
        have h3 : off < L.hb := h3
        have := low k (by omega)
        simp only [bas] at h5; omega
    | succ j =>
      cases sp' with
      | zero =>
        rw [bs] at h5
        have h4 : off' < L.hb := h4
        have := low j (by omega)
        simp only [bas] at h5; omega
      | succ k =>
        rw [bs, bs] at h5
        by_cases e : j = k
        · subst e; exact ⟨rfl, by omega⟩
        · have := apart j k (by omega) (by omega) e; omega
  · intro sp off h1 h2
    cases sp with
    | zero =>
      simp only [Lay.dflt, bas, Nat.zero_add]
      cases hr : romB L.rom off with
      | some b =>
        rw [hrom] at hr
        have hA : A.dat = true := by
          cases h : A.dat with
          | true => rfl
          | false => simp [romA, h, romB] at hr
        simp only [romA, hA, Bool.cond_true] at hr
        exact (romB_ok hA R m.datas (fun d h => h) hdat off b hr).symm
      | none =>
        simp only [T.ev]
        show rho _ _ _ _ (bvar 0 off) % 2 ^ 8 = _
        rw [rho_b _ _ _ _ _ _ (by decide)]
        have h2 : off < L.hb := h2
        have := R.low; have := R.size
        simp only []
        rw [m0of_byte (by omega)]
        exact Nat.mod_eq_of_lt (UInt8.toNat_lt _)
    | succ k =>
      obtain ⟨g, g1, g2, g3⟩ := gk k (by omega)
      have hb2 := P.bytes k off (by rw [List.length_map]; omega) (by rw [g3, g.length]; omega)
      rw [g3, g.get (by omega)] at hb2
      rw [bs]
      have e : (st.mem.byte ((ps.getD k 0).toNat + off)).toNat = (g.b off).toNat := by rw [← hb2]; rfl
      rw [e]
      have key : rhoOf xs gs ps st (bvar (k+1) off) = (g.b off).toNat := by
        show rho _ _ _ _ _ = _
        rw [rho_b _ _ _ _ _ _ (by omega)]; simp only [bfun_get gs k g g1]
      simp only [Lay.dflt]
      cases hf : look L.fix (bvar (k+1) off) with
      | some x =>
        have := rhoF_ok (hfix _ (look_mem hf)) ps (m0of st)
        simp only [T.ev]; rw [← key]; exact this.symm
      | none =>
        simp only [T.ev]; rw [key]; exact Nat.mod_eq_of_lt (BitVec.isLt _)

theorem sxw {w : Nat} (x : BitVec 64) (hw : 0 < w) (h : x.toNat < 2 ^ w) : BitVec.ofNat w x.toNat = x.setWidth w := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat, BitVec.toNat_setWidth]

theorem args_ok (hfix : ∀ p ∈ L.fix, rhoF xs gs p.1 = some p.2) (m0 : Nat → Nat) : ∀ (pk : List PK) (xs' : List (BitVec 64)) (ps' : List (BitVec 32)) (i k : Nat),
    (pk.all fun p => match p with | .sc w _ => Nat.blt 0 w && Nat.ble w 64 && (Nat.ble w 32 || Nat.beq w 64) | .reg => true) = true →
    (∀ j, nthX xs' j = nthX xs (i + j)) → (∀ j, ps'.getD j 0 = ps.getD (k + j) 0) → Typed pk xs' → ps'.length = nReg pk →
    con (rho xs gs ps m0) (argsOf L.fix pk i k) = callArgs pk xs' ps' ∧ Ok (rho xs gs ps m0) (argsOf L.fix pk i k)
  | [], xs', ps', i, k, _, _, _, _, _ => ⟨by cases xs' <;> rfl, .nil⟩
  | .reg :: r, xs', ps', i, k, hv, hx, hp, ht, hn => by
    cases ps' with
    | nil => simp [nReg] at hn
    | cons p ps' =>
      simp only [List.all_cons, Bool.true_and] at hv
      obtain ⟨h1, h2⟩ := args_ok hfix m0 r xs' ps' i (k+1) hv hx (fun j => by have := hp (j+1); simpa [Nat.add_assoc, Nat.add_comm 1 j] using this) (by simpa [Typed] using ht) (by simpa [nReg] using hn)
      have hp0 : p = ps.getD k 0 := by have := hp 0; simpa using this
      have e : T.ev (rho xs gs ps m0) (.v 32 (pvar k)) = p.toNat := by
        simp only [T.ev]; rw [rho_p, ← hp0]; exact Nat.mod_eq_of_lt (BitVec.isLt _)
      refine ⟨?_, .cons (by simp only [SV.ok, e]; exact BitVec.isLt _) h2⟩
      simp only [argsOf, con, List.map_cons, SV.con, e, ofNat_self, callArgs]
      exact congrArg _ h1
  | .sc w sg :: r, xs', ps', i, k, hv, hx, hp, ht, hn => by
    cases xs' with
    | nil => simp [Typed] at ht
    | cons x xs' =>
      simp only [List.all_cons, Bool.and_eq_true, Bool.or_eq_true] at hv
      obtain ⟨⟨⟨hw0, hw64⟩, hw32⟩, hv⟩ := hv
      have hw0 : 0 < w := Nat.le_of_ble_eq_true hw0
      have hw64 : w ≤ 64 := Nat.le_of_ble_eq_true hw64
      simp only [Typed] at ht
      obtain ⟨h1, h2⟩ := args_ok hfix m0 r xs' ps' (i+1) k hv (fun j => by have := hx (j+1); simpa [nthX, Nat.add_assoc, Nat.add_comm 1 j] using this) hp ht.2 (by simpa [nReg] using hn)
      have hx0 : nthX xs i = x := by have := hx 0; simpa [nthX] using this.symm
      have e : T.ev (rho xs gs ps m0) (scT L.fix w i) = x.toNat := by
        unfold scT
        cases hf : look L.fix (svar i) with
        | some n =>
          have := rhoF_ok (hfix _ (look_mem hf)) ps m0
          simp only [T.ev]; rw [rho_s, hx0] at this; exact this.symm
        | none => simp only [T.ev]; rw [rho_s, hx0]; exact Nat.mod_eq_of_lt ht.1
      simp only [argsOf]
      generalize scT L.fix w i = t at e
      cases hle : Nat.ble w 32
      · simp only [Bool.cond_false]
        have h64 : w = 64 := by
          rcases hw32 with h | h
          · rw [hle] at h; cases h
          · exact Nat.eq_of_beq_eq_true h
        subst h64
        refine ⟨?_, .cons (by simp only [SV.ok, e]; exact BitVec.isLt _) h2⟩
        simp only [con, List.map_cons, SV.con, e, callArgs, ofNat_self]
        rw [if_neg (by decide)]
        exact congrArg _ h1
      · simp only [Bool.cond_true]
        have h32 : w ≤ 32 := Nat.le_of_ble_eq_true hle
        have hx32 : x.toNat < 2 ^ 32 := Nat.lt_of_lt_of_le ht.1 (Nat.pow_le_pow_right (by decide) h32)
        have ex : BitVec.ofNat 32 x.toNat = x.setWidth 32 := by
          apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat, BitVec.toNat_setWidth]
        cases hs : (sg && Nat.blt w 32)
        · simp only [Bool.cond_false]
          refine ⟨?_, .cons (by simp only [SV.ok, e]; exact hx32) h2⟩
          simp only [con, List.map_cons, SV.con, e, callArgs, ex]
          rw [if_pos h32, if_neg (by
            rintro ⟨h1, h2⟩
            rw [h1, Bool.true_and] at hs
            rw [show Nat.blt w 32 = true from Nat.ble_eq_true_of_le h2] at hs; cases hs)]
          exact congrArg _ h1
        · simp only [Bool.cond_true]
          simp only [Bool.and_eq_true] at hs
          refine ⟨?_, .cons (by simp only [SV.ok, T.ev_mkSx]; exact BitVec.isLt _) h2⟩
          simp only [con, List.map_cons, SV.con, callArgs, ofNat_mkSx, e]
          rw [if_pos h32, if_pos ⟨hs.1, Nat.le_of_ble_eq_true hs.2⟩, sxw x hw0 ht.1]
          exact congrArg _ h1

theorem gloL_ok (keep : List Nat) (ρ : Nat → Nat) : ∀ (l : List Global) (i : Nat) (vs : List Value),
    (l.all fun g => match g.init with
      | .cons (.i32Const _) .nil => true
      | .cons (.i64Const _) .nil => true
      | _ => false) = true →
    GloOk keep i l vs → (∀ j, ρ (gvar (i + j)) = gnat vs j) → con ρ (gloL keep i l) = vs ∧ Ok ρ (gloL keep i l)
  | [], _, [], _, _, _ => ⟨rfl, .nil⟩
  | [], _, _ :: _, _, G, _ => G.elim
  | _ :: _, _, [], _, G, _ => G.elim
  | g :: r, i, w :: vs, h, G, hv => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := gloL_ok keep ρ r (i+1) vs h.2 G.2 fun j => by
      rw [show i + 1 + j = i + (j + 1) by omega, hv (j+1)]; simp only [gnat, List.getElem?_cons_succ]
    have h0 := hv 0
    simp only [Nat.add_zero, gnat, List.getElem?_cons_zero] at h0
    have g1 := G.1
    have hg := h.1
    split at hg
    · rename_i x hx
      simp only [hx, constExpr] at g1
      simp only [gloL, hx]
      cases hf : freeG keep i g
      · rw [hf, if_neg (by decide)] at g1
        subst g1
        refine ⟨?_, .cons (by simp only [SV.ok, Bool.cond_false, T.ev]; exact BitVec.isLt _) h2⟩
        simp only [con, List.map_cons, SV.con, Bool.cond_false, T.ev, ofNat_self]; exact congrArg _ h1
      · rw [hf, if_pos rfl] at g1
        cases w <;> simp only [sameKind, reduceCtorEq] at g1
        rename_i y
        have e : T.ev ρ (.v 32 (gvar i)) = y.toNat := by simp only [T.ev, h0]; exact Nat.mod_eq_of_lt (BitVec.isLt _)
        refine ⟨?_, .cons (by simp only [SV.ok, Bool.cond_true, e]; exact BitVec.isLt _) h2⟩
        simp only [con, List.map_cons, SV.con, Bool.cond_true, e, ofNat_self]; exact congrArg _ h1
    · rename_i x hx
      simp only [hx, constExpr] at g1
      simp only [gloL, hx]
      cases hf : freeG keep i g
      · rw [hf, if_neg (by decide)] at g1
        subst g1
        refine ⟨?_, .cons (by simp only [SV.ok, Bool.cond_false, T.ev]; exact BitVec.isLt _) h2⟩
        simp only [con, List.map_cons, SV.con, Bool.cond_false, T.ev, ofNat_self]; exact congrArg _ h1
      · rw [hf, if_pos rfl] at g1
        cases w <;> simp only [sameKind, reduceCtorEq] at g1
        rename_i y
        have e : T.ev ρ (.v 64 (gvar i)) = y.toNat := by simp only [T.ev, h0]; exact Nat.mod_eq_of_lt (BitVec.isLt _)
        refine ⟨?_, .cons (by simp only [SV.ok, Bool.cond_true, e]; exact BitVec.isLt _) h2⟩
        simp only [con, List.map_cons, SV.con, Bool.cond_true, e, ofNat_self]; exact congrArg _ h1
    · cases hg
theorem glo_ok (h : gloChk m = true) (R : Ready m hb A st) :
    con (rhoOf xs gs ps st) (gloOf A.glo m) = st.globals ∧ Ok (rhoOf xs gs ps st) (gloOf A.glo m) := by
  refine gloL_ok A.glo _ m.globals 0 st.globals h R.globals fun j => ?_
  unfold rhoOf gvar
  rw [rho_b _ _ _ _ _ _ (by decide)]
  have e : Nat.add 8589934592 (0 + j) = 8589934592 + j := by rw [Nat.zero_add]; rfl
  simp only [m0of, e]
  rw [if_neg (by omega), Nat.add_sub_cancel_left]
end

theorem regsOf_get (L : Lay) (t : Tr) : ∀ (l : List Nat) (k j : Nat), (regsOf L t k l)[j]? = (l[j]?).map fun n => L.rdG t (k + j + 1) n 0
  | [], _, _ => rfl
  | n :: r, k, 0 => rfl
  | n :: r, k, j+1 => by
    show (regsOf L t (k+1) r)[j]? = _
    rw [regsOf_get L t r (k+1) j, List.getElem?_cons_succ, show k + 1 + j = k + (j+1) by omega]
theorem outRs_get (ρ : Nat → Nat) (gs : List Rg) : ∀ (a : List Rg) (q : List (List T)) (j : Nat), a.length = q.length →
    (outRs ρ gs a q)[j]? = match a[j]?, q[j]? with | some g, some ts => some (ts.map (tb ρ gs) ++ g.tl) | _, _ => none
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | g :: a, ts :: q, 0, _ => by
    simp only [outRs, List.getElem?_cons_zero]
    unfold Rg.tl
    cases g.rest with
    | none => simp only [List.append_nil]
    | some t => rfl
  | g :: a, ts :: q, j+1, h => by
    simp only [outRs, List.getElem?_cons_succ]; exact outRs_get ρ gs a q j (by simpa using h)
theorem outRs_len (ρ : Nat → Nat) (gs : List Rg) : ∀ (a : List Rg) (q : List (List T)), a.length = q.length → (outRs ρ gs a q).length = a.length
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | g :: a, ts :: q, h => by simp only [outRs, List.length_cons, outRs_len ρ gs a q (by simpa using h)]

theorem mem_ownW : ∀ {l : List Nat} {w : Nat}, w * 8 ∈ l → w ∈ ownW l
  | [], _, h => by cases h
  | k :: r, w, h => by
    simp only [ownW]
    rcases List.mem_cons.mp h with h | h
    · subst h
      have h1 : Nat.beq (Nat.mod (w * 8) 8) 0 = true := by
        show Nat.beq (w * 8 % 8) 0 = true
        rw [Nat.mul_mod_left]; rfl
      rw [h1, Bool.cond_true]
      have : Nat.div (w * 8) 8 = w := Nat.mul_div_cancel w (by decide)
      rw [this]; exact List.mem_cons_self ..
    · cases Nat.beq (Nat.mod k 8) 0
      · exact mem_ownW h
      · exact List.mem_cons_of_mem _ (mem_ownW h)

theorem retVal_ok {ρ : Nat → Nat} {ret : Option Nat} {rs : List SV} {r : BitVec 64} (h : outRet ρ ret rs = some r) (ho : Ok ρ rs) :
    retVal ret (con ρ rs) = some r := by
  unfold outRet at h
  split at h
  · exact h
  · rename_i w t
    cases hw : Nat.ble w 32 <;> simp only [hw, Bool.cond_true, Bool.cond_false] at h
    · cases h
    · have hw : w ≤ 32 := Nat.le_of_ble_eq_true hw
      have ht : T.ev ρ t < 2 ^ 32 := ho.hd
      simp only [con, List.map_cons, List.map_nil, SV.con, retVal]
      rw [if_pos hw, ← h]
      congr 1
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ht]
  · exact h
  · cases h

theorem res_of_run {m : Module} {f hb : Nat} {A : Assume} {own : List (Nat × Nat)} {pk : List PK} {ret : Option Nat}
    {post : List (BitVec 64) → List Bs → BitVec 64 → List Bs → Bool}
    (xs : List (BitVec 64)) (gs : List Rg) (L : Lay) (sel : Bool) (fe : Nat → List (T × Bool) → T → Nat) (F : Nat) (d : Dec) (tree : Tree Out)
    (hrun : runC ⟨m, L, sel, fe⟩ pk F f d = tree)
    (hchk : tree.chk own (gloOf A.glo m) = true)
    (hlay : layChk m hb pk L.lens = true) (hL : L.hb = hb) (hglA : L.glo = A.glo) (hrom : L.rom = romA A m)
    (hdat : (m.datas.all fun d => d.bytes.all fun x => Nat.blt x 256) = true)
    (hlens : L.lens = gs.map Rg.n) (hty : Typed pk xs) (hfix : ∀ p ∈ L.fix, rhoF xs gs p.1 = some p.2)
    (hob : ∀ (ps : List (BitVec 32)) (m0 : Nat → Nat), (∀ k, k < gs.length → hb ≤ (ps.getD k 0).toNat) →
      Obl (rho xs gs ps m0) (fun o => ∃ r, outRet (rho xs gs ps m0) ret o.res = some r ∧
        post xs (gs.map Rg.l) r (outRs (rho xs gs ps m0) gs gs o.regs) = true) tree) :
    Res m f hb A own pk ret post xs (gs.map Rg.l) := by
  intro σ host st ps hi R P
  simp only [layChk, Bool.and_eq_true] at hlay
  obtain ⟨⟨⟨hglo, hreg⟩, h8⟩, hpk⟩ := hlay
  have len : L.lens.length = gs.length := by rw [hlens, List.length_map]
  have h8 : gs.length < 8 := by rw [← len]; exact Nat.le_of_ble_eq_true h8
  have hreg : nReg pk = gs.length := by rw [← len]; exact Nat.eq_of_beq_eq_true hreg
  have hps : ps.length = gs.length := by rw [P.len, List.length_map]
  have PL := place_ok (xs := xs) hL hrom hdat hlens h8 hfix R P
  obtain ⟨ha, hao⟩ := args_ok (L := L) (ps := ps) hfix (m0of st) pk xs ps 0 0 hpk (fun j => by rw [Nat.zero_add]) (fun j => by rw [Nat.zero_add]) hty (by rw [hps, hreg])
  obtain ⟨hg, hgo⟩ := glo_ok (xs := xs) (gs := gs) (ps := ps) hglo R
  let ρ := rhoOf xs gs ps st
  let Φ : FRes σ → Out → Prop := fun r o => ∃ t m', r = .ok (con ρ o.res) ⟨m', con ρ o.glo, st.world⟩ ∧ MRel ρ L st.mem t m' ∧
    Ok ρ o.res ∧ o.regs = regsOf L t 0 L.lens ∧ o.wr = ownW (t.keys [])
  have S := sinv_ok (α := Out) (C := ⟨m, L, sel, fe⟩) (w := st.world) PL hi F f (argsOf L.fix pk 0 0) (gloOf A.glo m) .nil d st.mem Φ
    (fun rs glo mem _ => .done ⟨rs, regsOf L mem 0 L.lens, glo, ownW (mem.keys [])⟩) hao hgo (MRel.nil PL)
    (fun rs glo' mem' dec' m' o1 o2 M => ⟨mem', m', rfl, M, o1, rfl, rfl⟩)
  have S : Sat ρ tree (Φ (invoke host F m f (con ρ (argsOf L.fix pk 0 0)) ⟨st.mem, con ρ (gloOf A.glo m), st.world⟩)) := by
    rw [← hrun]; unfold runC; rw [hglA]; exact S
  have S := chk_sat hchk S
  have O := hob ps (m0of st) (fun k hk => P.low k (by simpa using hk))
  obtain ⟨o, ⟨⟨t, m', e, M, oo, er, ew⟩, c1, c2⟩, r, q1, q2⟩ := obl_sat S O
  have eg0 : con ρ (gloOf A.glo m) = st.globals := hg
  have eg : con ρ o.glo = st.globals := by rw [svSame_eq c1]; exact hg
  have ea : con ρ (argsOf L.fix pk 0 0) = callArgs pk xs ps := ha
  have ei : invoke host F m f (callArgs pk xs ps) st = .ok (con ρ o.res) ⟨m', st.globals, st.world⟩ := by
    rw [← eg, ← e, ea, eg0]
  -- facts about regions
  have bs : ∀ k, bas ρ (k+1) = (ps.getD k 0).toNat := fun k => rho_p xs gs ps (m0of st) k
  have gk : ∀ k, k < gs.length → ∃ g, gs[k]? = some g ∧ L.len (k+1) = g.n ∧ (gs.map Rg.l).getD k [] = g.l := fun k hk => by
    refine ⟨gs[k], List.getElem?_eq_getElem hk, ?_, getD_l _ _ _ (List.getElem?_eq_getElem hk)⟩
    show getN L.lens k = _
    rw [hlens, getN_map, List.getElem?_eq_getElem hk]; rfl
  have lr : o.regs.length = gs.length := by
    rw [er, ← len]
    have : ∀ (l : List Nat) k, (regsOf L t k l).length = l.length := by
      intro l; induction l with
      | nil => intro k; rfl
      | cons n r ih => intro k; simp only [regsOf, List.length_cons, ih]
    exact this _ _
  have rg : ∀ k g, gs[k]? = some g → (outRs ρ gs gs o.regs).getD k [] = (L.rdG t (k+1) g.n 0).map (tb ρ gs) ++ g.tl := fun k g hg => by
    rw [List.getD_eq_getElem?_getD, outRs_get ρ gs gs o.regs k lr.symm, hg, er, regsOf_get, hlens, List.getElem?_map, hg]
    simp only [Option.map_some, Option.getD_some, Nat.zero_add]
  have rl : ∀ k g, gs[k]? = some g → ((outRs ρ gs gs o.regs).getD k []).length = g.l.length := fun k g hg => by
    rw [rg k g hg, List.length_append, List.length_map, length_rdG, g.length]
  have ol : (outRs ρ gs gs o.regs).length = gs.length := outRs_len _ _ _ _ lr.symm
  -- a byte beyond the known part of region `k` is outside every space
  have far : ∀ k i, k < gs.length → L.len (k+1) ≤ i → i < ((gs.map Rg.l).getD k []).length →
      ∀ sp off, sp ≤ L.lens.length → off < L.len sp → (ps.getD k 0).toNat + i ≠ bas ρ sp + off := by
    intro k i hk h1 h2 sp off h3 h4
    have lo := P.low k (by simpa using hk)
    cases sp with
    | zero => have h4 : off < L.hb := h4; simp only [bas]; omega
    | succ j =>
      rw [bs]
      by_cases ej : j = k
      · subst ej; omega
      · have := P.apart j k (by rw [List.length_map]; omega) (by rw [List.length_map]; omega) ej
        obtain ⟨g', _, g2', g3'⟩ := gk j (by omega)
        rw [g3', g'.length] at this
        omega
  refine ⟨F, con ρ o.res, ⟨m', st.globals, st.world⟩, r, outRs ρ gs gs o.regs, ?_, retVal_ok q1 oo, q2, ?_, ?_, rfl, rfl, M.size, M.pages, ?_⟩
  · intro fuel hf
    rw [← Fuel.invoke_stable host m F fuel f _ st hf (by rw [ei]; exact fun h => by cases h)]
    exact ei
  · refine ⟨by rw [ol, hps], fun k hk => P.low k (by rw [List.length_map]; omega), fun k hk => ?_, fun k i hk hi' => ?_, fun j k hj hk hne => ?_⟩
    · obtain ⟨g, g1, g2, g3⟩ := gk k (by omega)
      rw [rl k g g1, ← g3]; show _ ≤ m'.size; rw [M.size]
      exact P.fit k (by rw [List.length_map]; omega)
    · have hk' : k < gs.length := by omega
      obtain ⟨g, g1, g2, g3⟩ := gk k hk'
      rw [rl k g g1] at hi'
      rw [rg k g g1]
      show (m'.byte _).toBitVec = _
      by_cases hin : i < g.n
      · have := M.byte (k+1) i (by omega) (by omega)
        rw [bs] at this
        rw [List.getD_eq_getElem?_getD (l := _ ++ _), List.getElem?_append_left (by rw [List.length_map, length_rdG]; exact hin), List.getElem?_map,
          getElem_rdG L t _ _ _ _ hin, Nat.zero_add]
        simp only [Option.map_some, Option.getD_some]
        rw [show tb ρ gs (L.byteAt t (k+1) i) = .ofNat 8 (T.ev ρ (L.byteAt t (k+1) i)) from tb_ok .., ← this]
        exact (ofNat_self _).symm
      · rw [M.out _ (far k i hk' (by omega) (by rw [g3]; exact hi'))]
        rw [P.bytes k i (by rw [List.length_map]; omega) (by rw [g3]; exact hi'), g3, g.get_tl (by omega)]
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD (l := _ ++ _), List.getElem?_append_right (by rw [List.length_map, length_rdG]; omega),
          List.length_map, length_rdG]
    · obtain ⟨g, g1, g2, g3⟩ := gk k (by omega)
      obtain ⟨g', g1', g2', g3'⟩ := gk j (by omega)
      have := P.apart j k (by rw [List.length_map]; omega) (by rw [List.length_map]; omega) hne
      rw [rl k g g1, rl j g' g1', ← g3, ← g3']; exact this
  · refine List.ext_getElem? fun k => ?_
    rw [List.getElem?_map, List.getElem?_map]
    by_cases hk : k < gs.length
    · obtain ⟨g, g1, g2, g3⟩ := gk k hk
      have h1 := rl k g g1
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)] at h1
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by rw [List.length_map]; omega)]
      simp only [Option.map_some, Option.getD_some] at h1 ⊢
      rw [h1, List.getElem_map]
      have := (List.getElem?_eq_some_iff.mp g1).2
      rw [this]
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by rw [List.length_map]; omega)]
  · intro a h1 h2
    show m'.byte a = _
    by_cases ha' : a < hb
    · have key := M.byte 0 a (Nat.zero_le _) (by show a < L.hb; omega)
      have hd := PL.ini 0 a (Nat.zero_le _) (by show a < L.hb; omega)
      simp only [bas, Nat.zero_add] at key hd
      have : L.byteAt t 0 a = L.dflt 0 a := by
        rw [← byteAt_nil L 0 a, Lay.byteAt_def, Lay.byteAt_def]
        congr 1
        unfold Lay.getCh
        have e1 : Nat.add (Nat.mul (a/4) 8) 0 = a/4*8 := rfl
        rw [e1]
        have hn : t.get 0 (a/4*8) = none := by
          cases hgt : t.get 0 (a/4*8) with
          | none => rfl
          | some x =>
            have := mem_ownW (Tr.mem_keys t [] 0 _ x hgt)
            rw [← ew] at this
            have := List.all_eq_true.mp c2 _ this
            simp only [inOwn, List.any_eq_true, Bool.and_eq_true] at this
            obtain ⟨q, hq, l1, l2⟩ := this
            have l1 : q.1 ≤ a/4*4 := Nat.le_of_ble_eq_true l1
            have l2 : a/4*4+4 ≤ q.2 := Nat.le_of_ble_eq_true l2
            have := h2 q hq
            omega
        rw [hn]; rfl
      rw [this] at key
      exact UInt8.toNat_inj.mp (key.trans hd)
    · refine M.out a fun sp off h3 h4 => ?_
      cases sp with
      | zero => have h4 : off < L.hb := h4; simp only [bas]; omega
      | succ k =>
        rw [bs]
        obtain ⟨g, g1, g2, g3⟩ := gk k (by omega)
        have := h1 k (by rw [List.length_map]; omega)
        rw [g3, g.length] at this
        omega

end Wasm2Lean.Contract
