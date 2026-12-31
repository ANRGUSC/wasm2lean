/-
  Wasm2Lean.Contract.Sound2 — soundness of the symbolic executor, instruction by instruction,
  and for whole invocations (`sinv_ok`).
-/
import Wasm2Lean.Contract.Sound
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace Wasm2Lean.Contract
open T
variable {σ α : Type} {ρ : Nat → Nat} {C : Cfg} {m0 : Mem} {w : World σ}

theorem ofNat_self {n : Nat} (x : BitVec n) : BitVec.ofNat n x.toNat = x := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt x.isLt]

theorem lt32 {t : T} (l : Bool) (h : ev ρ t < 2 ^ W l) : ev ρ t < M l := by rw [M_eq]; exact h

theorem sbin32_ok {op : IBinOp} {a b : T} {s : S} {k : S → T → Tree α} {P : FRes σ → α → Prop}
    {ok : BitVec 32 → FRes σ} {trap : FRes σ} (ha : ev ρ a < 2 ^ 32) (hb : ev ρ b < 2 ^ 32)
    (h : ∀ d x, ev ρ x < 2 ^ 32 → Sat ρ (k ⟨s.stk, s.loc, s.glo, s.mem, d⟩ x) (P (ok (.ofNat 32 (ev ρ x))))) :
    Sat ρ (sbin C false op a b s k) (P (I32.binopK op (.ofNat 32 (ev ρ a)) (.ofNat 32 (ev ρ b)) ok trap)) := by
  have e : ∀ op, BitVec.ofNat 32 (ev ρ (mkBin false op a b)) = bin32 op (.ofNat 32 (ev ρ a)) (.ofNat 32 (ev ρ b)) := by
    intro op; rw [ev_mkBin (l := false) ha hb]; exact ofNat_self _
  have l : ∀ op, ev ρ (mkBin false op a b) < 2 ^ 32 := by
    intro op; rw [ev_mkBin (l := false) ha hb]; exact BitVec.isLt _
  have g : ∀ op d, Sat ρ (k ⟨s.stk, s.loc, s.glo, s.mem, d⟩ (mkBin false op a b)) (P (ok (bin32 op (.ofNat 32 (ev ρ a)) (.ofNat 32 (ev ρ b))))) := by
    intro op d; rw [← e]; exact h d _ (l op)
  have z : ev ρ b ≠ 0 → I32.isZero (.ofNat 32 (ev ρ b)) = false := fun h => by rw [isZero_con hb]; exact decide_eq_false h
  have ov : (ev ρ b ≠ 0xFFFFFFFF ∨ ev ρ a ≠ 0x80000000) → I32.divSOvf (.ofNat 32 (ev ρ a)) (.ofNat 32 (ev ρ b)) = false := by
    intro h; rw [I32.divSOvf_eq, Bool.eq_false_iff]
    simp only [ne_eq, Bool.and_eq_true, beq_iff_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
    omega
  have rn : ∀ t y, ev ρ t < 2 ^ 32 → y < 2 ^ 32 → ev ρ (mkRel false .ne t (.c y)) ≠ 0 → ev ρ t ≠ y := by
    intro t y ht hy h h'
    rw [ev_mkRel (l := false) (b := .c y) ht hy, (srel_u (l := false) (y := ev ρ (.c y)) ht hy).2.1 rfl] at h
    simp [ev, h', b2n] at h
  cases op <;> simp only [sbin, I32.binopK] <;> first | exact g _ s.dec | skip
  · refine branch_ok (fun h1 d => ?_) (fun _ _ => trivial)
    rw [z h1, Bool.cond_false]
    refine branch_ok (fun h2 d => ?_) (fun _ d => branch_ok (fun h2 d => ?_) (fun _ _ => trivial))
    · rw [ov (Or.inl (rn _ _ hb (by decide) h2)), Bool.cond_false]; exact g .divS d
    · rw [ov (Or.inr (rn _ _ ha (by decide) h2)), Bool.cond_false]; exact g .divS d
  all_goals
    refine branch_ok (fun h1 d => ?_) (fun _ _ => trivial)
    rw [z h1, Bool.cond_false]
    exact g _ d

theorem sbin64_ok {op : IBinOp} {a b : T} {s : S} {k : S → T → Tree α} {P : FRes σ → α → Prop}
    {ok : BitVec 64 → FRes σ} {trap : FRes σ} (ha : ev ρ a < 2 ^ 64) (hb : ev ρ b < 2 ^ 64)
    (h : ∀ d x, ev ρ x < 2 ^ 64 → Sat ρ (k ⟨s.stk, s.loc, s.glo, s.mem, d⟩ x) (P (ok (.ofNat 64 (ev ρ x))))) :
    Sat ρ (sbin C true op a b s k) (P (I64.binopK op (.ofNat 64 (ev ρ a)) (.ofNat 64 (ev ρ b)) ok trap)) := by
  have e : ∀ op, BitVec.ofNat 64 (ev ρ (mkBin true op a b)) = bin64 op (.ofNat 64 (ev ρ a)) (.ofNat 64 (ev ρ b)) := by
    intro op; rw [ev_mkBin (l := true) ha hb]; exact ofNat_self _
  have l : ∀ op, ev ρ (mkBin true op a b) < 2 ^ 64 := by
    intro op; rw [ev_mkBin (l := true) ha hb]; exact BitVec.isLt _
  have g : ∀ op d, Sat ρ (k ⟨s.stk, s.loc, s.glo, s.mem, d⟩ (mkBin true op a b)) (P (ok (bin64 op (.ofNat 64 (ev ρ a)) (.ofNat 64 (ev ρ b))))) := by
    intro op d; rw [← e]; exact h d _ (l op)
  have z : ev ρ b ≠ 0 → I64.isZero (.ofNat 64 (ev ρ b)) = false := fun h => by rw [isZero64_con hb]; exact decide_eq_false h
  have ov : (ev ρ b ≠ 0xFFFFFFFFFFFFFFFF ∨ ev ρ a ≠ 0x8000000000000000) → I64.divSOvf (.ofNat 64 (ev ρ a)) (.ofNat 64 (ev ρ b)) = false := by
    intro h; rw [I64.divSOvf_eq, Bool.eq_false_iff]
    simp only [ne_eq, Bool.and_eq_true, beq_iff_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
    omega
  have rn : ∀ t y, ev ρ t < 2 ^ 64 → y < 2 ^ 64 → ev ρ (mkRel true .ne t (.c y)) ≠ 0 → ev ρ t ≠ y := by
    intro t y ht hy h h'
    rw [ev_mkRel (l := true) (b := .c y) ht hy, (srel_u (l := true) (y := ev ρ (.c y)) ht hy).2.1 rfl] at h
    simp [ev, h', b2n] at h
  cases op <;> simp only [sbin, I64.binopK] <;> first | exact g _ s.dec | skip
  · refine branch_ok (fun h1 d => ?_) (fun _ _ => trivial)
    rw [z h1, Bool.cond_false]
    refine branch_ok (fun h2 d => ?_) (fun _ d => branch_ok (fun h2 d => ?_) (fun _ _ => trivial))
    · rw [ov (Or.inl (rn _ _ hb (by decide) h2)), Bool.cond_false]; exact g .divS d
    · rw [ov (Or.inr (rn _ _ ha (by decide) h2)), Bool.cond_false]; exact g .divS d
  all_goals
    refine branch_ok (fun h1 d => ?_) (fun _ _ => trivial)
    rw [z h1, Bool.cond_false]
    exact g _ d

theorem rel32_ok {op a b} (ha : ev ρ a < 2 ^ 32) (hb : ev ρ b < 2 ^ 32) :
    BitVec.ofNat 32 (ev ρ (mkRel false op a b)) = I32.ofBool (I32.rel op (.ofNat 32 (ev ρ a)) (.ofNat 32 (ev ρ b))) := by
  rw [ev_mkRel (l := false) ha hb]
  show BitVec.ofNat 32 (b2n (I32.rel op _ _)) = _
  cases I32.rel op (.ofNat 32 (ev ρ a)) (.ofNat 32 (ev ρ b)) <;> rfl
theorem rel64_ok {op a b} (ha : ev ρ a < 2 ^ 64) (hb : ev ρ b < 2 ^ 64) :
    BitVec.ofNat 32 (ev ρ (mkRel true op a b)) = I32.ofBool (I64.rel op (.ofNat 64 (ev ρ a)) (.ofNat 64 (ev ρ b))) := by
  rw [ev_mkRel (l := true) ha hb]
  show BitVec.ofNat 32 (b2n (I64.rel op _ _)) = _
  cases I64.rel op (.ofNat 64 (ev ρ a)) (.ofNat 64 (ev ρ b)) <;> rfl
theorem rel_lt {l op a b} (ha : ev ρ a < M l) (hb : ev ρ b < M l) : ev ρ (mkRel l op a b) < 2 ^ 32 := by
  rw [ev_mkRel ha hb]; exact Nat.lt_trans (b2n_lt _) (by decide)

/-! ### loads and stores -/

theorem sx_ofNat {f t x : Nat} (h : x < 2 ^ f) (hf : f ≤ t) : (BitVec.ofNat f x).setWidth t = BitVec.ofNat t x := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
theorem ofNat_mkSx {f t a} : BitVec.ofNat t (ev ρ (mkSx f t a)) = (BitVec.ofNat f (ev ρ a)).signExtend t := by
  rw [ev_mkSx]; exact ofNat_self _

/-- a load whose bytes are known as terms -/
theorem load_bytes {op : LoadOp} {m : Mem} {a : T} {off p : Nat} {l : List T}
    (ha : ev ρ a < 2 ^ 32) (h1 : ev ρ a + off = p) (h2 : p + ldSize op ≤ m.size) (hB : Bytes ρ l) (hv : evs ρ l = m.readN p (ldSize op))
    (ok : Value → FRes σ) (trap : FRes σ) :
    loadK op m ((BitVec.ofNat 32 (ev ρ a)).toNat + off) ok trap = ok ((ldVal op (fuse l)).con ρ) ∧ (ldVal op (fuse l)).ok ρ := by
  have hf := ev_fuse hB
  rw [hv] at hf
  have hlt : ev ρ (fuse l) < 256 ^ ldSize op := by rw [hf]; exact Mem.readN_lt _ _ _
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, h1]
  generalize fuse l = x at hf hlt
  have hs : ∀ {f k : Nat}, k ≤ f → ev ρ (mkSx k f x) < 2 ^ f := fun _ => by rw [ev_mkSx]; exact BitVec.isLt _
  cases op <;> simp only [ldSize] at hf hlt h2 <;> simp only [loadK, ldVal, SV.ok] <;>
    first
      | rw [Mem.load8_eq_some (by omega)]
      | rw [Mem.load16_eq_some (by omega)]
      | rw [Mem.load32_eq_some (by omega)]
      | rw [Mem.load64_eq_some (by omega)]
  all_goals simp only [optK, Mem.read8, Mem.read16, Mem.read32, Mem.read64, ← hf, SV.con, ofNat_mkSx]
  all_goals first
    | exact ⟨trivial, by omega⟩
    | exact ⟨rfl, by omega⟩
    | exact ⟨trivial, hs (by decide)⟩
    | exact ⟨rfl, hs (by decide)⟩
    | (refine ⟨?_, by omega⟩; rw [sx_ofNat (by omega) (by decide)])

theorem load_ok {L : Lay} {op : LoadOp} {t : Tr} {m : Mem} {a : T} {off sp o : Nat} (P : Place ρ L m0) (R : MRel ρ L m0 t m)
    (ha : ev ρ a < 2 ^ 32) (hr : resolve L a off (ldSize op) = some (sp, o)) (ok : Value → FRes σ) (trap : FRes σ) :
    loadK op m ((BitVec.ofNat 32 (ev ρ a)).toNat + off) ok trap = ok ((ldVal op (fuse (L.rdN t sp (ldSize op) o))).con ρ) ∧
      (ldVal op (fuse (L.rdN t sp (ldSize op) o))).ok ρ := by
  obtain ⟨h1, h2, h3⟩ := resolve_ok P (by cases op <;> decide) hr ha
  have hfit := P.fit sp h3
  rw [← R.size] at hfit
  obtain ⟨hB, hv⟩ := rdG_ok R h3 (ldSize op) o h2
  rw [Lay.rdN_eq]
  exact load_bytes ha h1 (Nat.le_trans (by omega) hfit) hB hv ok trap

/-- the bytes that `tabB` names are those of the memory, by the bytes of `rdG` -/
theorem tabB_ok {L : Lay} {t : Tr} {m : Mem} (P : Place ρ L m0) (R : MRel ρ L m0 t m) {x : T} {v lo len : Nat} (hhb : lo + len ≤ L.hb)
    (hc : clr (t.keys []) lo (lo + len) = true) (hr : romS L.rom lo len = some v) : ∀ n j, ev ρ x + j + n ≤ len →
    Bytes ρ (Lay.tabB x v n j) ∧ evs ρ (Lay.tabB x v n j) = m.readN (lo + ev ρ x + j) n
  | 0, _, _ => ⟨.nil, rfl⟩
  | n+1, j, h => by
    obtain ⟨h1, h2⟩ := tabB_ok (x := x) P R hhb hc hr n (j+1) (by omega)
    have hk : t.get 0 ((lo + (ev ρ x + j)) / 4 * 8 + 0) = none := by
      cases hg : t.get 0 ((lo + (ev ρ x + j)) / 4 * 8 + 0) with
      | none => rfl
      | some y =>
        have := clr_ok hc ((lo + (ev ρ x + j)) / 4) (Tr.mem_keys t [] 0 _ y hg)
        omega
    have hb : L.byteAt t 0 (lo + (ev ρ x + j)) = .c (Nat.shiftRight v (8 * (ev ρ x + j)) % 256) := by
      have e : L.byteAt t 0 (lo + (ev ρ x + j)) = L.byteAt .nil 0 (lo + (ev ρ x + j)) := by
        simp only [Lay.byteAt_def, Lay.getCh]
        have hk' : t.get 0 (Nat.add (Nat.mul ((lo + (ev ρ x + j)) / 4) 8) 0) = none := hk
        rw [hk']; rfl
      rw [e, byteAt_nil]
      simp only [Lay.dflt, romS_ok hr (ev ρ x + j) (by omega)]
    have hm := R.byte 0 (lo + (ev ρ x + j)) (Nat.zero_le _) (by show lo + (ev ρ x + j) < L.hb; exact Nat.lt_of_lt_of_le (by omega) hhb)
    rw [hb] at hm
    simp only [bas, Nat.zero_add] at hm
    have he : ev ρ (.rd x (Nat.shiftRight v (Nat.mul 8 j))) = (m.byte (lo + ev ρ x + j)).toNat := by
      rw [show lo + ev ρ x + j = lo + (ev ρ x + j) by omega, hm]
      show (v >>> (8 * j)) >>> (8 * ev ρ x) % 256 = v >>> (8 * (ev ρ x + j)) % 256
      rw [← Nat.shiftRight_add, show 8 * j + 8 * ev ρ x = 8 * (ev ρ x + j) by omega]
    refine ⟨.cons (by rw [he]; exact UInt8.toNat_lt _) h1, ?_⟩
    show ev ρ _ + 256 * evs ρ _ = _
    rw [he, h2]; rfl

theorem tab_ok {L : Lay} {op : LoadOp} {t : Tr} {m : Mem} {a x : T} {off v : Nat} (P : Place ρ L m0) (R : MRel ρ L m0 t m)
    (ha : ev ρ a < 2 ^ 32) (hr : L.tabAt t a off (ldSize op) = some (x, v)) (ok : Value → FRes σ) (trap : FRes σ) :
    loadK op m ((BitVec.ofNat 32 (ev ρ a)).toNat + off) ok trap = ok ((ldVal op (fuse (Lay.tabB x v (ldSize op) 0))).con ρ) ∧
      (ldVal op (fuse (Lay.tabB x v (ldSize op) 0))).ok ρ := by
  unfold Lay.tabAt at hr
  cases ht : L.tab
  · rw [ht] at hr; cases hr
  rw [ht] at hr
  have hp := peel_ok ρ a ha
  generalize peel a = q at hr hp
  obtain ⟨y, k⟩ := q
  simp only [Bool.cond_true] at hr hp
  cases hc : (Nat.ble (Nat.add (Nat.add off k) (Nat.add (ub y) (ldSize op))) L.hb && clr (t.keys []) (Nat.add off k) (Nat.add (Nat.add off k) (Nat.add (ub y) (ldSize op))))
  · rw [hc] at hr; cases hr
  rw [hc] at hr
  simp only [Bool.cond_true] at hr
  split at hr
  · rename_i w hw
    cases hr
    simp only [Bool.and_eq_true] at hc
    have h1 : off + k + (ub x + ldSize op) ≤ L.hb := Nat.le_of_ble_eq_true hc.1
    have hu := ub_ok ρ x
    obtain ⟨hB, hv⟩ := tabB_ok (x := x) P R h1 hc.2 hw (ldSize op) 0 (by omega)
    have hfit : 0 + L.hb ≤ m.size := by have h := P.fit 0 (Nat.zero_le _); rw [← R.size] at h; exact h
    exact load_bytes ha (p := off + k + ev ρ x + 0) (by omega) (by omega) hB hv ok trap
  · cases hr

/-- as `tab_ok`, on the path where the index is at most the bound -/
theorem tabG_ok {L : Lay} {op : LoadOp} {t : Tr} {m : Mem} {a x : T} {off v b : Nat} (P : Place ρ L m0) (R : MRel ρ L m0 t m)
    (ha : ev ρ a < 2 ^ 32) (hr : L.tabG t a off (ldSize op) = some (x, v, b)) (hb : ev ρ (.r32 .leU x (.c b)) ≠ 0) (ok : Value → FRes σ) (trap : FRes σ) :
    loadK op m ((BitVec.ofNat 32 (ev ρ a)).toNat + off) ok trap = ok ((ldVal op (fuse (Lay.tabB x v (ldSize op) 0))).con ρ) ∧
      (ldVal op (fuse (Lay.tabB x v (ldSize op) 0))).ok ρ := by
  unfold Lay.tabG at hr
  cases ht : L.grd
  · rw [ht] at hr; cases hr
  rw [ht] at hr
  have hp : ev ρ a = (ev ρ (peelG a).1 + (peelG a).2) % 2 ^ 32 := by
    unfold peelG
    split
    · rename_i y k
      show (BitVec.ofNat 32 (ev ρ y) + BitVec.ofNat 32 k).toNat = (ev ρ y + k) % 2 ^ 32
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
    · exact (Nat.mod_eq_of_lt ha).symm
  generalize peelG a = q at hr hp
  obtain ⟨y, k⟩ := q
  simp only [Bool.cond_true] at hr hp
  generalize hl : romE L.rom (Nat.add off k) = len at hr
  cases hc : (Nat.ble (ldSize op) len && Nat.ble (wd y) 32 && Nat.ble (Nat.add (Nat.add off k) len) L.hb && Nat.blt (Nat.add (Nat.add off k) len) 4294967296 &&
      clr (t.keys []) (Nat.add off k) (Nat.add (Nat.add off k) len))
  · rw [hc] at hr; cases hr
  rw [hc] at hr
  simp only [Bool.cond_true] at hr
  split at hr
  · rename_i w hw
    cases hr
    simp only [Bool.and_eq_true] at hc
    have h0 : ldSize op ≤ len := Nat.le_of_ble_eq_true hc.1.1.1.1
    have h1 : off + k + len ≤ L.hb := Nat.le_of_ble_eq_true hc.1.1.2
    have h2 : off + k + len < 4294967296 := Nat.le_of_ble_eq_true hc.1.2
    have hx : ev ρ x < 2 ^ 32 := ev_lt_of_wd (Nat.le_of_ble_eq_true hc.1.1.1.2)
    have hs : 0 < ldSize op := by cases op <;> decide
    have hu : ev ρ x ≤ len - ldSize op := by
      apply Classical.byContradiction; intro hn
      apply hb
      show b2n (decide ((BitVec.ofNat 32 (ev ρ x)).toNat ≤ (BitVec.ofNat 32 (len - ldSize op)).toNat)) = 0
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt (by omega), decide_eq_false hn]; rfl
    obtain ⟨hB, hv⟩ := tabB_ok (x := x) P R h1 hc.2 hw (ldSize op) 0 (by omega)
    have hfit : 0 + L.hb ≤ m.size := by have h := P.fit 0 (Nat.zero_le _); rw [← R.size] at h; exact h
    exact load_bytes ha (p := off + k + ev ρ x + 0) (by omega) (by omega) hB hv ok trap
  · cases hr

theorem store_ok {L : Lay} {op : StoreOp} {t : Tr} {m : Mem} {x : SV} {l : List T} {a : T} {off sp o : Nat} (P : Place ρ L m0) (R : MRel ρ L m0 t m)
    (ha : ev ρ a < 2 ^ 32) (hx : x.ok ρ) (hl : stBytes op x = some l) (hr : resolve L a off l.length = some (sp, o))
    (ok : Mem → FRes σ) (trap inv : FRes σ) :
    ∃ m', storeK op m ((BitVec.ofNat 32 (ev ρ a)).toNat + off) (x.con ρ) ok trap inv = ok m' ∧ MRel ρ L m0 (L.wrN t sp l o) m' := by
  have main : ∀ (n : Nat) (y : T) (z : Nat), 0 < n → l = bys n y → z % 256 ^ n = ev ρ y % 256 ^ n →
      MRel ρ L m0 (L.wrN t sp l o) (m.writeN ((BitVec.ofNat 32 (ev ρ a)).toNat + off) n z) ∧
      (BitVec.ofNat 32 (ev ρ a)).toNat + off + n ≤ m.size := by
    intro n y z hn e hz
    have len : l.length = n := by rw [e, length_bys]
    rw [len] at hr
    obtain ⟨h1, h2, h3⟩ := resolve_ok P hn hr ha
    have hfit := P.fit sp h3
    rw [← R.size] at hfit
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, h1]
    refine ⟨?_, by omega⟩
    have := R.writeN P h3 (l := l) (off := o) (x := z) (by omega) (by rw [e]; exact bytes_bys ρ _ _) (by rw [len, e, evs_bys, hz])
    rwa [len] at this
  have e32 : ∀ y, ev ρ y < 2 ^ 32 → (BitVec.ofNat 32 (ev ρ y)).toNat = ev ρ y := fun y h => by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
  have e64 : ∀ y, ev ρ y < 2 ^ 64 → (BitVec.ofNat 64 (ev ρ y)).toNat = ev ρ y := fun y h => by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
  cases op <;> cases x <;> simp only [stBytes, Option.some.injEq, reduceCtorEq] at hl <;> rename_i y <;> simp only [SV.ok] at hx <;>
    simp only [storeK, SV.con]
  · obtain ⟨h1, h2⟩ := main 4 y (BitVec.ofNat 32 (ev ρ y)).toNat (by decide) hl.symm (by rw [e32 y hx])
    exact ⟨_, by rw [Mem.store32_eq_some h2]; rfl, h1⟩
  · obtain ⟨h1, h2⟩ := main 8 y (BitVec.ofNat 64 (ev ρ y)).toNat (by decide) hl.symm (by rw [e64 y hx])
    exact ⟨_, by rw [Mem.store64_eq_some h2]; rfl, h1⟩
  · obtain ⟨h1, h2⟩ := main 4 y (BitVec.ofNat 32 (ev ρ y)).toNat (by decide) hl.symm (by rw [e32 y hx])
    exact ⟨_, by rw [Mem.store32_eq_some h2]; rfl, h1⟩
  · obtain ⟨h1, h2⟩ := main 8 y (BitVec.ofNat 64 (ev ρ y)).toNat (by decide) hl.symm (by rw [e64 y hx])
    exact ⟨_, by rw [Mem.store64_eq_some h2]; rfl, h1⟩
  · obtain ⟨h1, h2⟩ := main 1 y ((BitVec.ofNat 32 (ev ρ y)).setWidth 8).toNat (by decide) hl.symm (by rw [BitVec.toNat_setWidth, e32 y hx]; omega)
    exact ⟨_, by rw [Mem.store8_eq_some h2]; rfl, h1⟩
  · obtain ⟨h1, h2⟩ := main 2 y ((BitVec.ofNat 32 (ev ρ y)).setWidth 16).toNat (by decide) hl.symm (by rw [BitVec.toNat_setWidth, e32 y hx]; omega)
    exact ⟨_, by rw [Mem.store16_eq_some h2]; rfl, h1⟩
  · obtain ⟨h1, h2⟩ := main 1 y ((BitVec.ofNat 64 (ev ρ y)).setWidth 8).toNat (by decide) hl.symm (by rw [BitVec.toNat_setWidth, e64 y hx]; omega)
    exact ⟨_, by rw [Mem.store8_eq_some h2]; rfl, h1⟩
  · obtain ⟨h1, h2⟩ := main 2 y ((BitVec.ofNat 64 (ev ρ y)).setWidth 16).toNat (by decide) hl.symm (by rw [BitVec.toNat_setWidth, e64 y hx]; omega)
    exact ⟨_, by rw [Mem.store16_eq_some h2]; rfl, h1⟩
  · obtain ⟨h1, h2⟩ := main 4 y ((BitVec.ofNat 64 (ev ρ y)).setWidth 32).toNat (by decide) hl.symm (by rw [BitVec.toNat_setWidth, e64 y hx]; omega)
    exact ⟨_, by rw [Mem.store32_eq_some h2]; rfl, h1⟩

theorem copy_ok {L : Lay} {t : Tr} {m : Mem} {a d : T} {n sp o sp' o' : Nat} (P : Place ρ L m0) (R : MRel ρ L m0 t m)
    (ha : ev ρ a < 2 ^ 32) (hd : ev ρ d < 2 ^ 32) (hn : 0 < n) (h1 : resolve L a 0 n = some (sp, o)) (h2 : resolve L d 0 n = some (sp', o')) :
    ∃ m', m.copy (ev ρ d) (ev ρ a) n = some m' ∧ MRel ρ L m0 (L.wrG t sp' (L.rdG t sp n o) o') m' := by
  obtain ⟨a1, a2, a3⟩ := resolve_ok P hn h1 ha
  obtain ⟨d1, d2, d3⟩ := resolve_ok P hn h2 hd
  have f1 := P.fit sp a3
  have f2 := P.fit sp' d3
  rw [← R.size] at f1 f2
  rw [Nat.add_zero] at a1 d1
  have hs : ev ρ a + n ≤ m.size := by omega
  have hd' : ev ρ d + n ≤ m.size := by omega
  refine ⟨_, Mem.copy_eq_some hs hd', ?_⟩
  have len := length_rdG L t sp n o
  refine R.write P d3 (l := L.rdG t sp n o) (by omega) (Mem.size_copied _ _ _ _ hs hd') rfl (fun i hi => ?_) (fun x hx => ?_)
    (fun sp'' off' h' => Lay.byteAt_wrG L (Nat.lt_of_le_of_lt d3 P.n) h' _ t _ off')
  · rw [len] at hi
    rw [Mem.byte_copied _ _ _ _ _ hs hd']
    have hc : ev ρ d ≤ bas ρ sp' + o' + i ∧ bas ρ sp' + o' + i < ev ρ d + n := by omega
    have g := getElem_rdG L t sp n o i hi
    have g2 := List.getElem?_eq_getElem (l := L.rdG t sp n o) (i := i) (by omega)
    rw [g2] at g
    rw [Option.some.inj g, ← R.byte sp (o+i) a3 (by omega), if_pos hc]
    congr 2; omega
  · rw [Mem.byte_copied _ _ _ _ _ hs hd', if_neg (by rw [len] at hx; omega)]

theorem fill_ok {L : Lay} {t : Tr} {m : Mem} {x d : T} {n sp o : Nat} (P : Place ρ L m0) (R : MRel ρ L m0 t m)
    (hx : ev ρ x < 2 ^ 32) (hd : ev ρ d < 2 ^ 32) (hn : 0 < n) (h1 : resolve L d 0 n = some (sp, o)) :
    ∃ m', m.fill (ev ρ d) (.ofNat 32 (ev ρ x)) n = some m' ∧ MRel ρ L m0 (L.wrG t sp (List.replicate n (mkBy 0 x)) o) m' := by
  obtain ⟨a1, a2, a3⟩ := resolve_ok P hn h1 hd
  have f1 := P.fit sp a3
  rw [← R.size] at f1
  rw [Nat.add_zero] at a1
  have hs : ev ρ d + n ≤ m.size := by omega
  refine ⟨_, Mem.fill_eq_some hs, ?_⟩
  have len : (List.replicate n (mkBy 0 x)).length = n := List.length_replicate ..
  refine R.write P a3 (l := List.replicate n (mkBy 0 x)) (by omega) (Mem.size_filled _ _ _ _) rfl (fun i hi => ?_) (fun y hy => ?_)
    (fun sp'' off' h' => Lay.byteAt_wrG L (Nat.lt_of_le_of_lt a3 P.n) h' _ t _ off')
  · rw [len] at hi
    rw [Mem.byte_filled _ _ _ _ _ hs, if_pos (by omega), List.getElem_replicate, ev_mkBy]
    simp only [UInt8.toNat_ofNat', BitVec.toNat_ofNat, Nat.pow_zero, Nat.div_one]
    rw [Nat.mod_eq_of_lt hx]; omega
  · rw [Mem.byte_filled _ _ _ _ _ hs, if_neg (by rw [len] at hy; omega)]

/-! ### one plain instruction -/

theorem unop_ok {l op a} (h : ev ρ a < M l) : ev ρ (mkUn l op a) < M l := by
  rw [ev_mkUn]; cases l <;> exact BitVec.isLt _

/-- what the executor assumes about the environment of a body -/
structure EnvOk (C : Cfg) (env : Env σ) (F : Nat) : Prop where
  m : env.module = C.m
  F : env.fuel = F
  ind : env.host.indirect = none

theorem sbrt_ok {i : T} {d : Nat} {s : S} {k : Nat → S → Tree α} {P : FRes σ → α → Prop} {f : Nat → FRes σ}
    (hi : ev ρ i < 2 ^ 32) (h : ∀ l d, Sat ρ (k l ⟨s.stk, s.loc, s.glo, s.mem, d⟩) (P (f l))) :
    ∀ ls j dc, j + ls.length < 2 ^ 32 → Sat ρ (sbrt C i d ⟨s.stk, s.loc, s.glo, s.mem, dc⟩ k ls j) (P (brTableK (.ofNat 32 (ev ρ i)) d f ls j))
  | [], j, dc, _ => h d dc
  | l :: ls, j, dc, hj => by
    simp only [List.length_cons] at hj
    have hjj : j < 2 ^ 32 := by omega
    have e : ev ρ (mkRel false .eq i (.c j)) = b2n (decide (ev ρ i = j)) := by
      rw [ev_mkRel (l := false) (b := .c j) hi hjj, (srel_u (l := false) (y := ev ρ (.c j)) hi hjj).1 rfl]; rfl
    have ix : I32.isIdx (.ofNat 32 (ev ρ i)) j = decide (ev ρ i = j) := by
      rw [I32.isIdx_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi]; rfl
    simp only [sbrt, brTableK, ix]
    refine branch_ok (fun h1 d' => ?_) (fun h1 d' => ?_)
    · rw [e] at h1
      cases hd : decide (ev ρ i = j)
      · simp [hd, b2n] at h1
      · exact h l d'
    · rw [e] at h1
      cases hd : decide (ev ρ i = j)
      · exact sbrt_ok hi h ls (j+1) d' (by omega)
      · simp [hd, b2n] at h1

/-- the return of a call -/
theorem call_ok {call : Nat → List SV → List SV → Tr → Dec → CK α → Tree α} {env : Env σ} {F : Nat} (E : EnvOk C env F)
    (hc : CR ρ C m0 w call env.call) {Φ : FRes σ → α → Prop} {K : SR → Tree α} {k : Res σ → FRes σ} (hK : KR ρ C m0 w Φ K k)
    {f : Nat} (hf : Nat.blt f C.m.nImportedFuncs = false) {ft : FuncType} {stk loc glo : List SV} {t : Tr} {dec : Dec} {m : Mem}
    (h1 : Ok ρ stk) (h2 : Ok ρ loc) (h3 : Ok ρ glo) (R : MRel ρ C.L m0 t m) :
    Sat ρ (call f ((stk.take ft.params.length).reverse) glo t dec fun rs glo mem dec =>
          bif tyOK ft.results rs && tyOK C.m.globalTypes glo then
            K (.ok ⟨rs.reverse ++ stk.drop ft.params.length, loc, glo, mem, dec⟩)
          else .bad 5 (c 0))
      (Φ (callRetK ft.results env.module.globalTypes
        (callFn env f (((con ρ stk).take ft.params.length).reverse) ⟨m, con ρ glo, w⟩)
        (fun rs m gs w => k (.ok ⟨(encodeTuple ft.results rs).reverse ++ (con ρ stk).drop ft.params.length,
                                  con ρ loc, ⟨m, encodeTuple env.module.globalTypes gs, w⟩⟩))
        (fun st => k (.trap st)) (fun x st => k (.exit x st)) (k .oof) (k .invalid) (k .unsupported))) := by
  have hf' : ¬ f < C.m.nImportedFuncs := fun h => by
    have : Nat.blt f C.m.nImportedFuncs = true := Nat.ble_eq_true_of_le h
    rw [hf] at this; cases this
  rw [callFn, E.m, if_neg hf', ← con_take, ← con_rev]
  refine hc f _ glo t dec m (fun r => Φ (callRetK ft.results C.m.globalTypes r _ _ _ _ _ _)) _ (h1.take _).rev h3 R ?_
  intro rs glo' mem' dec' m' o1 o2 R'
  cases ht : (tyOK ft.results rs && tyOK C.m.globalTypes glo')
  · trivial
  · simp only [Bool.and_eq_true] at ht
    obtain ⟨p, p1, p2⟩ := tyOK_ok ρ _ _ ht.1
    obtain ⟨q, q1, q2⟩ := tyOK_ok ρ _ _ ht.2
    simp only [Bool.cond_true, callRetK, p1, q1, p2, q2]
    rw [← con_rev, ← con_drop, ← con_app]
    exact hK _ _ (.ok (s := ⟨rs.reverse ++ stk.drop ft.params.length, loc, glo', mem', dec'⟩) (m := m')
      ⟨o1.rev.app (h1.drop _), h2, o2, R'⟩)

theorem splain_ok (P : Place ρ C.L m0) {call : Nat → List SV → List SV → Tr → Dec → CK α → Tree α} {env : Env σ} {F : Nat}
    (E : EnvOk C env F) (hc : CR ρ C m0 w call env.call) {Φ : FRes σ → α → Prop} {K : SR → Tree α} {k : Res σ → FRes σ}
    (hK : KR ρ C m0 w Φ K k) (i : Instr) (s : S) (m : Mem) (G : Good ρ C m0 s m) :
    Sat ρ (splain i C call s K) (Φ (plainStep i env (cfg ρ w s m) k)) := by
  obtain ⟨stk, loc, glo, t, dec⟩ := s
  obtain ⟨g1, g2, g3, g4⟩ := G
  simp only at g1 g2 g3 g4
  have fin : ∀ {stk loc glo t dec m}, Ok ρ stk → Ok ρ loc → Ok ρ glo → MRel ρ C.L m0 t m →
      Sat ρ (K (.ok ⟨stk, loc, glo, t, dec⟩)) (Φ (k (.ok (cfg ρ w ⟨stk, loc, glo, t, dec⟩ m)))) :=
    fun a b c d => hK _ _ (.ok ⟨a, b, c, d⟩)
  cases i with
  | nop => exact fin g1 g2 g3 g4
  | br l => exact hK _ _ (.br ⟨g1, g2, g3, g4⟩)
  | ret => exact hK _ _ (.ret ⟨g1, g2, g3, g4⟩)
  | brIf l =>
    rcases stk with _ | ⟨(q | q | q | q), stk⟩ <;> try trivial
    have hq : ev ρ q < 2 ^ 32 := g1.hd
    simp only [splain, plainStep, cfg, con, List.map_cons, SV.con, isZero_con hq]
    refine branch_ok (fun h d => ?_) (fun h d => ?_)
    · rw [decide_eq_false h]; exact hK _ _ (.br (s := ⟨stk, loc, glo, t, d⟩) ⟨g1.tl, g2, g3, g4⟩)
    · rw [decide_eq_true h]; exact fin g1.tl g2 g3 g4
  | brTable ls d =>
    rcases stk with _ | ⟨(q | q | q | q), stk⟩ <;> try trivial
    have hq : ev ρ q < 2 ^ 32 := g1.hd
    simp only [splain, plainStep, cfg, con, List.map_cons, SV.con]
    cases hl : Nat.blt ls.length 0x100000000
    · trivial
    · exact sbrt_ok (s := ⟨stk, loc, glo, t, dec⟩) hq (fun l d => hK _ _ (.br (s := ⟨stk, loc, glo, t, d⟩) ⟨g1.tl, g2, g3, g4⟩))
        ls 0 dec (by have : ls.length + 1 ≤ 0x100000000 := Nat.le_of_ble_eq_true hl; omega)
  | call f =>
    simp only [splain, plainStep, E.m]
    cases hft : C.m.funcType f with
    | none => trivial
    | some ft =>
      simp only []
      cases hi : Nat.blt f C.m.nImportedFuncs
      · rw [← E.m]; have := call_ok E hc hK hi (ft := ft) (dec := dec) g1 g2 g3 g4; rw [E.m] at this ⊢; exact this
      · trivial
  | callIndirect ty tb =>
    simp only [splain, plainStep, E.m]
    cases hft : C.m.types[ty]? with
    | none => rcases stk with _ | ⟨(q | q | q | q), stk⟩ <;> trivial
    | some ft =>
      rcases stk with _ | ⟨(q | q | q | q), stk⟩ <;> try trivial
      cases q <;> try trivial
      rename_i i
      have hi : i < 2 ^ 32 := g1.hd
      simp only [cfg, con, List.map_cons, SV.con]
      cases tb with
      | succ _ => trivial
      | zero =>
        cases hs : C.m.staticTable with
        | false => trivial
        | true =>
          cases ht : tableLookupImpl C.m.elems i with
          | none => trivial
          | some f =>
            simp only []
            cases hcc : (decide (C.m.funcType f = some ft) && !Nat.blt f C.m.nImportedFuncs) with
            | false => trivial
            | true =>
              simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_eq_eq_not, Bool.not_true] at hcc
              have e : callIndirectFn env 0 ft (.ofNat 32 i) (((con ρ stk).take ft.params.length).reverse) ⟨m, con ρ glo, w⟩ =
                  callFn env f (((con ρ stk).take ft.params.length).reverse) ⟨m, con ρ glo, w⟩ := by
                simp only [callIndirectFn, E.ind, E.m, hs, tableLookup_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi, ht, hcc.1,
                  ne_eq, not_true_eq_false, Bool.true_eq_false, or_self, if_false, if_true]
              have := call_ok E hc hK hcc.2 (ft := ft) (dec := dec) g1.tl g2 g3 g4
              rw [← e, E.m] at this
              rw [Bool.cond_true, E.m]; exact this
  | drop =>
    rcases stk with _ | ⟨x, stk⟩ <;> try trivial
    exact fin g1.tl g2 g3 g4
  | select _ =>
    rcases stk with _ | ⟨(q | q | q | q), _ | ⟨(b | b | b | b), _ | ⟨(a | a | a | a), stk⟩⟩⟩ <;> try trivial
    all_goals
      have hq : ev ρ q < 2 ^ 32 := g1.hd
      have hb := g1.tl.hd
      have ha := g1.tl.tl.hd
      have hs := g1.tl.tl.tl
      simp only [splain, plainStep, cfg, con, List.map_cons, SV.con, selectV, isZero_con hq]
      cases C.sel
      · rw [Bool.cond_false]
        refine branch_ok (fun h d => ?_) (fun h d => ?_)
        · rw [decide_eq_false h]; exact fin (.cons ha hs) g2 g3 g4
        · rw [decide_eq_true h]; exact fin (.cons hb hs) g2 g3 g4
      · by_cases h : ev ρ q = 0
        · have e : ev ρ (mkIte q a b) = ev ρ b := by rw [ev_mkIte, if_pos h]
          rw [decide_eq_true h, Bool.cond_true, Bool.cond_true, ← e]
          exact fin (.cons (by simp only [SV.ok, e]; exact hb) hs) g2 g3 g4
        · have e : ev ρ (mkIte q a b) = ev ρ a := by rw [ev_mkIte, if_neg h]
          rw [decide_eq_false h, Bool.cond_true, Bool.cond_false, ← e]
          exact fin (.cons (by simp only [SV.ok, e]; exact ha) hs) g2 g3 g4
  | localGet i =>
    simp only [splain, plainStep, cfg]
    have e : (con ρ loc)[i]? = (loc[i]?).map (SV.con ρ) := by simp only [con, List.getElem?_map]
    cases h : loc[i]? with
    | none => trivial
    | some x => rw [e, h]; exact fin (.cons (g2.get h) g1) g2 g3 g4
  | localSet i =>
    rcases stk with _ | ⟨x, stk⟩ <;> try trivial
    simp only [splain, plainStep, cfg, con, List.map_cons]
    have := fin (dec := dec) g1.tl (g2.set g1.hd i) g3 g4
    simp only [cfg, con_set] at this; exact this
  | localTee i =>
    rcases stk with _ | ⟨x, stk⟩ <;> try trivial
    simp only [splain, plainStep, cfg, con, List.map_cons]
    have := fin (dec := dec) g1 (g2.set g1.hd i) g3 g4
    simp only [cfg, con_set] at this; exact this
  | globalGet i =>
    simp only [splain, plainStep, cfg]
    have e : (con ρ glo)[i]? = (glo[i]?).map (SV.con ρ) := by simp only [con, List.getElem?_map]
    cases h : glo[i]? with
    | none => trivial
    | some x => rw [e, h]; exact fin (.cons (g3.get h) g1) g2 g3 g4
  | globalSet i =>
    rcases stk with _ | ⟨x, stk⟩ <;> try trivial
    simp only [splain, plainStep, cfg, con, List.map_cons]
    have := fin (dec := dec) g1.tl g2 (g3.set g1.hd i) g4
    simp only [cfg, con_set] at this; exact this
  | load op al off =>
    rcases stk with _ | ⟨(a | a | a | a), stk⟩ <;> try trivial
    have ha : ev ρ a < 2 ^ 32 := g1.hd
    simp only [splain, plainStep, cfg, con, List.map_cons, SV.con]
    cases hr : resolve C.L a off (ldSize op) with
    | none =>
      simp only []
      cases ht : C.L.tabAt t a off (ldSize op) with
      | none =>
        simp only []
        cases hg : C.L.tabG t a off (ldSize op) with
        | none => trivial
        | some p =>
          obtain ⟨x, v, b⟩ := p
          refine ⟨fun hb => ?_, fun _ => trivial⟩
          obtain ⟨h1, h2⟩ := tabG_ok P g4 ha hg hb (fun v => k (.ok ⟨v :: con ρ stk, con ρ loc, ⟨m, con ρ glo, w⟩⟩)) (k (.trap ⟨m, con ρ glo, w⟩))
          refine Eq.mpr (congrArg (fun z => Sat ρ _ (Φ z)) h1) ?_
          exact fin (.cons h2 g1.tl) g2 g3 g4
      | some p =>
        obtain ⟨x, v⟩ := p
        obtain ⟨h1, h2⟩ := tab_ok P g4 ha ht (fun v => k (.ok ⟨v :: con ρ stk, con ρ loc, ⟨m, con ρ glo, w⟩⟩)) (k (.trap ⟨m, con ρ glo, w⟩))
        refine Eq.mpr (congrArg (fun z => Sat ρ _ (Φ z)) h1) ?_
        exact fin (.cons h2 g1.tl) g2 g3 g4
    | some p =>
      obtain ⟨sp, o⟩ := p
      obtain ⟨h1, h2⟩ := load_ok P g4 ha hr (fun v => k (.ok ⟨v :: con ρ stk, con ρ loc, ⟨m, con ρ glo, w⟩⟩)) (k (.trap ⟨m, con ρ glo, w⟩))
      refine Eq.mpr (congrArg (fun z => Sat ρ _ (Φ z)) h1) ?_
      exact fin (.cons h2 g1.tl) g2 g3 g4
  | store op al off =>
    rcases stk with _ | ⟨x, _ | ⟨(a | a | a | a), stk⟩⟩ <;> try trivial
    all_goals first | (cases x <;> trivial; done) | skip
    have ha : ev ρ a < 2 ^ 32 := g1.tl.hd
    simp only [splain, plainStep, cfg, con, List.map_cons]
    cases hl : stBytes op x with
    | none => trivial
    | some l =>
      simp only []
      cases hr : resolve C.L a off l.length with
      | none => trivial
      | some p =>
        obtain ⟨sp, o⟩ := p
        obtain ⟨m', h1, h2⟩ := store_ok P g4 ha g1.hd hl hr (fun m => k (.ok ⟨con ρ stk, con ρ loc, ⟨m, con ρ glo, w⟩⟩)) (k (.trap ⟨m, con ρ glo, w⟩)) (k .invalid)
        refine Eq.mpr (congrArg (fun z => Sat ρ _ (Φ z)) h1) ?_
        exact fin g1.tl.tl g2 g3 h2
  | memoryCopy =>
    rcases stk with _ | ⟨(n | n | n | n), _ | ⟨(a | a | a | a), _ | ⟨(d | d | d | d), stk⟩⟩⟩ <;> try trivial
    cases n <;> try trivial
    rename_i n
    cases n with
    | zero => trivial
    | succ n =>
      have hn : n + 1 < 2 ^ 32 := g1.hd
      have ha : ev ρ a < 2 ^ 32 := g1.tl.hd
      have hd : ev ρ d < 2 ^ 32 := g1.tl.tl.hd
      simp only [splain, plainStep, cfg, con, List.map_cons, SV.con]
      cases hr : resolve C.L a 0 (n+1) with
      | none => trivial
      | some p =>
        cases hr' : resolve C.L d 0 (n+1) with
        | none => trivial
        | some q =>
          obtain ⟨m', h1, h2⟩ := copy_ok P g4 ha hd (Nat.succ_pos n) hr hr'
          have e : ∀ x, x < 2 ^ 32 → (BitVec.ofNat 32 x).toNat = x := fun x h => by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
          rw [e _ hd, e _ ha, show (BitVec.ofNat 32 (ev ρ (T.c (n+1)))).toNat = n+1 from e _ hn, h1]
          exact fin g1.tl.tl.tl g2 g3 h2
  | memoryFill =>
    rcases stk with _ | ⟨(n | n | n | n), _ | ⟨(a | a | a | a), _ | ⟨(d | d | d | d), stk⟩⟩⟩ <;> try trivial
    cases n <;> try trivial
    rename_i n
    cases n with
    | zero => trivial
    | succ n =>
      have hn : n + 1 < 2 ^ 32 := g1.hd
      have ha : ev ρ a < 2 ^ 32 := g1.tl.hd
      have hd : ev ρ d < 2 ^ 32 := g1.tl.tl.hd
      simp only [splain, plainStep, cfg, con, List.map_cons, SV.con]
      cases hr : resolve C.L d 0 (n+1) with
      | none => trivial
      | some p =>
        obtain ⟨m', h1, h2⟩ := fill_ok P g4 ha hd (Nat.succ_pos n) hr
        have e : ∀ x, x < 2 ^ 32 → (BitVec.ofNat 32 x).toNat = x := fun x h => by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
        rw [e _ hd, show (BitVec.ofNat 32 (ev ρ (T.c (n+1)))).toNat = n+1 from e _ hn, h1]
        exact fin g1.tl.tl.tl g2 g3 h2
  | i32Const n =>
    have := fin (dec := dec) (.cons (x := .i32 (.c n.toNat)) (BitVec.isLt n) g1) g2 g3 g4
    simp only [cfg, con, List.map_cons, SV.con, ev, ofNat_self] at this; exact this
  | i64Const n =>
    have := fin (dec := dec) (.cons (x := .i64 (.c n.toNat)) (BitVec.isLt n) g1) g2 g3 g4
    simp only [cfg, con, List.map_cons, SV.con, ev, ofNat_self] at this; exact this
  | f32Const n =>
    have := fin (dec := dec) (.cons (x := .f32 (.c n.toNat)) (BitVec.isLt n) g1) g2 g3 g4
    simp only [cfg, con, List.map_cons, SV.con, ev, ofNat_self] at this; exact this
  | f64Const n =>
    have := fin (dec := dec) (.cons (x := .f64 (.c n.toNat)) (BitVec.isLt n) g1) g2 g3 g4
    simp only [cfg, con, List.map_cons, SV.con, ev, ofNat_self] at this; exact this
  | iunop wd op =>
    cases wd <;> rcases stk with _ | ⟨(a | a | a | a), stk⟩ <;> try trivial
    · have ha : ev ρ a < 2 ^ 32 := g1.hd
      have := fin (dec := dec) (.cons (x := .i32 (mkUn false op a)) (unop_ok (l := false) ha) g1.tl) g2 g3 g4
      simp only [cfg, con, List.map_cons, SV.con, ev_mkUn, semu, ofNat_self] at this; exact this
    · have ha : ev ρ a < 2 ^ 64 := g1.hd
      have := fin (dec := dec) (.cons (x := .i64 (mkUn true op a)) (unop_ok (l := true) ha) g1.tl) g2 g3 g4
      simp only [cfg, con, List.map_cons, SV.con, ev_mkUn, semu, ofNat_self] at this; exact this
  | ibinop wd op =>
    cases wd <;> rcases stk with _ | ⟨(b | b | b | b), _ | ⟨(a | a | a | a), stk⟩⟩ <;> try trivial
    · exact sbin32_ok (s := ⟨stk, loc, glo, t, dec⟩) (P := Φ) (k := fun s x => K (.ok ⟨.i32 x :: s.stk, s.loc, s.glo, s.mem, s.dec⟩)) (ok := fun r => k (.ok ⟨.i32 r :: con ρ stk, con ρ loc, ⟨m, con ρ glo, w⟩⟩))
        g1.tl.hd g1.hd fun d x hx => fin (.cons (x := .i32 x) hx g1.tl.tl) g2 g3 g4
    · exact sbin64_ok (s := ⟨stk, loc, glo, t, dec⟩) (P := Φ) (k := fun s x => K (.ok ⟨.i64 x :: s.stk, s.loc, s.glo, s.mem, s.dec⟩)) (ok := fun r => k (.ok ⟨.i64 r :: con ρ stk, con ρ loc, ⟨m, con ρ glo, w⟩⟩))
        g1.tl.hd g1.hd fun d x hx => fin (.cons (x := .i64 x) hx g1.tl.tl) g2 g3 g4
  | ieqz wd =>
    cases wd <;> rcases stk with _ | ⟨(a | a | a | a), stk⟩ <;> try trivial
    · have ha : ev ρ a < 2 ^ 32 := g1.hd
      have := fin (dec := dec) (.cons (x := .i32 (mkRel false .eq a (.c 0))) (rel_lt (l := false) (b := .c 0) ha (by simp only [ev]; decide)) g1.tl) g2 g3 g4
      simp only [cfg, con, List.map_cons, SV.con] at this
      rw [rel32_ok (b := .c 0) ha (by simp only [ev]; decide)] at this; exact this
    · have ha : ev ρ a < 2 ^ 64 := g1.hd
      have := fin (dec := dec) (.cons (x := .i32 (mkRel true .eq a (.c 0))) (rel_lt (l := true) (b := .c 0) ha (by simp only [ev]; decide)) g1.tl) g2 g3 g4
      simp only [cfg, con, List.map_cons, SV.con] at this
      rw [rel64_ok (b := .c 0) ha (by simp only [ev]; decide)] at this; exact this
  | irelop wd op =>
    cases wd <;> rcases stk with _ | ⟨(b | b | b | b), _ | ⟨(a | a | a | a), stk⟩⟩ <;> try trivial
    · have hb : ev ρ b < 2 ^ 32 := g1.hd
      have ha : ev ρ a < 2 ^ 32 := g1.tl.hd
      have := fin (dec := dec) (.cons (x := .i32 (mkRel false op a b)) (rel_lt (l := false) ha hb) g1.tl.tl) g2 g3 g4
      simp only [cfg, con, List.map_cons, SV.con] at this
      rw [rel32_ok ha hb] at this; exact this
    · have hb : ev ρ b < 2 ^ 64 := g1.hd
      have ha : ev ρ a < 2 ^ 64 := g1.tl.hd
      have := fin (dec := dec) (.cons (x := .i32 (mkRel true op a b)) (rel_lt (l := true) ha hb) g1.tl.tl) g2 g3 g4
      simp only [cfg, con, List.map_cons, SV.con] at this
      rw [rel64_ok ha hb] at this; exact this
  | cvt op =>
    cases op <;> try trivial
    · rcases stk with _ | ⟨(a | a | a | a), stk⟩ <;> try trivial
      have ha : ev ρ a < 2 ^ 64 := g1.hd
      have := fin (dec := dec) (.cons (x := .i32 (mkTr a)) (by simp only [SV.ok, ev_mkTr]; exact Nat.mod_lt _ (by decide)) g1.tl) g2 g3 g4
      simp only [cfg, con, List.map_cons, SV.con] at this
      have e : BitVec.ofNat 32 (ev ρ (mkTr a)) = (BitVec.ofNat 64 (ev ρ a)).setWidth 32 := by
        apply BitVec.eq_of_toNat_eq
        rw [ev_mkTr]; simp only [BitVec.toNat_ofNat, BitVec.toNat_setWidth, Nat.mod_eq_of_lt ha, Nat.mod_mod]
      rw [e] at this; exact this
    · rcases stk with _ | ⟨(a | a | a | a), stk⟩ <;> try trivial
      have ha : ev ρ a < 2 ^ 32 := g1.hd
      have := fin (dec := dec) (.cons (x := .i64 (mkSx 32 64 a)) (by simp only [SV.ok, ev_mkSx]; exact BitVec.isLt _) g1.tl) g2 g3 g4
      simp only [cfg, con, List.map_cons, SV.con, ofNat_mkSx] at this
      exact this
    · rcases stk with _ | ⟨(a | a | a | a), stk⟩ <;> try trivial
      have ha : ev ρ a < 2 ^ 32 := g1.hd
      have := fin (dec := dec) (.cons (x := .i64 a) (by simp only [SV.ok]; omega) g1.tl) g2 g3 g4
      simp only [cfg, con, List.map_cons, SV.con] at this
      rw [← sx_ofNat ha (by decide)] at this; exact this
  | _ => trivial

end Wasm2Lean.Contract
