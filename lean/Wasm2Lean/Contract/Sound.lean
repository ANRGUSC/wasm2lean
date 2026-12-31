/-
  Wasm2Lean.Contract.Sound — the symbolic executor describes every run of the reference
  semantics: under an assignment `ρ` of the inputs, the leaf of the tree that the conditions
  select is the final state of `invoke`.
-/
import Wasm2Lean.Contract.Exec
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace Wasm2Lean.Contract
open T

/-- the satisfied leaf fulfils `P` (a leaf without a state says nothing) -/
def Sat {α : Type} (ρ : Nat → Nat) : Tree α → (α → Prop) → Prop
  | .done a, P => P a
  | .bad _ _, _ => True
  | .dead, _ => True
  | .br t l r, P => (ev ρ t ≠ 0 → Sat ρ l P) ∧ (ev ρ t = 0 → Sat ρ r P)

/-! ### memory -/

/-- where a space begins -/
def bas (ρ : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => ρ (pvar k)

/-- The assignment, the layout and the initial memory fit together. -/
structure Place (ρ : Nat → Nat) (L : Lay) (m0 : Mem) : Prop where
  n : L.lens.length < 8
  lt : ∀ k, k ≤ L.lens.length → bas ρ k < 2 ^ 32
  fit : ∀ sp, sp ≤ L.lens.length → bas ρ sp + L.len sp ≤ m0.size
  sz : m0.size ≤ 2 ^ 32
  inj : ∀ sp sp' off off', sp ≤ L.lens.length → sp' ≤ L.lens.length → off < L.len sp → off' < L.len sp' →
    bas ρ sp + off = bas ρ sp' + off' → sp = sp' ∧ off = off'
  ini : ∀ sp off, sp ≤ L.lens.length → off < L.len sp → ev ρ (L.dflt sp off) = (m0.byte (bas ρ sp + off)).toNat

structure MRel (ρ : Nat → Nat) (L : Lay) (m0 : Mem) (t : Tr) (m : Mem) : Prop where
  size : m.size = m0.size
  pages : m.maxPages = m0.maxPages
  byte : ∀ sp off, sp ≤ L.lens.length → off < L.len sp → (m.byte (bas ρ sp + off)).toNat = ev ρ (L.byteAt t sp off)
  out : ∀ a, (∀ sp off, sp ≤ L.lens.length → off < L.len sp → a ≠ bas ρ sp + off) → m.byte a = m0.byte a

theorem byteAt_nil (L : Lay) (sp off : Nat) : L.byteAt .nil sp off = L.dflt sp off := by
  rw [Lay.byteAt_def]
  show (Ch.mk (L.dflt sp (off/4*4)) (L.dflt sp (off/4*4+1)) (L.dflt sp (off/4*4+2)) (L.dflt sp (off/4*4+3))).nth (off%4) = _
  rcases (show off % 4 = 0 ∨ off % 4 = 1 ∨ off % 4 = 2 ∨ off % 4 = 3 by omega) with h | h | h | h <;> rw [h]
  · show L.dflt sp (off/4*4) = _; congr 1; omega
  · show L.dflt sp (off/4*4+1) = _; congr 1; omega
  · show L.dflt sp (off/4*4+2) = _; congr 1; omega
  · show L.dflt sp (off/4*4+3) = _; congr 1; omega

theorem MRel.nil {ρ L m0} (P : Place ρ L m0) : MRel ρ L m0 .nil m0 :=
  ⟨rfl, rfl, fun sp off h h' => by rw [byteAt_nil, P.ini sp off h h'], fun _ _ => rfl⟩

theorem byteAt_lt {ρ L m0 t m} (M : MRel ρ L m0 t m) {sp off} (h : sp ≤ L.lens.length) (h' : off < L.len sp) :
    ev ρ (L.byteAt t sp off) < 256 := by
  rw [← M.byte sp off h h']; exact UInt8.toNat_lt _

theorem rdG_ok {ρ L m0 t m} (M : MRel ρ L m0 t m) {sp} (h : sp ≤ L.lens.length) :
    ∀ n off, off + n ≤ L.len sp → Bytes ρ (L.rdG t sp n off) ∧ evs ρ (L.rdG t sp n off) = m.readN (bas ρ sp + off) n
  | 0, _, _ => ⟨.nil, rfl⟩
  | n+1, off, hb => by
    obtain ⟨h1, h2⟩ := rdG_ok M h n (off+1) (by omega)
    refine ⟨.cons (byteAt_lt M h (by omega)) h1, ?_⟩
    show ev ρ (L.byteAt t sp off) + 256 * evs ρ (L.rdG t sp n (off+1)) = _
    rw [h2, ← M.byte sp off h (by omega)]; rfl

theorem length_rdG (L : Lay) (t : Tr) (sp : Nat) : ∀ n off, (L.rdG t sp n off).length = n
  | 0, _ => rfl
  | n+1, off => by simp only [Lay.rdG, List.length_cons, length_rdG L t sp n]
theorem getElem_rdG (L : Lay) (t : Tr) (sp : Nat) : ∀ n off i, i < n → (L.rdG t sp n off)[i]? = some (L.byteAt t sp (off + i))
  | 0, _, _, h => by omega
  | n+1, off, 0, _ => rfl
  | n+1, off, i+1, h => by
    show (L.rdG t sp n (off+1))[i]? = _
    rw [getElem_rdG L t sp n (off+1) i (by omega)]; congr 2; omega

theorem evs_get {ρ : Nat → Nat} : ∀ {l : List T} (i : Nat) (h : i < l.length), Bytes ρ l → evs ρ l / 256 ^ i % 256 = ev ρ l[i]
  | [], _, h, _ => by simp at h
  | b :: r, 0, _, hb => by
    have := hb b (List.mem_cons_self ..)
    simp only [evs, Nat.pow_zero, Nat.div_one, List.getElem_cons_zero]; omega
  | b :: r, i+1, h, hb => by
    have h1 := hb b (List.mem_cons_self ..)
    have := evs_get (l := r) i (by simpa using h) fun z hz => hb z (List.mem_cons_of_mem _ hz)
    simp only [evs, List.getElem_cons_succ]
    rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul, show (ev ρ b + 256 * evs ρ r) / 256 = evs ρ r by omega, this]

/-- a write described byte by byte -/
theorem MRel.write {ρ L m0 t m} (P : Place ρ L m0) (M : MRel ρ L m0 t m) {sp off} (h : sp ≤ L.lens.length)
    {l : List T} {t' : Tr} {m' : Mem} (hl : off + l.length ≤ L.len sp)
    (hs : m'.size = m.size) (hp : m'.maxPages = m.maxPages)
    (hin : ∀ i (hi : i < l.length), (m'.byte (bas ρ sp + off + i)).toNat = ev ρ l[i])
    (hout : ∀ a, (a < bas ρ sp + off ∨ bas ρ sp + off + l.length ≤ a) → m'.byte a = m.byte a)
    (ht : ∀ sp' off', sp' < 8 → L.byteAt t' sp' off' =
      if sp' = sp ∧ off ≤ off' then (l[off' - off]?).getD (L.byteAt t sp' off') else L.byteAt t sp' off') :
    MRel ρ L m0 t' m' := by
  refine ⟨hs.trans M.size, hp.trans M.pages, fun sp' off' h1 h2 => ?_, fun a ha => ?_⟩
  · rw [ht sp' off' (Nat.lt_of_le_of_lt h1 P.n)]
    by_cases e : sp' = sp ∧ off ≤ off'
    · rw [if_pos e]
      obtain ⟨rfl, e⟩ := e
      by_cases e2 : off' - off < l.length
      · rw [List.getElem?_eq_getElem e2]
        have := hin (off' - off) e2
        rw [show bas ρ sp' + off + (off' - off) = bas ρ sp' + off' by omega] at this
        rw [this]; rfl
      · rw [List.getElem?_eq_none (by omega), Option.getD_none, hout _ (Or.inr (by omega))]
        exact M.byte sp' off' h1 h2
    · rw [if_neg e, hout, M.byte sp' off' h1 h2]
      by_cases e3 : sp' = sp
      · subst e3; exact Or.inl (by simp only [true_and] at e; omega)
      · refine Decidable.byContradiction fun hc => e3 ?_
        have hc : bas ρ sp + off ≤ bas ρ sp' + off' ∧ bas ρ sp' + off' < bas ρ sp + off + l.length := by omega
        exact (P.inj sp' sp off' (bas ρ sp' + off' - bas ρ sp) h1 h h2 (by omega) (by omega)).1
  · rw [hout, M.out a ha]
    refine Decidable.byContradiction fun hc => ?_
    exact ha sp (a - bas ρ sp) h (by omega) (by omega)

theorem MRel.writeN {ρ L m0 t m} (P : Place ρ L m0) (M : MRel ρ L m0 t m) {sp off} (h : sp ≤ L.lens.length)
    {l : List T} (hl : off + l.length ≤ L.len sp) (hB : Bytes ρ l) {x : Nat} (hx : x % 256 ^ l.length = evs ρ l) :
    MRel ρ L m0 (L.wrN t sp l off) (m.writeN (bas ρ sp + off) l.length x) := by
  have hfit : bas ρ sp + off + l.length ≤ m.size := by have := P.fit sp h; rw [M.size]; omega
  refine M.write P h hl (Mem.size_writeN _ _ _ _) rfl (fun i hi => ?_) (fun a ha => Mem.byte_writeN_of_disjoint _ _ _ _ _ ha)
    (fun sp' off' h' => Lay.byteAt_wrN L (Nat.lt_of_le_of_lt h P.n) h' l t off off')
  rw [Mem.byte_writeN_in _ _ _ _ _ hfit hi, ← evs_get i hi hB, ← hx]
  have h1 : x % 256 ^ l.length / 256 ^ i % 256 = x / 256 ^ i % 256 := by
    have : 256 ^ l.length = 256 ^ i * (256 * 256 ^ (l.length - i - 1)) := by
      rw [← Nat.pow_succ', ← Nat.pow_add]; congr 1; omega
    rw [this, Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod]
  rw [h1]
  simp only [UInt8.toNat_ofNat']; omega

theorem resolve_ok {ρ L m0} (P : Place ρ L m0) {a : T} {off n sp o : Nat} (hn : 0 < n)
    (h : resolve L a off n = some (sp, o)) (ha : ev ρ a < 2 ^ 32) :
    ev ρ a + off = bas ρ sp + o ∧ o + n ≤ L.len sp ∧ sp ≤ L.lens.length := by
  unfold resolve at h
  split at h
  · rename_i x
    cases hb : Nat.ble (Nat.add (Nat.add x off) n) L.hb <;> simp only [hb, Bool.cond_true, Bool.cond_false] at h
    · cases h
    · cases h
      exact ⟨by simp only [ev, bas]; exact (Nat.zero_add _).symm, Nat.le_of_ble_eq_true hb, Nat.zero_le _⟩
  · rename_i i
    cases hb : (Nat.beq (Nat.mod i 4) 2 && Nat.blt (Nat.div i 4) L.lens.length && Nat.ble (Nat.add off n) (L.len (Nat.add (Nat.div i 4) 1))) <;>
      simp only [hb, Bool.cond_true, Bool.cond_false] at h
    · cases h
    · cases h
      simp only [Bool.and_eq_true] at hb
      obtain ⟨⟨h1, h2⟩, h3⟩ := hb
      have h1 : i % 4 = 2 := Nat.eq_of_beq_eq_true h1
      have h2 : i / 4 + 1 ≤ L.lens.length := Nat.le_of_ble_eq_true h2
      have h3 : off + n ≤ L.len (i / 4 + 1) := Nat.le_of_ble_eq_true h3
      have hp := P.lt (i/4+1) h2
      have e : pvar (i / 4) = i := by unfold pvar; omega
      simp only [bas, e] at hp
      refine ⟨?_, h3, h2⟩
      show ρ i % 2 ^ 32 + off = ρ (pvar (i/4)) + off
      rw [e, Nat.mod_eq_of_lt hp]
  · rename_i i x
    cases hb : (Nat.beq (Nat.mod i 4) 2 && Nat.blt (Nat.div i 4) L.lens.length && Nat.ble (Nat.add (Nat.add x off) n) (L.len (Nat.add (Nat.div i 4) 1))) <;>
      simp only [hb, Bool.cond_true, Bool.cond_false] at h
    · cases h
    · cases h
      simp only [Bool.and_eq_true] at hb
      obtain ⟨⟨h1, h2⟩, h3⟩ := hb
      have h1 : i % 4 = 2 := Nat.eq_of_beq_eq_true h1
      have h2 : i / 4 + 1 ≤ L.lens.length := Nat.le_of_ble_eq_true h2
      have h3 : x + off + n ≤ L.len (i / 4 + 1) := Nat.le_of_ble_eq_true h3
      have hp := P.lt (i/4+1) h2
      have hf := P.fit (i/4+1) h2
      have hz := P.sz
      have e : pvar (i / 4) = i := by unfold pvar; omega
      simp only [bas, e] at hp hf
      refine ⟨?_, h3, h2⟩
      have : ev ρ (o32 .add (.v 32 i) (.c x)) = (ρ i % 2 ^ 32 + x) % 2 ^ 32 := sem_add false _ _
      rw [this]
      show _ = ρ (pvar (i/4)) + (x + off)
      rw [e, Nat.mod_eq_of_lt hp, Nat.mod_eq_of_lt (by omega)]; omega
  · cases h

/-! ### values -/

def SV.con (ρ : Nat → Nat) : SV → Value
  | .i32 t => .i32 (.ofNat 32 (ev ρ t))
  | .i64 t => .i64 (.ofNat 64 (ev ρ t))
  | .f32 t => .f32 (.ofNat 32 (ev ρ t))
  | .f64 t => .f64 (.ofNat 64 (ev ρ t))
def SV.ok (ρ : Nat → Nat) : SV → Prop
  | .i32 t => ev ρ t < 2 ^ 32
  | .i64 t => ev ρ t < 2 ^ 64
  | .f32 t => ev ρ t < 2 ^ 32
  | .f64 t => ev ρ t < 2 ^ 64
def con (ρ : Nat → Nat) (l : List SV) : List Value := l.map (SV.con ρ)
def Ok (ρ : Nat → Nat) (l : List SV) : Prop := ∀ x ∈ l, SV.ok ρ x

theorem Ok.nil {ρ} : Ok ρ [] := fun _ h => by cases h
theorem Ok.cons {ρ x l} (h : SV.ok ρ x) (hl : Ok ρ l) : Ok ρ (x :: l) := by
  intro y hy; cases hy with | head => exact h | tail _ hy => exact hl _ hy
theorem Ok.hd {ρ x l} (h : Ok ρ (x :: l)) : SV.ok ρ x := h _ (List.mem_cons_self ..)
theorem Ok.tl {ρ x l} (h : Ok ρ (x :: l)) : Ok ρ l := fun y hy => h y (List.mem_cons_of_mem _ hy)
theorem Ok.app {ρ a b} (h : Ok ρ a) (h' : Ok ρ b) : Ok ρ (a ++ b) := fun x hx =>
  (List.mem_append.mp hx).elim (h x) (h' x)
theorem Ok.take {ρ l} (h : Ok ρ l) (n : Nat) : Ok ρ (l.take n) := fun x hx => h x (List.mem_of_mem_take hx)
theorem Ok.drop {ρ l} (h : Ok ρ l) (n : Nat) : Ok ρ (l.drop n) := fun x hx => h x (List.mem_of_mem_drop hx)
theorem Ok.rev {ρ l} (h : Ok ρ l) : Ok ρ l.reverse := fun x hx => h x (List.mem_reverse.mp hx)
theorem Ok.set {ρ l x} (h : Ok ρ l) (hx : SV.ok ρ x) (i : Nat) : Ok ρ (l.set i x) := fun y hy =>
  (List.mem_or_eq_of_mem_set hy).elim (h y) (fun e => e ▸ hx)
theorem Ok.get {ρ l} (h : Ok ρ l) {i : Nat} {x} (hx : l[i]? = some x) : SV.ok ρ x := h x (List.mem_of_getElem? hx)

theorem tyOK_ok (ρ) : ∀ (ts : List ValType) (vs : List SV), tyOK ts vs = true →
    ∃ p, decodeTuple ts (con ρ vs) = some p ∧ encodeTuple ts p = con ρ vs
  | [], [], _ => ⟨(), rfl, rfl⟩
  | [], _ :: _, h => by simp [tyOK] at h
  | t :: ts, [], h => by cases t <;> simp [tyOK] at h
  | t :: ts, x :: vs, h => by
    have key : ∀ (y : t.denote), encodeVal t y = x.con ρ → decodeVal t (x.con ρ) = some y → tyOK ts vs = true →
        ∃ p, decodeTuple (t :: ts) (con ρ (x :: vs)) = some p ∧ encodeTuple (t :: ts) p = con ρ (x :: vs) := by
      intro y h1 h2 h3
      obtain ⟨p, g1, g2⟩ := tyOK_ok ρ ts vs h3
      refine ⟨(y, p), ?_, ?_⟩
      · show (match decodeVal t (x.con ρ), decodeTuple ts (con ρ vs) with | some a, some b => some (a, b) | _, _ => none) = _
        simp only [h2, g1]; rfl
      · show encodeVal t y :: encodeTuple ts p = _
        rw [h1, g2]; rfl
    cases t <;> cases x <;> simp only [tyOK, Bool.false_eq_true] at h <;> exact key _ rfl rfl h

theorem svZero_ok {ρ t x} (h : svZero t = some x) : ValType.zero t = SV.con ρ x ∧ SV.ok ρ x := by
  cases t <;> simp only [svZero, Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
    exact ⟨rfl, by simp only [SV.ok, ev]; decide⟩
theorem svZeros_ok {ρ} : ∀ {ts : List ValType} {xs}, svZeros ts = some xs → ts.map ValType.zero = con ρ xs ∧ Ok ρ xs
  | [], xs, h => by simp only [svZeros, Option.some.injEq] at h; subst h; exact ⟨rfl, .nil⟩
  | t :: ts, xs, h => by
    simp only [svZeros] at h
    split at h
    · rename_i a b h1 h2
      cases h
      obtain ⟨e1, o1⟩ := svZero_ok (ρ := ρ) h1
      obtain ⟨e2, o2⟩ := svZeros_ok (ρ := ρ) h2
      exact ⟨by simp only [List.map_cons, con, e1]; exact congrArg _ e2, .cons o1 o2⟩
    · cases h

/-! ### states -/

section
variable {σ α : Type} (ρ : Nat → Nat) (C : Cfg) (m0 : Mem) (w : World σ)

/-- the configuration that a symbolic state stands for -/
def cfg (s : S) (m : Mem) : Config σ := ⟨con ρ s.stk, con ρ s.loc, ⟨m, con ρ s.glo, w⟩⟩

structure Good (s : S) (m : Mem) : Prop where
  stk : Ok ρ s.stk
  loc : Ok ρ s.loc
  glo : Ok ρ s.glo
  mem : MRel ρ C.L m0 s.mem m

/-- results of an instruction sequence -/
inductive RR : SR → Res σ → Prop
  | ok {s m} : Good ρ C m0 s m → RR (.ok s) (.ok (cfg ρ w s m))
  | br {l s m} : Good ρ C m0 s m → RR (.br l s) (.br l (cfg ρ w s m))
  | ret {s m} : Good ρ C m0 s m → RR (.ret s) (.ret (cfg ρ w s m))

/-- the symbolic continuation follows the concrete one -/
def KR (Φ : FRes σ → α → Prop) (K : SR → Tree α) (k : Res σ → FRes σ) : Prop :=
  ∀ r r', RR ρ C m0 w r r' → Sat ρ (K r) (Φ (k r'))

/-- the same for calls -/
def CR (call : Nat → List SV → List SV → Tr → Dec → CK α → Tree α) (icall : Nat → List Value → Store σ → FRes σ) : Prop :=
  ∀ f args glo mem dec m (Φ : FRes σ → α → Prop) (K : CK α), Ok ρ args → Ok ρ glo → MRel ρ C.L m0 mem m →
    (∀ rs glo' mem' dec' m', Ok ρ rs → Ok ρ glo' → MRel ρ C.L m0 mem' m' →
      Sat ρ (K rs glo' mem' dec') (Φ (.ok (con ρ rs) ⟨m', con ρ glo', w⟩))) →
    Sat ρ (call f args glo mem dec K) (Φ (icall f (con ρ args) ⟨m, con ρ glo, w⟩))
end

variable {σ α : Type} {ρ : Nat → Nat} {C : Cfg} {m0 : Mem} {w : World σ}

theorem isZero_con {x : Nat} (h : x < 2 ^ 32) : I32.isZero (.ofNat 32 x) = decide (x = 0) := by
  rw [I32.isZero_eq, Bool.eq_iff_iff]
  simp only [beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h, Nat.zero_mod]
theorem isZero64_con {x : Nat} (h : x < 2 ^ 64) : I64.isZero (.ofNat 64 x) = decide (x = 0) := by
  rw [I64.isZero_eq, Bool.eq_iff_iff]
  simp only [beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h, Nat.zero_mod]

/-- a branch: both sides may assume their condition; only the decisions change in the state -/
theorem branch_ok {t : T} {s : S} {kt kf : S → Tree α} {P : α → Prop}
    (ht : ev ρ t ≠ 0 → ∀ d, Sat ρ (kt ⟨s.stk, s.loc, s.glo, s.mem, d⟩) P)
    (hf : ev ρ t = 0 → ∀ d, Sat ρ (kf ⟨s.stk, s.loc, s.glo, s.mem, d⟩) P) :
    Sat ρ (branch C t s kt kf) P := by
  unfold branch
  split
  · split
    · exact hf rfl s.dec
    · exact ht (by simp only [ev]; exact Nat.succ_ne_zero _) s.dec
  · split
    split
    · trivial
    · exact ⟨fun h => ht h _, fun _ => trivial⟩
    · exact ⟨fun _ => trivial, fun h => hf h _⟩
    · exact ⟨fun h => ht h _, fun h => hf h _⟩
    · split
      · exact ⟨fun h => ht h _, fun h => hf h _⟩
      · exact ⟨fun h => ht h _, fun _ => trivial⟩
      · exact ⟨fun _ => trivial, fun h => hf h _⟩
      · trivial
      · trivial

theorem con_app (a b : List SV) : con ρ (a ++ b) = con ρ a ++ con ρ b := List.map_append
theorem con_take (l : List SV) (n : Nat) : con ρ (l.take n) = (con ρ l).take n := List.map_take
theorem con_drop (l : List SV) (n : Nat) : con ρ (l.drop n) = (con ρ l).drop n := List.map_drop
theorem con_rev (l : List SV) : con ρ l.reverse = (con ρ l).reverse := List.map_reverse
theorem con_set (l : List SV) (i : Nat) (x : SV) : con ρ (l.set i x) = (con ρ l).set i (x.con ρ) := by
  simp only [con, List.map_set]

end Wasm2Lean.Contract
