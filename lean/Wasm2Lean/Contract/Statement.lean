/-
  Wasm2Lean.Contract.Statement — what "the module fulfils the contract" means, and how the
  symbolic executor proves it.

  Read `Holds` first: it is the statement of every contract theorem.  Everything after it is proof.
-/
import Wasm2Lean.Contract.Sound3
import Wasm2Lean.Contract.Search
import Wasm2Lean.Fuel
set_option linter.deprecated false
set_option linter.unusedVariables false
namespace Wasm2Lean.Contract

/-! ### the statement -/

/-- What a call sees and leaves, as in the contract kit: scalars zero-extended to 64 bits from their
    declared width, and the bytes of every region. -/
abbrev Bs := List (BitVec 8)

/-- scalars fit their declared width -/
def Typed : List PK → List (BitVec 64) → Prop
  | [], [] => True
  | .sc w _ :: r, x :: xs => x.toNat < 2 ^ w ∧ Typed r xs
  | .reg :: r, xs => Typed r xs
  | _, _ => False

/-- The Wasm values of the arguments under the C calling convention: small integers are extended to
    32 bits by their sign, regions are passed as addresses. -/
def callArgs : List PK → List (BitVec 64) → List (BitVec 32) → List Value
  | .sc w sg :: r, x :: xs, ps =>
    (if w ≤ 32 then .i32 (if sg = true ∧ w < 32 then (x.setWidth w).signExtend 32 else x.setWidth 32) else .i64 x) :: callArgs r xs ps
  | .reg :: r, xs, p :: ps => .i32 p :: callArgs r xs ps
  | _, _, _ => []

/-- the declared result (0 for `void`), from the Wasm result -/
def retVal : Option Nat → List Value → Option (BitVec 64)
  | none, [] => some 0
  | some w, [.i32 v] => if w ≤ 32 then some ((v.setWidth w).setWidth 64) else none
  | some 64, [.i64 v] => some v
  | _, _ => none

/-- The regions `rs` lie at the addresses `ps`: inside the memory, above the module's own part
    `[0, hb)`, without overlap, and with these bytes. -/
structure Placed (hb : Nat) (m : Mem) (ps : List (BitVec 32)) (rs : List Bs) : Prop where
  len : ps.length = rs.length
  low : ∀ k, k < rs.length → hb ≤ (ps.getD k 0).toNat
  fit : ∀ k, k < rs.length → (ps.getD k 0).toNat + (rs.getD k []).length ≤ m.size
  bytes : ∀ k i, k < rs.length → i < (rs.getD k []).length →
    (m.byte ((ps.getD k 0).toNat + i)).toBitVec = (rs.getD k []).getD i 0
  apart : ∀ j k, j < rs.length → k < rs.length → j ≠ k →
    (ps.getD j 0).toNat + (rs.getD j []).length ≤ (ps.getD k 0).toNat ∨
    (ps.getD k 0).toNat + (rs.getD k []).length ≤ (ps.getD j 0).toNat

/-- the initial values of the globals -/
def globals0 (m : Module) : List Value := m.globals.map fun g => constExpr [] g.init

/-- What a theorem assumes about values that an earlier call can have changed. -/
structure Assume where
  /-- the mutable globals that must hold their start value (in practice the stack pointer) -/
  glo : List Nat
  /-- do the data segments have to be in memory as in the file? -/
  dat : Bool
  deriving Repr, DecidableEq, Inhabited

def sameKind : Value → Value → Prop
  | .i32 _, .i32 _ => True
  | .i64 _, .i64 _ => True
  | a, b => a = b

/-- Constant globals and those in `keep` hold their start value; any other global holds any value of
    its type. -/
def GloOk (keep : List Nat) : Nat → List Global → List Value → Prop
  | _, [], [] => True
  | i, g :: gs, v :: vs =>
    (if freeG keep i g = true then sameKind (constExpr [] g.init) v else v = constExpr [] g.init) ∧ GloOk keep (i+1) gs vs
  | _, _, _ => False

/-- The instance is ready for a call.  Everything that `A` does not name is arbitrary: other mutable
    globals, the data segments unless `A.dat`, the stack, zero-initialized variables and everything
    above `hb`.  So with `A.dat = false` the theorem holds whatever earlier calls left there. -/
structure Ready {σ : Type} (m : Module) (hb : Nat) (A : Assume) (st : Store σ) : Prop where
  globals : GloOk A.glo 0 m.globals st.globals
  low : hb ≤ st.mem.size
  size : st.mem.size ≤ 2 ^ 32
  data : A.dat = true → ∀ d ∈ m.datas, ∀ i o, d.mode = .active i (.cons (.i32Const o) .nil) →
    ∀ j b, d.bytes[j]? = some b → (st.mem.byte (o.toNat + j)).toNat = b % 256

/-- Function `f` of module `m` meets the contract `pre`/`post`.

    For every intended input, every host, and every ready instance with the regions placed anywhere
    (`host.indirect = none`: the function table is the module's own, the host has not changed it):
    the call returns with all fuel from some bound on (it terminates without a trap); the result and
    the bytes of the regions afterwards satisfy `post`; the regions keep their places and lengths;
    globals, memory size and the outside world are unchanged; and so is every byte outside the
    regions, except in the parts `own` of the module's own memory below `hb` (dead stack frames and
    static variables). -/
def Holds (m : Module) (f hb : Nat) (A : Assume) (own : List (Nat × Nat)) (pk : List PK) (ret : Option Nat)
    (pre : List (BitVec 64) → List Bs → Bool) (post : List (BitVec 64) → List Bs → BitVec 64 → List Bs → Bool) : Prop :=
  (∀ r ∈ own, r.2 ≤ hb) ∧
  ∀ (xs : List (BitVec 64)) (rs : List Bs), Typed pk xs → pre xs rs = true →
  ∀ (σ : Type) (host : Host σ) (st : Store σ) (ps : List (BitVec 32)),
    host.indirect = none → Ready m hb A st → Placed hb st.mem ps rs →
  ∃ (F : Nat) (vs : List Value) (st' : Store σ) (r : BitVec 64) (rs' : List Bs),
    (∀ fuel, F ≤ fuel → invoke host fuel m f (callArgs pk xs ps) st = .ok vs st') ∧
    retVal ret vs = some r ∧ post xs rs r rs' = true ∧
    Placed hb st'.mem ps rs' ∧ rs'.map List.length = rs.map List.length ∧
    st'.globals = st.globals ∧ st'.world = st.world ∧
    st'.mem.size = st.mem.size ∧ st'.mem.maxPages = st.mem.maxPages ∧
    (∀ a, (∀ k, k < rs.length → a < (ps.getD k 0).toNat ∨ (ps.getD k 0).toNat + (rs.getD k []).length ≤ a) →
      (∀ r ∈ own, a < r.1 ∨ r.2 ≤ a) → st'.mem.byte a = st.mem.byte a)

/-! ### from the symbolic run to the statement -/

/-- the conclusion of `Holds` for one input -/
def Res (m : Module) (f hb : Nat) (A : Assume) (own : List (Nat × Nat)) (pk : List PK) (ret : Option Nat)
    (post : List (BitVec 64) → List Bs → BitVec 64 → List Bs → Bool) (xs : List (BitVec 64)) (rs : List Bs) : Prop :=
  ∀ (σ : Type) (host : Host σ) (st : Store σ) (ps : List (BitVec 32)),
    host.indirect = none → Ready m hb A st → Placed hb st.mem ps rs →
  ∃ (F : Nat) (vs : List Value) (st' : Store σ) (r : BitVec 64) (rs' : List Bs),
    (∀ fuel, F ≤ fuel → invoke host fuel m f (callArgs pk xs ps) st = .ok vs st') ∧
    retVal ret vs = some r ∧ post xs rs r rs' = true ∧
    Placed hb st'.mem ps rs' ∧ rs'.map List.length = rs.map List.length ∧
    st'.globals = st.globals ∧ st'.world = st.world ∧
    st'.mem.size = st.mem.size ∧ st'.mem.maxPages = st.mem.maxPages ∧
    (∀ a, (∀ k, k < rs.length → a < (ps.getD k 0).toNat ∨ (ps.getD k 0).toNat + (rs.getD k []).length ≤ a) →
      (∀ r ∈ own, a < r.1 ∨ r.2 ≤ a) → st'.mem.byte a = st.mem.byte a)

theorem holds_of_res {m f hb A own pk ret pre post} (ho : own.all (fun r => Nat.ble r.2 hb) = true)
    (h : ∀ xs rs, Typed pk xs → pre xs rs = true → Res m f hb A own pk ret post xs rs) :
    Holds m f hb A own pk ret pre post :=
  ⟨fun r hr => Nat.le_of_ble_eq_true (List.all_eq_true.mp ho r hr), h⟩

/-- the data segments that the executor may use -/
def romA (A : Assume) (m : Module) : List (Nat × Nat × Nat) := bif A.dat then romOf m else []

/-- a region given by its first `n` bytes and perhaps a rest -/
structure Rg where
  b : Nat → BitVec 8
  n : Nat
  rest : Option Bs
def Rg.tl (g : Rg) : Bs := match g.rest with | none => [] | some t => t
/-- `b j`, `b (j+1)`, … -/
def ofF (b : Nat → BitVec 8) : Nat → Nat → Bs
  | 0, _ => []
  | n+1, j => b j :: ofF b n (Nat.add j 1)
def Rg.l (g : Rg) : Bs := match g.rest with | none => ofF g.b g.n 0 | some t => ofF g.b g.n 0 ++ t

theorem length_ofF (b) : ∀ n j, (ofF b n j).length = n
  | 0, _ => rfl
  | n+1, j => by simp only [ofF, List.length_cons, length_ofF b n]
theorem getElem_ofF (b) : ∀ n j i, i < n → (ofF b n j)[i]? = some (b (j + i))
  | 0, _, _, h => by omega
  | n+1, j, 0, _ => rfl
  | n+1, j, i+1, h => by
    show (ofF b n (j+1))[i]? = _
    rw [getElem_ofF b n (j+1) i (by omega)]; congr 2; omega
theorem Rg.l_eq (g : Rg) : g.l = ofF g.b g.n 0 ++ g.tl := by
  unfold Rg.l Rg.tl; cases g.rest with
  | none => simp only [List.append_nil]
  | some t => rfl
theorem Rg.length (g : Rg) : g.l.length = g.n + g.tl.length := by rw [g.l_eq, List.length_append, length_ofF]
theorem Rg.get (g : Rg) {i : Nat} (h : i < g.n) : g.l.getD i 0 = g.b i := by
  rw [g.l_eq, List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [length_ofF]; exact h), getElem_ofF _ _ _ _ h, Nat.zero_add]; rfl
theorem Rg.get_tl (g : Rg) {i : Nat} (h : g.n ≤ i) : g.l.getD i 0 = g.tl.getD (i - g.n) 0 := by
  rw [g.l_eq, List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [length_ofF]; exact h), length_ofF, List.getD_eq_getElem?_getD]

/-- every list is a region of its first `n` bytes and the rest -/
theorem rg_exact (l : Bs) (n : Nat) (h : l.length = n) : ∃ b, l = ofF b n 0 := by
  refine ⟨fun i => l.getD i 0, List.ext_getElem? fun i => ?_⟩
  by_cases hi : i < n
  · rw [getElem_ofF _ _ _ _ hi, Nat.zero_add, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by rw [length_ofF]; omega)]
theorem rg_prefix (l : Bs) (n : Nat) (h : n ≤ l.length) : ∃ b t, l = ofF b n 0 ++ t := by
  obtain ⟨b, hb⟩ := rg_exact (l.take n) n (by rw [List.length_take]; omega)
  exact ⟨b, l.drop n, by rw [← hb, List.take_append_drop]⟩

/-- element of an explicit list of bytes -/
def nth8 : Bs → Nat → BitVec 8
  | [], _ => 0
  | b :: _, 0 => b
  | _ :: r, i+1 => nth8 r i

/-- the byte functions of the regions -/
def bfun (gs : List Rg) (k : Nat) : Nat → BitVec 8 :=
  match gs, k with
  | [], _ => fun _ => 0
  | g :: _, 0 => g.b
  | _ :: r, k+1 => bfun r k
def nthX : List (BitVec 64) → Nat → BitVec 64
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: r, n+1 => nthX r n

/-- the assignment that belongs to an input -/
def rho (xs : List (BitVec 64)) (gs : List Rg) (ps : List (BitVec 32)) (m0 : Nat → Nat) (i : Nat) : Nat :=
  match Nat.mod i 4 with
  | 0 => match Nat.mod (Nat.div i 4) 8 with
    | 0 => m0 (Nat.div (Nat.div i 4) 8)
    | k+1 => (bfun gs k (Nat.div (Nat.div i 4) 8)).toNat
  | 1 => (nthX xs (Nat.div i 4)).toNat
  | 2 => (ps.getD (Nat.div i 4) 0).toNat
  | _ => 0

theorem rho_b (xs gs ps m0) (sp off : Nat) (h : sp < 8) : rho xs gs ps m0 (bvar sp off) =
    (match sp with | 0 => m0 off | k+1 => (bfun gs k off).toNat : Nat) := by
  have h1 : bvar sp off % 4 = 0 := by unfold bvar; omega
  have h2 : bvar sp off / 4 % 8 = sp := by unfold bvar; omega
  have h3 : bvar sp off / 4 / 8 = off := by unfold bvar; omega
  unfold rho
  have e1 : Nat.mod (bvar sp off) 4 = 0 := h1
  have e2 : Nat.mod (Nat.div (bvar sp off) 4) 8 = sp := h2
  have e3 : Nat.div (Nat.div (bvar sp off) 4) 8 = off := h3
  simp only [e1, e2, e3]
  cases sp <;> rfl
theorem rho_s (xs gs ps m0) (j : Nat) : rho xs gs ps m0 (svar j) = (nthX xs j).toNat := by
  have e1 : Nat.mod (svar j) 4 = 1 := by show svar j % 4 = 1; unfold svar; omega
  have e2 : Nat.div (svar j) 4 = j := by show svar j / 4 = j; unfold svar; omega
  unfold rho; simp only [e1, e2]
theorem rho_p (xs gs ps m0) (k : Nat) : rho xs gs ps m0 (pvar k) = (ps.getD k 0).toNat := by
  have e1 : Nat.mod (pvar k) 4 = 2 := by show pvar k % 4 = 2; unfold pvar; omega
  have e2 : Nat.div (pvar k) 4 = k := by show pvar k / 4 = k; unfold pvar; omega
  unfold rho; simp only [e1, e2]

/-- a byte term as a byte; input bytes and constants stay as they are -/
def tb (ρ : Nat → Nat) (gs : List Rg) (t : T) : BitVec 8 :=
  match t with
  | .c n => .ofNat 8 n
  | .v 8 i => match Nat.mod i 4, Nat.mod (Nat.div i 4) 8 with
    | 0, k+1 => bfun gs k (Nat.div (Nat.div i 4) 8)
    | _, _ => .ofNat 8 (T.ev ρ (.v 8 i))
  | t => .ofNat 8 (T.ev ρ t)

theorem tb_ok (xs gs ps m0) (t : T) : tb (rho xs gs ps m0) gs t = .ofNat 8 (T.ev (rho xs gs ps m0) t) := by
  unfold tb
  split
  · rfl
  · rename_i i
    split
    · rename_i k h1 h2
      simp only [T.ev, rho, h1, h2]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ofNat]; omega
    · rfl
  · rfl

/-- the regions afterwards -/
def outRs (ρ : Nat → Nat) (gs : List Rg) : List Rg → List (List T) → List Bs
  | g :: r, ts :: q => (match g.rest with | none => ts.map (tb ρ gs) | some tl => ts.map (tb ρ gs) ++ tl) :: outRs ρ gs r q
  | _, _ => []

/-- the result -/
def outRet (ρ : Nat → Nat) (ret : Option Nat) (r : List SV) : Option (BitVec 64) :=
  match ret, r with
  | none, [] => some 0
  | some w, [.i32 t] => bif Nat.ble w 32 then some (.ofNat 64 (T.ev ρ t % 2 ^ w)) else none
  | some 64, [.i64 t] => some (.ofNat 64 (T.ev ρ t))
  | _, _ => none

/-- all leaves of the tree fulfil `Q` where their conditions hold, and the others cannot be reached -/
def Obl {α : Type} (ρ : Nat → Nat) (Q : α → Prop) : Tree α → Prop
  | .done a => Q a
  | .bad _ _ => False
  | .dead => False
  | .br t l r => (T.ev ρ t ≠ 0 → Obl ρ Q l) ∧ (T.ev ρ t = 0 → Obl ρ Q r)

theorem obl_sat {α : Type} {ρ : Nat → Nat} {P Q : α → Prop} : ∀ {t : Tree α}, Sat ρ t P → Obl ρ Q t → ∃ a, P a ∧ Q a
  | .done a, h, h' => ⟨a, h, h'⟩
  | .bad _ _, _, h' => h'.elim
  | .dead, _, h' => h'.elim
  | .br t l r, h, h' => by
    by_cases e : T.ev ρ t = 0
    · exact obl_sat (h.2 e) (h'.2 e)
    · exact obl_sat (h.1 e) (h'.1 e)

def inOwn (own : List (Nat × Nat)) (k : Nat) : Bool := own.any fun r => Nat.ble r.1 (Nat.mul k 4) && Nat.ble (Nat.add (Nat.mul k 4) 4) r.2
def svSame : List SV → List SV → Bool
  | [], [] => true
  | .i32 a :: r, .i32 b :: q => T.same a b && svSame r q
  | .i64 a :: r, .i64 b :: q => T.same a b && svSame r q
  | _, _ => false
theorem svSame_eq : ∀ {a b : List SV}, svSame a b = true → a = b
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [svSame] at h
  | _ :: _, [], h => by simp [svSame] at h
  | x :: a, y :: b, h => by
    cases x <;> cases y <;> simp only [svSame, Bool.and_eq_true, Bool.false_eq_true] at h
    · rw [T.same_eq h.1, svSame_eq h.2]
    · rw [T.same_eq h.1, svSame_eq h.2]
/-- globals are back to their initial values and only `own` was written -/
def Tree.chk (own : List (Nat × Nat)) (glo : List SV) : Tree Out → Bool
  | .done o => svSame o.glo glo && o.wr.all (inOwn own)
  | .br _ l r => l.chk own glo && r.chk own glo
  | _ => true

theorem chk_sat {own glo} {ρ : Nat → Nat} {P : Out → Prop} : ∀ {t : Tree Out}, Tree.chk own glo t = true → Sat ρ t P →
    Sat ρ t fun o => P o ∧ svSame o.glo glo = true ∧ o.wr.all (inOwn own) = true
  | .done o, h, h' => by simp only [Tree.chk, Bool.and_eq_true] at h; exact ⟨h', h⟩
  | .br t l r, h, h' => by
    simp only [Tree.chk, Bool.and_eq_true] at h
    exact ⟨fun e => chk_sat h.1 (h'.1 e), fun e => chk_sat h.2 (h'.2 e)⟩
  | .bad _ _, _, _ => trivial
  | .dead, _, _ => trivial

end Wasm2Lean.Contract
