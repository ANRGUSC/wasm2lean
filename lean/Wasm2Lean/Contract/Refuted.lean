/-
  Wasm2Lean.Contract.Refuted — what a refutation of a contract says, and how one run proves it.

  Read `Breaks` first: an admitted call returns and the postcondition is false.  Every refutation proves it, and `Refuted`, that no
  proof of the contract can exist, follows.
-/
import Wasm2Lean.Contract.Witness
set_option linter.unusedVariables false
namespace Wasm2Lean.Contract

/-- **No proof of the contract is possible**: the bytes decode to `m`, function `f` is
    exported as `name`, and the function does not meet the contract, whatever a theorem may assume about start values (`A`) and
    whichever parts of the module's own memory it may leave open (`own`).

    The first three parts are those of `Fulfilled`; the last is the negation of its `Holds` for every choice that
    `Fulfilled` leaves to the prover.  So no `Fulfilled bytes m name f hb A own pk ret pre post` is true.  `¬ Fulfilled …` alone
    would be the wrong statement: it also holds when the bytes do not decode or the export is another function. -/
def Refuted (bytes : List Nat) (m : Module) (name : List Nat) (f hb : Nat) (pk : List PK) (ret : Option Nat)
    (pre : List (BitVec 64) → List Bs → Bool) (post : List (BitVec 64) → List Bs → BitVec 64 → List Bs → Bool) : Prop :=
  decode bytes = some m ∧ m.start = none ∧ (∃ e ∈ m.exports, e.name = name ∧ e.kind = 0 ∧ e.idx = f) ∧
  ∀ (A : Assume) (own : List (Nat × Nat)), ¬ Holds m f hb A own pk ret pre post

theorem Refuted.not_fulfilled {bytes m name f hb pk ret pre post} (h : Refuted bytes m name f hb pk ret pre post)
    (A : Assume) (own : List (Nat × Nat)) : ¬ Fulfilled bytes m name f hb A own pk ret pre post :=
  fun g => h.2.2.2 A own g.2.2.2.2

/-- the memory fixes the regions that lie at given places with given lengths -/
theorem Placed.unique {hb : Nat} {m : Mem} {ps : List (BitVec 32)} {a b : List Bs} (ha : Placed hb m ps a) (hb' : Placed hb m ps b)
    (hl : a.map List.length = b.map List.length) : a = b := by
  have hn : a.length = b.length := by rw [← ha.len, hb'.len]
  refine List.ext_getElem hn fun k h1 h2 => ?_
  have e1 : a.getD k [] = a[k] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]; rfl
  have e2 : b.getD k [] = b[k] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]; rfl
  have hk : a[k].length = b[k].length := by
    have := congrArg (fun l => l[k]?) hl
    simpa only [List.getElem?_map, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2, Option.map_some, Option.some.injEq] using this
  refine List.ext_getElem hk fun i i1 i2 => ?_
  have x := ha.bytes k i h1 (by rw [e1]; exact i1)
  have y := hb'.bytes k i h2 (by rw [e2]; exact i2)
  rw [e1] at x; rw [e2] at y
  have g1 : (a[k]).getD i 0 = a[k][i] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i1]; rfl
  have g2 : (b[k]).getD i 0 = b[k][i] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i2]; rfl
  rw [g1] at x; rw [g2] at y
  exact x.symm.trans y

/-- a host that answers every call of an import with a trap and has no table of its own -/
def quietHost : Host Unit := { call := fun _ _ mem globals hs => .trap mem globals hs, nan := fun _ _ _ => 0#64 }

/-- how many regions the parameters have -/
def regions : List PK → Nat
  | [] => 0
  | .reg :: r => regions r + 1
  | .sc .. :: r => regions r

/-- **What a `refuted` row stands for: a wrong result.**  The bytes decode to `m`, function `f` is exported as `name`, and there are
    an input that meets `pre` (scalars that fit their types, as many regions as the parameters say), a new instance and places for
    the regions such that the call returns, with the same outcome for all fuel from some bound on, and `post` is **false** of the
    result and of the regions afterwards.

    `Refuted` follows (`Breaks.refuted`) and says less: it is also true when an admitted call traps, does not return, or changes
    something that `Holds` protects.  The separate check asks for this statement. -/
def Breaks (bytes : List Nat) (m : Module) (name : List Nat) (f hb : Nat) (pk : List PK) (ret : Option Nat)
    (pre : List (BitVec 64) → List Bs → Bool) (post : List (BitVec 64) → List Bs → BitVec 64 → List Bs → Bool) : Prop :=
  decode bytes = some m ∧ m.start = none ∧ (∃ e ∈ m.exports, e.name = name ∧ e.kind = 0 ∧ e.idx = f) ∧
  ∃ (xs : List (BitVec 64)) (rs : List Bs) (st : Store Unit) (ps : List (BitVec 32)),
    Typed pk xs ∧ rs.length = regions pk ∧ pre xs rs = true ∧
    NewInstance m hb st ∧ (∀ A, Ready m hb A st) ∧ Placed hb st.mem ps rs ∧
    ∃ (F : Nat) (vs : List Value) (st' : Store Unit) (r : BitVec 64) (rs' : List Bs),
      (∀ fuel, F ≤ fuel → invoke quietHost fuel m f (callArgs pk xs ps) st = .ok vs st') ∧
      retVal ret vs = some r ∧ Placed hb st'.mem ps rs' ∧ rs'.map List.length = rs.map List.length ∧
      post xs rs r rs' = false

/-- **One admitted call that returns with `post` false refutes the contract.**

    If the contract held, the same call would return from some fuel on with `post` true; at the larger of the two bounds both runs
    are the same run, the result is the same, and the memory fixes the regions afterwards. -/
theorem Breaks.refuted {bytes m name f hb pk ret pre post} (h : Breaks bytes m name f hb pk ret pre post) :
    Refuted bytes m name f hb pk ret pre post := by
  obtain ⟨h1, h2, h3, xs, rs, st, ps, hT, _, hp, _, hR, hP, F2, vs2, st2, r2, rs2, i2, v2, P2, l2, p2⟩ := h
  refine ⟨h1, h2, h3, fun A own H => ?_⟩
  obtain ⟨F1, vs1, st1, r1, rs1, i1, v1, p1, P1, l1, _⟩ := H.2 xs rs hT hp Unit quietHost st ps rfl (hR A) hP
  have e := (i1 (max F1 F2) (Nat.le_max_left ..)).symm.trans (i2 (max F1 F2) (Nat.le_max_right ..))
  injection e with e1 e2
  subst e1; subst e2
  obtain rfl : r1 = r2 := Option.some.inj (v1.symm.trans v2)
  obtain rfl : rs1 = rs2 := P1.unique P2 (l1.trans l2.symm)
  rw [p1] at p2
  cases p2

/-- `Breaks` from one run.  `xs`, `rs` is the input: it meets `pre`, its scalars fit their widths, and the regions fit into a
    memory.  `hr` is the run, as the symbolic executor proves it for the contract with `post` negated: on this input every ready
    instance returns from some fuel on, with a result and regions on which `post` is false.  The new instance with the regions
    behind `hb` is ready whatever is assumed. -/
theorem breaks {bytes m name f hb pk ret pre post} {A0 : Assume} {own0 : List (Nat × Nat)}
    (h1 : decode bytes = some m) (h2 : m.start = none)
    (h3 : (m.exports.any fun e => decide (e.name = name ∧ e.kind = 0 ∧ e.idx = f)) = true)
    (xs : List (BitVec 64)) (rs : List Bs) (hc : datChk m hb = true)
    (h : (pre xs rs && typedB pk xs && Nat.beq rs.length (regions pk) && Nat.blt (Nat.add hb (total rs)) 4294967296) = true)
    (hr : Res m f hb A0 own0 pk ret (fun xs rs r rs' => !post xs rs r rs') xs rs) : Breaks bytes m name f hb pk ret pre post := by
  simp only [Bool.and_eq_true] at h
  obtain ⟨st, ps, hR, hP, hN⟩ := ready_exists_all m hb hc rs (Nat.le_of_ble_eq_true h.2)
  obtain ⟨F, vs, st', r, rs', i, v, p, P, l, _⟩ := hr Unit quietHost st ps rfl (hR A0) hP
  have p : (!post xs rs r rs') = true := p
  obtain ⟨e, he, h3⟩ := List.any_eq_true.mp h3
  exact ⟨h1, h2, ⟨e, he, of_decide_eq_true h3⟩, xs, rs, st, ps, typedB_ok h.1.1.2, Nat.eq_of_beq_eq_true h.1.2, h.1.1.1, hN, hR, hP,
    F, vs, st', r, rs', i, v, P, l, by simpa using p⟩
end Wasm2Lean.Contract
