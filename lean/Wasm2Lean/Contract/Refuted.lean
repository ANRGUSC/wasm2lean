/-
  Wasm2Lean.Contract.Refuted — what a refutation of a contract says, and how one run proves it.

  Read `Refuted` first: it is the statement of every refutation.
-/
import Wasm2Lean.Contract.Witness
set_option linter.unusedVariables false
namespace Wasm2Lean.Contract

/-- **What `wasm2lean prove contract` proves when the code breaks the contract**: the bytes decode to `m`, function `f` is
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

/-- **One admitted call that returns with `post` false refutes the contract.**

    `xs`, `rs` is the input: it meets `pre`, its scalars fit their widths, and the regions fit into a memory.  `hr` is the run, as
    the symbolic executor proves it for the contract with `post` negated: on this input every ready instance returns from some
    fuel on, with a result and regions on which `post` is false.  The new instance with the regions behind `hb` is ready whatever
    is assumed.  If the contract held, the same call would return from some fuel on with `post` true; at the larger of the two
    bounds both runs are the same run, the result is the same, and the memory fixes the regions afterwards. -/
theorem not_holds {m : Module} {f hb : Nat} {A0 : Assume} {own0 : List (Nat × Nat)} {pk : List PK} {ret : Option Nat}
    {pre : List (BitVec 64) → List Bs → Bool} {post : List (BitVec 64) → List Bs → BitVec 64 → List Bs → Bool}
    (xs : List (BitVec 64)) (rs : List Bs) (hc : datChk m hb = true)
    (h : (pre xs rs && typedB pk xs && Nat.blt (Nat.add hb (total rs)) 4294967296) = true)
    (hr : Res m f hb A0 own0 pk ret (fun xs rs r rs' => !post xs rs r rs') xs rs) :
    ∀ (A : Assume) (own : List (Nat × Nat)), ¬ Holds m f hb A own pk ret pre post := by
  intro A own H
  simp only [Bool.and_eq_true] at h
  obtain ⟨st, ps, hR, hP, _⟩ := ready_exists_all m hb hc rs (Nat.le_of_ble_eq_true h.2)
  obtain ⟨F1, vs1, st1, r1, rs1, i1, v1, p1, P1, l1, _⟩ := H.2 xs rs (typedB_ok h.1.2) h.1.1 Unit quietHost st ps rfl (hR A) hP
  obtain ⟨F2, vs2, st2, r2, rs2, i2, v2, p2, P2, l2, _⟩ := hr Unit quietHost st ps rfl (hR A0) hP
  have e := (i1 (max F1 F2) (Nat.le_max_left ..)).symm.trans (i2 (max F1 F2) (Nat.le_max_right ..))
  injection e with e1 e2
  subst e1; subst e2
  obtain rfl : r1 = r2 := Option.some.inj (v1.symm.trans v2)
  obtain rfl : rs1 = rs2 := P1.unique P2 (l1.trans l2.symm)
  have p2 : (!post xs rs r1 rs1) = true := p2
  rw [p1] at p2
  cases p2

theorem refuted {bytes m name f hb pk ret pre post} (h1 : decode bytes = some m) (h2 : m.start = none)
    (h3 : (m.exports.any fun e => decide (e.name = name ∧ e.kind = 0 ∧ e.idx = f)) = true)
    (h4 : ∀ (A : Assume) (own : List (Nat × Nat)), ¬ Holds m f hb A own pk ret pre post) : Refuted bytes m name f hb pk ret pre post := by
  refine ⟨h1, h2, ?_, h4⟩
  obtain ⟨e, he, h⟩ := List.any_eq_true.mp h3
  exact ⟨e, he, of_decide_eq_true h⟩
end Wasm2Lean.Contract
