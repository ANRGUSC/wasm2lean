/-
  Wasm2Lean.Summary — simplified summaries of lifted functions.

  A lifted equation describes exactly what the code does, shadow-stack traffic
  included: an unoptimised build stores every local in its stack frame and loads it
  back.  The tools here turn such an equation into a *stack-free summary*:

  * `w2l_summary name binders : lhs := by tac` runs `tac` on `lhs` and records the
    result as `theorem name binders : lhs = rhs`.  The right-hand side is whatever the
    tactic arrives at; it is not written by the lifter.
  * `w2l_sf [eqs]` is the tactic for it: it rewrites with the node equations `eqs`,
    turns stores and loads whose bounds follow from the hypotheses (by `omega`) into
    total writes and reads, and resolves reads over writes.
  * `FRes.view s r` is what is visible of an outcome `r` at and above address `s`:
    `w2l_view` removes the writes below `s` (the dead frame).

  Nothing here is trusted: the results are ordinary theorems about the lifted functions.
-/
import Wasm2Lean.SummaryAttr
import Wasm2Lean.Semantics
import Wasm2Lean.MemLemmas
import Wasm2Lean.Lemmas
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace Wasm2Lean

/-! ### the result holder used by `w2l_summary` -/

/-- `Hold a b` is `a = b`, in a form `simp` does not close by reflexivity -/
def Hold {α : Sort u} (a b : α) : Prop := a = b
theorem Hold.intro {α : Sort u} (a : α) : Hold a a := rfl
theorem Hold.elim {α : Sort u} {a b : α} (h : Hold a b) : a = b := h

namespace SummaryImpl
open Lean Meta

/-- memory operations, with the position of their address argument -/
def memOps : List (Name × Nat) :=
  [(``Mem.load8, 1), (``Mem.load16, 1), (``Mem.load32, 1), (``Mem.load64, 1),
   (``Mem.store8, 1), (``Mem.store16, 1), (``Mem.store32, 1), (``Mem.store64, 1),
   (``Mem.copy, 1), (``Mem.fill, 1), (``Mem.grow, 0)]

end SummaryImpl

open Lean Elab Meta Command Term in
/-- `w2l_summary name binders : lhs := by tac`: adds `theorem name binders : lhs = rhs`, where
    `rhs` is what `tac` turns `lhs` into.  `tac` gets the goal `Hold lhs ?rhs` and has to
    close it (normally: rewrite `lhs`, then `exact Hold.intro _`).

    With `avoiding x` the command fails unless `rhs` is free of traffic through `x`: no
    memory operation of `rhs` may have `x` in its address.  This is how "stack-free" is
    checked: `x` is the stack pointer. -/
elab "w2l_summary " name:ident bs:bracketedBinder* " : " lhs:term avoid:((" avoiding " ident)?) " := " "by " tac:tacticSeq : command => do
  let ns ← getCurrNamespace
  let declName := ns ++ name.getId
  runTermElabM fun _ => do
    Term.elabBinders bs fun xs => do
      let lhsE ← Term.elabTerm lhs none
      Term.synthesizeSyntheticMVarsNoPostponing
      let lhsE ← instantiateMVars lhsE
      let α ← inferType lhsE
      let rhs ← mkFreshExprMVar α
      let goalTy ← mkAppM ``Hold #[lhsE, rhs]
      let goal ← mkFreshExprMVar goalTy
      let rest ← Tactic.run goal.mvarId! (Tactic.evalTactic tac)
      unless rest.isEmpty do
        throwError "w2l_summary: the tactic left goals{indentD (goalsToMessageData rest)}"
      let rhsI ← instantiateMVars rhs
      if rhsI.hasExprMVar then
        throwError "w2l_summary: the right-hand side was not determined{indentExpr rhsI}"
      if avoid.raw.getNumArgs > 0 then
        let x := avoid.raw[1].getId
        let some fv ← xs.findM? (fun v => do return (← v.fvarId!.getUserName) == x)
          | throwError "w2l_summary: no binder named {x}"
        let memWrite (c : Name) : Bool :=
          c == ``Mem.write8 || c == ``Mem.write16 || c == ``Mem.write32 || c == ``Mem.write64 ||
          c == ``Mem.read8 || c == ``Mem.read16 || c == ``Mem.read32 || c == ``Mem.read64 ||
          c == ``Mem.writeN || c == ``Mem.readN
        let bad := rhsI.find? fun e =>
          e.isApp && (match e.getAppFn with
            | .const c _ =>
              let args := e.getAppArgs
              (memWrite c && args.size ≥ 2 && args[1]!.containsFVar fv.fvarId!) ||
              (SummaryImpl.memOps.any fun (c', i) => c == c' && args.size > i + 1 && args[i + 1]!.containsFVar fv.fvarId!)
            | _ => false)
        if let some e := bad then
          throwError "w2l_summary: the result still goes through {x}:{indentExpr e}"
      let prf ← instantiateMVars goal
      let ty ← mkForallFVars xs (← mkEq lhsE rhsI)
      let val ← mkLambdaFVars xs (← mkAppM ``Hold.elim #[prf])
      let ty ← instantiateMVars ty
      let val ← instantiateMVars val
      addDecl (.thmDecl { name := declName, levelParams := [], type := ty, value := val })

/-! ### rules -/

@[w2l_sf] theorem optK_some {α β : Type} (v : β) (f : β → α) (d : α) : optK (some v) f d = f v := rfl
@[w2l_sf] theorem optK_none {α β : Type} (f : β → α) (d : α) : optK (none : Option β) f d = d := rfl

/-- the frame pointer: `sp - n` does not wrap when the stack has room -/
@[w2l_sf] theorem toNat_sub_lit (x : BitVec 32) (n : Nat) (h : n ≤ x.toNat) :
    (x - BitVec.ofNat 32 n).toNat = x.toNat - n := by
  have := x.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  have hn : n % 2 ^ 32 = n := Nat.mod_eq_of_lt (by omega)
  rw [hn]
  omega

attribute [w2l_sf] Mem.store8_eq_some Mem.store16_eq_some Mem.store32_eq_some Mem.store64_eq_some
  Mem.load8_eq_some Mem.load16_eq_some Mem.load32_eq_some Mem.load64_eq_some
  Mem.size_write8 Mem.size_write16 Mem.size_write32 Mem.size_write64
  Mem.read8_write8_same Mem.read16_write16_same Mem.read32_write32_same Mem.read64_write64_same
  Mem.read8_write8_disjoint Mem.read8_write16_disjoint Mem.read8_write32_disjoint Mem.read8_write64_disjoint
  Mem.read16_write8_disjoint Mem.read16_write16_disjoint Mem.read16_write32_disjoint Mem.read16_write64_disjoint
  Mem.read32_write8_disjoint Mem.read32_write16_disjoint Mem.read32_write32_disjoint Mem.read32_write64_disjoint
  Mem.read64_write8_disjoint Mem.read64_write16_disjoint Mem.read64_write32_disjoint Mem.read64_write64_disjoint
  BitVec.sub_add_cancel BitVec.add_sub_cancel

/-! stores and loads whose bounds are not known: a test, then the total operation -/
theorem optK_ite {α β : Type} (c : Prop) [Decidable c] (x : β) (f : β → α) (d : α) :
    optK (if c then some x else none) f d = if c then f x else d := by
  by_cases h : c <;> simp [h, optK]
theorem Mem.store8_total (m : Mem) (a : Nat) (v : BitVec 8) :
    m.store8 a v = if a + 1 ≤ m.size then some (m.write8 a v) else none := by
  by_cases h : a + 1 ≤ m.size
  · rw [if_pos h, Mem.store8_eq_some h]
  · rw [if_neg h, Mem.store8_eq_none (by omega)]
theorem Mem.store16_total (m : Mem) (a : Nat) (v : BitVec 16) :
    m.store16 a v = if a + 2 ≤ m.size then some (m.write16 a v) else none := by
  by_cases h : a + 2 ≤ m.size
  · rw [if_pos h, Mem.store16_eq_some h]
  · rw [if_neg h, Mem.store16_eq_none (by omega)]
theorem Mem.store32_total (m : Mem) (a : Nat) (v : BitVec 32) :
    m.store32 a v = if a + 4 ≤ m.size then some (m.write32 a v) else none := by
  by_cases h : a + 4 ≤ m.size
  · rw [if_pos h, Mem.store32_eq_some h]
  · rw [if_neg h, Mem.store32_eq_none (by omega)]
theorem Mem.store64_total (m : Mem) (a : Nat) (v : BitVec 64) :
    m.store64 a v = if a + 8 ≤ m.size then some (m.write64 a v) else none := by
  by_cases h : a + 8 ≤ m.size
  · rw [if_pos h, Mem.store64_eq_some h]
  · rw [if_neg h, Mem.store64_eq_none (by omega)]
theorem Mem.load8_total (m : Mem) (a : Nat) :
    m.load8 a = if a + 1 ≤ m.size then some (m.read8 a) else none := by
  by_cases h : a + 1 ≤ m.size
  · rw [if_pos h, Mem.load8_eq_some h]
  · rw [if_neg h, Mem.load8_eq_none (by omega)]
theorem Mem.load16_total (m : Mem) (a : Nat) :
    m.load16 a = if a + 2 ≤ m.size then some (m.read16 a) else none := by
  by_cases h : a + 2 ≤ m.size
  · rw [if_pos h, Mem.load16_eq_some h]
  · rw [if_neg h, Mem.load16_eq_none (by omega)]
theorem Mem.load32_total (m : Mem) (a : Nat) :
    m.load32 a = if a + 4 ≤ m.size then some (m.read32 a) else none := by
  by_cases h : a + 4 ≤ m.size
  · rw [if_pos h, Mem.load32_eq_some h]
  · rw [if_neg h, Mem.load32_eq_none (by omega)]
theorem Mem.load64_total (m : Mem) (a : Nat) :
    m.load64 a = if a + 8 ≤ m.size then some (m.read64 a) else none := by
  by_cases h : a + 8 ≤ m.size
  · rw [if_pos h, Mem.load64_eq_some h]
  · rw [if_neg h, Mem.load64_eq_none (by omega)]
attribute [w2l_sf low] Mem.store8_total Mem.store16_total Mem.store32_total Mem.store64_total
  Mem.load8_total Mem.load16_total Mem.load32_total Mem.load64_total
attribute [w2l_sf] optK_ite Nat.add_zero

/-- side conditions of the rules: bounds and disjointness, linear in the addresses -/
macro "w2l_disch" : tactic =>
  `(tactic| ((try simp only [Mem.size_write8, Mem.size_write16, Mem.size_write32, Mem.size_write64]); omega))

/-- simplify with the node equations `eqs` and the memory rules -/
syntax "w2l_sf " "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| w2l_sf [$eqs,*]) =>
    `(tactic| (simp (config := { contextual := true }) (disch := w2l_disch) only [$eqs,*, w2l_sf]; exact Hold.intro _))

/-! ### the view above an address -/

/-- what is visible of a memory at and above an address -/
structure MemView where
  size : Nat
  maxPages : Nat
  byte : Nat → UInt8

/-- the memory at and above `s` (below `s`: forgotten) -/
def Mem.above (s : Nat) (m : Mem) : MemView := ⟨m.size, m.maxPages, fun a => if s ≤ a then m.byte a else 0⟩

/-- a write seen through a view -/
def MemView.writeN (mv : MemView) (a n v : Nat) : MemView :=
  ⟨mv.size, mv.maxPages,
   fun j => if a ≤ j ∧ j < a + n ∧ j < mv.size then UInt8.ofNat (v / 256 ^ (j - a) % 256) else mv.byte j⟩
def MemView.write8 (mv : MemView) (a : Nat) (v : BitVec 8) : MemView := mv.writeN a 1 v.toNat
def MemView.write16 (mv : MemView) (a : Nat) (v : BitVec 16) : MemView := mv.writeN a 2 v.toNat
def MemView.write32 (mv : MemView) (a : Nat) (v : BitVec 32) : MemView := mv.writeN a 4 v.toNat
def MemView.write64 (mv : MemView) (a : Nat) (v : BitVec 64) : MemView := mv.writeN a 8 v.toNat

theorem Mem.above_writeN_below (m : Mem) (s a n v : Nat) (h : a + n ≤ s) :
    (m.writeN a n v).above s = m.above s := by
  simp only [Mem.above, Mem.size_writeN, Mem.maxPages_writeN, MemView.mk.injEq, true_and]
  funext j
  by_cases hj : s ≤ j
  · rw [if_pos hj, if_pos hj, Mem.byte_writeN_of_disjoint _ _ _ _ _ (Or.inr (by omega))]
  · rw [if_neg hj, if_neg hj]

theorem Mem.above_writeN_above (m : Mem) (s a n v : Nat) (h : s ≤ a) :
    (m.writeN a n v).above s = (m.above s).writeN a n v := by
  simp only [Mem.above, MemView.writeN, Mem.size_writeN, Mem.maxPages_writeN, MemView.mk.injEq, true_and]
  funext j
  by_cases hj : s ≤ j
  · rw [if_pos hj, if_pos hj, Mem.byte_writeN]; rfl
  · rw [if_neg hj, if_neg hj]
    exact (if_neg (by intro hc; omega)).symm

@[w2l_view] theorem Mem.above_write8_below {m : Mem} {s a : Nat} {v : BitVec 8} (h : a + 1 ≤ s) :
    (m.write8 a v).above s = m.above s := Mem.above_writeN_below _ _ _ _ _ h
@[w2l_view] theorem Mem.above_write16_below {m : Mem} {s a : Nat} {v : BitVec 16} (h : a + 2 ≤ s) :
    (m.write16 a v).above s = m.above s := Mem.above_writeN_below _ _ _ _ _ h
@[w2l_view] theorem Mem.above_write32_below {m : Mem} {s a : Nat} {v : BitVec 32} (h : a + 4 ≤ s) :
    (m.write32 a v).above s = m.above s := Mem.above_writeN_below _ _ _ _ _ h
@[w2l_view] theorem Mem.above_write64_below {m : Mem} {s a : Nat} {v : BitVec 64} (h : a + 8 ≤ s) :
    (m.write64 a v).above s = m.above s := Mem.above_writeN_below _ _ _ _ _ h
@[w2l_view] theorem Mem.above_write8_above {m : Mem} {s a : Nat} {v : BitVec 8} (h : s ≤ a) :
    (m.write8 a v).above s = (m.above s).write8 a v := Mem.above_writeN_above _ _ _ _ _ h
@[w2l_view] theorem Mem.above_write16_above {m : Mem} {s a : Nat} {v : BitVec 16} (h : s ≤ a) :
    (m.write16 a v).above s = (m.above s).write16 a v := Mem.above_writeN_above _ _ _ _ _ h
@[w2l_view] theorem Mem.above_write32_above {m : Mem} {s a : Nat} {v : BitVec 32} (h : s ≤ a) :
    (m.write32 a v).above s = (m.above s).write32 a v := Mem.above_writeN_above _ _ _ _ _ h
@[w2l_view] theorem Mem.above_write64_above {m : Mem} {s a : Nat} {v : BitVec 64} (h : s ≤ a) :
    (m.write64 a v).above s = (m.above s).write64 a v := Mem.above_writeN_above _ _ _ _ _ h

/-- an outcome as seen at and above an address -/
inductive FView
  | ok (vals : List Value) (mem : MemView) (globals : List Value)
  | trap | oof | invalid | unsupported

def FRes.view (s : Nat) : FRes → FView
  | .ok vs st => .ok vs (st.mem.above s) st.globals
  | .trap => .trap
  | .oof => .oof
  | .invalid => .invalid
  | .unsupported => .unsupported

@[w2l_view] theorem FRes.view_ok (s : Nat) (vs : List Value) (m : Mem) (gs : List Value) :
    FRes.view s (.ok vs ⟨m, gs⟩) = .ok vs (m.above s) gs := rfl
@[w2l_view] theorem FRes.view_trap (s : Nat) : FRes.view s .trap = .trap := rfl
@[w2l_view] theorem FRes.view_oof (s : Nat) : FRes.view s .oof = .oof := rfl
@[w2l_view] theorem FRes.view_invalid (s : Nat) : FRes.view s .invalid = .invalid := rfl
@[w2l_view] theorem FRes.view_unsupported (s : Nat) : FRes.view s .unsupported = .unsupported := rfl
@[w2l_view] theorem FRes.view_cond (s : Nat) (c : Bool) (a b : FRes) :
    FRes.view s (bif c then a else b) = bif c then FRes.view s a else FRes.view s b := by cases c <;> rfl
@[w2l_view] theorem FRes.view_ite (s : Nat) (c : Prop) [Decidable c] (a b : FRes) :
    FRes.view s (if c then a else b) = if c then FRes.view s a else FRes.view s b := by
  by_cases h : c <;> simp [h]
@[w2l_view] theorem FRes.view_optK {β : Type} (s : Nat) (o : Option β) (f : β → FRes) (d : FRes) :
    FRes.view s (optK o f d) = optK o (fun v => FRes.view s (f v)) (FRes.view s d) := by cases o <;> rfl

/-- push a view inward and drop the writes below it; closes a `w2l_summary` goal -/
syntax "w2l_view " "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| w2l_view [$eqs,*]) =>
    `(tactic| (simp (config := { contextual := true }) (disch := w2l_disch) only [$eqs,*, w2l_view, w2l_sf]; exact Hold.intro _))

end Wasm2Lean
