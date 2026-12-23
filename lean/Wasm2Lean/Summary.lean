/-
  Wasm2Lean.Summary — simplified summaries of lifted functions.

  A lifted equation describes exactly what the code does, shadow-stack traffic
  included: an unoptimised build stores every local in its stack frame and loads it
  back.  The tools here turn such an equation into a *stack-free summary*:

  * `w2l_summary name binders : lhs := by tac` runs `tac` on `lhs` and records the
    result as `theorem name binders : lhs = rhs`.  The right-hand side is whatever the
    tactic arrives at; it is not written by the lifter.
  * `w2l_sf [eqs]` is the tactic for it: it rewrites with the node equations `eqs`,
    turns stores and loads into a bounds test and a total write or read, and resolves
    reads over writes whose ranges are disjoint (by `omega`).
  * `FRes.view lo hi r` is what is visible of an outcome `r` outside the address range
    `[lo, hi)`, the dead frame: `w2l_view` pushes the view to the leaves, where writes
    into the range disappear.
  * With `separating lo hi` the command finds the hypotheses itself: for every address the
    result reads or writes outside the frame it adds "this access is clear of `[lo, hi)`"
    and tries again, until the result is stable.  The hypotheses are part of the theorem.
  * With `avoiding x` the command fails unless no memory operation of the result has an
    address that mentions `x` (the stack pointer).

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
theorem Hold.of_eq {α : Sort u} {a b : α} (h : a = b) : Hold a b := h

namespace SummaryImpl
open Lean Meta

/-- memory operations: (name, position of the address argument, bytes accessed; 0 = not a
    fixed width) -/
def memOps : List (Name × Nat × Nat) :=
  [(``Mem.load8, 1, 1), (``Mem.load16, 1, 2), (``Mem.load32, 1, 4), (``Mem.load64, 1, 8), (``Mem.load128, 1, 16),
   (``Mem.store8, 1, 1), (``Mem.store16, 1, 2), (``Mem.store32, 1, 4), (``Mem.store64, 1, 8), (``Mem.store128, 1, 16),
   (``Mem.read8, 1, 1), (``Mem.read16, 1, 2), (``Mem.read32, 1, 4), (``Mem.read64, 1, 8), (``Mem.read128, 1, 16),
   (``Mem.write8, 1, 1), (``Mem.write16, 1, 2), (``Mem.write32, 1, 4), (``Mem.write64, 1, 8), (``Mem.write128, 1, 16),
   (``Mem.readN, 1, 0), (``Mem.writeN, 1, 0), (``Mem.copy, 1, 0), (``Mem.fill, 1, 0)]

/-- writes on views: (name, position of the address argument) -/
def viewOps : List (Name × Nat) :=
  [(`Wasm2Lean.MemView.write8, 1), (`Wasm2Lean.MemView.write16, 1), (`Wasm2Lean.MemView.write32, 1),
   (`Wasm2Lean.MemView.write64, 1), (`Wasm2Lean.MemView.write128, 1), (`Wasm2Lean.MemView.writeN, 1)]

/-- the addresses of the view writes of `e` -/
def viewWrites (e : Expr) : Array Expr := Id.run do
  let mut out : Array Expr := #[]
  let mut todo : Array Expr := #[e]
  let mut seen : Std.HashSet Expr := {}
  while !todo.isEmpty do
    let x := todo.back!
    todo := todo.pop
    if seen.contains x then continue
    seen := seen.insert x
    match x with
    | .app f a =>
      todo := (todo.push f).push a
      if let .const c _ := x.getAppFn then
        let args := x.getAppArgs
        for (c', i) in viewOps do
          if c == c' then
            if h : i < args.size then out := out.push args[i]
    | .lam _ t b _ => todo := (todo.push t).push b
    | .forallE _ t b _ => todo := (todo.push t).push b
    | .letE _ t v b _ => todo := ((todo.push t).push v).push b
    | .mdata _ b => todo := todo.push b
    | .proj _ _ b => todo := todo.push b
    | _ => pure ()
  return out

/-- the memory operations of `e` as (address, width) -/
def accesses (e : Expr) : Array (Expr × Nat) := Id.run do
  let mut out : Array (Expr × Nat) := #[]
  let mut todo : Array Expr := #[e]
  let mut seen : Std.HashSet Expr := {}
  while !todo.isEmpty do
    let x := todo.back!
    todo := todo.pop
    if seen.contains x then continue
    seen := seen.insert x
    match x with
    | .app f a =>
      todo := (todo.push f).push a
      if let .const c _ := x.getAppFn then
        let args := x.getAppArgs
        for (c', i, w) in memOps do
          if c == c' && args.size == (if c.getString!.startsWith "load" || c.getString!.startsWith "read" then 2 else 3) + (if w == 0 then 1 else 0) then
            if h : i < args.size then out := out.push (args[i], w)
    | .lam _ t b _ => todo := (todo.push t).push b
    | .forallE _ t b _ => todo := (todo.push t).push b
    | .letE _ t v b _ => todo := ((todo.push t).push v).push b
    | .mdata _ b => todo := todo.push b
    | .proj _ _ b => todo := todo.push b
    | _ => pure ()
  return out

/-- a subterm of `e` in which the variable `x` occurs, other than in the places where the
    stack pointer may show up in a stack-free result: the bounds of a view
    (`Mem.outside lo hi _`) and the globals of the final state (`FView.ok _ _ gs _`) -/
partial def stray (x : FVarId) (e : Expr) : Option Expr :=
  if !e.containsFVar x then none
  else match e with
    | .app .. =>
      let args := e.getAppArgs
      let fn := e.getAppFn
      let skip : Array Nat :=
        if fn.isConstOf `Wasm2Lean.Mem.outside && args.size == 3 then #[0, 1]
        else if fn.isConstOf `Wasm2Lean.FView.ok && args.size == 5 then #[3]
        else #[]
      Id.run do
        if let some r := stray x fn then return some r
        for i in [0:args.size] do
          if skip.contains i then continue
          if let some r := stray x args[i]! then
            return some (if r.isFVar then e else r)
        return none
    | .lam _ t b _ => (stray x t).orElse fun _ => stray x b
    | .forallE _ t b _ => (stray x t).orElse fun _ => stray x b
    | .letE _ t v b _ => ((stray x t).orElse fun _ => stray x v).orElse fun _ => stray x b
    | .mdata _ b => stray x b
    | .proj _ _ b => stray x b
    | _ => some e

end SummaryImpl

open Lean Elab Meta Command Term in
/-- `w2l_summary name binders : lhs := by tac`: adds `theorem name binders : lhs = rhs`, where
    `rhs` is what `tac` turns `lhs` into.  `tac` gets the goal `Hold lhs ?rhs` and has to
    close it (normally: rewrite `lhs`, then `exact Hold.intro _`).

    `around x lo hi`: the command adds hypotheses of its own.  `[lo, hi)` is the dead range
    below the stack pointer `x`.  For every memory operation of `rhs` whose address `e` is a
    term over the binders that does not mention `x`, and for every separation side condition
    about such an `e` that a rule needed and could not prove, it adds
    `e + width ≤ lo ∨ hi ≤ e` (the access is clear of the range) and runs `tac` again with
    the hypotheses in the context, until nothing new shows up.  The theorem is
    `∀ binders, hypotheses → lhs = rhs`; an information message gives their number.

    `avoiding x`: the command fails unless `rhs` is free of `x`, except as the bounds of the
    view and in the globals of the final state.  This is how "stack-free" is checked: `x` is
    the stack pointer, so no address, no value and no call argument of the result depends
    on it.

    `pruning`: a hypothesis among the binders that the proof does not use is left out of the
    theorem (the caller offers what may be needed: the stack pointer in range, the memory at
    least as large as declared; the theorem keeps what was needed).

    The command also fails when the tactic changes nothing.

    When `lhs` is a test (`Bool`) or a statement (`Prop`), the command reports what it came to
    and under which hypotheses (`w2l_result …`); for a test it also adds the definition
    `name.rhs` (the result as a function of the binders that are not hypotheses), and for a
    statement that came to `True` it also adds `name.holds : ∀ binders, hypotheses → lhs`. -/
elab "w2l_summary " name:ident bs:bracketedBinder* " : " lhs:term
    sep:((" around " ident term:max term:max)?) avoid:((" avoiding " ident)?) prune:((" pruning")?) " := " "by " tac:tacticSeq : command => do
  let ns ← getCurrNamespace
  let declName := ns ++ name.getId
  runTermElabM fun _ => do
    Term.elabBinders bs fun xs => do
      let lhsE ← Term.elabTerm lhs none
      Term.synthesizeSyntheticMVarsNoPostponing
      let lhsE ← instantiateMVars lhsE
      let α ← inferType lhsE
      let findBinder (x : Name) : TermElabM FVarId := do
        let some fv ← xs.findM? (fun v => do return (← v.fvarId!.getUserName) == x)
          | throwError "w2l_summary: no binder named {x}"
        pure fv.fvarId!
      let avoidFV : Option FVarId ← do
        if avoid.raw.getNumArgs > 0 then pure (some (← findBinder avoid.raw[1].getId)) else pure none
      let range : Option (FVarId × Expr × Expr) ← do
        if sep.raw.getNumArgs > 0 then
          let sp ← findBinder sep.raw[1].getId
          let lo ← Term.elabTermEnsuringType sep.raw[2] (mkConst ``Nat)
          let hi ← Term.elabTermEnsuringType sep.raw[3] (mkConst ``Nat)
          Term.synthesizeSyntheticMVarsNoPostponing
          pure (some (sp, ← instantiateMVars lo, ← instantiateMVars hi))
        else pure none
      let xsSet : Std.HashSet FVarId := xs.foldl (fun s v => s.insert v.fvarId!) {}
      let attempt (hyps : Array Expr) (round : Nat) : TermElabM (Array Expr) := do
        let decls := hyps.mapIdx fun i t => (Name.mkSimple s!"hsep{i}", fun (_ : Array Expr) => (pure t : TermElabM Expr))
        let more ← withLocalDeclsD decls fun hs => do
          SummaryImpl.sepLog.set #[]
          SummaryImpl.noteLog.set #[]
          let rhs ← mkFreshExprMVar α
          let goalTy ← mkAppM ``Hold #[lhsE, rhs]
          let goal ← mkFreshExprMVar goalTy
          let rest ← Tactic.run goal.mvarId! (Tactic.evalTactic tac)
          unless rest.isEmpty do
            throwError "w2l_summary: the tactic left goals{indentD (goalsToMessageData rest)}"
          let rhsI ← instantiateMVars rhs
          if rhsI.hasExprMVar then
            throwError "w2l_summary: the right-hand side was not determined{indentExpr rhsI}"
          let acc := SummaryImpl.accesses rhsI
          -- new separation hypotheses
          let mut new : Array Expr := #[]
          if let some (sp, lo, hi) := range then
            if round < 16 then
              let failed ← SummaryImpl.sepLog.get
              for (e, w) in acc ++ failed do
                if w == 0 || e.hasLooseBVars || e.containsFVar sp then continue
                if e.hasAnyFVar (fun fv => !xsSet.contains fv) then continue
                let h := mkApp2 (mkConst ``Or) (← mkAppM ``LE.le #[← mkAppM ``HAdd.hAdd #[e, mkNatLit w], lo]) (← mkAppM ``LE.le #[hi, e])
                unless hyps.contains h || new.contains h do new := new.push h
          unless new.isEmpty do return new
          if rhsI == lhsE then
            throwError "w2l_summary: the tactic made no progress on{indentExpr lhsE}"
          if let some fv := avoidFV then
            if let some e := SummaryImpl.stray fv rhsI then
              throwError "w2l_summary: the result still depends on the avoided variable, in{indentExpr e}\nresult:{indentExpr rhsI}"
          let prf ← instantiateMVars goal
          -- `pruning`: the hypotheses among the binders that the proof does not use are not
          -- part of the theorem
          let mut xs := xs
          let mut dropped : Array Name := #[]
          if prune.raw.getNumArgs > 0 then
            let mut keep : Array Expr := #[]
            for x in xs do
              if (← isProp (← inferType x)) && !prf.containsFVar x.fvarId! then
                dropped := dropped.push (← x.fvarId!.getUserName)
              else keep := keep.push x
            xs := keep
          let ty ← mkForallFVars (xs ++ hs) (← mkEq lhsE rhsI)
          let val ← mkLambdaFVars (xs ++ hs) (← mkAppM ``Hold.elim #[prf])
          let ty ← instantiateMVars ty
          let val ← instantiateMVars val
          addDecl (.thmDecl { name := declName, levelParams := [], type := ty, value := val })
          -- a test: its value as a function of the binders, `name.rhs` (for statements about it)
          if α.isConstOf ``Bool then
            let vars ← xs.filterM fun x => do return !(← isProp (← inferType x))
            let dval ← instantiateMVars (← mkLambdaFVars vars rhsI)
            let dty ← instantiateMVars (← inferType dval)
            addDecl (.defnDecl { name := declName ++ `rhs, levelParams := [], type := dty, value := dval,
                                 hints := .abbrev, safety := .safe })
            setReducibilityStatus (declName ++ `rhs) .reducible
            enableRealizationsForConst (declName ++ `rhs)
          -- a statement that came to `True`: also in its plain form, `name.holds : ∀ …, lhs`
          if α.isProp && rhsI.isConstOf ``True then
            let ty' ← instantiateMVars (← mkForallFVars (xs ++ hs) lhsE)
            let val' ← instantiateMVars (← mkLambdaFVars (xs ++ hs) (← mkAppM ``of_eq_true #[← mkAppM ``Hold.elim #[prf]]))
            addDecl (.thmDecl { name := declName ++ `holds, levelParams := [], type := ty', value := val' })
          let named ← xs.filterMapM fun x => do
            if (← isProp (← inferType x)) then return some (← x.fvarId!.getUserName) else return none
          logInfo m!"w2l_summary {name.getId}: {hyps.size} separation hypotheses{if named.isEmpty then "" else s!"; uses {named.toList}"}"
          -- a test (`Bool`) or a statement (`Prop`): say what it came to, for the tools that read the output
          if α.isProp || α.isConstOf ``Bool then
            let hypsMsg := MessageData.joinSep (hyps.toList.map fun h => m!"\nw2l_hyp {h}") ""
            let notes := String.join ((← SummaryImpl.noteLog.get).toList.map fun n => s!"\nw2l_note {n}")
            logInfo m!"w2l_result {name.getId}: {rhsI}\nw2l_hyps {hyps.size}{hypsMsg}{notes}\nw2l_end"
          return #[]
        return more
      let mut hyps : Array Expr := #[]
      for round in [0:18] do
        let more ← attempt hyps round
        if more.isEmpty then break
        hyps := hyps ++ more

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

attribute [w2l_sf] Mem.store8_eq_some Mem.store16_eq_some Mem.store32_eq_some Mem.store64_eq_some Mem.store128_eq_some
  Mem.load8_eq_some Mem.load16_eq_some Mem.load32_eq_some Mem.load64_eq_some Mem.load128_eq_some
  Mem.size_write8 Mem.size_write16 Mem.size_write32 Mem.size_write64 Mem.size_write128
  Mem.read8_write8_same Mem.read16_write16_same Mem.read32_write32_same Mem.read64_write64_same Mem.read128_write128_same
  Mem.read8_write8_disjoint Mem.read8_write16_disjoint Mem.read8_write32_disjoint Mem.read8_write64_disjoint
  Mem.read16_write8_disjoint Mem.read16_write16_disjoint Mem.read16_write32_disjoint Mem.read16_write64_disjoint
  Mem.read32_write8_disjoint Mem.read32_write16_disjoint Mem.read32_write32_disjoint Mem.read32_write64_disjoint
  Mem.read64_write8_disjoint Mem.read64_write16_disjoint Mem.read64_write32_disjoint Mem.read64_write64_disjoint
  Mem.read8_write128_disjoint Mem.read16_write128_disjoint Mem.read32_write128_disjoint Mem.read64_write128_disjoint
  Mem.read128_write8_disjoint Mem.read128_write16_disjoint Mem.read128_write32_disjoint Mem.read128_write64_disjoint Mem.read128_write128_disjoint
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
theorem Mem.store128_total (m : Mem) (a : Nat) (v : BitVec 128) :
    m.store128 a v = if a + 16 ≤ m.size then some (m.write128 a v) else none := by
  by_cases h : a + 16 ≤ m.size
  · rw [if_pos h, Mem.store128_eq_some h]
  · rw [if_neg h, Mem.store128_eq_none (by omega)]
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
theorem Mem.load128_total (m : Mem) (a : Nat) :
    m.load128 a = if a + 16 ≤ m.size then some (m.read128 a) else none := by
  by_cases h : a + 16 ≤ m.size
  · rw [if_pos h, Mem.load128_eq_some h]
  · rw [if_neg h, Mem.load128_eq_none (by omega)]

/-! Stores and loads under `optK`, rewritten from the outside (`↓`): the continuation is applied
    to the written memory before `simp` looks inside it, so no rule ever sees a bound memory.
    When the bounds follow from the hypotheses the test disappears; otherwise it stays. -/
@[w2l_sf ↓ high] theorem optK_store8_some {α : Type} (m : Mem) (a : Nat) (v : BitVec 8) (f : Mem → α) (d : α)
    (h : a + 1 ≤ m.size) : optK (m.store8 a v) f d = f (m.write8 a v) := by
  rw [Mem.store8_eq_some h]; rfl
@[w2l_sf ↓ low] theorem optK_store8_total {α : Type} (m : Mem) (a : Nat) (v : BitVec 8) (f : Mem → α) (d : α) :
    optK (m.store8 a v) f d = if a + 1 ≤ m.size then f (m.write8 a v) else d := by
  rw [Mem.store8_total, optK_ite]
@[w2l_sf ↓ high] theorem optK_load8_some {α : Type} (m : Mem) (a : Nat) (f : BitVec 8 → α) (d : α)
    (h : a + 1 ≤ m.size) : optK (m.load8 a) f d = f (m.read8 a) := by
  rw [Mem.load8_eq_some h]; rfl
@[w2l_sf ↓ low] theorem optK_load8_total {α : Type} (m : Mem) (a : Nat) (f : BitVec 8 → α) (d : α) :
    optK (m.load8 a) f d = if a + 1 ≤ m.size then f (m.read8 a) else d := by
  rw [Mem.load8_total, optK_ite]
@[w2l_sf ↓ high] theorem optK_store16_some {α : Type} (m : Mem) (a : Nat) (v : BitVec 16) (f : Mem → α) (d : α)
    (h : a + 2 ≤ m.size) : optK (m.store16 a v) f d = f (m.write16 a v) := by
  rw [Mem.store16_eq_some h]; rfl
@[w2l_sf ↓ low] theorem optK_store16_total {α : Type} (m : Mem) (a : Nat) (v : BitVec 16) (f : Mem → α) (d : α) :
    optK (m.store16 a v) f d = if a + 2 ≤ m.size then f (m.write16 a v) else d := by
  rw [Mem.store16_total, optK_ite]
@[w2l_sf ↓ high] theorem optK_load16_some {α : Type} (m : Mem) (a : Nat) (f : BitVec 16 → α) (d : α)
    (h : a + 2 ≤ m.size) : optK (m.load16 a) f d = f (m.read16 a) := by
  rw [Mem.load16_eq_some h]; rfl
@[w2l_sf ↓ low] theorem optK_load16_total {α : Type} (m : Mem) (a : Nat) (f : BitVec 16 → α) (d : α) :
    optK (m.load16 a) f d = if a + 2 ≤ m.size then f (m.read16 a) else d := by
  rw [Mem.load16_total, optK_ite]
@[w2l_sf ↓ high] theorem optK_store32_some {α : Type} (m : Mem) (a : Nat) (v : BitVec 32) (f : Mem → α) (d : α)
    (h : a + 4 ≤ m.size) : optK (m.store32 a v) f d = f (m.write32 a v) := by
  rw [Mem.store32_eq_some h]; rfl
@[w2l_sf ↓ low] theorem optK_store32_total {α : Type} (m : Mem) (a : Nat) (v : BitVec 32) (f : Mem → α) (d : α) :
    optK (m.store32 a v) f d = if a + 4 ≤ m.size then f (m.write32 a v) else d := by
  rw [Mem.store32_total, optK_ite]
@[w2l_sf ↓ high] theorem optK_load32_some {α : Type} (m : Mem) (a : Nat) (f : BitVec 32 → α) (d : α)
    (h : a + 4 ≤ m.size) : optK (m.load32 a) f d = f (m.read32 a) := by
  rw [Mem.load32_eq_some h]; rfl
@[w2l_sf ↓ low] theorem optK_load32_total {α : Type} (m : Mem) (a : Nat) (f : BitVec 32 → α) (d : α) :
    optK (m.load32 a) f d = if a + 4 ≤ m.size then f (m.read32 a) else d := by
  rw [Mem.load32_total, optK_ite]
@[w2l_sf ↓ high] theorem optK_store64_some {α : Type} (m : Mem) (a : Nat) (v : BitVec 64) (f : Mem → α) (d : α)
    (h : a + 8 ≤ m.size) : optK (m.store64 a v) f d = f (m.write64 a v) := by
  rw [Mem.store64_eq_some h]; rfl
@[w2l_sf ↓ high] theorem optK_store128_some {α : Type} (m : Mem) (a : Nat) (v : BitVec 128) (f : Mem → α) (d : α)
    (h : a + 16 ≤ m.size) : optK (m.store128 a v) f d = f (m.write128 a v) := by
  rw [Mem.store128_eq_some h]; rfl
@[w2l_sf ↓ low] theorem optK_store64_total {α : Type} (m : Mem) (a : Nat) (v : BitVec 64) (f : Mem → α) (d : α) :
    optK (m.store64 a v) f d = if a + 8 ≤ m.size then f (m.write64 a v) else d := by
  rw [Mem.store64_total, optK_ite]
@[w2l_sf ↓ low] theorem optK_store128_total {α : Type} (m : Mem) (a : Nat) (v : BitVec 128) (f : Mem → α) (d : α) :
    optK (m.store128 a v) f d = if a + 16 ≤ m.size then f (m.write128 a v) else d := by
  rw [Mem.store128_total, optK_ite]
@[w2l_sf ↓ high] theorem optK_load64_some {α : Type} (m : Mem) (a : Nat) (f : BitVec 64 → α) (d : α)
    (h : a + 8 ≤ m.size) : optK (m.load64 a) f d = f (m.read64 a) := by
  rw [Mem.load64_eq_some h]; rfl
@[w2l_sf ↓ high] theorem optK_load128_some {α : Type} (m : Mem) (a : Nat) (f : BitVec 128 → α) (d : α)
    (h : a + 16 ≤ m.size) : optK (m.load128 a) f d = f (m.read128 a) := by
  rw [Mem.load128_eq_some h]; rfl
@[w2l_sf ↓ low] theorem optK_load64_total {α : Type} (m : Mem) (a : Nat) (f : BitVec 64 → α) (d : α) :
    optK (m.load64 a) f d = if a + 8 ≤ m.size then f (m.read64 a) else d := by
  rw [Mem.load64_total, optK_ite]
@[w2l_sf ↓ low] theorem optK_load128_total {α : Type} (m : Mem) (a : Nat) (f : BitVec 128 → α) (d : α) :
    optK (m.load128 a) f d = if a + 16 ≤ m.size then f (m.read128 a) else d := by
  rw [Mem.load128_total, optK_ite]
attribute [w2l_sf] optK_ite Nat.add_zero

/-! ### `memory.grow` -/

@[w2l_sf ↓] theorem growK_total {α : Type} (m : Mem) (n : BitVec 32) (k : Mem → BitVec 32 → α) :
    growK m n k =
      if m.pages + n.toNat ≤ m.maxPages then k (m.grown n.toNat) (BitVec.ofNat 32 m.pages) else k m 0xFFFFFFFF#32 := by
  unfold growK
  by_cases h : m.pages + n.toNat ≤ m.maxPages
  · rw [if_pos h, Mem.grow_eq_some h]
  · rw [if_neg h, Mem.grow_eq_none (by omega)]
@[w2l_sf] theorem Mem.read8_grown (m : Mem) (n a : Nat) : (m.grown n).read8 a = m.read8 a :=
  Mem.read8_congr (fun _ _ => Mem.byte_grown _ _ _)
@[w2l_sf] theorem Mem.read16_grown (m : Mem) (n a : Nat) : (m.grown n).read16 a = m.read16 a :=
  Mem.read16_congr (fun _ _ => Mem.byte_grown _ _ _)
@[w2l_sf] theorem Mem.read32_grown (m : Mem) (n a : Nat) : (m.grown n).read32 a = m.read32 a :=
  Mem.read32_congr (fun _ _ => Mem.byte_grown _ _ _)
@[w2l_sf] theorem Mem.read64_grown (m : Mem) (n a : Nat) : (m.grown n).read64 a = m.read64 a :=
  Mem.read64_congr (fun _ _ => Mem.byte_grown _ _ _)
@[w2l_sf] theorem Mem.read128_grown (m : Mem) (n a : Nat) : (m.grown n).read128 a = m.read128 a :=
  Mem.read128_congr (fun _ _ => Mem.byte_grown _ _ _)
@[w2l_sf] theorem Mem.pages_grown (m : Mem) (n : Nat) : (m.grown n).pages = m.pages + n := by
  show (m.grown n).size / Mem.pageSize = m.size / Mem.pageSize + n
  rw [Mem.size_grown]
  exact Nat.add_mul_div_right _ _ (by decide)
attribute [w2l_sf] Mem.size_grown Mem.maxPages_grown
  Mem.maxPages_write8 Mem.maxPages_write16 Mem.maxPages_write32 Mem.maxPages_write64 Mem.maxPages_write128
  Mem.pages_write8 Mem.pages_write16 Mem.pages_write32 Mem.pages_write64 Mem.pages_write128

/-! ### calls

  A call site is `callRetK rts gts (g host fuel mem …) k trap oof invalid unsupported`.  For a
  callee with a summary, `w2l_summary` derives `g.callsx`: the same term with the summary
  pushed through, `k` applied at every leaf.  Callers use it from the outside (`↓`), so the
  continuation `k` is applied to the callee's final memory before `simp` looks inside it. -/

@[w2l_call] theorem callRetK_ok {σ α : Type} (rts gts : List ValType) (vs : List Value) (m : Mem) (gs : List Value)
    (w : World σ) (k : Tuple rts → Mem → Tuple gts → World σ → α) (t : Store σ → α) (x : BitVec 32 → Store σ → α)
    (o i u : α) :
    callRetK rts gts (.ok vs ⟨m, gs, w⟩) k t x o i u =
      match decodeTuple rts vs, decodeTuple gts gs with
      | some a, some b => k a m b w
      | _, _ => i := rfl
@[w2l_call] theorem callRetK_trap {σ α : Type} (rts gts : List ValType) (w : Store σ)
    (k : Tuple rts → Mem → Tuple gts → World σ → α) (t : Store σ → α) (x : BitVec 32 → Store σ → α) (o i u : α) :
    callRetK rts gts (.trap w) k t x o i u = t w := rfl
@[w2l_call] theorem callRetK_exit {σ α : Type} (rts gts : List ValType) (c : BitVec 32) (w : Store σ)
    (k : Tuple rts → Mem → Tuple gts → World σ → α) (t : Store σ → α) (x : BitVec 32 → Store σ → α) (o i u : α) :
    callRetK rts gts (.exit c w) k t x o i u = x c w := rfl
@[w2l_call] theorem callRetK_oof {σ α : Type} (rts gts : List ValType)
    (k : Tuple rts → Mem → Tuple gts → World σ → α) (t : Store σ → α) (x : BitVec 32 → Store σ → α) (o i u : α) :
    callRetK rts gts .oof k t x o i u = o := rfl
@[w2l_call] theorem callRetK_invalid {σ α : Type} (rts gts : List ValType)
    (k : Tuple rts → Mem → Tuple gts → World σ → α) (t : Store σ → α) (x : BitVec 32 → Store σ → α) (o i u : α) :
    callRetK rts gts .invalid k t x o i u = i := rfl
@[w2l_call] theorem callRetK_unsupported {σ α : Type} (rts gts : List ValType)
    (k : Tuple rts → Mem → Tuple gts → World σ → α) (t : Store σ → α) (x : BitVec 32 → Store σ → α) (o i u : α) :
    callRetK rts gts .unsupported k t x o i u = u := rfl
@[w2l_call] theorem callRetK_cond {σ α : Type} (rts gts : List ValType) (c : Bool) (a b : FRes σ)
    (k : Tuple rts → Mem → Tuple gts → World σ → α) (t : Store σ → α) (x : BitVec 32 → Store σ → α) (o i u : α) :
    callRetK rts gts (bif c then a else b) k t x o i u =
      bif c then callRetK rts gts a k t x o i u else callRetK rts gts b k t x o i u := by cases c <;> rfl
@[w2l_call] theorem callRetK_ite {σ α : Type} (rts gts : List ValType) (c : Prop) [Decidable c] (a b : FRes σ)
    (k : Tuple rts → Mem → Tuple gts → World σ → α) (t : Store σ → α) (x : BitVec 32 → Store σ → α) (o i u : α) :
    callRetK rts gts (if c then a else b) k t x o i u =
      if c then callRetK rts gts a k t x o i u else callRetK rts gts b k t x o i u := by
  by_cases h : c <;> simp [h]
@[w2l_call] theorem decodeTuple_nil : decodeTuple [] [] = some () := rfl
@[w2l_call] theorem decodeTuple_cons (t : ValType) (ts : List ValType) (v : Value) (vs : List Value) :
    decodeTuple (t :: ts) (v :: vs) =
      match decodeVal t v, decodeTuple ts vs with
      | some a, some b => some (a, b)
      | _, _ => none := rfl
@[w2l_call] theorem decodeVal_i32 (x : BitVec 32) : decodeVal .i32 (.i32 x) = some x := rfl
@[w2l_call] theorem decodeVal_i64 (x : BitVec 64) : decodeVal .i64 (.i64 x) = some x := rfl
@[w2l_call] theorem decodeVal_f32 (x : BitVec 32) : decodeVal .f32 (.f32 x) = some x := rfl
@[w2l_call] theorem decodeVal_f64 (x : BitVec 64) : decodeVal .f64 (.f64 x) = some x := rfl
@[w2l_call] theorem decodeVal_v128 (x : BitVec 128) : decodeVal .v128 (.v128 x) = some x := rfl

/-- the address of a local of the frame, as a number -/
@[w2l_sf] theorem toNat_sub_add_lit (x : BitVec 32) (n k : Nat) (h : n ≤ x.toNat) (hk : k ≤ n) :
    (x - BitVec.ofNat 32 n + BitVec.ofNat 32 k).toNat = x.toNat - n + k := by
  have := x.isLt
  have hn : n % 2 ^ 32 = n := Nat.mod_eq_of_lt (by omega)
  have hk' : k % 2 ^ 32 = k := Nat.mod_eq_of_lt (by omega)
  rw [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, hn, hk']
  omega

/-! ### the view outside an address range -/

/-- what is visible of a memory outside the range `[lo, hi)` -/
structure MemView where
  size : Nat
  maxPages : Nat
  lo : Nat
  hi : Nat
  byte : Nat → UInt8

/-- the memory outside `[lo, hi)` (inside: forgotten) -/
def Mem.outside (lo hi : Nat) (m : Mem) : MemView :=
  ⟨m.size, m.maxPages, lo, hi, fun a => if lo ≤ a ∧ a < hi then 0 else m.byte a⟩

/-- a write seen through a view: the part that falls into the forgotten range is not seen -/
def MemView.writeN (mv : MemView) (a n v : Nat) : MemView :=
  ⟨mv.size, mv.maxPages, mv.lo, mv.hi,
   fun j => if mv.lo ≤ j ∧ j < mv.hi then 0
            else if a ≤ j ∧ j < a + n ∧ j < mv.size then UInt8.ofNat (v / 256 ^ (j - a) % 256) else mv.byte j⟩
def MemView.write8 (mv : MemView) (a : Nat) (v : BitVec 8) : MemView := mv.writeN a 1 v.toNat
def MemView.write16 (mv : MemView) (a : Nat) (v : BitVec 16) : MemView := mv.writeN a 2 v.toNat
def MemView.write32 (mv : MemView) (a : Nat) (v : BitVec 32) : MemView := mv.writeN a 4 v.toNat
def MemView.write64 (mv : MemView) (a : Nat) (v : BitVec 64) : MemView := mv.writeN a 8 v.toNat
def MemView.write128 (mv : MemView) (a : Nat) (v : BitVec 128) : MemView := mv.writeN a 16 v.toNat

theorem MemView.lo_writeN (mv : MemView) (a n v : Nat) : (mv.writeN a n v).lo = mv.lo := rfl
theorem MemView.hi_writeN (mv : MemView) (a n v : Nat) : (mv.writeN a n v).hi = mv.hi := rfl
theorem MemView.lo_outside (m : Mem) (lo hi : Nat) : (m.outside lo hi).lo = lo := rfl
theorem MemView.hi_outside (m : Mem) (lo hi : Nat) : (m.outside lo hi).hi = hi := rfl

/-- a view is well formed when it shows nothing inside its range (views of memories are) -/
def MemView.WF (mv : MemView) : Prop := ∀ j, mv.lo ≤ j → j < mv.hi → mv.byte j = 0
theorem MemView.wf_outside (m : Mem) (lo hi : Nat) : (m.outside lo hi).WF := by
  intro j h1 h2; simp only [Mem.outside]; rw [if_pos ⟨h1, h2⟩]
theorem MemView.wf_writeN (mv : MemView) (a n v : Nat) : (mv.writeN a n v).WF := by
  intro j h1 h2; simp only [MemView.writeN] at h1 h2 ⊢; rw [if_pos ⟨h1, h2⟩]

/-- views commute with writes, whatever the address -/
theorem Mem.outside_writeN (m : Mem) (lo hi a n v : Nat) :
    (m.writeN a n v).outside lo hi = (m.outside lo hi).writeN a n v := by
  have hb : ∀ j, (if lo ≤ j ∧ j < hi then (0 : UInt8) else (m.writeN a n v).byte j) =
      (if lo ≤ j ∧ j < hi then 0
       else if a ≤ j ∧ j < a + n ∧ j < m.size then UInt8.ofNat (v / 256 ^ (j - a) % 256)
       else (if lo ≤ j ∧ j < hi then 0 else m.byte j)) := by
    intro j
    by_cases hj : lo ≤ j ∧ j < hi
    · rw [if_pos hj, if_pos hj]
    · rw [if_neg hj, if_neg hj, if_neg hj, Mem.byte_writeN]
  show MemView.mk _ _ _ _ _ = MemView.mk _ _ _ _ _
  congr 1
  · exact Mem.size_writeN _ _ _ _
  · funext j; exact hb j

/-- a write into the forgotten range is not seen -/
theorem MemView.writeN_dead (mv : MemView) (a n v : Nat) (hw : mv.WF) (h1 : mv.lo ≤ a) (h2 : a + n ≤ mv.hi) :
    mv.writeN a n v = mv := by
  cases mv with
  | mk size maxPages lo hi byte =>
    simp only [MemView.writeN, MemView.mk.injEq, true_and]
    funext j
    by_cases hj : lo ≤ j ∧ j < hi
    · rw [if_pos hj]; exact (hw j hj.1 hj.2).symm
    · rw [if_neg hj]
      exact if_neg (by intro hc; apply hj; simp only at h1 h2; omega)

theorem MemView.writeN_dead' (m : Mem) (lo hi a n v : Nat) (h1 : lo ≤ a) (h2 : a + n ≤ hi) :
    (m.outside lo hi).writeN a n v = m.outside lo hi :=
  MemView.writeN_dead _ _ _ _ (MemView.wf_outside _ _ _) h1 h2

@[w2l_view] theorem Mem.outside_write8 (m : Mem) (lo hi a : Nat) (v : BitVec 8) :
    (m.write8 a v).outside lo hi = (m.outside lo hi).write8 a v := Mem.outside_writeN _ _ _ _ _ _
@[w2l_view] theorem Mem.outside_write16 (m : Mem) (lo hi a : Nat) (v : BitVec 16) :
    (m.write16 a v).outside lo hi = (m.outside lo hi).write16 a v := Mem.outside_writeN _ _ _ _ _ _
@[w2l_view] theorem Mem.outside_write32 (m : Mem) (lo hi a : Nat) (v : BitVec 32) :
    (m.write32 a v).outside lo hi = (m.outside lo hi).write32 a v := Mem.outside_writeN _ _ _ _ _ _
@[w2l_view] theorem Mem.outside_write64 (m : Mem) (lo hi a : Nat) (v : BitVec 64) :
    (m.write64 a v).outside lo hi = (m.outside lo hi).write64 a v := Mem.outside_writeN _ _ _ _ _ _
@[w2l_view] theorem Mem.outside_write128 (m : Mem) (lo hi a : Nat) (v : BitVec 128) :
    (m.write128 a v).outside lo hi = (m.outside lo hi).write128 a v := Mem.outside_writeN _ _ _ _ _ _

/-- a view of a grown memory -/
def MemView.grown (mv : MemView) (n : Nat) : MemView := ⟨mv.size + n * Mem.pageSize, mv.maxPages, mv.lo, mv.hi, mv.byte⟩
theorem MemView.wf_grown (mv : MemView) (n : Nat) (h : mv.WF) : (mv.grown n).WF := h
theorem MemView.lo_grown (mv : MemView) (n : Nat) : (mv.grown n).lo = mv.lo := rfl
theorem MemView.hi_grown (mv : MemView) (n : Nat) : (mv.grown n).hi = mv.hi := rfl
@[w2l_view] theorem Mem.outside_grown (m : Mem) (lo hi n : Nat) :
    (m.grown n).outside lo hi = (m.outside lo hi).grown n := by
  show MemView.mk _ _ _ _ _ = MemView.mk _ _ _ _ _
  congr 1
  · exact Mem.size_grown _ _
  · funext j; rw [Mem.byte_grown]; rfl

/-- dead writes, on a view that is a memory's view followed by writes -/
theorem MemView.wf_write8 (mv : MemView) (a : Nat) (v : BitVec 8) : (mv.write8 a v).WF := MemView.wf_writeN _ _ _ _
theorem MemView.wf_write16 (mv : MemView) (a : Nat) (v : BitVec 16) : (mv.write16 a v).WF := MemView.wf_writeN _ _ _ _
theorem MemView.wf_write32 (mv : MemView) (a : Nat) (v : BitVec 32) : (mv.write32 a v).WF := MemView.wf_writeN _ _ _ _
theorem MemView.wf_write64 (mv : MemView) (a : Nat) (v : BitVec 64) : (mv.write64 a v).WF := MemView.wf_writeN _ _ _ _
theorem MemView.wf_write128 (mv : MemView) (a : Nat) (v : BitVec 128) : (mv.write128 a v).WF := MemView.wf_writeN _ _ _ _

/-- well-formedness of the views that occur: decided by the shape -/
macro "w2l_wf" : tactic =>
  `(tactic| first | exact MemView.wf_outside _ _ _ | exact MemView.wf_write8 _ _ _ | exact MemView.wf_write16 _ _ _
                  | exact MemView.wf_write32 _ _ _ | exact MemView.wf_write64 _ _ _ | exact MemView.wf_write128 _ _ _
                  | exact MemView.wf_grown _ _ (MemView.wf_outside _ _ _)
                  | exact MemView.wf_grown _ _ (MemView.wf_write8 _ _ _) | exact MemView.wf_grown _ _ (MemView.wf_write16 _ _ _)
                  | exact MemView.wf_grown _ _ (MemView.wf_write32 _ _ _) | exact MemView.wf_grown _ _ (MemView.wf_write64 _ _ _)
                  | exact MemView.wf_grown _ _ (MemView.wf_write128 _ _ _))

@[w2l_view] theorem MemView.write8_dead (mv : MemView) (a : Nat) (v : BitVec 8) (hw : mv.WF)
    (h1 : mv.lo ≤ a) (h2 : a + 1 ≤ mv.hi) : mv.write8 a v = mv := MemView.writeN_dead _ _ _ _ hw h1 h2
@[w2l_view] theorem MemView.write16_dead (mv : MemView) (a : Nat) (v : BitVec 16) (hw : mv.WF)
    (h1 : mv.lo ≤ a) (h2 : a + 2 ≤ mv.hi) : mv.write16 a v = mv := MemView.writeN_dead _ _ _ _ hw h1 h2
@[w2l_view] theorem MemView.write32_dead (mv : MemView) (a : Nat) (v : BitVec 32) (hw : mv.WF)
    (h1 : mv.lo ≤ a) (h2 : a + 4 ≤ mv.hi) : mv.write32 a v = mv := MemView.writeN_dead _ _ _ _ hw h1 h2
@[w2l_view] theorem MemView.write64_dead (mv : MemView) (a : Nat) (v : BitVec 64) (hw : mv.WF)
    (h1 : mv.lo ≤ a) (h2 : a + 8 ≤ mv.hi) : mv.write64 a v = mv := MemView.writeN_dead _ _ _ _ hw h1 h2
@[w2l_view] theorem MemView.write128_dead (mv : MemView) (a : Nat) (v : BitVec 128) (hw : mv.WF)
    (h1 : mv.lo ≤ a) (h2 : a + 16 ≤ mv.hi) : mv.write128 a v = mv := MemView.writeN_dead _ _ _ _ hw h1 h2

open Lean Elab Tactic Meta in
/-- `omega`, after dropping the separation hypotheses `e + w ≤ lo ∨ hi ≤ e` whose address `e`
    does not occur in the goal (`omega` splits every disjunction it is given).  A goal that is
    itself a separation condition and cannot be proved is noted for `w2l_summary`. -/
elab "w2l_omega" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let mut drop : Array FVarId := #[]
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if ty.isAppOfArity ``Or 2 then
      let r := ty.getArg! 1
      if r.isAppOfArity ``LE.le 4 then
        let e := r.getArg! 3
        unless (t.find? (· == e)).isSome do drop := drop.push d.fvarId
  let g' ← g.tryClearMany drop
  setGoals [g']
  try
    evalTactic (← `(tactic| omega))
  catch ex =>
    if t.isAppOfArity ``Or 2 then
      let l := t.getArg! 0
      let r := t.getArg! 1
      if l.isAppOfArity ``LE.le 4 && r.isAppOfArity ``LE.le 4 then
        let e := r.getArg! 3
        let lhs := l.getArg! 2
        if lhs.isAppOfArity ``HAdd.hAdd 6 && lhs.getArg! 4 == e then
          if let some w := (lhs.getArg! 5).nat? then
            SummaryImpl.sepLog.modify (·.push (e, w))
        else if let (some n, some m) := (lhs.nat?, e.nat?) then
          -- a constant address: `m + w` has been evaluated to the literal `n`
          if m < n then SummaryImpl.sepLog.modify (·.push (e, n - m))
    throw ex

open Lean Elab Tactic Meta in
/-- The side condition `host.indirect = none` of a call through the table (`ciT` in
    `Props.lean`), closed by the hypothesis of the statement.  Only that shape, and matched
    syntactically: `assumption` or `show` would unify every side condition with the context
    (slow on large terms, and it changes which rewrites apply, and so the summaries). -/
elab "w2l_hp" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let some (_, lhs, _) := t.eq? | throwError "w2l_hp: not an equation"
  unless lhs.isAppOf ``Wasm2Lean.Host.indirect do throwError "w2l_hp: not `host.indirect = _`"
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let dt ← instantiateMVars d.type
    if dt == t then
      g.assign d.toExpr
      return
  throwError "w2l_hp: no such hypothesis"

/-- side conditions of the rules: bounds and disjointness, linear in the addresses; and the
    hypothesis `host.indirect = none` of a statement with a call through the table -/
macro "w2l_disch" : tactic =>
  `(tactic| first
      | w2l_hp
      | w2l_wf
      | ((try simp (disch := omega) only [toNat_sub_add_lit, toNat_sub_lit, Nat.add_zero,
                Mem.size_write8, Mem.size_write16, Mem.size_write32, Mem.size_write64, Mem.size_write128,
                MemView.lo_writeN, MemView.hi_writeN, MemView.lo_outside, MemView.hi_outside,
                MemView.lo_grown, MemView.hi_grown, Mem.size_grown,
                MemView.write8, MemView.write16, MemView.write32, MemView.write64, MemView.write128]);
         w2l_omega))

/-- `w2l_disch`, and constant addresses evaluated (`1024 + 4` to `1028`), so that a separation
    condition on a constant address is recorded by `w2l_omega`.  For the properties of
    `Props.lean` (`wasm2lean prove`, `equiv`); the stack-free summaries keep `w2l_disch`, on
    which evaluating the constants costs time (one function of the dev split went from 27 s to
    over 10 minutes) and one summary. -/
macro "w2l_dischc" : tactic =>
  `(tactic| first
      | w2l_hp
      | w2l_wf
      | ((try simp (disch := omega) only [toNat_sub_add_lit, toNat_sub_lit, Nat.add_zero, BitVec.reduceToNat, Nat.reduceAdd,
                Mem.size_write8, Mem.size_write16, Mem.size_write32, Mem.size_write64, Mem.size_write128,
                MemView.lo_writeN, MemView.hi_writeN, MemView.lo_outside, MemView.hi_outside,
                MemView.lo_grown, MemView.hi_grown, Mem.size_grown,
                MemView.write8, MemView.write16, MemView.write32, MemView.write64, MemView.write128]);
         w2l_omega))

/-- Step limit of the summary tactics.  Since a trap carries the store, every trapping
    alternative of a summary contains the memory at that point, and `simp` walks all of it;
    the default of 100,000 steps was reached by one function of the dev split
    (`c/utf8`, `wopt-O3`, function 2: 80 s, well within this limit). -/
abbrev w2l_steps : Nat := 4000000

/-- simplify with the node equations `eqs` and the memory rules -/
syntax "w2l_sf " "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| w2l_sf [$eqs,*]) =>
    `(tactic| (simp (config := { contextual := true, failIfUnchanged := false, maxSteps := w2l_steps }) (disch := w2l_disch) only [$eqs,*, w2l_sf, w2l_call, ↓reduceIte]; exact Hold.intro _))

/-- push the continuation of a call through the callee's summary `eqs` -/
syntax "w2l_call " "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| w2l_call [$eqs,*]) =>
    `(tactic| (simp (config := { contextual := true, failIfUnchanged := false, maxSteps := w2l_steps }) (disch := w2l_disch) only [$eqs,*, w2l_call, ↓reduceIte]; exact Hold.intro _))

/-- `w2l_call` with `w2l_dischc`, for the properties of `Props.lean` -/
syntax "w2l_callc " "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| w2l_callc [$eqs,*]) =>
    `(tactic| (simp (config := { contextual := true, failIfUnchanged := false, maxSteps := w2l_steps }) (disch := w2l_dischc) only [$eqs,*, w2l_call, ↓reduceIte]; exact Hold.intro _))

/-- An outcome as seen outside an address range.  The view of a return keeps the memory
    outside the range and the globals; the view of a trap or an exit keeps the world only
    (the host state and the trace).  A stack-free summary therefore describes the memory
    and the globals of **successful returns**; the store of a trap is in the node equations
    (`.trap ⟨mem, globals, w⟩`) and in the frame contract, not in the view. -/
inductive FView (σ : Type)
  | ok (vals : List Value) (mem : MemView) (globals : List Value) (world : World σ)
  | trap (world : World σ)
  | exit (code : BitVec 32) (world : World σ)
  | oof | invalid | unsupported

def FRes.view {σ : Type} (lo hi : Nat) : FRes σ → FView σ
  | .ok vs st => .ok vs (st.mem.outside lo hi) st.globals st.world
  | .trap st => .trap st.world
  | .exit c st => .exit c st.world
  | .oof => .oof
  | .invalid => .invalid
  | .unsupported => .unsupported

variable {σ : Type}

@[w2l_view] theorem FRes.view_ok (lo hi : Nat) (vs : List Value) (m : Mem) (gs : List Value) (w : World σ) :
    FRes.view lo hi (.ok vs ⟨m, gs, w⟩) = .ok vs (m.outside lo hi) gs w := rfl
@[w2l_view] theorem FRes.view_trap (lo hi : Nat) (m : Mem) (gs : List Value) (w : World σ) :
    FRes.view lo hi (.trap ⟨m, gs, w⟩) = .trap w := rfl
@[w2l_view] theorem FRes.view_exit (lo hi : Nat) (c : BitVec 32) (m : Mem) (gs : List Value) (w : World σ) :
    FRes.view lo hi (.exit c ⟨m, gs, w⟩) = .exit c w := rfl
@[w2l_view] theorem FRes.view_oof (lo hi : Nat) : FRes.view lo hi (.oof : FRes σ) = .oof := rfl
@[w2l_view] theorem FRes.view_invalid (lo hi : Nat) : FRes.view lo hi (.invalid : FRes σ) = .invalid := rfl
@[w2l_view] theorem FRes.view_unsupported (lo hi : Nat) : FRes.view lo hi (.unsupported : FRes σ) = .unsupported := rfl
@[w2l_view] theorem FRes.view_cond (lo hi : Nat) (c : Bool) (a b : FRes σ) :
    FRes.view lo hi (bif c then a else b) = bif c then FRes.view lo hi a else FRes.view lo hi b := by cases c <;> rfl
@[w2l_view] theorem FRes.view_ite (lo hi : Nat) (c : Prop) [Decidable c] (a b : FRes σ) :
    FRes.view lo hi (if c then a else b) = if c then FRes.view lo hi a else FRes.view lo hi b := by
  by_cases h : c <;> simp [h]
@[w2l_view] theorem FRes.view_optK {β : Type} (lo hi : Nat) (o : Option β) (f : β → FRes σ) (d : FRes σ) :
    FRes.view lo hi (optK o f d) = optK o (fun v => FRes.view lo hi (f v)) (FRes.view lo hi d) := by cases o <;> rfl

/-- push a view inward and drop the writes into its range; closes a `w2l_summary` goal -/
syntax "w2l_view " "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| w2l_view [$eqs,*]) =>
    `(tactic| (simp (config := { contextual := true, failIfUnchanged := false, maxSteps := w2l_steps }) (disch := w2l_disch) only [$eqs,*, w2l_view, w2l_sf, ↓reduceIte]; exact Hold.intro _))

end Wasm2Lean
