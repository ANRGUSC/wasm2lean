import Wasm2Lean

/-! Whole-result preservation under relocation of a closed graph of defined
functions. The graph can contain cycles. The only run-time induction is on
the common call budget, so the result also covers nonterminating functions. -/
namespace Relocate
open Wasm2Lean
variable {σ : Type}

abbrev Graph := List (Nat × Nat)

def dest (g : Graph) (f : Nat) : Nat :=
  (g.lookup f).getD 0

def member (g : Graph) (f : Nat) : Bool := (g.lookup f).isSome

def plainBlock : BlockType → Bool
  | .idx _ => false
  | _ => true

mutual
  def rename (g : Graph) : Instrs → Instrs
    | .nil => .nil
    | .cons i rest => .cons (renameInstr g i) (rename g rest)

  def renameInstr (g : Graph) : Instr → Instr
    | .block bt code => .block bt (rename g code)
    | .loop bt code => .loop bt (rename g code)
    | .ite bt yes no => .ite bt (rename g yes) (rename g no)
    | .call f => .call (dest g f)
    | i => i
end

mutual
  def closed (g : Graph) : Instrs → Bool
    | .nil => true
    | .cons i rest => allowed g i && closed g rest

  def allowed (g : Graph) : Instr → Bool
    | .block bt code | .loop bt code => plainBlock bt && closed g code
    | .ite bt yes no => plainBlock bt && closed g yes && closed g no
    | .call f => member g f
    | .callIndirect _ _ => false
    -- Host-managed table and segment instructions can depend on the module.
    | .other opc sub imms =>
      match TOp.ofOther opc sub imms with
      | some op => op.pure
      | none => true
    | _ => true
end

private theorem sameBlock (a b : Module) (bt : BlockType) (ok : plainBlock bt = true) :
    a.blockParams bt = b.blockParams bt ∧ a.blockResults bt = b.blockResults bt := by
  cases bt <;> first | exact ⟨rfl, rfl⟩ | contradiction

section
variable (a b : Module) (host : Host σ) (fuel : Nat) (g : Graph)
variable (globals : a.globalTypes = b.globalTypes)
variable (calls : ∀ f, member g f = true →
  a.funcType f = b.funcType (dest g f) ∧
  callFn (mkEnv a host fuel) f = callFn (mkEnv b host fuel) (dest g f))

-- code_eq passes both hypotheses through mutual recursion to instr_eq.
set_option linter.unusedSectionVars false
include globals calls
mutual
  theorem code_eq : ∀ code, closed g code = true →
      execK code (mkEnv a host fuel) = execK (rename g code) (mkEnv b host fuel)
    | .nil, _ => rfl
    | .cons i rest, h => by
      simp only [closed, Bool.and_eq_true] at h
      simp only [rename, execK, instr_eq i h.1, code_eq rest h.2]

  theorem instr_eq : ∀ i, allowed g i = true →
      execInstrK i (mkEnv a host fuel) = execInstrK (renameInstr g i) (mkEnv b host fuel)
    | .block bt body, h => by
      simp only [allowed, Bool.and_eq_true] at h
      have eq := sameBlock a b bt h.1
      simp only [renameInstr, execInstrK, code_eq body h.2]
      simp only [mkEnv, eq.1, eq.2]
    | .loop bt body, h => by
      simp only [allowed, Bool.and_eq_true] at h
      have eq := sameBlock a b bt h.1
      simp only [renameInstr, execInstrK, code_eq body h.2]
      simp only [mkEnv, eq.1, eq.2]
    | .ite bt yes no, h => by
      simp only [allowed, Bool.and_eq_true] at h
      have eq := sameBlock a b bt h.1.1
      simp only [renameInstr, execInstrK, code_eq yes h.1.2, code_eq no h.2]
      simp only [mkEnv, eq.1, eq.2]
    | .call f, h => by
      have eq := calls f h
      simp only [renameInstr, execInstrK, plainStep, eq.2]
      simp only [mkEnv, eq.1]
      rw [globals]
    | .callIndirect _ _, h => by contradiction
    | .other opc sub imms, h => by
      simp only [renameInstr, execInstrK, plainStep]
      cases FOp.ofOther opc sub imms <;> try rfl
      cases VOp.ofOther opc sub imms <;> try rfl
      cases ht : TOp.ofOther opc sub imms with
      | none => rfl
      | some op =>
        simp only [allowed, ht] at h
        cases op <;> first | rfl | contradiction
    | .iunop w _, _ | .ibinop w _, _ | .ieqz w, _ | .irelop w _, _ => by cases w <;> rfl
    | .cvt op, _ => by cases op <;> rfl
    | .unreachable, _ | .nop, _ | .br _, _ | .brIf _, _ | .brTable _ _, _ | .ret, _
    | .drop, _ | .select _, _ | .localGet _, _ | .localSet _, _ | .localTee _, _
    | .globalGet _, _ | .globalSet _, _ | .load _ _ _, _ | .store _ _ _, _
    | .memorySize, _ | .memoryGrow, _ | .memoryCopy, _ | .memoryFill, _ | .i32Const _, _
    | .i64Const _, _ | .f32Const _, _ | .f64Const _, _
    | .fnum _, _ => rfl
end
end

example : allowed [] (.select (some .i32)) = true := rfl
example : allowed [] (.other 0xD2 0 [7]) = true := rfl
example : allowed [] (.other 0x25 0 [0]) = false := rfl
example : allowed [] (.other 0xFC 8 [0]) = false := rfl

def checkFn (a b : Module) (g : Graph) (f : Nat) : Bool :=
  match a.funcs[f]?, b.funcs[dest g f]? with
  | some x, some y =>
    decide (a.funcType f = b.funcType (dest g f)) && decide (a.nResults x.type = b.nResults y.type) &&
    decide (x.locals = y.locals) && closed g x.body && decide (rename g x.body = y.body)
  | _, _ => false

def check (a b : Module) (g : Graph) : Bool :=
  decide (a.nImportedFuncs = 0) && decide (b.nImportedFuncs = 0) &&
  decide (a.globalTypes = b.globalTypes) && g.all (fun p => checkFn a b g p.1)

theorem preserve (a b : Module) (g : Graph) (h : check a b g = true)
    (host : Host σ) (fuel : Nat) :
    ∀ f, member g f = true → invoke host fuel a f = invoke host fuel b (dest g f) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨ha, hb⟩, hg⟩, hall⟩ := h
  have good (f : Nat) (hf : member g f = true) : checkFn a b g f = true := by
    unfold member at hf
    obtain ⟨p, hp, eq⟩ := List.lookup_isSome_iff.mp hf
    rw [beq_iff_eq.mp eq]
    exact hall p hp
  induction fuel with
  | zero => intros; rfl
  | succ fuel ih =>
    have calls : ∀ f, member g f = true →
        a.funcType f = b.funcType (dest g f) ∧
        callFn (mkEnv a host fuel) f = callFn (mkEnv b host fuel) (dest g f) := by
      intro f hf
      have pair := good f hf
      unfold checkFn at pair
      split at pair
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at pair
        exact ⟨pair.1.1.1.1, by
          funext args st
          simp [callFn, mkEnv, ha, hb, ih f hf]⟩
      · contradiction
    intro f hf
    have pair := good f hf
    unfold checkFn at pair
    split at pair
    · rename_i x y hx hy
      simp only [Bool.and_eq_true, decide_eq_true_eq] at pair
      obtain ⟨⟨⟨⟨_, results⟩, locals⟩, safe⟩, body⟩ := pair
      have same := code_eq a b host fuel g hg calls x.body safe
      rw [body] at same
      funext args st
      simp only [invoke, ha, hb, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, hx, hy,
        results, locals]
      exact congrFun (congrFun same _) _
    · contradiction

end Relocate
