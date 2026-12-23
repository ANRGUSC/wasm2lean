/- The reference interpreter's fuel is a bound, not an observable input.
   If execution does not run out of fuel, increasing the bound preserves the
   entire result, including memory and host traces on a trap or exit. -/
import Wasm2Lean.Direct

namespace Wasm2Lean
namespace Fuel
variable {σ : Type}
def weaker (r s : Res σ) : Prop := r = .oof ∨ r = s
def fweaker (r s : FRes σ) : Prop := r = .oof ∨ r = s

theorem block_weaker (n : Nat) (ss : List Value) {a b : Res σ} (h : weaker a b) :
    weaker (blockR n ss a) (blockR n ss b) := by
  rcases h with h | h
  · subst a; exact Or.inl rfl
  · subst a; exact Or.inr rfl

theorem loop_weaker (a b : Config σ → Res σ) (h : ∀ c, weaker (a c) (b c))
    (np nr : Nat) (ss : List Value) :
    ∀ f g c, f ≤ g → weaker (loopD a np nr ss f c) (loopD b np nr ss g c)
  | 0, _, _, _ => Or.inl rfl
  | f+1, 0, _, hf => by omega
  | f+1, g+1, c, hf => by
      rw [loopD, loopD]
      rcases h c with hr | hr
      · rw [hr]; exact Or.inl rfl
      · rw [← hr]
        cases hc : a c with
        | br label c' =>
          cases label with
          | zero => exact loop_weaker a b h np nr ss f g _ (by omega)
          | succ _ => exact Or.inr rfl
        | _ => exact Or.inr rfl

section
variable (m : Module) (host : Host σ) (lo hi : Nat)
variable (callA callB : Nat → List Value → Store σ → FRes σ)
local notation "EA" => (Env.mk m callA host lo)
local notation "EB" => (Env.mk m callB host hi)

theorem callFn_weaker
    (h : ∀ f args st, fweaker (callA f args st) (callB f args st))
    (f) (args) (st) : fweaker (callFnD EA f args st) (callFnD EB f args st) := by
  simp only [callFnD]
  split <;> first | exact Or.inr rfl | exact h f args st

theorem callIndirect_weaker
    (h : ∀ f args st, fweaker (callA f args st) (callB f args st))
    (tb) (ft) (i) (args) (st) :
    fweaker (callIndirectFn EA tb ft i args st) (callIndirectFn EB tb ft i args st) := by
  unfold callIndirectFn
  cases host.indirect with
  | some _ => exact Or.inr rfl
  | none =>
    simp only
    split
    · exact Or.inr rfl
    · split
      · exact Or.inr rfl
      · split
        · exact callFn_weaker m host lo hi callA callB h _ args st
        · exact Or.inr rfl

theorem callReturn_weaker (ft : FuncType) (a b : List Value → Store σ → FRes σ)
    (h : ∀ args st, fweaker (a args st) (b args st)) (stack locals : List Value) (st : Store σ) :
    weaker (callD EA ft a stack locals st) (callD EB ft b stack locals st) := by
  simp only [callD_eq]
  rcases h ((stack.take ft.params.length).reverse) st with ha | ha
  · rw [ha]; exact Or.inl rfl
  · rw [ha]; exact Or.inr rfl

mutual
  theorem exec_weaker (hf : lo ≤ hi)
      (h : ∀ f args st, fweaker (callA f args st) (callB f args st)) :
      ∀ is c, weaker (exec is EA c) (exec is EB c)
    | .nil, _ => Or.inr rfl
    | .cons i is, c => by
      simp only [exec]
      rcases instr_weaker hf h i c with ho | he
      · rw [ho]; exact Or.inl rfl
      · rw [← he]
        cases execInstr i EA c with
        | ok c' => exact exec_weaker hf h is c'
        | _ => exact Or.inr rfl

  theorem instr_weaker (hf : lo ≤ hi)
      (h : ∀ f args st, fweaker (callA f args st) (callB f args st)) :
      ∀ i c, weaker (execInstr i EA c) (execInstr i EB c)
    | .block bt body, c => by
      simp only [execInstr]
      exact block_weaker _ _ (exec_weaker hf h body _)
    | .loop bt body, c => by
      simp only [execInstr]
      exact loop_weaker _ _ (exec_weaker hf h body) _ _ _ lo hi _ hf
    | .ite bt thn els, c => by
      cases hs : c.stack with
      | nil => simp only [execInstr, hs]; exact Or.inr rfl
      | cons v stk =>
        cases v with
        | i32 v =>
          simp only [execInstr, hs]
          cases I32.isZero v with
          | false => exact block_weaker _ _ (exec_weaker hf h thn _)
          | true => exact block_weaker _ _ (exec_weaker hf h els _)
        | _ => simp only [execInstr, hs]; exact Or.inr rfl
    | .call n, c => by
      simp only [execInstr, step]
      cases m.funcType n with
      | none => exact Or.inr rfl
      | some ft =>
        exact callReturn_weaker m host lo hi callA callB ft _ _
          (callFn_weaker m host lo hi callA callB h n) _ _ _
    | .callIndirect ty tb, c => by
      simp only [execInstr, step]
      cases m.types[ty]? with
      | none => exact Or.inr rfl
      | some ft =>
        cases c.stack with
        | nil => exact Or.inr rfl
        | cons v stk =>
          cases v with
          | i32 n =>
            exact callReturn_weaker m host lo hi callA callB ft _ _
              (callIndirect_weaker m host lo hi callA callB h tb ft n) _ _ _
          | _ => exact Or.inr rfl
    | .iunop w _, _ | .ibinop w _, _ | .ieqz w, _ | .irelop w _, _ =>
      by cases w <;> exact Or.inr rfl
    | .cvt op, _ => by cases op <;> exact Or.inr rfl
    | .unreachable, _ | .nop, _ | .br _, _ | .brIf _, _ | .brTable _ _, _ | .ret, _
    | .drop, _ | .select _, _ | .localGet _, _ | .localSet _, _ | .localTee _, _
    | .globalGet _, _ | .globalSet _, _ | .load _ _ _, _ | .store _ _ _, _
    | .memorySize, _ | .memoryGrow, _ | .memoryCopy, _ | .memoryFill, _ | .i32Const _, _
    | .i64Const _, _ | .f32Const _, _ | .f64Const _, _
    | .fnum _, _ | .other _ _ _, _ => Or.inr rfl
end
end

theorem invokeD_weaker (host : Host σ) (m : Module) :
    ∀ lo hi f args st, lo ≤ hi →
      fweaker (invokeD host lo m f args st) (invokeD host hi m f args st)
  | 0, _, _, _, _, _ => Or.inl rfl
  | lo+1, 0, _, _, _, hf => by omega
  | lo+1, hi+1, f, args, st, hf => by
    simp only [invokeD]
    split
    · exact Or.inr rfl
    · split
      · rename_i fn _
        have hf' : lo ≤ hi := by omega
        have pred := fun f' as' st' => invokeD_weaker host m lo hi f' as' st' hf'
        have h := exec_weaker m host lo hi (invokeD host lo m) (invokeD host hi m) hf' pred fn.body
            ⟨[], args ++ fn.locals.map ValType.zero, st⟩
        rcases h with ho | he
        · rw [ho]; exact Or.inl rfl
        · rw [he]; exact Or.inr rfl
      · exact Or.inr rfl

/-- All non-exhausted invocations are stable under additional fuel. This
    theorem does not assert termination, successful return, or valid code. -/
theorem invoke_stable (host : Host σ) (m : Module) (lo hi f args st)
    (hle : lo ≤ hi) (done : invoke host lo m f args st ≠ .oof) :
    invoke host lo m f args st = invoke host hi m f args st := by
  simp only [invoke_eq] at done ⊢
  exact (invokeD_weaker host m lo hi f args st hle).resolve_left done

/-- A shared-fuel equivalence implies agreement for two independent fuel
    choices once both executions have a result other than fuel exhaustion. -/
theorem equivalent_if_completed (hostA hostB : Host σ) (A B : Module)
    (fa fb : Nat) (argsA argsB : List Value) (stA stB : Store σ)
    (same : ∀ fuel, invoke hostA fuel A fa argsA stA = invoke hostB fuel B fb argsB stB)
    (a b : Nat)
    (a_done : invoke hostA a A fa argsA stA ≠ .oof)
    (b_done : invoke hostB b B fb argsB stB ≠ .oof) :
    invoke hostA a A fa argsA stA = invoke hostB b B fb argsB stB :=
  (invoke_stable hostA A a (max a b) fa argsA stA (Nat.le_max_left _ _) a_done).trans
    ((same (max a b)).trans
      (invoke_stable hostB B b (max a b) fb argsB stB (Nat.le_max_right _ _) b_done).symm)

/-- Proving that one build does not exhaust fuel at a known bound suffices,
    together with shared-fuel equality, to handle any independent larger bounds. -/
theorem equivalent_above (hostA hostB : Host σ) (A B : Module)
    (fa fb : Nat) (argsA argsB : List Value) (stA stB : Store σ)
    (same : ∀ fuel, invoke hostA fuel A fa argsA stA = invoke hostB fuel B fb argsB stB)
    (bound a b : Nat) (ha : bound ≤ a) (hb : bound ≤ b)
    (done : invoke hostA bound A fa argsA stA ≠ .oof) :
    invoke hostA a A fa argsA stA = invoke hostB b B fb argsB stB := by
  have notB : invoke hostB bound B fb argsB stB ≠ .oof := by
    rw [← same bound]; exact done
  exact (invoke_stable hostA A bound a fa argsA stA ha done).symm.trans
    ((same bound).trans (invoke_stable hostB B bound b fb argsB stB hb notB))

#print axioms invoke_stable
#print axioms equivalent_if_completed
#print axioms equivalent_above
end Fuel
end Wasm2Lean
