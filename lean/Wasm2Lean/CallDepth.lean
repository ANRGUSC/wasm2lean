/-
  A path-insensitive fuel certificate. A leaf needs one unit. All calls in a
  body share the same predecessor budget, including calls in sequence. Check
  the actual decoded body, once per function. Neither symbolic memory bounds
  nor expansion of the execution tree is necessary.

  The guarantee is *only* exclusion of .oof. A trap, invalid instruction or
  unsupported result still counts as a completed invocation. Reject loops,
  indirect calls and imports (an arbitrary host can itself return .oof).
-/
import Wasm2Lean.Frame

namespace Wasm2Lean.CallDepth
open Frame
variable {σ : Type}

def acceptsPlain (calls : List Nat) : Instr → Bool
  | .call f => calls.contains f
  | .callIndirect _ _ => false
  | _ => true

mutual
  def accepts (calls : List Nat) : Instrs → Bool
    | .nil => true
    | .cons i is => acceptsInstr calls i && accepts calls is
  def acceptsInstr (calls : List Nat) : Instr → Bool
    | .block _ body => accepts calls body
    | .ite _ yes no => accepts calls yes && accepts calls no
    | .loop _ _ => false
    | i => acceptsPlain calls i
end

private def Done (r : FRes σ) : Prop := r ≠ .oof
private def Keeps (k : Kont σ) : Prop := ∀ r, r ≠ .oof → Done (k r)
private def Safe (calls : List Nat) (env : Env σ) : Prop :=
  ∀ f, calls.contains f = true → ∀ args st, Done (callFn env f args st)

private theorem plain {calls : List Nat} {env : Env σ} (safe : Safe calls env)
    (i : Instr) (hi : acceptsPlain calls i = true) (c : Config σ) (k : Kont σ)
    (hk : Keeps k) : Done (plainStep i env c k) := by
  have ok : ∀ c, Done (k (.ok c)) := fun _ => hk _ (by simp)
  have trap : Done (k (.trap c.store)) := hk _ (by simp)
  have invalid : Done (k .invalid) := hk _ (by simp)
  have unsupported : Done (k .unsupported) := hk _ (by simp)
  cases i with
  | call f =>
    simp only [plainStep]
    split
    · rename_i ft _
      have h := safe f hi ((c.stack.take ft.params.length).reverse) c.store
      cases hr : callFn env f ((c.stack.take ft.params.length).reverse) c.store with
      | oof => exact False.elim (h hr)
      | ok vs st =>
        simp only [callRetK]
        split <;> first | exact ok _ | exact invalid
      | trap st => exact hk (.trap st) (by simp)
      | exit x st => exact hk (.exit x st) (by simp)
      | invalid => exact invalid
      | unsupported => exact unsupported
    · exact invalid
  | callIndirect _ _ => simp [acceptsPlain] at hi
  | brTable ls d =>
    simp only [plainStep]
    split
    · refine brTableK_elim Done _ _ _ ?_ _ _
      intro l
      exact hk (.br l _) (by simp)
    · exact invalid
  | brIf l =>
    simp only [plainStep]
    split
    · exact cond_elim Done _ _ _ (ok _) (hk (.br l _) (by simp))
    · exact invalid
  | select =>
    simp only [plainStep]
    split
    · split <;> first | exact ok _ | exact invalid
    · exact invalid
  | load op al off =>
    simp only [plainStep]
    split
    · exact loadK_elim Done _ _ _ _ _ (fun _ => ok _) trap
    · exact invalid
  | store op al off =>
    simp only [plainStep]
    split
    · exact storeK_elim Done _ _ _ _ _ _ _ (fun _ _ _ => ok _) trap invalid
    · exact invalid
  | memoryCopy | memoryFill =>
    simp only [plainStep]
    split
    · exact optK_elim Done _ _ _ (fun _ _ => ok _) trap
    · exact invalid
  | memoryGrow =>
    simp only [plainStep]
    split
    · exact growK_elim Done _ _ _ (fun _ => ok _) (fun _ => ok _)
    · exact invalid
  | ibinop w op =>
    cases w <;> simp only [plainStep] <;> split <;>
      first
      | exact invalid
      | exact i32binopK_elim Done _ _ _ _ _ (fun _ => ok _) trap
      | exact i64binopK_elim Done _ _ _ _ _ (fun _ => ok _) trap
  | iunop w _ | ieqz w | irelop w _ =>
    cases w <;> simp only [plainStep] <;> split <;> first | exact ok _ | exact invalid
  | cvt op =>
    cases op <;> simp only [plainStep] <;> split <;> first | exact ok _ | exact invalid
  | fnum op =>
    simp only [plainStep]
    cases FOp.ofOpcode op with
    | none => exact unsupported
    | some _ => exact fopK_elim Done _ _ _ _ _ _ (fun _ => ok _) trap invalid
  | other opc sub imms =>
    simp only [plainStep]
    cases FOp.ofOther opc sub imms with
    | none => exact unsupported
    | some _ => exact fopK_elim Done _ _ _ _ _ _ (fun _ => ok _) trap invalid
  | _ =>
    simp only [plainStep]
    first
    | exact hk _ (by simp)
    | (split <;> first | exact ok _ | exact invalid)

private theorem block {k : Kont σ} (hk : Keeps k) (n : Nat) (ss : List Value) :
    Keeps (blockK n ss k) := by
  intro r hr
  match r with
  | .br 0 _ | .br (_+1) _ | .ok _ | .ret _ | .trap _ | .exit _ _ | .invalid | .unsupported =>
    simp only [blockK]
    exact hk _ (by simp)
  | .oof => exact False.elim (hr rfl)

private theorem seq {k : Kont σ} (hk : Keeps k) (next : Config σ → FRes σ)
    (hn : ∀ c, Done (next c)) : Keeps (seqK next k) := by
  intro r hr
  cases r <;> first | exact hn _ | exact hk _ hr

private theorem plain_eq (calls : List Nat) (i : Instr)
    (h : ∀ bt body, i ≠ .block bt body) (h' : ∀ bt body, i ≠ .loop bt body)
    (h'' : ∀ bt t e, i ≠ .ite bt t e) :
    acceptsInstr calls i = acceptsPlain calls i := by
  cases i <;> first | rfl | exact absurd rfl (h _ _) | exact absurd rfl (h' _ _) | exact absurd rfl (h'' _ _ _)

/-- Compositional proof over the CPS interpreter. -/
private theorem exec_aux {calls : List Nat} {env : Env σ} (safe : Safe calls env) : ∀ n : Nat,
    (∀ code : Instrs, sizeOf code ≤ n → accepts calls code = true →
      ∀ (c : Config σ) (k : Kont σ), Keeps k → Done (execK code env c k)) ∧
    (∀ i : Instr, sizeOf i ≤ n → acceptsInstr calls i = true →
      ∀ (c : Config σ) (k : Kont σ), Keeps k → Done (execInstrK i env c k))
  | 0 => by
    constructor
    · intro code h; cases code <;> simp at h
    · intro i h; cases i <;> simp at h
  | n+1 => by
    have ih := exec_aux safe n
    constructor
    · intro code hs ha c k hk
      cases code with
      | nil => exact hk (.ok c) (by simp)
      | cons i is =>
        simp only [accepts, Bool.and_eq_true] at ha
        simp only [Instrs.cons.sizeOf_spec] at hs
        simp only [execK]
        apply ih.2 i (by omega) ha.1 c
        exact seq hk _ (fun c' => ih.1 is (by omega) ha.2 c' k hk)
    · intro i hs ha c k hk
      by_cases hb : ∃ bt body, i = .block bt body
      · obtain ⟨bt, body, rfl⟩ := hb
        simp only [Instr.block.sizeOf_spec] at hs
        simp only [acceptsInstr] at ha
        simp only [execInstrK]
        exact ih.1 body (by omega) ha _ _ (block hk _ _)
      by_cases hl : ∃ bt body, i = .loop bt body
      · obtain ⟨bt, body, rfl⟩ := hl
        simp [acceptsInstr] at ha
      by_cases ht : ∃ bt t e, i = .ite bt t e
      · obtain ⟨bt, yes, no, rfl⟩ := ht
        simp only [Instr.ite.sizeOf_spec] at hs
        simp only [acceptsInstr, Bool.and_eq_true] at ha
        simp only [execInstrK]
        split
        · exact cond_elim Done _ _ _
            (ih.1 no (by omega) ha.2 _ _ (block hk _ _))
            (ih.1 yes (by omega) ha.1 _ _ (block hk _ _))
        · exact hk .invalid (by simp)
      have n1 : ∀ bt body, i ≠ .block bt body := fun bt body e => hb ⟨bt, body, e⟩
      have n2 : ∀ bt body, i ≠ .loop bt body := fun bt body e => hl ⟨bt, body, e⟩
      have n3 : ∀ bt t e, i ≠ .ite bt t e := fun bt t e' e => ht ⟨bt, t, e', e⟩
      rw [execInstrK_plain i env c k n1 n2 n3]
      rw [plain_eq calls i n1 n2 n3] at ha
      exact plain safe i ha c k hk

/-- No hypotheses on arguments, memory, globals, or host. -/
structure Bound (m : Module) (f depth : Nat) : Prop where
  definedHere : m.nImportedFuncs ≤ f
  sufficient : ∀ {σ : Type} (host : Host σ) (fuel : Nat), depth ≤ fuel →
    ∀ args st, invoke host fuel m f args st ≠ .oof

def Callees (m : Module) (d : Nat) (calls : List Nat) : Prop :=
  ∀ f ∈ calls, Bound m f d

theorem empty (m : Module) (d : Nat) : Callees m d [] := by
  intro f hf; simp at hf

theorem more {m : Module} {f d budget : Nat} {calls : List Nat}
    (h : Bound m f d) (le : d ≤ budget) (tail : Callees m budget calls) :
    Callees m budget (f :: calls) := by
  intro g hg
  rcases List.mem_cons.mp hg with rfl | rest
  · exact ⟨h.definedHere, fun host fuel hf => h.sufficient host fuel (Nat.le_trans le hf)⟩
  · exact tail g rest

def check (m : Module) (f : Nat) (calls : List Nat) : Bool :=
  decide (m.nImportedFuncs ≤ f) &&
  match m.funcs[f - m.nImportedFuncs]? with
  | none => false
  | some fn => accepts calls fn.body

private theorem finish (n : Nat) : Keeps (σ := σ) (finishK n) := by
  intro r hr
  match r with
  | .br 0 _ | .br (_+1) _ | .ok _ | .ret _ | .trap _ | .exit _ _ | .invalid | .unsupported =>
    simp [Done, finishK]
  | .oof => exact False.elim (hr rfl)

/-- Each proof refers to the decoded module, with every allowed callee
    separately certified at a strictly smaller budget. -/
theorem certify (m : Module) (f d : Nat) (calls : List Nat)
    (hc : check m f calls = true) (hs : Callees m d calls) : Bound m f (d+1) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨hdef, body⟩ := hc
  refine ⟨hdef, ?_⟩
  intro σ host fuel hf args st
  cases fuel with
  | zero => omega
  | succ fuel =>
    have hd : d ≤ fuel := by omega
    have safe : Safe calls (mkEnv m host fuel) := by
      intro g hg vs s
      have h := hs g (by simpa using hg)
      unfold callFn
      split
      · rename_i himp
        exact False.elim ((Nat.not_lt.mpr h.definedHere) himp)
      · exact h.sufficient host fuel hd vs s
    simp only [invoke, ite_eq_right (Nat.not_lt.mpr hdef)]
    cases he : m.funcs[f - m.nImportedFuncs]? with
    | none => simp [he] at body
    | some fn =>
      simp only [he] at body
      exact (exec_aux safe (sizeOf fn.body)).1 fn.body (Nat.le_refl _) body _ _ (finish _)

end Wasm2Lean.CallDepth
