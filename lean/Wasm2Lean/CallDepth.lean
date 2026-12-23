/-
  A path-insensitive fuel certificate. A leaf needs one unit. All calls in a
  body share the same predecessor budget, including calls in sequence. Check
  the actual decoded body, once per function. Neither symbolic memory bounds
  nor expansion of the execution tree is necessary.

  The guarantee is *only* exclusion of .oof. A trap, invalid instruction or
  unsupported result still counts as a completed invocation. Reject loops,
  indirect calls and imports (an arbitrary host can itself return .oof).
  A separate conditional theorem admits indirect calls only for a host
  that owns the table and whose dispatch never reports .oof.
-/
import Wasm2Lean.Frame

namespace Wasm2Lean.CallDepth
open Frame
variable {σ : Type}

def acceptsPlainWith (managed : Bool) (calls : List Nat) : Instr → Bool
  | .call f => calls.contains f
  | .callIndirect _ _ => managed
  -- the owner of the tables could report `.oof`
  | .other opc sub imms => match TOp.ofOther opc sub imms with | some o => o.pure | none => true
  | _ => true

mutual
  def acceptsWith (managed : Bool) (calls : List Nat) : Instrs → Bool
    | .nil => true
    | .cons i is => acceptsInstrWith managed calls i && acceptsWith managed calls is
  def acceptsInstrWith (managed : Bool) (calls : List Nat) : Instr → Bool
    | .block _ body => acceptsWith managed calls body
    | .ite _ yes no => acceptsWith managed calls yes && acceptsWith managed calls no
    | .loop _ _ => false
    | i => acceptsPlainWith managed calls i
end

-- The original public predicates continue to require direct calls.
abbrev acceptsPlain := acceptsPlainWith false
abbrev acceptsInstr := acceptsInstrWith false
abbrev accepts := acceptsWith false

/-- Host-managed dispatch, including linked tables. This excludes the default
    private table and any callback that can propagate fuel exhaustion. -/
def ManagedTable (host : Host σ) : Prop :=
  ∃ dispatch, host.indirect = some dispatch ∧
    ∀ tb ft i args mem globals hs, dispatch tb ft i args mem globals hs ≠ .oof

variable {managed : Bool}

private def Done (r : FRes σ) : Prop := r ≠ .oof
private def Keeps (k : Kont σ) : Prop := ∀ r, r ≠ .oof → Done (k r)
private structure Safe (managed : Bool) (calls : List Nat) (env : Env σ) : Prop where
  table : managed = true → ManagedTable env.host
  direct : ∀ f, calls.contains f = true → ∀ args st, Done (callFn env f args st)

private theorem plain {calls : List Nat} {env : Env σ} (safe : Safe managed calls env)
    (i : Instr) (hi : acceptsPlainWith managed calls i = true) (c : Config σ) (k : Kont σ)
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
      have h := safe.direct f hi ((c.stack.take ft.params.length).reverse) c.store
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
  | callIndirect ty tb =>
    obtain ⟨dispatch, hm, hdone⟩ := safe.table hi
    simp only [plainStep]
    split
    · rename_i ft i stk _ _
      simp only [callIndirectFn, hm]
      have h := hdone tb ft i ((stk.take ft.params.length).reverse) c.store.mem
        c.store.globals c.store.world.hs
      cases hr : dispatch tb ft i ((stk.take ft.params.length).reverse) c.store.mem
          c.store.globals c.store.world.hs with
      | oof => exact False.elim (h hr)
      | ok vs mem gs hs =>
        simp only [hostRes, callRetK]
        split <;> first | exact ok _ | exact invalid
      | trap => exact hk (.trap _) (by simp)
      | exit => exact hk (.exit _ _) (by simp)
      | invalid => exact invalid
      | unsupported => exact unsupported
    · exact invalid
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
    | none =>
      simp only []
      cases VOp.ofOther opc sub imms with
      | none =>
        simp only []
        simp only [acceptsPlainWith] at hi
        cases ht : TOp.ofOther opc sub imms with
        | none => exact unsupported
        | some o =>
          rw [ht] at hi
          cases o <;> simp only [TOp.pure] at hi <;> first
            | exact absurd hi (by decide)
            | (rename_i ext; cases ext <;> exact ok _)
            | exact ok _
            | (simp only [refK]; split <;> first | exact ok _ | exact invalid)
      | some _ => exact vopK_elim Done _ _ _ _ _ _ _ _ (fun _ => ok _) (fun _ _ _ _ _ => ok _) trap invalid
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
    acceptsInstrWith managed calls i = acceptsPlainWith managed calls i := by
  cases i <;> first | rfl | exact absurd rfl (h _ _) | exact absurd rfl (h' _ _) | exact absurd rfl (h'' _ _ _)

/-- Compositional proof over the CPS interpreter. -/
private theorem exec_aux {calls : List Nat} {env : Env σ} (safe : Safe managed calls env) : ∀ n : Nat,
    (∀ code : Instrs, sizeOf code ≤ n → acceptsWith managed calls code = true →
      ∀ (c : Config σ) (k : Kont σ), Keeps k → Done (execK code env c k)) ∧
    (∀ i : Instr, sizeOf i ≤ n → acceptsInstrWith managed calls i = true →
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
        simp only [acceptsWith, Bool.and_eq_true] at ha
        simp only [Instrs.cons.sizeOf_spec] at hs
        simp only [execK]
        apply ih.2 i (by omega) ha.1 c
        exact seq hk _ (fun c' => ih.1 is (by omega) ha.2 c' k hk)
    · intro i hs ha c k hk
      by_cases hb : ∃ bt body, i = .block bt body
      · obtain ⟨bt, body, rfl⟩ := hb
        simp only [Instr.block.sizeOf_spec] at hs
        simp only [acceptsInstrWith] at ha
        simp only [execInstrK]
        exact ih.1 body (by omega) ha _ _ (block hk _ _)
      by_cases hl : ∃ bt body, i = .loop bt body
      · obtain ⟨bt, body, rfl⟩ := hl
        simp [acceptsInstrWith] at ha
      by_cases ht : ∃ bt t e, i = .ite bt t e
      · obtain ⟨bt, yes, no, rfl⟩ := ht
        simp only [Instr.ite.sizeOf_spec] at hs
        simp only [acceptsInstrWith, Bool.and_eq_true] at ha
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
      rw [plain_eq (managed := managed) calls i n1 n2 n3] at ha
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

def checkWith (managed : Bool) (m : Module) (f : Nat) (calls : List Nat) : Bool :=
  decide (m.nImportedFuncs ≤ f) &&
  match m.funcs[f - m.nImportedFuncs]? with
  | none => false
  | some fn => acceptsWith managed calls fn.body

abbrev check := checkWith false

private theorem finish (n : Nat) : Keeps (σ := σ) (finishK n) := by
  intro r hr
  match r with
  | .br 0 _ | .br (_+1) _ | .ok _ | .ret _ | .trap _ | .exit _ _ | .invalid | .unsupported =>
    simp [Done, finishK]
  | .oof => exact False.elim (hr rfl)

private theorem certifyAt {m : Module} {f d : Nat} {calls : List Nat}
    (hc : checkWith managed m f calls = true) (host : Host σ)
    (ht : managed = true → ManagedTable host)
    (hs : ∀ g ∈ calls, m.nImportedFuncs ≤ g ∧
      ∀ fuel, d ≤ fuel → ∀ args st, invoke host fuel m g args st ≠ .oof)
    (fuel : Nat) (hf : d+1 ≤ fuel) (args : List Value) (st : Store σ) :
    invoke host fuel m f args st ≠ .oof := by
  simp only [checkWith, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨hdef, body⟩ := hc
  cases fuel with
  | zero => omega
  | succ fuel =>
    have hd : d ≤ fuel := by omega
    have safe : Safe managed calls (mkEnv m host fuel) := by
      refine ⟨ht, ?_⟩
      intro g hg vs s
      have h := hs g (by simpa using hg)
      unfold callFn
      split
      · rename_i himp
        exact False.elim ((Nat.not_lt.mpr h.1) himp)
      · exact h.2 fuel hd vs s
    simp only [invoke, ite_eq_right (Nat.not_lt.mpr hdef)]
    cases he : m.funcs[f - m.nImportedFuncs]? with
    | none => simp [he] at body
    | some fn =>
      simp only [he] at body
      exact (exec_aux safe (sizeOf fn.body)).1 fn.body (Nat.le_refl _) body _ _ (finish _)

/-- Each proof refers to the decoded module, with every allowed callee
    separately certified at a strictly smaller budget. -/
theorem certify (m : Module) (f d : Nat) (calls : List Nat)
    (hc : check m f calls = true) (hs : Callees m d calls) : Bound m f (d+1) := by
  refine ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp hc).1, ?_⟩
  intro σ host
  exact certifyAt hc host (by simp) fun g hg =>
    ⟨(hs g hg).definedHere, (hs g hg).sufficient host⟩

/-- Conditional fuel bound for modules called with a managed table. The
    guest budget counts direct guest calls. Dispatch is a host operation. -/
structure ManagedBound (m : Module) (f depth : Nat) : Prop where
  definedHere : m.nImportedFuncs ≤ f
  sufficient : ∀ {σ : Type} (host : Host σ), ManagedTable host →
    ∀ fuel, depth ≤ fuel → ∀ args st, invoke host fuel m f args st ≠ .oof

theorem Bound.toManaged {m : Module} {f d : Nat} (h : Bound m f d) :
    ManagedBound m f d :=
  ⟨h.definedHere, fun host _ => h.sufficient host⟩

namespace Managed

def Callees (m : Module) (d : Nat) (calls : List Nat) : Prop :=
  ∀ f ∈ calls, ManagedBound m f d

theorem empty (m : Module) (d : Nat) : Callees m d [] := by
  intro f hf; simp at hf

theorem more {m : Module} {f d budget : Nat} {calls : List Nat}
    (h : ManagedBound m f d) (le : d ≤ budget) (tail : Callees m budget calls) :
    Callees m budget (f :: calls) := by
  intro g hg
  rcases List.mem_cons.mp hg with rfl | rest
  · exact ⟨h.definedHere, fun host ht fuel hf => h.sufficient host ht fuel (Nat.le_trans le hf)⟩
  · exact tail g rest

theorem certify (m : Module) (f d : Nat) (calls : List Nat)
    (hc : checkWith true m f calls = true) (hs : Callees m d calls) : ManagedBound m f (d+1) := by
  refine ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp hc).1, ?_⟩
  intro σ host ht
  exact certifyAt hc host (fun _ => ht) fun g hg =>
    ⟨(hs g hg).definedHere, (hs g hg).sufficient host ht⟩

end Managed
end Wasm2Lean.CallDepth
