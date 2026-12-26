/- Transport successful executions from a restricted host to a richer host.
   Partial hosts can reject unmodeled imports. Their successful executions
   still certify a run of the full host when it agrees on those imports.
   The world mapping may change host state and the initial event trace;
   the guest memory, globals, operands and locals are identical. -/
import Wasm2Lean.Direct

namespace Wasm2Lean.HostRefinement
variable {σ τ : Type}

def mapStore (φ : World σ → World τ) (s : Store σ) : Store τ :=
  ⟨s.mem, s.globals, φ s.world⟩

def mapConfig (φ : World σ → World τ) (c : Config σ) : Config τ :=
  ⟨c.stack, c.locals, mapStore φ c.store⟩

def mapRes (φ : World σ → World τ) : Res σ → Res τ
  | .ok c => .ok (mapConfig φ c)
  | .br l c => .br l (mapConfig φ c)
  | .ret c => .ret (mapConfig φ c)
  | .trap s => .trap (mapStore φ s)
  | .exit code s => .exit code (mapStore φ s)
  | .oof => .oof
  | .invalid => .invalid
  | .unsupported => .unsupported

/-- Only continuing control outcomes need to be related: an unsuccessful
    source execution cannot later return normally. -/
def Related (φ : World σ → World τ) (a : Res σ) (b : Res τ) : Prop :=
  match a with
  | .ok c => b = .ok (mapConfig φ c)
  | .br l c => b = .br l (mapConfig φ c)
  | .ret c => b = .ret (mapConfig φ c)
  | _ => True

def CallRelated (φ : World σ → World τ) (a : FRes σ) (b : FRes τ) : Prop :=
  match a with
  | .ok vals st => b = .ok vals (mapStore φ st)
  | _ => True

theorem related_map (φ : World σ → World τ) (r : Res σ) :
    Related φ r (mapRes φ r) := by cases r <;> simp [Related, mapRes]

theorem related_of_map (φ : World σ → World τ) (a : Res σ) (b : Res τ)
    (h : b = mapRes φ a) : Related φ a b := by
  rw [h]
  exact related_map φ a

theorem block_related (φ : World σ → World τ) (n : Nat) (below : List Value)
    {a : Res σ} {b : Res τ} (h : Related φ a b) :
    Related φ (blockR n below a) (blockR n below b) := by
  cases a with
  | ok c => simp only [Related] at h; subst b; rfl
  | br l c => simp only [Related] at h; subst b; cases l <;> rfl
  | ret c => simp only [Related] at h; subst b; rfl
  | _ => exact True.intro

theorem loop_related (φ : World σ → World τ) (a : Config σ → Res σ)
    (b : Config τ → Res τ) (h : ∀ c, Related φ (a c) (b (mapConfig φ c)))
    (np nr : Nat) (below : List Value) :
    ∀ f c, Related φ (loopD a np nr below f c) (loopD b np nr below f (mapConfig φ c))
  | 0, _ => True.intro
  | f+1, c => by
    have hr := h c
    rw [loopD, loopD]
    cases ha : a c with
    | ok c' => rw [ha] at hr; simp only [Related] at hr; rw [hr]; rfl
    | br l c' =>
      rw [ha] at hr; simp only [Related] at hr; rw [hr]
      cases l with
      | zero => exact loop_related φ a b h np nr below f _
      | succ _ => rfl
    | ret c' => rw [ha] at hr; simp only [Related] at hr; rw [hr]; rfl
    | _ => exact True.intro

section
variable (φ : World σ → World τ) (m : Module) (hostA : Host σ) (hostB : Host τ)
    (fuel : Nat) (callA : Nat → List Value → Store σ → FRes σ)
    (callB : Nat → List Value → Store τ → FRes τ)
local notation "EA" => (Env.mk m callA hostA fuel)
local notation "EB" => (Env.mk m callB hostB fuel)

theorem callFn_related
    (hi : ∀ f args st, CallRelated φ (hostCallD hostA f args st)
        (hostCallD hostB f args (mapStore φ st)))
    (hc : ∀ f args st, CallRelated φ (callA f args st) (callB f args (mapStore φ st)))
    (f : Nat) (args : List Value) (st : Store σ) :
    CallRelated φ (callFnD EA f args st) (callFnD EB f args (mapStore φ st)) := by
  simp only [callFnD]
  split <;> first | exact hi f args st | exact hc f args st

theorem callIndirect_related
    (ha : hostA.indirect = none) (hb : hostB.indirect = none)
    (hi : ∀ f args st, CallRelated φ (hostCallD hostA f args st)
        (hostCallD hostB f args (mapStore φ st)))
    (hc : ∀ f args st, CallRelated φ (callA f args st) (callB f args (mapStore φ st)))
    (tb : Nat) (ft : FuncType) (i : BitVec 32) (args : List Value) (st : Store σ) :
    CallRelated φ (callIndirectFn EA tb ft i args st) (callIndirectFn EB tb ft i args (mapStore φ st)) := by
  simp only [callIndirectFn, ha, hb]
  split
  · exact True.intro
  · split
    · exact True.intro
    · split
      · rw [← callFnD_eq, ← callFnD_eq]
        exact callFn_related φ m hostA hostB fuel callA callB hi hc _ _ _
      · exact True.intro

theorem callReturn_related (ft : FuncType)
    (a : List Value → Store σ → FRes σ) (b : List Value → Store τ → FRes τ)
    (h : ∀ args st, CallRelated φ (a args st) (b args (mapStore φ st)))
    (stack locals : List Value) (st : Store σ) :
    Related φ (callD EA ft a stack locals st) (callD EB ft b stack locals (mapStore φ st)) := by
  simp only [callD_eq]
  have hh := h ((stack.take ft.params.length).reverse) st
  cases hr : a ((stack.take ft.params.length).reverse) st with
  | ok vals out =>
    rw [hr] at hh
    simp only [CallRelated] at hh
    rw [hh]
    simp only [callRetK, mapStore]
    split <;> first | exact True.intro | rfl
  | _ => exact True.intro

macro "stk1 " s:ident : tactic =>
  `(tactic| rcases $s:ident with _ | ⟨(_ | _ | _ | _), _⟩)
macro "stk2 " s:ident : tactic =>
  `(tactic| rcases $s:ident with _ | ⟨(_ | _ | _ | _), _ | ⟨(_ | _ | _ | _), _⟩⟩)
macro "stk3 " s:ident : tactic =>
  `(tactic| rcases $s:ident with
      _ | ⟨(_ | _ | _ | _), _ | ⟨(_ | _ | _ | _), _ | ⟨(_ | _ | _ | _), _⟩⟩⟩)

/-- Instructions without calls commute with the world mapping. This proof
    deliberately covers traps, exits and unsupported opcodes as well. -/
theorem step_related
    (ha : hostA.indirect = none) (hb : hostB.indirect = none) (hn : hostA.nan = hostB.nan) (hinst : hostA.inst = hostB.inst)
    (hi : ∀ f args st, CallRelated φ (hostCallD hostA f args st)
        (hostCallD hostB f args (mapStore φ st)))
    (hc : ∀ f args st, CallRelated φ (callA f args st) (callB f args (mapStore φ st)))
    (i : Instr) (c : Config σ) :
    Related φ (step i EA c) (step i EB (mapConfig φ c)) := by
  obtain ⟨stack, locals, st⟩ := c
  cases i with
  | call f =>
    simp only [step, mapConfig]
    cases m.funcType f with
    | none => trivial
    | some ft =>
      exact callReturn_related φ m hostA hostB fuel callA callB ft _ _
        (callFn_related φ m hostA hostB fuel callA callB hi hc f) _ _ _
  | callIndirect ty tb =>
    simp only [step, mapConfig]
    cases m.types[ty]? with
    | none => trivial
    | some ft =>
      stk1 stack <;> first | trivial | (exact callReturn_related φ m hostA hostB fuel callA callB ft _ _ (callIndirect_related φ m hostA hostB fuel callA callB ha hb hi hc tb ft _) _ _ _)
  | brIf l =>
    stk1 stack <;> first | trivial | (simp only [step, mapConfig]; cases I32.isZero _ <;> first | rfl | exact True.intro)
  | brTable ls d =>
    stk1 stack <;> first | trivial | (
      simp only [step, mapConfig]
      apply related_of_map
      (refine Eq.trans ?_ (brTableK_comm (mapRes φ) _ _ _ _ _); rfl))
  | select =>
    stk3 stack <;> first | trivial | (simp only [step, mapConfig]; split <;> first | rfl | exact True.intro)
  | localGet i => simp only [step, mapConfig]; split <;> first | rfl | exact True.intro
  | globalGet i => simp only [step, mapConfig, mapStore]; split <;> first | rfl | exact True.intro
  | load op al off =>
    stk1 stack <;> first | trivial | (
      simp only [step, mapConfig, mapStore]
      apply related_of_map
      (refine Eq.trans ?_ (loadK_comm (mapRes φ) _ _ _ _ _); rfl))
  | store op al off =>
    stk2 stack <;> first | trivial | (
      simp only [step, mapConfig, mapStore, storeD_eq]
      apply related_of_map
      (refine Eq.trans ?_ (storeK_comm (mapRes φ) _ _ _ _ _ _ _); rfl))
  | memoryGrow =>
    stk1 stack <;> first | trivial | (
      simp only [step, mapConfig, mapStore, growKD_eq]
      apply related_of_map
      (refine Eq.trans ?_ (growK_comm (mapRes φ) _ _ _); rfl))
  | memoryCopy =>
    stk3 stack <;> first | trivial | (
      simp only [step, mapConfig, mapStore, copyD_eq]
      apply related_of_map
      (refine Eq.trans ?_ (optK_comm (mapRes φ) _ _ _); rfl))
  | memoryFill =>
    stk3 stack <;> first | trivial | (
      simp only [step, mapConfig, mapStore, fillD_eq]
      apply related_of_map
      (refine Eq.trans ?_ (optK_comm (mapRes φ) _ _ _); rfl))
  | ibinop w op =>
    cases w <;> stk2 stack <;> first | trivial | (
      simp only [step, mapConfig]
      apply related_of_map
      first | (refine Eq.trans ?_ (I32.binopK_comm (mapRes φ) _ _ _ _ _); rfl) | (refine Eq.trans ?_ (I64.binopK_comm (mapRes φ) _ _ _ _ _); rfl))
  | fnum op =>
    simp only [step, mapConfig, hn]
    split
    · apply related_of_map; (refine Eq.trans ?_ (fopK_comm (mapRes φ) _ _ _ _ _ _); rfl)
    · trivial
  | other opc sub imms =>
    simp only [step, mapConfig, hn, hinst]
    split
    · apply related_of_map; (refine Eq.trans ?_ (fopK_comm (mapRes φ) _ _ _ _ _ _); rfl)
    · split
      · simp only [vopD_eq, mapStore]
        apply related_of_map
        refine Eq.trans ?_ (vopK_comm (mapRes φ) _ _ _ _ _ _ _ _)
        rfl
      · split
        · rename_i o _
          have tableStep :
              (match TOp.sig m o with
               | some ft => callD EB ft (tableFn EB o) stack locals (mapStore φ st)
               | none => Res.invalid) =
              mapRes φ (match TOp.sig m o with
               | some ft => callD EA ft (tableFn EA o) stack locals st
               | none => Res.invalid) := by
            cases TOp.sig m o <;> simp only [mapRes, callD_eq, tableFn, ha, hb, callRetK]
          apply related_of_map
          rw [← refK_comm (mapRes φ)]
          exact congrArg (refK hostB.inst o stack (fun stk => Res.ok ⟨stk, locals, mapStore φ st⟩) .invalid) tableStep
        · trivial
  | iunop w op => cases w <;> stk1 stack <;> first | rfl | exact True.intro
  | ieqz w => cases w <;> stk1 stack <;> first | rfl | exact True.intro
  | irelop w op => cases w <;> stk2 stack <;> first | rfl | exact True.intro
  | cvt op => cases op <;> stk1 stack <;> first | rfl | exact True.intro
  | drop | localSet _ | localTee _ | globalSet _ => stk1 stack <;> first | rfl | exact True.intro
  | _ => first | rfl | exact True.intro

mutual
theorem exec_related
    (ha : hostA.indirect = none) (hb : hostB.indirect = none) (hn : hostA.nan = hostB.nan) (hinst : hostA.inst = hostB.inst)
    (hi : ∀ f args st, CallRelated φ (hostCallD hostA f args st)
        (hostCallD hostB f args (mapStore φ st)))
    (hc : ∀ f args st, CallRelated φ (callA f args st) (callB f args (mapStore φ st))) :
    ∀ is c, Related φ (exec is EA c) (exec is EB (mapConfig φ c))
  | .nil, _ => rfl
  | .cons i is, c => by
    have hr := instr_related ha hb hn hinst hi hc i c
    simp only [exec]
    cases h : execInstr i EA c with
    | ok c' =>
      rw [h] at hr; simp only [Related] at hr; rw [hr]
      exact exec_related ha hb hn hinst hi hc is c'
    | br l c' => rw [h] at hr; simp only [Related] at hr; rw [hr]; rfl
    | ret c' => rw [h] at hr; simp only [Related] at hr; rw [hr]; rfl
    | _ => trivial

theorem instr_related
    (ha : hostA.indirect = none) (hb : hostB.indirect = none) (hn : hostA.nan = hostB.nan) (hinst : hostA.inst = hostB.inst)
    (hi : ∀ f args st, CallRelated φ (hostCallD hostA f args st)
        (hostCallD hostB f args (mapStore φ st)))
    (hc : ∀ f args st, CallRelated φ (callA f args st) (callB f args (mapStore φ st))) :
    ∀ i c, Related φ (execInstr i EA c) (execInstr i EB (mapConfig φ c))
  | .block bt body, c => by
    simp only [execInstr]
    exact block_related φ _ _ (exec_related ha hb hn hinst hi hc body _)
  | .loop bt body, c => by
    simp only [execInstr]
    exact loop_related φ _ _ (exec_related ha hb hn hinst hi hc body) _ _ _ fuel _
  | .ite bt thn els, c => by
    cases hs : c.stack with
    | nil => simp [execInstr, hs, Related]
    | cons v stk =>
      cases v with
      | i32 n =>
        simp only [execInstr, mapConfig, hs]
        cases I32.isZero n
        · exact block_related φ _ _ (exec_related ha hb hn hinst hi hc thn _)
        · exact block_related φ _ _ (exec_related ha hb hn hinst hi hc els _)
      | _ => simp [execInstr, hs, Related]
  | .unreachable, c | .nop, c | .br _, c | .brIf _, c | .brTable _ _, c | .ret, c
  | .drop, c | .select _, c | .localGet _, c | .localSet _, c | .localTee _, c
  | .globalGet _, c | .globalSet _, c | .load _ _ _, c | .store _ _ _, c
  | .memorySize, c | .memoryGrow, c | .memoryCopy, c | .memoryFill, c | .i32Const _, c
  | .i64Const _, c | .f32Const _, c | .f64Const _, c | .fnum _, c | .other _ _ _, c
  | .iunop _ _, c | .ibinop _ _, c | .ieqz _, c | .irelop _ _, c | .cvt _, c
  | .call _, c | .callIndirect _ _, c =>
    step_related φ m hostA hostB fuel callA callB ha hb hn hinst hi hc _ c
end
end

theorem finish_related (φ : World σ → World τ) (n : Nat) {a : Res σ} {b : Res τ}
    (h : Related φ a b) : CallRelated φ (finishK n a) (finishK n b) := by
  cases a with
  | ok c => simp only [Related] at h; subst b; rfl
  | br l c => simp only [Related] at h; subst b; cases l <;> first | rfl | exact True.intro
  | ret c => simp only [Related] at h; subst b; rfl
  | _ => exact True.intro

theorem invokeD_related (φ : World σ → World τ) (m : Module) (hostA : Host σ) (hostB : Host τ)
    (ha : hostA.indirect = none) (hb : hostB.indirect = none) (hn : hostA.nan = hostB.nan) (hinst : hostA.inst = hostB.inst)
    (hi : ∀ f args st, CallRelated φ (hostCallD hostA f args st)
        (hostCallD hostB f args (mapStore φ st))) :
    ∀ fuel f args st, CallRelated φ (invokeD hostA fuel m f args st)
        (invokeD hostB fuel m f args (mapStore φ st))
  | 0, _, _, _ => True.intro
  | fuel+1, f, args, st => by
    simp only [invokeD]
    split
    · exact hi f args st
    · split
      · rename_i fn _
        exact finish_related φ _ (exec_related φ m hostA hostB fuel _ _ ha hb hn hinst hi
          (invokeD_related φ m hostA hostB ha hb hn hinst hi fuel) fn.body _)
      · trivial

/-- A restricted interpreter run returning normally transfers its entire
    guest store to the richer host. The host state and event trace transform
    according to the specified world map. -/
theorem invoke_ok (φ : World σ → World τ) (m : Module) (hostA : Host σ) (hostB : Host τ)
    (ha : hostA.indirect = none) (hb : hostB.indirect = none) (hn : hostA.nan = hostB.nan) (hinst : hostA.inst = hostB.inst)
    (hi : ∀ f args st, CallRelated φ (hostCallD hostA f args st)
        (hostCallD hostB f args (mapStore φ st)))
    (fuel f : Nat) (args vals : List Value) (st out : Store σ)
    (ok : invoke hostA fuel m f args st = .ok vals out) :
    invoke hostB fuel m f args (mapStore φ st) = .ok vals (mapStore φ out) := by
  simp only [invoke_eq] at ok ⊢
  have hr := invokeD_related φ m hostA hostB ha hb hn hinst hi fuel f args st
  rw [ok] at hr
  exact hr

#print axioms invoke_ok
end Wasm2Lean.HostRefinement
