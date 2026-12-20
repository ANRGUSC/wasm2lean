/- Compositional, kernel-checked relational reasoning about Wasm loop steps. -/
import Wasm2Lean.Direct

namespace Wasm2Lean.LoopSimulation

inductive Action (S R : Type)
  | next (state : S)
  | done (result : R)

def run (step : S → Action S R) : Nat → S → Option R
  | 0, _ => none
  | fuel+1, s =>
    match step s with
    | .next s' => run step fuel s'
    | .done r => some r

inductive StepRel (I : S₁ → S₂ → Prop) (O : R₁ → R₂ → Prop) :
    Action S₁ R₁ → Action S₂ R₂ → Prop
  | next {a b} : I a b → StepRel I O (.next a) (.next b)
  | done {a b} : O a b → StepRel I O (.done a) (.done b)

inductive ResultRel (O : R₁ → R₂ → Prop) : Option R₁ → Option R₂ → Prop
  | exhausted : ResultRel O none none
  | done {a b} : O a b → ResultRel O (some a) (some b)

/-- A loop invariant closes all equal-budget and mirrored exits, without
    enumerating initial states or setting a fixed unrolling depth. -/
theorem run_synchronous
    (stepA : S₁ → Action S₁ R₁) (stepB : S₂ → Action S₂ R₂)
    (I : S₁ → S₂ → Prop) (O : R₁ → R₂ → Prop)
    (step_ok : ∀ a b, I a b → StepRel I O (stepA a) (stepB b)) :
    ∀ fuel a b, I a b → ResultRel O (run stepA fuel a) (run stepB fuel b) := by
  intro fuel
  induction fuel with
  | zero =>
    intro a b h
    exact .exhausted
  | succ fuel ih =>
    intro a b h
    have hs := step_ok a b h
    generalize ha : stepA a = actA at hs
    generalize hb : stepB b = actB at hs
    cases hs with
    | next inv => simpa only [run, ha, hb] using ih _ _ inv
    | done obs => simpa only [run, ha, hb] using ResultRel.done obs

/-- Embed loopD's real iteration protocol, including jumps out of the loop,
    abnormal outcomes and the distinction between initial and spent loop fuel. -/
def wasmStep {σ : Type} (body : Config σ → Res σ) (np nr : Nat)
    (below : List Value) (c : Config σ) : Action (Config σ) (Res σ) :=
  match body c with
  | .ok c' => .done (.ok ⟨c'.stack.take nr ++ below, c'.locals, c'.store⟩)
  | .br 0 c' => .next ⟨c'.stack.take np, c'.locals, c'.store⟩
  | .br (l+1) c' => .done (.br l c')
  | r => .done r

theorem loopD_run {σ : Type} (body : Config σ → Res σ) (np nr : Nat) (below : List Value)
    (fuel : Nat) (c : Config σ) :
    loopD body np nr below fuel c = (run (wasmStep body np nr below) fuel c).getD .oof := by
  induction fuel generalizing c with
  | zero => rfl
  | succ f ih =>
    cases hb : body c with
    | br l c' => cases l <;> simp [loopD, run, wasmStep, hb, ih]
    | _ => simp [loopD, run, wasmStep, hb]

theorem ResultRel.getD {O : R₁ → R₂ → Prop} {a : Option R₁} {b : Option R₂}
    (h : ResultRel O a b) {x : R₁} {y : R₂} (missing : O x y) :
    O (a.getD x) (b.getD y) := by
  cases h with
  | exhausted => exact missing
  | done result => exact result

theorem relate_loopD {σ₁ σ₂ : Type}
    (bodyA : Config σ₁ → Res σ₁) (bodyB : Config σ₂ → Res σ₂)
    (npA nrA npB nrB : Nat) (belowA belowB : List Value)
    (I : Config σ₁ → Config σ₂ → Prop) (O : Res σ₁ → Res σ₂ → Prop)
    (step_ok : ∀ a b, I a b →
      StepRel I O (wasmStep bodyA npA nrA belowA a) (wasmStep bodyB npB nrB belowB b))
    (exhausted : O .oof .oof) (fuel : Nat) (a : Config σ₁) (b : Config σ₂)
    (entry_ok : I a b) :
    O (loopD bodyA npA nrA belowA fuel a) (loopD bodyB npB nrB belowB fuel b) := by
  rw [loopD_run, loopD_run]
  exact (run_synchronous _ _ I O step_ok fuel a b entry_ok).getD exhausted

end Wasm2Lean.LoopSimulation
