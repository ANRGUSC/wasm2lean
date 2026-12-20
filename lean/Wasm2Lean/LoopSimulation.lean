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

/-- Take a fixed chunk of steps, stopping permanently when a result is reached. -/
def advance (step : S → Action S R) : Nat → S → Action S R
  | 0, s => .next s
  | n+1, s =>
    match step s with
    | .next s' => advance step n s'
    | .done r => .done r

theorem run_advance (step : S → Action S R) (chunk rest : Nat) (s : S) :
    run step (chunk + rest) s =
      match advance step chunk s with
      | .next s' => run step rest s'
      | .done r => some r := by
  induction chunk generalizing s with
  | zero => simp only [Nat.zero_add, advance]
  | succ n ih =>
    cases hs : step s with
    | next s' => simpa only [Nat.succ_add, advance, run, hs] using ih s'
    | done r => simp only [Nat.succ_add, advance, run, hs]

theorem persists (step : S → Action S R) (fuel extra : Nat) (s : S) (r : R)
    (hr : run step fuel s = some r) : run step (fuel + extra) s = some r := by
  have h := run_advance step fuel 0 s
  rw [Nat.add_zero, hr] at h
  rw [run_advance]
  cases ha : advance step fuel s with
  | next s' =>
    simp only [ha, run] at h
    contradiction
  | done r' => simpa only [ha] using h.symm

/-- Ranked stuttering simulation: the two machines may advance by different
    chunks. Every nonterminal paired advance decreases the supplied rank.
    The claim is independent adequate budgets, not equal-budget convergence. -/
theorem terminate_chunked
    (stepA : S₁ → Action S₁ R₁) (stepB : S₂ → Action S₂ R₂)
    (I : S₁ → S₂ → Prop) (O : R₁ → R₂ → Prop)
    (rank costA costB : S₁ → S₂ → Nat)
    (progress : ∀ a b, I a b →
      (∃ x y, advance stepA (costA a b) a = .done x ∧
        advance stepB (costB a b) b = .done y ∧ O x y) ∨
      (∃ a' b', advance stepA (costA a b) a = .next a' ∧
        advance stepB (costB a b) b = .next b' ∧ I a' b' ∧ rank a' b' < rank a b))
    (a : S₁) (b : S₂) (entry : I a b) :
    ∃ fA fB x y, run stepA fA a = some x ∧ run stepB fB b = some y ∧ O x y := by
  have main : ∀ n a b, rank a b = n → I a b →
      ∃ fA fB x y, run stepA fA a = some x ∧ run stepB fB b = some y ∧ O x y := by
    intro n
    induction n using Nat.strongRecOn
    rename_i n ih
    intro a b hn hab
    rcases progress a b hab with ⟨x, y, ha, hb, hx⟩ | ⟨a', b', ha, hb, hab', hlt⟩
    · refine ⟨costA a b + 0, costB a b + 0, x, y, ?_, ?_, hx⟩
      · simp only [run_advance, ha]
      · simp only [run_advance, hb]
    · rw [hn] at hlt
      obtain ⟨fA, fB, x, y, hA, hB, hxy⟩ := ih (rank a' b') hlt a' b' rfl hab'
      refine ⟨costA a b + fA, costB a b + fB, x, y, ?_, ?_, hxy⟩
      · simpa only [run_advance, ha] using hA
      · simpa only [run_advance, hb] using hB
  exact main (rank a b) a b rfl entry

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


/-- The ranked, asymmetric rule applies to actual `loopD` outcomes. Witness
    budgets are independent; once both suffice, extra loop fuel cannot alter
    their body-level outcomes. Preconditions on the loop bodies remain explicit. -/
theorem relate_loopD_sufficient {σ₁ σ₂ : Type}
    (bodyA : Config σ₁ → Res σ₁) (bodyB : Config σ₂ → Res σ₂)
    (npA nrA npB nrB : Nat) (belowA belowB : List Value)
    (I : Config σ₁ → Config σ₂ → Prop) (O : Res σ₁ → Res σ₂ → Prop)
    (rank costA costB : Config σ₁ → Config σ₂ → Nat)
    (progress : ∀ a b, I a b →
      (∃ x y, advance (wasmStep bodyA npA nrA belowA) (costA a b) a = .done x ∧
        advance (wasmStep bodyB npB nrB belowB) (costB a b) b = .done y ∧ O x y) ∨
      (∃ a' b', advance (wasmStep bodyA npA nrA belowA) (costA a b) a = .next a' ∧
        advance (wasmStep bodyB npB nrB belowB) (costB a b) b = .next b' ∧
        I a' b' ∧ rank a' b' < rank a b))
    (a : Config σ₁) (b : Config σ₂) (entry : I a b) :
    ∃ boundA boundB x y, O x y ∧
      ∀ extraA extraB,
        loopD bodyA npA nrA belowA (boundA + extraA) a = x ∧
        loopD bodyB npB nrB belowB (boundB + extraB) b = y := by
  obtain ⟨fA, fB, x, y, hA, hB, rel⟩ :=
    terminate_chunked (wasmStep bodyA npA nrA belowA) (wasmStep bodyB npB nrB belowB)
      I O rank costA costB progress a b entry
  refine ⟨fA, fB, x, y, rel, ?_⟩
  intro extraA extraB
  rw [loopD_run, loopD_run, persists _ _ _ _ _ hA, persists _ _ _ _ _ hB]
  exact ⟨rfl, rfl⟩

end Wasm2Lean.LoopSimulation
