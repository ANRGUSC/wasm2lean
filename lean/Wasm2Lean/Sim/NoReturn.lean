/-
  Functions that never return: a simple check, and its soundness on the machine.

  Rust's panic functions store a message and then trap or loop. `nrs` goes over a body and asks
  whether its end can be reached; `Good` is the same question for a frame of the machine. A run
  from a state with a good frame does not end with a normal return (`never_ok`).
-/
import Wasm2Lean.Sim.Step

namespace Wasm2Lean
namespace Sim

variable {σ : Type}

/-- the invocation does not return: it traps, or the host ends the program -/
def Fails (r : FRes σ) : Prop := ∀ vs st, r ≠ .ok vs st

/-- instructions that only fall through or trap -/
def plain : Instr → Bool
  | .nop | .drop | .select _ | .localGet _ | .localSet _ | .localTee _ | .globalGet _ | .globalSet _
  | .load .. | .store .. | .i32Const _ | .i64Const _ | .f32Const _ | .f64Const _
  | .ibinop .w32 _ | .ieqz .w32 | .irelop .w32 _ => true
  | _ => false

mutual
/-- does the code never reach its end? `G`: the same for the targets of its branches; `ft`: for what
    follows; `N`: functions that never return; below `k`: imported functions -/
def nrs (k : Nat) (N : List Nat) : Instrs → List Bool → Bool → Bool
  | .nil, _, ft => ft
  | .cons i is, G, ft => nri k N i G (nrs k N is G ft)
def nri (k : Nat) (N : List Nat) : Instr → List Bool → Bool → Bool
  | .unreachable, _, _ => true
  | .block _ b, G, r => nrs k N b (r :: G) r
  | .loop _ b, G, r => nrs k N b (true :: G) r
  | .ite _ t e, G, r => nrs k N t (r :: G) r && nrs k N e (r :: G) r
  | .br l, G, _ => G.getD l false
  | .brIf l, G, r => r && G.getD l false
  | .call f, _, r => !Nat.blt f k && (r || N.any (Nat.beq f))
  | i, _, r => r && plain i
end

/-- the parts of a control entry that matter: the body of a loop, and what follows -/
def skC : Ctl → Option Instrs × Instrs
  | .blk _ _ is => (none, is)
  | .lp _ _ _ b is => (some b, is)
def skS : SCtl → Option Instrs × Instrs
  | .blk _ _ is => (none, is)
  | .lp _ _ _ b is => (some b, is)

/-- for each label and for the end of the innermost block: does the frame never return from there? -/
def info (k : Nat) (N : List Nat) : List (Option Instrs × Instrs) → List Bool × Bool
  | [] => ([], false)
  | (b, is) :: cs =>
    let p := info k N cs
    let r := nrs k N is p.1 p.2
    ((match b with | none => r | some b => nrs k N b (true :: p.1) r) :: p.1, r)

def goodF (k : Nat) (N : List Nat) (code : Instrs) (cs : List (Option Instrs × Instrs)) : Bool :=
  nrs k N code (info k N cs).1 (info k N cs).2

def goodS (k : Nat) (N : List Nat) (f : SFr) : Bool := goodF k N f.code (f.ctls.map skS)

/-- every function of the list never returns -/
def nrOk (m : Module) (N : List Nat) : Bool :=
  N.all fun f => !Nat.blt f m.nImportedFuncs && match m.funcs[f - m.nImportedFuncs]? with
    | some fn => nrs m.nImportedFuncs N fn.body [] false
    | none => false

def Good (k : Nat) (N : List Nat) (f : Fr) : Prop := goodF k N f.code (f.ctls.map skC) = true

def NR (k : Nat) (N : List Nat) : Out σ → Prop
  | .next s => ∃ f, f ∈ s.fr :: s.up ∧ Good k N f
  | .done r => Fails r

def NoJump : Res σ → Prop
  | .br _ _ | .ret _ => False
  | _ => True

theorem plain_step (i : Instr) (h : plain i = true) (env : Env σ) (c : Config σ) : NoJump (step i env c) := by
  cases i with
  | store op al off =>
    simp only [step]
    split
    · unfold storeD
      split <;> first | trivial | (simp only [writeD]; split <;> trivial)
    · trivial
  | load op al off =>
    simp only [step]
    split
    · cases op <;> simp only [loadK, optK] <;> split <;> trivial
    · trivial
  | ibinop w op =>
    cases w with
    | w64 => simp [plain] at h
    | w32 =>
      simp only [step]
      split
      · cases op <;> simp only [I32.binopK] <;> first | trivial | (cases I32.isZero _ <;> first | trivial | (rename_i a b _ _; cases I32.divSOvf _ _ <;> trivial))
      · trivial
  | ieqz w => cases w <;> first | (simp [plain] at h; done) | (simp only [step]; split <;> trivial)
  | irelop w op => cases w <;> first | (simp [plain] at h; done) | (simp only [step]; split <;> trivial)
  | select t =>
    simp only [step]
    split
    · split <;> trivial
    · trivial
  | _ => first | (simp [plain] at h; done) | trivial | (simp only [step]; split <;> trivial)

section
variable (k : Nat) (N : List Nat) (gts : List ValType)

theorem resume_nr (r : FRes σ) (rts : List ValType) : ∀ up : List Fr, (∃ f, f ∈ up ∧ Good k N f) →
    NR k N (resume gts r rts up)
  | [], ⟨_, h, _⟩ => by cases h
  | c :: up, ⟨f, hf, hg⟩ => by
    cases r with
    | ok vs st =>
      simp only [resume]
      split
      · rcases List.mem_cons.mp hf with e | e
        · exact ⟨_, List.mem_cons_self, by subst e; exact hg⟩
        · exact ⟨f, List.mem_cons_of_mem _ e, hg⟩
      · intro _ _ h; cases h
    | _ => intro _ _ h; cases h

theorem branch_nr (stk ls : List Value) (st : Store σ) (rts : List ValType) (up : List Fr) : ∀ (l : Nat) (cs : List Ctl),
    ((info k N (cs.map skC)).1.getD l false = true ∨ ∃ f, f ∈ up ∧ Good k N f) → NR k N (branch gts stk ls st rts up l cs)
  | 0, [], h => by
    rcases h with h | h
    · simp [info] at h
    · exact resume_nr k N gts _ _ up h
  | _+1, [], _ => by intro _ _ h; cases h
  | 0, .blk n b is :: cs, h => by
    rcases h with h | ⟨f, h, hg⟩
    · exact ⟨_, List.mem_cons_self, h⟩
    · exact ⟨f, List.mem_cons_of_mem _ h, hg⟩
  | 0, .lp np n b y is :: cs, h => by
    rcases h with h | ⟨f, h, hg⟩
    · refine ⟨_, List.mem_cons_self, ?_⟩
      simp only [List.map_cons, skC, info, List.getD_cons_zero] at h
      simp only [Good, goodF, List.map_cons, skC, info, h]
    · exact ⟨f, List.mem_cons_of_mem _ h, hg⟩
  | l+1, c :: cs, h => by
    simp only [branch]
    refine branch_nr stk ls st rts up l cs (h.imp (fun h => ?_) id)
    simpa [info] using h

theorem after_nr (is : Instrs) (cs : List Ctl) (rts : List ValType) (up : List Fr) (q : Res σ) (hq : NoJump q)
    (h : goodF k N is (cs.map skC) = true ∨ ∃ f, f ∈ up ∧ Good k N f) : NR k N (after gts is cs rts up q) := by
  cases q with
  | ok c =>
    rcases h with h | ⟨f, h, hg⟩
    · exact ⟨_, List.mem_cons_self, h⟩
    · exact ⟨f, List.mem_cons_of_mem _ h, hg⟩
  | br _ _ => cases hq
  | ret _ => cases hq
  | _ => intro _ _ h; cases h

/-- what is left when no frame below is good: any end or jump is fine -/
theorem after_up (is : Instrs) (cs : List Ctl) (rts : List ValType) (up : List Fr) (q : Res σ)
    (h : ∃ f, f ∈ up ∧ Good k N f) : NR k N (after gts is cs rts up q) := by
  cases q with
  | ok c => obtain ⟨f, h, hg⟩ := h; exact ⟨f, List.mem_cons_of_mem _ h, hg⟩
  | br l c => exact branch_nr k N gts _ _ _ _ _ l cs (Or.inr h)
  | ret c => exact resume_nr k N gts _ _ up h
  | _ => intro _ _ h; cases h
end

variable (m : Module) (host : Host σ) {N : List Nat}
local notation "K" => (Module.nImportedFuncs m)

theorem nr_step (hN : nrOk m N = true) (s : St σ) (h : NR K N (.next s)) : NR K N (mstep m host s) := by
  obtain ⟨⟨code, stk, cs, ls, rts⟩, up, st⟩ := s
  obtain ⟨f, hf, hg⟩ := h
  have hor : Good K N ⟨code, stk, cs, ls, rts⟩ ∨ ∃ f, f ∈ up ∧ Good K N f := by
    rcases List.mem_cons.mp hf with e | e
    · subst e; exact Or.inl hg
    · exact Or.inr ⟨f, e, hg⟩
  have en : ∀ g is stk, (nrs K N is (info K N (cs.map skC)).1 (info K N (cs.map skC)).2 = true ∨ g ∈ N ∨ ∃ f, f ∈ up ∧ Good K N f) →
      NR K N (enter m g is stk cs ls rts up st) := by
    intro g is stk h
    unfold enter
    split
    · rename_i fn ft h1 h2
      rcases h with h | h | ⟨f, h, hg⟩
      · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, h⟩
      · have := List.all_eq_true.mp hN g h
        rw [h1] at this
        simp only [Bool.and_eq_true] at this
        exact ⟨_, List.mem_cons_self, this.2⟩
      · exact ⟨f, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h), hg⟩
    · intro _ _ h; cases h
  have bad : ∀ {r : FRes σ}, (∀ vs s, r ≠ .ok vs s) → NR K N (.done r) := fun h => h
  cases code with
  | nil =>
    cases cs with
    | nil =>
      rcases hor with h | h
      · simp [Good, goodF, nrs, info] at h
      · exact resume_nr K N _ _ _ up h
    | cons c cs =>
      rcases hor with h | ⟨f, h, hg⟩
      · cases c <;> exact ⟨_, List.mem_cons_self, h⟩
      · cases c <;> exact ⟨f, List.mem_cons_of_mem _ h, hg⟩
  | cons i is =>
    rcases hor with h | h
    · -- the running frame never returns
      have h' : nri K N i (info K N (cs.map skC)).1 (nrs K N is (info K N (cs.map skC)).1 (info K N (cs.map skC)).2) = true := h
      have dflt : ∀ q : Res σ, (nrs K N is (info K N (cs.map skC)).1 (info K N (cs.map skC)).2 && plain i) = true →
          (plain i = true → NoJump q) → NR K N (after m.globalTypes is cs rts up q) := by
        intro q h hq
        simp only [Bool.and_eq_true] at h
        exact after_nr K N _ is cs rts up q (hq h.2) (Or.inl h.1)
      have gen := fun h hp => dflt (step i (idle m host) ⟨stk, ls, st⟩) h hp
      have pl := fun hp => plain_step i hp (idle m host) ⟨stk, ls, st⟩
      cases i with
      | unreachable => exact bad (by intros; simp)
      | block bt b => exact ⟨_, List.mem_cons_self, h'⟩
      | loop bt b =>
        refine ⟨_, List.mem_cons_self, ?_⟩
        simp only [nri] at h'
        simp only [Good, goodF, List.map_cons, skC, info, h']
      | ite bt t e =>
        simp only [nri, Bool.and_eq_true] at h'
        simp only [mstep]
        split
        · rename_i v stk
          refine ⟨_, List.mem_cons_self, ?_⟩
          cases I32.isZero v
          · exact h'.1
          · exact h'.2
        · exact bad (by intros; simp)
      | br l => exact branch_nr K N _ _ _ _ _ up l cs (Or.inl h')
      | brIf l =>
        simp only [nri, Bool.and_eq_true] at h'
        simp only [mstep, step]
        split
        · rename_i v stk
          cases I32.isZero v
          · exact branch_nr K N _ _ _ _ _ up l cs (Or.inl h'.2)
          · exact ⟨_, List.mem_cons_self, h'.1⟩
        · exact bad (by intros; simp)
      | call g =>
        simp only [nri, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true] at h'
        have hg : ¬ g < m.nImportedFuncs := by
          intro hh
          have : Nat.blt g m.nImportedFuncs = true := Nat.ble_eq_true_of_le hh
          rw [this] at h'; exact absurd h'.1 (by decide)
        simp only [mstep, hg, if_false]
        apply en
        rcases h'.2 with h | h
        · exact Or.inl h
        · obtain ⟨x, hx, e⟩ := List.any_eq_true.mp h
          have := Nat.eq_of_beq_eq_true e
          subst this; exact Or.inr (Or.inl hx)
      | callIndirect t tb => simp [nri, plain] at h'
      | _ => exact gen h' pl
    · -- a frame below never returns
      obtain ⟨f, hf, hg⟩ := h
      have keep : ∀ (fr : Fr) (st : Store σ), NR K N (.next ⟨fr, up, st⟩) := fun fr st => ⟨f, List.mem_cons_of_mem _ hf, hg⟩
      have aft := fun (q : Res σ) => after_up K N m.globalTypes is cs rts up q ⟨f, hf, hg⟩
      have gen := aft (step i (idle m host) ⟨stk, ls, st⟩)
      have ent := fun g stk => en g is stk (Or.inr (Or.inr ⟨f, hf, hg⟩))
      cases i with
      | block bt b => exact keep _ _
      | loop bt b => exact keep _ _
      | ite bt t e =>
        simp only [mstep]
        split
        · exact keep _ _
        · exact bad (by intros; simp)
      | call g =>
        simp only [mstep]
        split
        · exact aft _
        · exact ent _ _
      | callIndirect t tb =>
        simp only [mstep]
        split
        · exact aft _
        · split
          · split
            · exact bad (by intros; simp)
            · split
              · exact bad (by intros; simp)
              · split
                · split
                  · exact aft _
                  · exact ent _ _
                · exact bad (by intros; simp)
          · exact bad (by intros; simp)
      | _ => exact gen

theorem never_ok (hN : nrOk m N = true) : ∀ (n : Nat) (o : Out σ) (r : FRes σ), NR K N o → run m host n o = some r → Fails r
  | 0, .done _, _, h, e => by simp only [run, Option.some.injEq] at e; subst e; exact h
  | _+1, .done _, _, h, e => by simp only [run, Option.some.injEq] at e; subst e; exact h
  | 0, .next _, _, _, e => by simp [run] at e
  | n+1, .next s, r, h, e => never_ok hN n _ r (nr_step m host hN s h) e

theorem sk_map (I : Interp σ) (ρ : Nat → D σ) (cs : List SCtl) : (cs.map (dCtl I ρ)).map skC = cs.map skS := by
  rw [List.map_map]
  apply List.map_congr_left
  intro c _
  cases c <;> rfl

/-- a symbolic state with a good frame -/
def goodSt (k : Nat) (N : List Nat) (s : SSt) : Bool := goodS k N s.fr || s.up.any (goodS k N)

theorem goodSt_sound (I : Interp σ) (ρ : Nat → D σ) {k : Nat} {s : SSt} {c : St σ} (h : goodSt k N s = true) (hd : Den I ρ s c) :
    NR k N (.next c) := by
  obtain ⟨h1, h2, _⟩ := hd
  have key : ∀ f : SFr, goodS k N f = true → Good k N (dFr I ρ f) := by
    intro f hf
    simp only [Good, dFr, sk_map]; exact hf
  simp only [goodSt, Bool.or_eq_true] at h
  rcases h with h | h
  · exact ⟨_, List.mem_cons_self, by rw [h1]; exact key _ h⟩
  · obtain ⟨f, hf, hg⟩ := List.any_eq_true.mp h
    exact ⟨dFr I ρ f, List.mem_cons_of_mem _ (by rw [h2]; exact List.mem_map_of_mem hf), key f hg⟩

end Sim
end Wasm2Lean
