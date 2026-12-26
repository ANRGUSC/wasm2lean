/-
  Wasm2Lean.Sim.Stack — certificates for two builds that both use the stack, and for recursion.

  `Sim/Frames.lean` compares a build that keeps locals in a stack frame with one that does not.
  Here both builds may have a frame, each with its own size and its own slots, and both may call
  a pair of functions of the certificate at the same time, so that recursive functions can be compared.

  Let `lo ≤ a < hi` be the bytes of the stack that this invocation may use: `hi` is the stack pointer at entry.
  The checker writes the memory of each build as `os m j`: the bytes of `j` in the stack, those of `m`
  elsewhere. `m` is one term for both builds, `j` is different. A load or store at a constant distance
  below the stack pointer of the running function works on `j`, every other access on `m`.

  The theorem has two premises that no certificate can give, both about one run each:
  * `Outside`: the loads and stores of a build at a place that is not in its list `own` touch nothing in the
    stack: the program's own pointers do not point into the frames. A place in `own` is one where
    the checker has seen the build address a slot of its own frame.
  * `Room` (only if the certificate matches calls): at each call the stack pointer is at least `K` bytes above
    `lo`, so the stack does not overflow.
  Nothing here is trusted.
-/
import Wasm2Lean.Sim.Frames
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace Wasm2Lean
namespace Sim

variable {σ : Type}

/-! ### properties of every state of a run -/

/-- `P` holds for the running function and the store in every state that the run from `o` reaches -/
def Always (m : Module) (host : Host σ) (P : Fr → Store σ → Prop) (o : Out σ) : Prop :=
  ∀ n s, reach m host n o = some s → P s.fr s.store

theorem Always.step {m : Module} {host : Host σ} {P : Fr → Store σ → Prop} {s : St σ} (h : Always m host P (.next s)) :
    Always m host P (mstep m host s) := fun n s' hs => h (n+1) s' hs

theorem Always.now {m : Module} {host : Host σ} {P : Fr → Store σ → Prop} {s : St σ} (h : Always m host P (.next s)) :
    P s.fr s.store := h 0 s rfl

/-- a callee inside its caller -/
theorem reach_inner (m : Module) (host : Host σ) (up : List Fr) : ∀ (n : Nat) (fr : Fr) (u : List Fr) (st : Store σ)
    (s : St σ), reach m host n (.next ⟨fr, u, st⟩) = some s →
    reach m host n (.next ⟨fr, u ++ up, st⟩) = some ⟨s.fr, s.up ++ up, s.store⟩
  | 0, fr, u, st, s, h => by
    simp only [reach, Option.some.injEq] at h; subst h; rfl
  | n+1, fr, u, st, s, h => by
    simp only [reach] at h ⊢
    obtain ⟨e, _⟩ := mstep_ext m host up fr u st
    rw [e]
    cases hs : mstep m host ⟨fr, u, st⟩ with
    | done r => rw [hs] at h; cases n <;> simp [reach] at h
    | next s' =>
      obtain ⟨fr', u', st'⟩ := s'
      rw [hs] at h
      exact reach_inner m host up n fr' u' st' s h

theorem Always.inner {m : Module} {host : Host σ} {P : Fr → Store σ → Prop} {up : List Fr} {fr : Fr} {u : List Fr}
    {st : Store σ} (h : Always m host P (.next ⟨fr, u ++ up, st⟩)) : Always m host P (.next ⟨fr, u, st⟩) :=
  fun n s hs => h n ⟨s.fr, s.up ++ up, s.store⟩ (reach_inner m host up n fr u st s hs)

theorem Always.after {m : Module} {host : Host σ} {P : Fr → Store σ → Prop} {up : List Fr} : ∀ (n : Nat) {fr : Fr}
    {u : List Fr} {st : Store σ} {r1 : FRes σ}, run m host n (.next ⟨fr, u, st⟩) = some r1 →
    Always m host P (.next ⟨fr, u ++ up, st⟩) → Always m host P (resume m.globalTypes r1 (lastRts fr u) up)
  | 0, _, _, _, _, h, _ => by simp [run] at h
  | n+1, fr, u, st, r1, h, hq => by
    obtain ⟨e, hk⟩ := mstep_ext m host up fr u st
    have hq := hq.step
    rw [e] at hq
    simp only [run] at h
    cases hs : mstep m host ⟨fr, u, st⟩ with
    | done r2 =>
      rw [hs] at h hq
      have : r2 = r1 := by cases n <;> simpa [run] using h
      subst this; exact hq
    | next s =>
      obtain ⟨fr', u', st'⟩ := s
      rw [hs] at h hk hq
      have e2 : lastRts fr' u' = lastRts fr u := hk
      rw [← e2]
      exact Always.after n h hq

/-! ### the premises -/

/-- instructions from here to the end of the block -/
def lenI : Instrs → Nat
  | .nil => 0
  | .cons _ is => lenI is + 1

/-- the place of a load or store: its offset, and how many instructions follow it in its block -/
def site : Instrs → Nat × Nat
  | .cons (.load _ _ off) is => (off, lenI is)
  | .cons (.store _ _ off) is => (off, lenI is)
  | _ => (0, 0)

/-- the next instruction is at a place in `own`, or it reads and writes nothing at `lo ≤ a < hi` -/
def Outside (own : List (Nat × Nat)) (lo hi : Nat) (fr : Fr) (st : Store σ) : Prop :=
  site fr.code ∈ own ∨ ∀ r, r ∈ touches (⟨fr, [], st⟩ : St σ) → r.1 + r.2 ≤ st.mem.size →
    ∀ a, lo ≤ a → a < hi → ¬ (r.1 ≤ a ∧ a < r.1 + r.2)

/-- if the next instruction is a call, global `i` (the stack pointer) is at least `b` -/
def Room (i b : Nat) (fr : Fr) (st : Store σ) : Prop :=
  match fr.code with
  | .cons (.call _) _ => ∃ v, st.globals[i]? = some (.i32 v) ∧ b ≤ v.toNat
  | _ => True

/-! ### steps that leave the memory alone -/

/-- does `P` hold for the memory of an outcome? -/
def OutK (P : Mem → Prop) : Out σ → Prop
  | .next s => P s.store.mem
  | .done (.ok _ st) => P st.mem
  | _ => True

def ResK (P : Mem → Prop) : Res σ → Prop
  | .ok c | .br _ c | .ret c => P c.store.mem
  | _ => True

section
variable {P : Mem → Prop}

theorem resume_K (gts rts : List ValType) (vs : List Value) (st : Store σ) (h : P st.mem) : ∀ up,
    OutK P (resume gts (.ok vs st) rts up)
  | [] => h
  | c :: up => by
    simp only [resume]
    split
    · exact h
    · trivial

theorem branch_K (gts : List ValType) (stk ls : List Value) (st : Store σ) (rts : List ValType) (up : List Fr)
    (h : P st.mem) : ∀ (l : Nat) (cs : List Ctl), OutK P (branch gts stk ls st rts up l cs)
  | 0, [] => resume_K gts rts _ st h up
  | _+1, [] => trivial
  | 0, .blk _ _ _ :: _ => h
  | 0, .lp _ _ _ _ _ :: _ => h
  | l+1, _ :: cs => branch_K gts stk ls st rts up h l cs

theorem fall_K (gts : List ValType) (stk ls : List Value) (st : Store σ) (rts : List ValType) (up : List Fr)
    (h : P st.mem) : ∀ (cs : List Ctl), OutK P (fall gts stk ls st rts up cs)
  | [] => resume_K gts rts _ st h up
  | .blk _ _ _ :: _ => h
  | .lp _ _ _ _ _ :: _ => h

theorem after_K (gts : List ValType) (is : Instrs) (cs : List Ctl) (rts : List ValType) (up : List Fr) :
    ∀ {q : Res σ}, ResK P q → OutK P (after gts is cs rts up q)
  | .ok _, h => h
  | .br l c, h => branch_K gts _ _ _ rts up h l cs
  | .ret c, h => resume_K gts rts _ _ h up
  | .trap _, _ | .exit _ _, _ | .oof, _ | .invalid, _ | .unsupported, _ => trivial

theorem enter_K (m : Module) (f : Nat) (is : Instrs) (stk : List Value) (cs : List Ctl) (ls : List Value)
    (rts : List ValType) (up : List Fr) (st : Store σ) (h : P st.mem) : OutK P (enter m f is stk cs ls rts up st) := by
  unfold enter
  split
  · exact h
  · trivial

theorem brTableK_K (v : BitVec 32) (d : Nat) (k : Nat → Res σ) (h : ∀ l, ResK P (k l)) : ∀ (ls : List Nat) (i : Nat),
    ResK P (brTableK v d k ls i)
  | [], _ => h d
  | l :: ls, i => by
    unfold brTableK
    cases I32.isIdx v i with
    | true => exact h _
    | false => exact brTableK_K v d k h ls _

theorem fopK_K (nan : NanChoice) (o : FOp) (s : List Value) (k : List Value → Res σ) (h : ∀ l, ResK P (k l)) {st : Store σ} :
    ResK P (fopK nan o s k (.trap st) .invalid) := by
  unfold fopK
  repeat' split
  all_goals first
    | trivial
    | exact h _
    | (unfold optK
       split <;> first | trivial | exact h _)

theorem cond_K (b : Bool) {q r : Res σ} (h1 : ResK P q) (h2 : ResK P r) : ResK P (bif b then q else r) := by
  cases b
  · exact h2
  · exact h1
theorem bin32_K (op : IBinOp) (a b : BitVec 32) (k : BitVec 32 → Res σ) (st : Store σ) (h : ∀ r, ResK P (k r)) :
    ResK P (I32.binopK op a b k (.trap st)) := by
  cases op <;> simp only [I32.binopK] <;> first
    | exact h _
    | exact cond_K _ trivial (h _)
    | exact cond_K _ trivial (cond_K _ trivial (h _))
theorem bin64_K (op : IBinOp) (a b : BitVec 64) (k : BitVec 64 → Res σ) (st : Store σ) (h : ∀ r, ResK P (k r)) :
    ResK P (I64.binopK op a b k (.trap st)) := by
  cases op <;> simp only [I64.binopK] <;> first
    | exact h _
    | exact cond_K _ trivial (h _)
    | exact cond_K _ trivial (cond_K _ trivial (h _))

theorem via_step {m : Module} {host : Host σ} {i : Instr} {is : Instrs} {stk : List Value} {cs : List Ctl}
    {ls : List Value} {rts : List ValType} {up : List Fr} {st : Store σ}
    (e : mstep m host ⟨⟨.cons i is, stk, cs, ls, rts⟩, up, st⟩ =
      after m.globalTypes is cs rts up (step i (idle m host) ⟨stk, ls, st⟩))
    (h : ResK P (step i (idle m host) ⟨stk, ls, st⟩)) : OutK P (mstep m host ⟨⟨.cons i is, stk, cs, ls, rts⟩, up, st⟩) := by
  rw [e]; exact after_K _ _ _ _ _ h

/-- an instruction that does not write to the memory -/
def quietI (m : Module) (priv : Bool) : Instr → Bool
  | .memoryFill | .memoryCopy | .memoryGrow | .load _ _ _ | .store _ _ _ => false
  | .call f => !Nat.blt f m.nImportedFuncs
  | .callIndirect _ _ => priv && Nat.beq m.nImportedFuncs 0
  | .other a b c => (FOp.ofOther a b c).isSome
  | _ => true

theorem quietI_K {m : Module} {priv : Bool} {host : Host σ} (hp : priv = true → host.indirect = none) {i : Instr}
    (h : quietI m priv i = true) (is : Instrs) (stk : List Value) (cs : List Ctl) (ls : List Value) (rts : List ValType)
    (up : List Fr) (st : Store σ) (hP : P st.mem) :
    OutK P (mstep m host ⟨⟨.cons i is, stk, cs, ls, rts⟩, up, st⟩) := by
  cases i
  case block => exact hP
  case loop => exact hP
  case ite => simp only [mstep]; split <;> first | exact hP | trivial
  case call f =>
    simp only [quietI, Bool.not_eq_true'] at h
    have : ¬ f < m.nImportedFuncs := by
      intro hlt
      have : Nat.blt f m.nImportedFuncs = true := Nat.ble_eq_true_of_le hlt
      rw [this] at h; contradiction
    simp only [mstep, this, ↓reduceIte]
    exact enter_K m f is stk cs ls rts up st hP
  case callIndirect t tb =>
    simp only [quietI, Bool.and_eq_true] at h
    have h0 := Nat.eq_of_beq_eq_true h.2
    simp only [mstep, hp h.1, h0, Nat.not_lt_zero, ↓reduceIte]
    repeat' split
    all_goals first | trivial | exact enter_K m _ is _ cs ls rts up st hP
  case memoryFill => simp [quietI] at h
  case memoryCopy => simp [quietI] at h
  case memoryGrow => simp [quietI] at h
  case load => simp [quietI] at h
  case store => simp [quietI] at h
  case other a b c =>
    simp only [quietI, Option.isSome_iff_exists] at h
    obtain ⟨o, ho⟩ := h
    refine via_step rfl ?_
    simp only [step, ho]
    refine fopK_K _ o _ _ ?_
    intro l; exact hP
  case brTable l d =>
    refine via_step rfl ?_
    simp only [step]
    split
    · refine brTableK_K _ _ _ ?_ _ _
      intro l; exact hP
    · trivial
  case iunop w op => exact via_step rfl (by cases w <;> simp only [step] <;> split <;> first | trivial | exact hP)
  case ibinop w op =>
    refine via_step rfl ?_
    cases w <;> simp only [step] <;> split
    · exact bin32_K _ _ _ _ _ (fun _ => hP)
    · trivial
    · exact bin64_K _ _ _ _ _ (fun _ => hP)
    · trivial
  case ieqz w => exact via_step rfl (by cases w <;> simp only [step] <;> split <;> first | trivial | exact hP)
  case irelop w op => exact via_step rfl (by cases w <;> simp only [step] <;> split <;> first | trivial | exact hP)
  case cvt op => exact via_step rfl (by cases op <;> simp only [step] <;> split <;> first | trivial | exact hP)
  case fnum op =>
    refine via_step rfl ?_
    simp only [step]
    split
    · refine fopK_K _ _ _ _ ?_
      intro l; exact hP
    · trivial
  all_goals
    refine via_step rfl ?_
    first
      | (simp only [step]; repeat' split
         all_goals first | trivial | exact hP | (cases I32.isZero _ <;> exact hP))
      | skip

theorem load_K {m : Module} {host : Host σ} (op : LoadOp) (al off : Nat) (is : Instrs) (stk : List Value) (cs : List Ctl)
    (ls : List Value) (rts : List ValType) (up : List Fr) (st : Store σ) (hP : P st.mem) :
    OutK P (mstep m host ⟨⟨.cons (.load op al off) is, stk, cs, ls, rts⟩, up, st⟩) := by
  refine via_step rfl ?_
  simp only [step]
  split
  · cases op <;> simp only [loadK, optK] <;> split <;> first | trivial | exact hP
  · trivial
end

/-! ### terms for the stack -/

/-- the same bytes at `lo ≤ a < hi` -/
def Agree (lo hi : Nat) (M N : Mem) : Prop := ∀ a, lo ≤ a → a < hi → N.byte a = M.byte a

theorem Agree.trans {lo lo' hi : Nat} {M N R : Mem} (h : Agree lo hi M N) (h' : Agree lo' hi N R) (hl : lo' ≤ lo) :
    Agree lo hi M R := fun a h1 h2 => by rw [h' a (by omega) h2, h a h1 h2]

theorem OutK.trans {lo hi : Nat} {M N : Mem} (h : Agree lo hi M N) : ∀ {o : Out σ}, OutK (Agree lo hi N) o →
    OutK (Agree lo hi M) o
  | .next _, h' => Agree.trans h h' (Nat.le_refl _)
  | .done (.ok _ _), h' => Agree.trans h h' (Nat.le_refl _)
  | .done (.trap _), _ | .done (.exit _ _), _ | .done .oof, _ | .done .invalid, _ | .done .unsupported, _ => trivial

/-- the top of the stack part -/
def TOP : Tm := .node .top 0 .nil .nil .nil

/-- the stack lies in the memory -/
def topOk (F : Facts) (m j : Tm) : Bool :=
  decide (known F (mkInb m TOP 0) = some true) && decide (known F (mkInb j TOP 0) = some true)

def isPair (own : List (Nat × Nat)) (a b : Nat) : Bool := own.any fun p => Nat.beq p.1 a && Nat.beq p.2 b

theorem isPair_sound {own : List (Nat × Nat)} {a b : Nat} (h : (a, b) ∈ own) : isPair own a b = true := by
  apply List.any_eq_true.mpr
  exact ⟨_, h, by simp [Nat.beq_refl]⟩

/-- a memory of more than 4 GiB -/
def huge (m : Tm) : Tm := mkInb m (cst .w32 0) (2 ^ 32 + 1)

def nrmL (m a : Tm) (need : Nat) : Facts → Tm → Nat → Tm × Nat
  | [], b, c => (b, c)
  | (.node .inb k m' b' _, v) :: F, b, c =>
    bif v && Tm.beq m' m then
      match num .w32 (mkSub .w32 a b') with
      | some c' => bif Nat.blt c c' && Nat.ble (c' + need) k then nrmL m a need F b' c' else nrmL m a need F b c
      | none => nrmL m a need F b c
    else nrmL m a need F b c
  | _ :: F, b, c => nrmL m a need F b c

/-- The same address `a + off`, written with the lowest base for which the facts say that the access is in
    range. Different builds put a constant into the address or into the offset. -/
def nrm (F : Facts) (m a : Tm) (off sz : Nat) : Tm × Nat :=
  bif decide (known F (huge m) = some false) then
    let r := nrmL (base m) a (off + sz) F a 0
    place r.1 (off + r.2)
  else place a off

def lessA (a : Tm) (off : Nat) (b : Tm) (n : Nat) : Bool :=
  Nat.blt ((cS .w32 a).getD 0 + off) ((cS .w32 b).getD 0 + n)

/-- store, with stores that cannot meet in one order, and none twice to the same place -/
def insS (op : StoreOp) (off : Nat) (a v : Tm) : Tm → Tm
  | .node (.sto op') n f b u =>
    bif decide (op' = op) && Tm.beq b a && Nat.beq n off then .node (.sto op) off f a (cutV op v)
    else bif apart a off (ssz op) b n (ssz op') && lessA a off b n then .node (.sto op') n (insS op off a v f) b u
    else .node (.sto op) off (.node (.sto op') n f b u) a (cutV op v)
  | m => .node (.sto op) off m a (cutV op v)

theorem insS_sound (I : Interp σ) (ρ : Nat → D σ) {op : StoreOp} {off : Nat} {a v : Tm} (hv : tyOf (eval I ρ v).val = sty op) :
    ∀ m : Tm, eval I ρ (insS op off a v m) = .m (wr op (eval I ρ m).mem (adr I ρ a + off) (eval I ρ v).val) := by
  have top : ∀ m : Tm, eval I ρ (.node (.sto op) off m a (cutV op v)) =
      .m (wr op (eval I ρ m).mem (adr I ρ a + off) (eval I ρ v).val) := by
    intro m
    show D.m (wr op (eval I ρ m).mem (adr I ρ a + off) (eval I ρ (cutV op v)).val) = _
    rw [wr_cutV]
  intro m
  induction m with
  | leaf h n => exact top _
  | node h n f b u ih _ _ =>
    unfold insS
    split
    · rename_i op' n' f' b' u' e
      cases e
      cases h1 : (decide (op' = op) && Tm.beq b a && Nat.beq n off) with
      | true =>
        simp only [Bool.cond_true]
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
        obtain ⟨⟨e1, e2⟩, e3⟩ := h1
        have e2 := Tm.eq_of_beq e2
        have e3 := Nat.eq_of_beq_eq_true e3
        subst e1; subst e2; subst e3
        rw [top]
        show D.m (wr op' (eval I ρ f).mem (adr I ρ b + n) (eval I ρ v).val) =
          D.m (wr op' (wr op' (eval I ρ f).mem (adr I ρ b + n) (eval I ρ u).val) (adr I ρ b + n) (eval I ρ v).val)
        rw [wr_wr_same _ _ _ _ _ hv]
      | false =>
        simp only [Bool.cond_false]
        cases h2 : (apart a off (ssz op) b n (ssz op') && lessA a off b n) with
        | false => exact top _
        | true =>
          simp only [Bool.and_eq_true] at h2
          simp only [Bool.cond_true]
          show D.m (wr op' (eval I ρ (insS op off a v f)).mem (adr I ρ b + n) (eval I ρ u).val) =
            D.m (wr op (wr op' (eval I ρ f).mem (adr I ρ b + n) (eval I ρ u).val) (adr I ρ a + off) (eval I ρ v).val)
          have h3 : adr I ρ a + off + ssz op ≤ adr I ρ b + n ∨ adr I ρ b + n + ssz op' ≤ adr I ρ a + off := apart_sound I ρ h2.1
          rw [ih, mem_m, wr_wr_comm op op' _ _ _ _ _ h3]
    · exact top _

theorem huge_sound (I : Interp σ) (ρ : Nat → D σ) {F : Facts} (hF : Holds I ρ F) {m : Tm} (h : known F (huge m) = some false) :
    (eval I ρ m).mem.size ≤ 2 ^ 32 := by
  have h := known_sound I ρ hF h
  rw [huge, eval_mkInb, tb_b, eval_cst] at h
  have h := of_decide_eq_false h
  simp only [D.bv_ofBv, BitVec.toNat_ofNat, Nat.zero_mod] at h
  omega

theorem nrmL_sound (I : Interp σ) (ρ : Nat → D σ) {m a : Tm} {need : Nat} (hn : 0 < need) (hs : (eval I ρ m).mem.size ≤ 2 ^ 32) :
    ∀ (F : Facts) (b : Tm) (c : Nat), Holds I ρ F → adr I ρ b + c = adr I ρ a →
      adr I ρ (nrmL (base m) a need F b c).1 + (nrmL (base m) a need F b c).2 = adr I ρ a
  | [], b, c, _, h => h
  | (f, v) :: F, b, c, hF, h => by
    have hF' : Holds I ρ F := fun p hp => hF p (List.mem_cons_of_mem _ hp)
    have ih := nrmL_sound I ρ hn hs F b c hF' h
    cases f with
    | leaf _ _ => exact ih
    | node hd k m' b' x =>
      by_cases hh : hd = .inb
      · subst hh
        simp only [nrmL]
        cases h1 : (v && Tm.beq m' (base m)) with
        | false => exact ih
        | true =>
          simp only [Bool.cond_true]
          simp only [Bool.and_eq_true] at h1
          split
          · rename_i c' hc
            cases h2 : (Nat.blt c c' && Nat.ble (c' + need) k) with
            | false => exact ih
            | true =>
              simp only [Bool.cond_true]
              simp only [Bool.and_eq_true] at h2
              have h2 := Nat.le_of_ble_eq_true h2.2
              refine nrmL_sound I ρ hn hs F b' c' hF' ?_
              have hf := hF _ List.mem_cons_self
              simp only at hf
              rw [h1.1, Tm.eq_of_beq h1.2] at hf
              have hf : (D.b (decide (adr I ρ b' + k ≤ (eval I ρ (base m)).mem.size)) : D σ).tb = true := hf
              rw [tb_b] at hf
              have hf := of_decide_eq_true hf
              rw [(size_base I ρ m).1] at hf
              have e := congrArg (D.bv .w32) (num_sound I ρ hc)
              rw [eval_mkSub, D.bv_ofBv, D.bv_ofBv] at e
              have e := congrArg BitVec.toNat e
              rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show c' < 2 ^ wb .w32 by simp only [wb]; omega)] at e
              have l1 := adr_lt I ρ a
              have l2 := adr_lt I ρ b'
              unfold adr at *
              simp only [wb] at *
              omega
          · exact ih
      · have : nrmL (base m) a need ((.node hd k m' b' x, v) :: F) b c = nrmL (base m) a need F b c := by
          cases hd <;> first | rfl | exact absurd rfl hh
        rw [this]; exact ih

theorem nrm_sound (I : Interp σ) (ρ : Nat → D σ) {F : Facts} (hF : Holds I ρ F) (m a : Tm) (off : Nat) {sz : Nat} (hz : 0 < sz) :
    adr I ρ (nrm F m a off sz).1 + (nrm F m a off sz).2 = adr I ρ a + off := by
  unfold nrm
  cases h : decide (known F (huge m) = some false) with
  | false => exact place_sound I ρ a off
  | true =>
    simp only [Bool.cond_true]
    have hs := huge_sound I ρ hF (of_decide_eq_true h)
    have h1 := nrmL_sound I ρ (m := m) (a := a) (need := off + sz) (by omega) hs F a 0 hF (Nat.add_zero _)
    have h2 := place_sound I ρ (nrmL (base m) a (off + sz) F a 0).1 (off + (nrmL (base m) a (off + sz) F a 0).2)
    unfold adr at *
    omega

/-- A step of a build whose memory is split. -/
def tstep (M : Module) (priv : Bool) (K : Nat) (own : List (Nat × Nat)) (S : Tm) (F : Facts) (s : SSt) : SOut :=
  match s with
  | ⟨⟨.cons (.load op al off) is, a :: stk, cs, ls, rts⟩, up, .node .os n m j T, gs, w⟩ =>
    bif isTy a .i32 then
      match slot K S a off (lsz op) with
      | some p =>
        bif isPair own off (lenI is) && topOk F m j then .next ⟨⟨is, mkFwd op p j (fp K S) :: stk, cs, ls, rts⟩, up, .node .os n m j T, gs, w⟩
        else .bad
      | none => bif isPair own off (lenI is) then .bad else
            let r := nrm F m a off (lsz op)
            .fork (mkInb m r.1 (r.2 + lsz op)) (.next ⟨⟨is, mkFwd op r.2 m r.1 :: stk, cs, ls, rts⟩, up, .node .os n m j T, gs, w⟩)
              (.trap (.node .os n m j T) gs w)
    else .bad
  | ⟨⟨.cons (.store op al off) is, v :: a :: stk, cs, ls, rts⟩, up, .node .os n m j T, gs, w⟩ =>
    bif isTy a .i32 && isTy v (sty op) then
      match slot K S a off (ssz op) with
      | some p =>
        bif isPair own off (lenI is) && topOk F m j then
          .next ⟨⟨is, stk, cs, ls, rts⟩, up, .node .os n m (put op p (fp K S) v j) T, gs, w⟩
        else .bad
      | none => bif isPair own off (lenI is) then .bad else
            let r := nrm F m a off (ssz op)
            .fork (mkInb m r.1 (r.2 + ssz op)) (.next ⟨⟨is, stk, cs, ls, rts⟩, up, .node .os n (insS op r.2 r.1 v m) j T, gs, w⟩)
              (.trap (.node .os n m j T) gs w)
    else .bad
  | ⟨⟨.cons i is, stk, cs, ls, rts⟩, up, m, gs, w⟩ =>
    bif quietI M priv i then sstep M priv ⟨⟨.cons i is, stk, cs, ls, rts⟩, up, m, gs, w⟩ else .bad
  | s => sstep M priv s

section
variable (I : Interp σ) (ρ : Nat → D σ) (M : Module)

theorem adr_TOP (h : I.hi < 2 ^ 32) : adr I ρ TOP = I.hi := by
  simp only [adr, TOP, eval, evalNode, D.bv, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt h

theorem topOk_sound {F : Facts} {m j : Tm} (hF : Holds I ρ F) (h : topOk F m j = true) (hI : I.hi < 2 ^ 32) :
    I.hi ≤ (eval I ρ m).mem.size ∧ I.hi ≤ (eval I ρ j).mem.size := by
  simp only [topOk, Bool.and_eq_true, decide_eq_true_eq] at h
  have f1 := known_sound I ρ hF h.1
  have f2 := known_sound I ρ hF h.2
  rw [eval_mkInb, tb_b] at f1 f2
  have f1 := of_decide_eq_true f1
  have f2 := of_decide_eq_true f2
  have := adr_TOP I ρ hI
  unfold adr at this
  rw [this] at f1 f2
  exact ⟨by omega, by omega⟩

theorem eval_os (n : Nat) (m j T : Tm) :
    eval I ρ (.node .os n m j T) = .m (over I.lo I.hi (eval I ρ m).mem (eval I ρ j).mem) := rfl

theorem agree_over {lo hi s0 : Nat} {m m' j j' : Mem} (h : m'.size = m.size) (h1 : lo ≤ s0)
    (hj : ∀ a, s0 ≤ a → a < hi → j'.byte a = j.byte a) : Agree s0 hi (over lo hi m j) (over lo hi m' j') := by
  intro a ha hb
  by_cases hs : a < m.size
  · rw [byte_over _ _ _ _ _ hs, byte_over _ _ _ _ _ (by omega), if_pos (by omega), if_pos (by omega)]
    exact hj a ha hb
  · rw [Mem.byte_of_size_le (by rw [size_over]; omega), Mem.byte_of_size_le (by rw [size_over]; omega)]

/-- an access of the second build at a place that is not its own lies outside the stack -/
theorem outside_acc {own : List (Nat × Nat)} {s : SSt} {c : St σ} (hd : Den I ρ s c)
    (hB : Outside own I.lo I.hi c.fr c.store) {a : Tm} {off sz : Nat} {is : Instrs} (ho : isPair own off (lenI is) = false)
    (hz : 0 < sz) (hs : site s.fr.code = (off, lenI is))
    (ht : (adr I ρ a + off, sz) ∈ touches (⟨dFr I ρ s.fr, [], c.store⟩ : St σ))
    (hr : adr I ρ a + off + sz ≤ (eval I ρ s.mem).mem.size) :
    adr I ρ a + off + sz ≤ I.lo ∨ I.hi ≤ adr I ρ a + off ∨ I.hi ≤ I.lo := by
  have e : c.fr = dFr I ρ s.fr := hd.1
  rw [e] at hB
  have hsz : (eval I ρ s.mem).mem.size = c.store.mem.size := by rw [hd.2.2.1]; rfl
  rcases hB with h | h
  · have h : site s.fr.code ∈ own := h
    rw [hs] at h
    rw [isPair_sound h] at ho; contradiction
  · have h1 := h _ ht (by simp only; omega)
    have h2 := h1 I.lo (Nat.le_refl _)
    have h3 := h1 (adr I ρ a + off)
    simp only at h2 h3
    omega

/-- **The machine does what the step says**, and what lies above the frame of the running function stays. -/
theorem tstep_sound {priv : Bool} {K s0 : Nat} {own : List (Nat × Nat)} {S : Tm} {F : Facts}
    {s : SSt} {c : St σ} (hd : Den I ρ s c) (hp : priv = true → I.host.indirect = none) (hF : Holds I ρ F)
    (hI : I.hi < 2 ^ 32) (hS : adr I ρ S = s0) (hK : I.lo + K ≤ s0) (hh : s0 ≤ I.hi)
    (hB : Outside own I.lo I.hi c.fr c.store) :
    DOut I ρ (tstep M priv K own S F s) (mstep M I.host c) ∧
      (tstep M priv K own S F s ≠ .bad → OutK (Agree s0 I.hi c.store.mem) (mstep M I.host c)) := by
  have gen := sstep_sound I ρ M hd hp
  have same : Agree s0 I.hi c.store.mem c.store.mem := fun _ _ _ => rfl
  unfold tstep
  split
  · rename_i op al off is a stk cs ls rts up n m j T gs w
    have keepM : OutK (Agree s0 I.hi c.store.mem) (mstep M I.host c) := by
      obtain ⟨fr, u, st⟩ := c
      obtain ⟨h1, _⟩ := hd
      simp only at h1; subst h1
      exact load_K op al off is _ _ _ _ _ st same
    cases ht : isTy a .i32 with
    | false => exact ⟨trivial, fun h => absurd rfl h⟩
    | true =>
      simp only [Bool.cond_true]
      have key : ∀ t, adr I ρ a + off + lsz op ≤ (eval I ρ m).mem.size →
          eval I ρ t = .v (rd op (over I.lo I.hi (eval I ρ m).mem (eval I ρ j).mem) (adr I ρ a + off)) →
          DOut I ρ (.next ⟨⟨is, t :: stk, cs, ls, rts⟩, up, .node .os n m j T, gs, w⟩) (mstep M I.host c) := by
        intro t hr ev
        have g := gen
        simp only [sstep, plainS, ht, Bool.cond_true, DOut, eval_mkInb, tb_b, eval_os, mem_m, size_over] at g
        rw [decide_eq_true (by unfold adr at hr; omega)] at g
        simp only [Bool.cond_true, Ctx.k, DOut] at g
        obtain ⟨c', e1, e2⟩ := g
        refine ⟨c', e1, den_top I ρ (mem' := .nil) e2 ?_⟩
        rw [eval_mkFwd I ρ _ _ _ _ (by rw [eval_os]; simp only [mem_m, size_over]; unfold adr at hr; omega), ev, eval_os]
        rfl
      split
      · rename_i p hs
        cases hf : (isPair own off (lenI is) && topOk F m j) with
        | false => exact ⟨trivial, fun h => absurd rfl h⟩
        | true =>
          obtain ⟨f1, f2⟩ := topOk_sound I ρ hF (Bool.and_eq_true_iff.mp hf).2 hI
          obtain ⟨p1, p2⟩ := slot_sound I ρ hs (by omega)
          have p3 := adr_fp I ρ (K := K) (S := S) (by omega)
          refine ⟨?_, fun _ => keepM⟩
          simp only [Bool.cond_true]
          apply key _ (by omega)
          rw [eval_mkFwd I ρ _ _ _ _ (by unfold adr at p3 p1 hS; omega)]
          rw [rd_over_in _ _ _ _ _ _ (by omega) (by omega) (by omega)]
          unfold adr at p3 p1
          rw [p3, ← p1]; rfl
      · cases ho : isPair own off (lenI is) with
        | true => exact ⟨trivial, fun h => absurd rfl h⟩
        | false =>
          refine ⟨?_, fun _ => keepM⟩
          simp only [Bool.cond_false, DOut]
          have hz : 0 < lsz op := by cases op <;> decide
          have en := nrm_sound I ρ hF m a off hz
          generalize nrm F m a off (lsz op) = q at en ⊢
          have en' : ((eval I ρ q.1).bv .w32).toNat + q.2 = ((eval I ρ a).bv .w32).toNat + off := en
          have eb : (eval I ρ (mkInb m q.1 (q.2 + lsz op))).tb = (eval I ρ (mkInb m a (off + lsz op))).tb := by
            rw [eval_mkInb, eval_mkInb, tb_b, tb_b, ← Nat.add_assoc, ← Nat.add_assoc, en']
          rw [eb]
          cases hb : (eval I ρ (mkInb m a (off + lsz op))).tb with
          | true =>
            simp only [Bool.cond_true]
            have hr := hb
            rw [eval_mkInb, tb_b] at hr
            have hr := of_decide_eq_true hr
            have hr : adr I ρ a + off + lsz op ≤ (eval I ρ m).mem.size := by unfold adr; omega
            have r2 := outside_acc I ρ hd hB ho (a := a) (off := off) (sz := lsz op) (is := is) (by cases op <;> decide)
              rfl (by simp only [touches, dFr, vls_cons, isTy_i32 I ρ ht, List.mem_singleton, adr])
              (by rw [eval_os]; simp only [mem_m, size_over]; exact hr)
            apply key _ hr
            rw [eval_mkFwd I ρ _ _ _ _ (by unfold adr at hr; omega), rd_over_out _ _ _ _ _ _ r2, en']
            rfl
          | false =>
            simp only [Bool.cond_false]
            have g := gen
            simp only [sstep, plainS, ht, Bool.cond_true, DOut] at g
            have hb' : (eval I ρ (mkInb (.node .os n m j T) a (off + lsz op))).tb = false := hb
            rw [hb'] at g
            exact g
  · rename_i op al off is v a stk cs ls rts up n m j T gs w
    have hcm : c.store.mem = over I.lo I.hi (eval I ρ m).mem (eval I ρ j).mem := by
      have := hd.2.2.1
      rw [eval_os] at this
      exact (D.m.inj this).symm
    cases h : (isTy a .i32 && isTy v (sty op)) with
    | false => exact ⟨trivial, fun h => absurd rfl h⟩
    | true =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨ht, hv⟩ := h
      have hty : tyOf (eval I ρ v).val = sty op := vl_ty I ρ (of_decide_eq_true hv)
      simp only [Bool.cond_true]
      have key : ∀ m' j', adr I ρ a + off + ssz op ≤ (eval I ρ m).mem.size →
          over I.lo I.hi (eval I ρ m').mem (eval I ρ j').mem =
            wr op (over I.lo I.hi (eval I ρ m).mem (eval I ρ j).mem) (adr I ρ a + off) (eval I ρ v).val →
          DOut I ρ (.next ⟨⟨is, stk, cs, ls, rts⟩, up, .node .os n m' j' T, gs, w⟩) (mstep M I.host c) := by
        intro m' j' hr ev
        have g := gen
        simp only [sstep, plainS, ht, hv, Bool.and_self, Bool.cond_true, DOut, eval_mkInb, tb_b, eval_os, mem_m, size_over] at g
        rw [decide_eq_true (by unfold adr at hr; omega)] at g
        simp only [Bool.cond_true, Ctx.k, DOut] at g
        obtain ⟨c', e1, e2⟩ := g
        refine ⟨c', e1, den_mem I ρ e2 ?_⟩
        rw [eval_mkSto, eval_os, eval_os, ev]
        rfl
      have keepM : ∀ m' j', DOut I ρ (.next ⟨⟨is, stk, cs, ls, rts⟩, up, .node .os n m' j' T, gs, w⟩) (mstep M I.host c) →
          (eval I ρ m').mem.size = (eval I ρ m).mem.size →
          (∀ x, s0 ≤ x → x < I.hi → (eval I ρ j').mem.byte x = (eval I ρ j).mem.byte x) →
          OutK (Agree s0 I.hi c.store.mem) (mstep M I.host c) := by
        intro m' j' h1 h2 h3
        obtain ⟨c', e1, e2⟩ := h1
        rw [e1]
        have := e2.2.2.1
        rw [eval_os] at this
        show Agree s0 I.hi c.store.mem c'.store.mem
        rw [hcm, ← D.m.inj this]
        exact agree_over h2 (by omega) h3
      split
      · rename_i p hs
        cases hf : (isPair own off (lenI is) && topOk F m j) with
        | false => exact ⟨trivial, fun h => absurd rfl h⟩
        | true =>
          obtain ⟨f1, f2⟩ := topOk_sound I ρ hF (Bool.and_eq_true_iff.mp hf).2 hI
          obtain ⟨p1, p2⟩ := slot_sound I ρ hs (by omega)
          have p3 := adr_fp I ρ (K := K) (S := S) (by omega)
          simp only [Bool.cond_true]
          have e := key m (put op p (fp K S) v j) (by omega) (by
            rw [put_sound I ρ hty, p3, ← p1, mem_m]
            rw [wr_over_in _ _ _ _ _ _ _ hty (by omega) (by omega) (by omega) (by omega)])
          refine ⟨e, fun _ => keepM _ _ e rfl ?_⟩
          intro x hx _
          rw [put_sound I ρ hty, p3, mem_m]
          exact byte_wr _ _ _ _ _ (by omega)
      · cases ho : isPair own off (lenI is) with
        | true => exact ⟨trivial, fun h => absurd rfl h⟩
        | false =>
          simp only [Bool.cond_false, DOut]
          have hz : 0 < ssz op := by cases op <;> decide
          have en := nrm_sound I ρ hF m a off hz
          generalize nrm F m a off (ssz op) = q at en ⊢
          have en' : ((eval I ρ q.1).bv .w32).toNat + q.2 = ((eval I ρ a).bv .w32).toNat + off := en
          have eb : (eval I ρ (mkInb m q.1 (q.2 + ssz op))).tb = (eval I ρ (mkInb m a (off + ssz op))).tb := by
            rw [eval_mkInb, eval_mkInb, tb_b, tb_b, ← Nat.add_assoc, ← Nat.add_assoc, en']
          rw [eb]
          cases hb : (eval I ρ (mkInb m a (off + ssz op))).tb with
          | true =>
            simp only [Bool.cond_true]
            have hr := hb
            rw [eval_mkInb, tb_b] at hr
            have hr := of_decide_eq_true hr
            have hr : adr I ρ a + off + ssz op ≤ (eval I ρ m).mem.size := by unfold adr; omega
            have r2 := outside_acc I ρ hd hB ho (a := a) (off := off) (sz := ssz op) (is := is) (by cases op <;> decide)
              rfl (by simp only [touches, dFr, vls_cons, isTy_i32 I ρ ht, List.mem_singleton, adr])
              (by rw [eval_os]; simp only [mem_m, size_over]; exact hr)
            have ei := insS_sound I ρ (op := op) (off := q.2) (a := q.1) hty m
            rw [en] at ei
            have e := key (insS op q.2 q.1 v m) j hr (by
              rw [ei, mem_m, wr_over_out _ _ _ _ _ _ _ hty hr r2])
            exact ⟨e, fun _ => keepM _ _ e (by rw [ei, mem_m, size_wr]) (fun _ _ _ => rfl)⟩
          | false =>
            simp only [Bool.cond_false]
            have g := gen
            simp only [sstep, plainS, ht, hv, Bool.and_self, Bool.cond_true, DOut] at g
            have hb' : (eval I ρ (mkInb (.node .os n m j T) a (off + ssz op))).tb = false := hb
            rw [hb'] at g
            refine ⟨g, fun _ => ?_⟩
            obtain ⟨st, e, _⟩ := g
            rw [e]; trivial
  · rename_i i is stk cs ls rts up m gs w _ _
    cases hq : quietI M priv i with
    | false => exact ⟨trivial, fun h => absurd rfl h⟩
    | true =>
      refine ⟨gen, fun _ => ?_⟩
      obtain ⟨fr, u, st⟩ := c
      obtain ⟨h1, _⟩ := hd
      simp only at h1; subst h1
      exact quietI_K hp hq is _ _ _ _ _ st same
  · rename_i h1 h2 h3
    refine ⟨gen, fun _ => ?_⟩
    obtain ⟨⟨code, stk, cs, ls, rts⟩, up, m, gs, w⟩ := s
    obtain ⟨fr, u, st⟩ := c
    obtain ⟨e1, _⟩ := hd
    simp only at e1; subst e1
    cases code with
    | nil => exact fall_K _ _ _ st _ _ same _
    | cons i is => exact absurd rfl (h3 i is stk cs ls rts up m gs w)
end

/-- how far the pointer `t` is below `S`, if that is a constant at most `K` -/
def depth (K : Nat) (S t : Tm) : Option Nat :=
  match num .w32 (mkSub .w32 S t) with
  | some d => bif Nat.ble d K && Nat.blt d (2 ^ 32) then some d else none
  | none => none

theorem depth_sound (I : Interp σ) (ρ : Nat → D σ) {K d : Nat} {S t : Tm} (h : depth K S t = some d) (hK : K ≤ adr I ρ S) :
    d ≤ K ∧ adr I ρ t = adr I ρ S - d := by
  unfold depth at h
  split at h
  · rename_i n hn
    cases hc : (Nat.ble n K && Nat.blt n (2 ^ 32)) with
    | false => rw [hc] at h; simp at h
    | true =>
      rw [hc] at h
      simp only [Bool.cond_true, Option.some.injEq] at h
      subst h
      simp only [Bool.and_eq_true] at hc
      have h1 := Nat.le_of_ble_eq_true hc.1
      have h2 : n < 2 ^ 32 := Nat.le_of_ble_eq_true hc.2
      have e := congrArg (D.bv .w32) (num_sound I ρ hn)
      rw [eval_mkSub, D.bv_ofBv, D.bv_ofBv] at e
      have e := congrArg BitVec.toNat e
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2] at e
      have l1 := adr_lt I ρ S
      have l2 := adr_lt I ρ t
      refine ⟨h1, ?_⟩
      unfold adr at *
      simp only [wb] at *
      omega
  · contradiction

/-- the slots of a frame at or above position `p0`, stored over the memory `b` -/
def rebase (K p0 : Nat) (S b : Tm) : Tm → Option Tm
  | .node (.sto op) n f a u =>
    match rebase K p0 S b f, slot K S a n (ssz op) with
    | some r, some p =>
      bif Nat.ble p0 p then some (.node (.sto op) n r a u) else bif Nat.ble (p + ssz op) p0 then some r else none
    | _, _ => none
  | _ => some b

theorem rebase_bytes (I : Interp σ) (ρ : Nat → D σ) {K p0 : Nat} {S b : Tm} {M : Mem} (hb : eval I ρ b = .m M)
    (hK : K ≤ adr I ρ S) (hp : p0 ≤ K) (hM : adr I ρ S ≤ M.size) : ∀ (j r : Tm), rebase K p0 S b j = some r →
    adr I ρ S ≤ (eval I ρ j).mem.size →
    ∃ R, eval I ρ r = .m R ∧ R.size = M.size ∧ R.maxPages = M.maxPages ∧
      (∀ a, a < adr I ρ S - K + p0 ∨ adr I ρ S ≤ a → R.byte a = M.byte a) ∧
      (∀ a, adr I ρ S - K + p0 ≤ a → a < adr I ρ S → R.byte a = M.byte a ∨ R.byte a = (eval I ρ j).mem.byte a)
  | .leaf h n, r, e, _ => by
    simp only [rebase, Option.some.injEq] at e; subst e
    exact ⟨M, hb, rfl, rfl, fun _ _ => rfl, fun _ _ _ => Or.inl rfl⟩
  | .node h n f a u, r, e, hs => by
    unfold rebase at e
    split at e
    · rename_i op n' f' a' u' e0
      cases e0
      have ev : eval I ρ (.node (.sto op) n f a u) = .m (wr op (eval I ρ f).mem (adr I ρ a + n) (eval I ρ u).val) := rfl
      rw [ev, mem_m, size_wr] at hs
      split at e
      · rename_i r' p hr' hsl
        obtain ⟨R, h1, h2, h2', h3, h4⟩ := rebase_bytes I ρ hb hK hp hM f r' hr' hs
        obtain ⟨p1, p2⟩ := slot_sound I ρ hsl hK
        cases hc : Nat.ble p0 p with
        | true =>
          have hc := Nat.le_of_ble_eq_true hc
          rw [Nat.ble_eq_true_of_le hc] at e
          simp only [Bool.cond_true, Option.some.injEq] at e
          subst e
          refine ⟨wr op R (adr I ρ a + n) (eval I ρ u).val, ?_, by rw [size_wr, h2], by rw [maxPages_wr, h2'], ?_, ?_⟩
          · simp only [eval, evalNode, h1]; rfl
          · intro x hx
            rw [byte_wr _ _ _ _ _ (by omega)]
            exact h3 x hx
          · intro x hx1 hx2
            rw [ev, mem_m]
            rcases wr_form op (eval I ρ u).val with ⟨w, hw⟩ | ⟨_, hw⟩
            · rw [hw, hw, Mem.byte_writeN, Mem.byte_writeN]
              by_cases hin : adr I ρ a + n ≤ x ∧ x < adr I ρ a + n + ssz op
              · rw [if_pos ⟨hin.1, hin.2, by omega⟩, if_pos ⟨hin.1, hin.2, by omega⟩]
                exact Or.inr rfl
              · rw [if_neg (by omega), if_neg (by omega)]
                exact h4 x hx1 hx2
            · rw [hw, hw]; exact h4 x hx1 hx2
        | false =>
          rw [hc] at e
          simp only [Bool.cond_false] at e
          cases hc2 : Nat.ble (p + ssz op) p0 with
          | false => rw [hc2] at e; simp at e
          | true =>
            rw [hc2] at e
            have hc2 := Nat.le_of_ble_eq_true hc2
            simp only [Bool.cond_true, Option.some.injEq] at e
            subst e
            refine ⟨R, h1, h2, h2', h3, ?_⟩
            intro x hx1 hx2
            rw [ev, mem_m, byte_wr _ _ _ _ _ (by omega)]
            exact h4 x hx1 hx2
      · contradiction
    · simp only [Option.some.injEq] at e; subst e
      exact ⟨M, hb, rfl, rfl, fun _ _ => rfl, fun _ _ _ => Or.inl rfl⟩

/-- the slots of the caller are still there after a call -/
theorem rebase_sound (I : Interp σ) (ρ : Nat → D σ) {K p0 : Nat} {S b j r : Tm} {M : Mem} (hb : eval I ρ b = .m M)
    (h : rebase K p0 S b j = some r) (hK : K ≤ adr I ρ S) (hp : p0 ≤ K) (hM : adr I ρ S ≤ M.size)
    (hj : adr I ρ S ≤ (eval I ρ j).mem.size)
    (same : ∀ a, adr I ρ S - K + p0 ≤ a → a < adr I ρ S → M.byte a = (eval I ρ j).mem.byte a) : eval I ρ r = .m M := by
  obtain ⟨R, h1, h2, h2', h3, h4⟩ := rebase_bytes I ρ hb hK hp hM j r h hj
  rw [h1]
  congr 1
  apply Mem.ext_of_bytes h2 h2'
  intro a _
  by_cases hr : a < adr I ρ S - K + p0 ∨ adr I ρ S ≤ a
  · exact h3 a hr
  · rcases h4 a (by omega) (by omega) with h | h
    · exact h
    · rw [h, same a (by omega) (by omega)]

theorem over_eq {lo hi : Nat} {M N : Mem} (h : Mem.EqOutside lo hi M N) : over lo hi M N = N := by
  obtain ⟨h1, h2, h3⟩ := h
  apply Mem.ext_of_bytes (by rw [size_over, ← h1]) (by rw [maxPages_over, ← h2])
  intro a ha
  rw [size_over] at ha
  rw [byte_over _ _ _ _ _ ha]
  split
  · rfl
  · exact (h3 a (by omega)).symm

theorem over_both (lo hi : Nat) (m j j' : Mem) : Mem.EqOutside lo hi (over lo hi m j) (over lo hi m j') :=
  ⟨by rw [size_over, size_over], rfl, fun a h => by rw [byte_over_out lo hi m j a h, byte_over_out lo hi m j' a h]⟩

/-! ### certificates -/

/-- calls of the second build have numbers from here on -/
def BB : Nat := 1048576

/-- the global that stands in for the stack pointer where the other globals are compared -/
def z0 : Tm := cst .w32 0

structure TCert where
  /-- the modules, the globals and the memory bound; the stack pointers are `z0`; no pairs and no cut points -/
  base : Cert
  /-- globals at entry: those of `base`, or constants -/
  ea : List Tm
  eb : List Tm
  /-- the stack pointer at entry -/
  sa : Tm
  /-- the globals that hold the stack pointer; `i'` may be out of range if the second build has none -/
  i : Nat
  i' : Nat
  /-- bytes that a frame may have -/
  K : Nat
  /-- the slots of the frames: a store that fills each, and its position from the bottom -/
  lay : List (StoreOp × Nat)
  lay' : List (StoreOp × Nat)
  /-- places of each build that address its own frame -/
  own : List (Nat × Nat)
  own' : List (Nat × Nat)
  /-- does the second build move the stack pointer around a matched call? -/
  rb : Bool
  /-- class S4: nothing is claimed when the first build traps -/
  dbg : Bool
  /-- functions of the first build that never return -/
  nr : List Nat
  /-- functions that call each other -/
  pairs : List (Nat × Nat × FPrf)
  f : Nat
  g : Nat
  script : FPrf
  cuts : List (FCut × FPrf)

def advT (M : Module) (priv : Bool) (K : Nat) (own : List (Nat × Nat)) (S : Tm) (F : Facts) : Nat → SOut → Option SOut
  | 0, x => some x
  | n+1, x => match reduce F x with
    | .next s => advT M priv K own S F n (tstep M priv K own S F s)
    | _ => none

def spT (s : SSt) : Tm := match s.mem with
  | .node .os _ _ _ S => S
  | t => t

def isAt (gs : List Tm) (i : Nat) (S : Tm) (d : Bool) : Bool := match gs[i]? with
  | some t => Tm.beq t S
  | none => d

/-- both builds are about to call `f` and `g` with the same arguments: the facts and the states after the calls -/
def TCert.meet (C : TCert) (S T : Tm) (F : Facts) (s t : SSt) (f g : Nat) : Option (Facts × SSt × SSt) :=
  match C.base.A.funcType f, C.base.B.funcType g with
  | some ft, some ft' =>
    match atCall C.base.A f ft s, atCall C.base.B g ft t, s.mem, t.mem with
    | some (as, ra), some (bs, rb), .node .os _ m j S', .node .os _ m' j' T' =>
      let cA : Tm := .node .call f (listS as) (.node .pair 0 s.mem (listS s.gs) .nil) s.w
      let cB : Tm := .node .call (g + BB) (listS bs) (.node .pair 0 t.mem (listS t.gs) .nil) t.w
      let mA : Tm := .node .rmem 0 cA .nil .nil
      let mB : Tm := .node .rmem 0 cB .nil .nil
      let sp := (s.gs[C.i]?).getD .nil
      let tp := (t.gs[C.i']?).getD T
      match depth C.K S sp, depth C.K T tp with
      | some d, some d' =>
        match rebase C.K (C.K - d) S mA j, rebase C.K (C.K - d') T mB j' with
        | some r, some r' =>
          let θ := globS cA 0 C.base.ga
          let vs := rvalsS cA 0 ft.results
          let w : Tm := .node .rworld 0 cA .nil .nil
          bif isAt C.base.ga C.i z0 true && decide (ft = ft') && !Nat.blt f C.base.A.nImportedFuncs && !Nat.blt g C.base.B.nImportedFuncs &&
              (C.base.A.funcs[f - C.base.A.nImportedFuncs]?).isSome &&
              (C.base.B.funcs[g - C.base.B.nImportedFuncs]?).isSome && Nat.blt f BB &&
              tysOk as ft.params && beqL as bs && Tm.beq S' S && Tm.beq T' T && Tm.beq m m' && topOk F m j &&
              decide (known F (mkInb j' TOP 0) = some true) &&
              Tm.beq s.w t.w && sameG C.base (s.gs.set C.i z0) (t.gs.set C.i' z0) && isTy sp .i32 && isTy tp .i32 &&
              Nat.blt C.i s.gs.length && (C.rb || Nat.beq d' 0) && (!C.rb || Nat.blt C.i' t.gs.length) &&
              (Nat.beq C.base.min 0 || decide (known F (minF C.base.min m) = some true)) &&
              decide (known F (huge m) = some false) then
            some ((huge mA, false) :: (mkInb mA TOP 0, true) :: (mkInb mB TOP 0, true) :: F,
              ra vs (.node .os C.K mA r S) ((C.base.ga.map (inst θ)).set C.i sp) w,
              rb vs (.node .os C.K mA r' T) ((C.base.gb.map (inst θ)).set C.i' tp) w)
          else none
        | _, _ => none
      | _, _ => none
    | _, _, _, _ => none
  | _, _ => none

/-- replay a script; `S` and `T` are the stack pointers of the two running functions at their entry -/
def tcheck (C : TCert) : FPrf → Tm → Tm → Facts → SOut → SOut → Bool → Bool
  | .a n p, S, T, F, x, y, pa => match advT C.base.A C.base.priv C.K C.own S F n x with
    | some x => tcheck C p S T F x y (pa || Nat.blt 0 n)
    | none => false
  | .b n p, S, T, F, x, y, pa => match advT C.base.B C.base.priv C.K C.own' T F n y with
    | some y => tcheck C p S T F x y pa
    | none => false
  | .sa p q, S, T, F, x, y, pa => match reduce F x with
    | .fork t x1 x2 => tcheck C p S T (asm t true F) x1 y pa && tcheck C q S T (asm t false F) x2 y pa
    | _ => false
  | .sb p q, S, T, F, x, y, pa => match reduce F y with
    | .fork t y1 y2 => tcheck C p S T (asm t true F) x y1 pa && tcheck C q S T (asm t false F) x y2 pa
    | _ => false
  | .eq u v p, S, T, F, x, y, pa =>
    same F u v && tcheck C p (repl u v S) (repl u v T) (eqF u v F) (mapO (repl u v) x)
      (mapO (repl u v) y) pa
  | .tv t p, S, T, F, x, y, pa => match known F t with
    | some b =>
      let u := cst .w32 (bif b then 1 else 0)
      isBool t && tcheck C p (repl t u S) (repl t u T) F (mapO (repl t u) x) (mapO (repl t u) y) pa
    | none => false
  | .cs t p q, S, T, F, x, y, pa => tcheck C p S T (asm t true F) x y pa && tcheck C q S T (asm t false F) x y pa
  | .abs, _, _, F, _, _, _ => absurdF F
  | .cut k θ, S, T, F, x, y, pa => match C.cuts[k]?, reduce F x, reduce F y with
    | some (c, _), .next s, .next t =>
      let θ := θ ++ (bindS c.a s ++ bindS c.b t)
      pa && beqS (instS θ c.a) s && beqS (instS θ c.b) t && Tm.beq (inst θ (spT c.a)) S && Tm.beq (inst θ (spT c.b)) T &&
        c.F.all (fun p => decide (known F (inst θ p.1) = some p.2))
    | _, _, _ => false
  | .call k p, S, T, F, x, y, _ => match C.pairs[k]?, reduce F x, reduce F y with
    | some (f, g, _), .next s, .next t => match C.meet S T F s t f g with
      | some (F, s, t) => tcheck C p S T F (.next s) (.next t) true
      | none => false
    | _, _, _ => false
  | .fin, S, T, F, x, y, _ => match reduce F x, reduce F y with
    | .ok vs (.node .os _ m j S') g w, .ok vs' (.node .os _ m' j' T') g' w' =>
      Tm.beq S' S && Tm.beq T' T && beqL vs vs' && Tm.beq m m' && Tm.beq w w' && topOk F m j &&
        sameG C.base (g.set C.i z0) (g'.set C.i' z0) && isAt g C.i S false && isAt g' C.i' T true &&
        isTy S .i32 && isTy T .i32 && decide (known F (huge m) = some false)
    | .trap (.node .os _ m _ _) g w, .trap (.node .os _ m' _ _) g' w' =>
      Tm.beq m m' && Tm.beq w w' && sameG C.base (g.set C.i z0) (g'.set C.i' z0)
    | _, _ => false
  | .tr, _, _, F, x, _, _ => C.dbg && match reduce F x with
    | .trap _ _ _ => true
    | _ => false
  | .nr, _, _, F, x, _, _ => C.dbg && match reduce F x with
    | .next s => goodSt C.base.A.nImportedFuncs C.nr s
    | _ => false

/-- the whole memory of the first build at the entry of a function; `vM` is that of the second -/
def vA : Tm := .leaf .vmem 1002

/-- a memory with the slots of a frame named -/
def layT (b a : Tm) : List (StoreOp × Nat) → Tm
  | [] => b
  | (op, p) :: l => mkSto op p (layT b a l) a (mkLd (back op) p b a)

def TCert.entryF (C : TCert) : Facts := (huge vM, false) :: (mkInb vM TOP 0, true) :: (mkInb vA TOP 0, true) :: C.base.entryF

/-- functions `f` and `g`, entered with these globals and stack pointers -/
def TCert.okEntry (C : TCert) (ea eb : List Tm) (sa sb : Tm) (p : Nat × Nat × FPrf) : Bool :=
  match startS C.base.A p.1 (ea.set C.i sa), startS C.base.B p.2.1 (eb.set C.i' sb) with
  | some s, some t =>
    decide (C.base.A.funcType p.1 = C.base.B.funcType p.2.1) &&
    (match C.base.A.funcType p.1 with
      | some ft => Nat.ble ft.params.length 1000
      | none => false) &&
    tcheck C p.2.2 sa sb C.entryF (.next { s with mem := .node .os C.K vM (layT vA (fp C.K sa) C.lay) sa })
      (.next { t with mem := .node .os C.K vM (layT vM (fp C.K sb) C.lay') sb }) false
  | _, _ => false

/-- variables for the stack pointers at the entry of a pair -/
def vS : Tm := .leaf (.var .i32) 1190
def vT : Tm := .leaf (.var .i32) 1191

def lowVars (l : List Tm) : Bool := match varsG l with
  | some v => v.all fun p => Nat.blt p.1 1190
  | none => false

def TCert.okG (C : TCert) : Bool :=
  C.base.okG && ((beqL C.ea C.base.ga && beqL C.eb C.base.gb) || (decide (varsG C.ea = some []) && decide (varsG C.eb = some []))) &&
  (Tm.beq C.sa vS || ((num .w32 C.sa).isSome && isTy C.sa .i32)) && lowVars C.base.ga && lowVars C.base.gb &&
  Nat.blt C.i C.base.ga.length && Nat.blt C.i C.ea.length

def TCert.okCut (C : TCert) (c : FCut × FPrf) : Bool :=
  tcheck C c.2 (spT c.1.a) (spT c.1.b) c.1.F (.next c.1.a) (.next c.1.b) false

def TCert.ok (C : TCert) : Bool :=
  C.okG && nrOk C.base.A C.nr && C.okEntry C.ea C.eb C.sa C.sa (C.f, C.g, C.script) &&
  C.pairs.all (C.okEntry C.base.ga C.base.gb vS vT) && C.cuts.all C.okCut

/-! ### what a certificate proves -/

/-- the globals of the two builds match and the stack pointers are `sA` and `sB` -/
def TG (C : TCert) (I : Interp σ) (sA sB : Nat) (g g' : List Value) : Prop :=
  GRel C.base I (g.set C.i (.i32 0#32)) (g'.set C.i' (.i32 0#32)) ∧ g[C.i]? = some (.i32 (BitVec.ofNat 32 sA)) ∧
    ∀ v, g'[C.i']? = some v → v = .i32 (BitVec.ofNat 32 sB)

/-- the stack lies in the memory, and the memory has at most 4 GiB -/
def Sized (hi : Nat) (M : Mem) : Prop := hi ≤ M.size ∧ M.size ≤ 2 ^ 32

/-- The same outcome, except for the stack `lo ≤ a < hi`: both return the same values or both trap, with the
    same bytes outside the stack, the same world and matching globals. After a return the stack pointers are
    those of the entry, and the bytes above them are those of the entry, `MA` and `MB`. -/
def TRel (C : TCert) (I : Interp σ) (sA sB : Nat) (MA MB : Mem) : FRes σ → FRes σ → Prop
  | .ok vs st, .ok vs' st' =>
    vs = vs' ∧ Mem.EqOutside I.lo I.hi st.mem st'.mem ∧ Sized I.hi st.mem ∧ st.world = st'.world ∧
      TG C I sA sB st.globals st'.globals ∧ Agree sA I.hi MA st.mem ∧ Agree sB I.hi MB st'.mem
  | .trap st, .trap st' =>
    Mem.EqOutside I.lo I.hi st.mem st'.mem ∧ st.world = st'.world ∧
      GRel C.base I (st.globals.set C.i (.i32 0#32)) (st'.globals.set C.i' (.i32 0#32))
  | .invalid, .invalid => True
  | _, _ => False

section
variable (C : TCert) (host : Host σ) (lo hi : Nat)

/-- the interpretation of call terms: the first build's functions, and those of the second from `BB` on -/
noncomputable def itpT : Interp σ :=
  ⟨fun n a s => if n < BB then den C.base.A host n a s else den C.base.B host (n - BB) a s, host, lo, hi⟩
local notation "J" => itpT C host lo hi

/-- the premises on the rest of the two runs -/
def Prem (ox oy : Out σ) : Prop :=
  Always C.base.A host (Outside C.own lo hi) ox ∧ Always C.base.B host (Outside C.own' lo hi) oy ∧
    (C.pairs ≠ [] → Always C.base.A host (Room C.i (lo + C.K)) ox ∧
      (C.rb = true → Always C.base.B host (Room C.i' (lo + C.K)) oy))

/-- the runs of at most `n` steps of the first build have a matching run of the second -/
def TOK (n : Nat) (sA sB : Nat) (MA MB : Mem) (ox oy : Out σ) : Prop :=
  ∀ r, run C.base.A host n ox = some r → Prem C host lo hi ox oy →
    (C.dbg = true ∧ Fails r) ∨ ∃ r', Ends C.base.B host oy r' ∧ TRel C J sA sB MA MB r r'

/-- where a frame may start -/
def Fits (s : Nat) : Prop := lo + C.K ≤ s ∧ s ≤ hi

def TCutOK (n : Nat) : Prop := ∀ (k : Nat) (c : FCut) (p : FPrf), C.cuts[k]? = some (c, p) →
  ∀ ρ a b sA sB MA MB, Holds J ρ c.F → adr J ρ (spT c.a) = sA → adr J ρ (spT c.b) = sB →
  Fits C lo hi sA → Fits C lo hi sB → Agree sA hi MA a.store.mem → Agree sB hi MB b.store.mem →
  Den J ρ c.a a → Den J ρ c.b b → TOK C host lo hi n sA sB MA MB (.next a) (.next b)

def TPairOK (n : Nat) : Prop := ∀ (k f g : Nat) (p : FPrf), C.pairs[k]? = some (f, g, p) → ∀ fn gn ft args st st' sA sB,
  C.base.A.funcs[f - C.base.A.nImportedFuncs]? = some fn → C.base.B.funcs[g - C.base.B.nImportedFuncs]? = some gn →
  C.base.A.funcType f = some ft → C.base.B.funcType g = some ft → args.map tyOf = ft.params →
  Mem.EqOutside lo hi st.mem st'.mem → Sized hi st.mem → st.world = st'.world → TG C J sA sB st.globals st'.globals →
  C.base.min ≤ st.mem.size → Fits C lo hi sA → Fits C lo hi sB →
  TOK C host lo hi n sA sB st.mem st'.mem (.next (start fn ft.results args st)) (.next (start gn ft.results args st'))

theorem reduce_bad {F : Facts} {x : SOut} (h : reduce F x ≠ .bad) : x ≠ .bad := by
  intro e; subst e; exact h rfl

theorem advT_sound {M : Module} {own : List (Nat × Nat)} {F : Facts} {S : Tm} {ρ : Nat → D σ} {sA : Nat} {MA : Mem}
    (hF : Holds J ρ F) (hp : C.base.priv = true → host.indirect = none) (hI : hi < 2 ^ 32) (hS : adr J ρ S = sA)
    (hf : Fits C lo hi sA) :
    ∀ (n : Nat) {x x' : SOut} {o : Out σ}, advT M C.base.priv C.K own S F n x = some x' → DOut J ρ x o →
      Always M host (Outside own lo hi) o → (x ≠ .bad → OutK (Agree sA hi MA) o) →
    ∃ o', DOut J ρ x' o' ∧ (x' ≠ .bad → OutK (Agree sA hi MA) o') ∧
      (∀ P, Always M host P o → Always M host P o') ∧ (∀ r, Ends M host o' r → Ends M host o r) ∧
      ∀ k r, run M host k o = some r → ∃ j, j + n ≤ k ∧ run M host j o' = some r
  | 0, x, x', o, h, hd, hq, hk => by
    simp only [advT, Option.some.injEq] at h; subst h
    exact ⟨o, hd, hk, fun _ h => h, fun _ h => h, fun k r hr => ⟨k, by omega, hr⟩⟩
  | n+1, x, x', o, h, hd, hq, hk => by
    simp only [advT] at h
    split at h
    · rename_i s hs
      have h1 := reduce_sound J ρ hF hd
      rw [hs] at h1
      obtain ⟨c, hc, hden⟩ := h1
      subst hc
      have hk1 := hk (reduce_bad (F := F) (by rw [hs]; simp))
      obtain ⟨t1, t2⟩ := tstep_sound J ρ M (own := own) hden hp hF hI hS hf.1 hf.2 hq.now
      obtain ⟨o', h2, h3, h4, h6, h5⟩ := advT_sound hF hp hI hS hf n h t1 hq.step (fun hb => by
        have := t2 hb
        exact OutK.trans hk1 this)
      refine ⟨o', h2, h3, fun P hP => h4 P hP.step, fun r hr => Ends.step (h6 r hr), ?_⟩
      intro k r hr
      cases k with
      | zero => simp [run] at hr
      | succ k =>
        obtain ⟨j, hj, hr'⟩ := h5 k r hr
        exact ⟨j, by omega, hr'⟩
    · contradiction

theorem vls_set (I : Interp σ) (ρ : Nat → D σ) (l : List Tm) (i : Nat) (t : Tm) :
    vls I ρ (l.set i t) = (vls I ρ l).set i (vl I ρ t) := List.map_set
theorem vl_z0 (I : Interp σ) (ρ : Nat → D σ) : vl I ρ z0 = .i32 0#32 := rfl

theorem vl_adr (I : Interp σ) (ρ : Nat → D σ) {t : Tm} (h : isTy t .i32 = true) :
    vl I ρ t = .i32 (BitVec.ofNat 32 (adr I ρ t)) := by
  rw [vl_i32 I ρ (of_decide_eq_true h)]
  simp only [adr]
  exact congrArg Value.i32 (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])

theorem isAt_vls (I : Interp σ) (ρ : Nat → D σ) {gs : List Tm} {i : Nat} {S : Tm} {d : Bool} (h : isAt gs i S d = true) :
    ∀ v, (vls I ρ gs)[i]? = some v → v = vl I ρ S := by
  intro v hv
  unfold isAt at h
  rw [vls, List.getElem?_map] at hv
  cases hg : gs[i]? with
  | none => rw [hg] at hv; simp at hv
  | some t =>
    rw [hg] at h hv
    simp only [Option.map_some, Option.some.injEq] at hv
    rw [← hv, Tm.eq_of_beq h]

theorem isAt_some (I : Interp σ) (ρ : Nat → D σ) {gs : List Tm} {i : Nat} {S : Tm} (h : isAt gs i S false = true) :
    (vls I ρ gs)[i]? = some (vl I ρ S) := by
  unfold isAt at h
  rw [vls, List.getElem?_map]
  cases hg : gs[i]? with
  | none => rw [hg] at h; simp at h
  | some t => rw [hg] at h; rw [Tm.eq_of_beq h]; rfl

theorem set_back {l : List Value} {i : Nat} {v w : Value} (h : ∀ x, l[i]? = some x → x = v) : (l.set i w).set i v = l := by
  rw [List.set_set]
  apply List.ext_getElem?
  intro j
  rw [List.getElem?_set]
  split
  · rename_i e; subst e
    split
    · rename_i hl
      rw [List.getElem?_eq_getElem hl] at h ⊢
      rw [h _ rfl]
    · rename_i hl
      exact (List.getElem?_eq_none (by omega)).symm
  · rfl

theorem mapO_bad {f : Tm → Tm} {x : SOut} (h : mapO f x ≠ .bad) : x ≠ .bad := by
  intro e; subst e; exact h rfl

theorem set_same_ty {l : List ValType} {i : Nat} {t : ValType} (h : ∀ x, l[i]? = some x → x = t) : l.set i t = l := by
  apply List.ext_getElem?
  intro j
  rw [List.getElem?_set]
  split
  · rename_i e; subst e
    split
    · rename_i hl
      rw [List.getElem?_eq_getElem hl] at h ⊢
      rw [h _ rfl]
    · rename_i hl
      exact (List.getElem?_eq_none (by omega)).symm
  · rfl

theorem atCall_code {I : Interp σ} {m : Module} {f : Nat} {ft : FuncType} {s : SSt} {as : List Tm}
    {ra : List Tm → Tm → List Tm → Tm → SSt} (h : atCall m f ft s = some (as, ra)) {ρ : Nat → D σ} {c : St σ}
    (hd : Den I ρ s c) : ∃ is, c.fr.code = .cons (.call f) is := by
  have e : c.fr.code = s.fr.code := by rw [hd.1]; rfl
  rw [e]
  unfold atCall at h
  split at h
  · rename_i g is hc
    cases hg : Nat.beq f g with
    | false => rw [hg] at h; simp at h
    | true => rw [hc, Nat.eq_of_beq_eq_true hg]; exact ⟨is, rfl⟩
  · contradiction

/-- `globs_after` with one global set aside -/
theorem globs_after' (C : Cert) {I : Interp σ} (hG : C.okG = true) {ρ ρ1 : Nat → D σ} {c : Tm} {vs : List Value}
    {st : Store σ} {i : Nat} (hc : eval I ρ c = .r (.ok vs st)) (h1 : st.globals.set i (.i32 0#32) = vls I ρ1 C.ga)
    (hz : isAt C.ga i z0 true = true) :
    (∀ t, t ∈ C.ga → vl I (under I ρ (globS c 0 C.ga)) t = vl I ρ1 t) ∧
    (∀ t, t ∈ C.gb → vl I (under I ρ (globS c 0 C.ga)) t = vl I ρ1 t) := by
  refine globs_after C hG hc ?_
  intro j t v hj
  have hne : i ≠ j := by
    intro e; subst e
    unfold isAt at hz
    rw [hj] at hz
    have := Tm.eq_of_beq hz
    cases this
  have := congrArg (fun l => l[j]?) h1
  simp only [List.getElem?_set_ne hne, vls, List.getElem?_map, hj] at this
  exact this

/-- what the two states after a matched call stand for -/
theorem meet_sound (hG : C.base.okG = true) {F F' : Facts} {S T : Tm} {s t s' t' : SSt} {f g : Nat}
    (h : C.meet S T F s t f g = some (F', s', t')) {ρ : Nat → D σ} (hF : Holds J ρ F) (hI : hi < 2 ^ 32)
    {sA sB : Nat} {MA MB : Mem} (hS : adr J ρ S = sA) (hT : adr J ρ T = sB) (fA : Fits C lo hi sA) (fB : Fits C lo hi sB)
    {a b : St σ} (d1 : Den J ρ s a) (d2 : Den J ρ t b)
    (kA : Agree sA hi MA a.store.mem) (kB : Agree sB hi MB b.store.mem)
    (qA : Room C.i (lo + C.K) a.fr a.store) (qB : C.rb = true → Room C.i' (lo + C.K) b.fr b.store) :
    ∃ fn gn ft args sA' sB' ca ua cb ub,
      C.base.A.funcs[f - C.base.A.nImportedFuncs]? = some fn ∧ C.base.B.funcs[g - C.base.B.nImportedFuncs]? = some gn ∧
      C.base.A.funcType f = some ft ∧ C.base.B.funcType g = some ft ∧ args.map tyOf = ft.params ∧
      Mem.EqOutside lo hi a.store.mem b.store.mem ∧ Sized hi a.store.mem ∧ a.store.world = b.store.world ∧
      TG C J sA' sB' a.store.globals b.store.globals ∧ C.base.min ≤ a.store.mem.size ∧ Fits C lo hi sA' ∧ Fits C lo hi sB' ∧
      mstep C.base.A host a = .next ⟨(start fn ft.results args a.store).fr, ca :: ua, a.store⟩ ∧
      mstep C.base.B host b = .next ⟨(start gn ft.results args b.store).fr, cb :: ub, b.store⟩ ∧
      ∀ vs st st', den C.base.A host f args a.store = .ok vs st → den C.base.B host g args b.store = .ok vs st' →
        vs.map tyOf = ft.results →
        TRel C J sA' sB' a.store.mem b.store.mem (.ok vs st) (.ok vs st') →
        Holds J ρ F' ∧ Den J ρ s' ⟨{ ca with stack := vs.reverse ++ ca.stack }, ua, st⟩ ∧
          Den J ρ t' ⟨{ cb with stack := vs.reverse ++ cb.stack }, ub, st'⟩ ∧
          Agree sA hi MA st.mem ∧ Agree sB hi MB st'.mem ∧
          st.globals.map tyOf = C.base.A.globalTypes ∧ st'.globals.map tyOf = C.base.B.globalTypes := by
  unfold TCert.meet at h
  split at h <;> try contradiction
  rename_i ft ft' hft hft'
  split at h <;> try contradiction
  rename_i as ra bs rb k m j S' k' m' j' T' ha hb hsm htm
  dsimp only at h
  split at h <;> try contradiction
  rename_i d d' hd hd'
  split at h <;> try contradiction
  rename_i r r' hr hr'
  generalize hc : (_ && _ : Bool) = cond at h
  cases cond with
  | false => simp at h
  | true =>
  simp only [Bool.cond_true, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨hF', hs', ht'⟩ := h
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨c0, c1⟩, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩, c8⟩, c9⟩, c10⟩, c11⟩, c12⟩, c13⟩, c14⟩, c15⟩, c16⟩, c17⟩, c18⟩, c19⟩, c20⟩, c21⟩, c22⟩ := hc
  subst c1
  have hf : ¬ f < C.base.A.nImportedFuncs := by
    intro hlt
    have : Nat.blt f C.base.A.nImportedFuncs = true := Nat.ble_eq_true_of_le hlt
    rw [this] at c2; contradiction
  have hg : ¬ g < C.base.B.nImportedFuncs := by
    intro hlt
    have : Nat.blt g C.base.B.nImportedFuncs = true := Nat.ble_eq_true_of_le hlt
    rw [this] at c3; contradiction
  have hfB : f < BB := Nat.le_of_ble_eq_true c6
  obtain ⟨fn, hfn⟩ := Option.isSome_iff_exists.mp c4
  obtain ⟨gn, hgn⟩ := Option.isSome_iff_exists.mp c5
  have eab := beqL_sound c8
  subst eab
  have eS := Tm.eq_of_beq c9
  have eT := Tm.eq_of_beq c10
  have em := Tm.eq_of_beq c11
  subst eS; subst eT; subst em
  obtain ⟨ca, ua, sa, ka⟩ := atCall_sound host ha d1 hf hfn hft
  obtain ⟨cb, ub, sb, kb⟩ := atCall_sound host hb d2 hg hgn hft'
  -- the two memories at the call
  obtain ⟨m1, g1, w1⟩ := d1.2.2
  obtain ⟨m2, g2, w2⟩ := d2.2.2
  rw [hsm, eval_os] at m1
  rw [htm, eval_os] at m2
  have m1 : a.store.mem = over lo hi (eval J ρ m).mem (eval J ρ j).mem := (D.m.inj m1).symm
  have m2 : b.store.mem = over lo hi (eval J ρ m).mem (eval J ρ j').mem := (D.m.inj m2).symm
  obtain ⟨t1, t2⟩ := topOk_sound J ρ hF c12 hI
  have t3 : hi ≤ (eval J ρ j').mem.size := by
    have f2 := known_sound J ρ hF c13
    rw [eval_mkInb, tb_b] at f2
    have f2 := of_decide_eq_true f2
    have := adr_TOP J ρ hI
    unfold adr at this
    rw [this] at f2; exact f2
  have t1 : hi ≤ (eval J ρ m).mem.size := t1
  have t2 : hi ≤ (eval J ρ j).mem.size := t2
  have ty1 : isTy ((s.gs[C.i]?).getD .nil) .i32 = true := c16
  have ty2 : isTy ((t.gs[C.i']?).getD T') .i32 = true := c17
  have lenA : C.i < s.gs.length := Nat.le_of_ble_eq_true c18
  generalize hsp : (s.gs[C.i]?).getD .nil = sp at *
  have esp : s.gs[C.i]? = some sp := by
    rw [List.getElem?_eq_getElem lenA] at hsp ⊢
    simpa using hsp
  generalize htp : (t.gs[C.i']?).getD T' = tp at *
  obtain ⟨d1', e1⟩ := depth_sound J ρ hd (by rw [hS]; have := fA.1; omega)
  obtain ⟨d2', e2⟩ := depth_sound J ρ hd' (by rw [hT]; have := fB.1; omega)
  have gA : a.store.globals[C.i]? = some (.i32 (BitVec.ofNat 32 (adr J ρ sp))) := by
    rw [g1, vls, List.getElem?_map, esp, Option.map_some, vl_adr J ρ ty1]
  have ltA := adr_lt J ρ sp
  have ltB := adr_lt J ρ tp
  have fA' : Fits C lo hi (adr J ρ sp) := by
    have hc1 : ∃ is, a.fr.code = .cons (.call f) is := atCall_code ha d1
    obtain ⟨is, hc1⟩ := hc1
    unfold Room at qA
    rw [hc1] at qA
    obtain ⟨v, hv, hb⟩ := qA
    rw [gA] at hv
    have := Value.i32.inj (Option.some.inj hv)
    rw [← this, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ltA] at hb
    exact ⟨hb, by have := fA.2; omega⟩
  have gB : ∀ v, b.store.globals[C.i']? = some v → v = .i32 (BitVec.ofNat 32 (adr J ρ tp)) := by
    intro v hv
    rw [g2, vls, List.getElem?_map] at hv
    cases hx : t.gs[C.i']? with
    | none => rw [hx] at hv; simp at hv
    | some x =>
      rw [hx] at hv htp
      simp only [Option.getD_some] at htp
      subst htp
      simp only [Option.map_some, Option.some.injEq] at hv
      rw [← hv, vl_adr J ρ ty2]
  have fB' : Fits C lo hi (adr J ρ tp) := by
    cases hrb : C.rb with
    | false =>
      rw [hrb] at c19
      simp only [Bool.false_or] at c19
      have := Nat.eq_of_beq_eq_true c19
      subst this
      rw [e2, hT, Nat.sub_zero]; exact fB
    | true =>
      have hc1 : ∃ is, b.fr.code = .cons (.call g) is := atCall_code hb d2
      obtain ⟨is, hc1⟩ := hc1
      have qB := qB hrb
      unfold Room at qB
      rw [hc1] at qB
      obtain ⟨v, hv, hb⟩ := qB
      have := Value.i32.inj (gB _ hv)
      rw [this, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ltB] at hb
      exact ⟨hb, by have := fB.2; omega⟩
  have hmin : C.base.min ≤ a.store.mem.size := by
    simp only [Bool.or_eq_true] at c21
    rcases c21 with h | h
    · rw [Nat.eq_of_beq_eq_true h]; exact Nat.zero_le _
    · have := known_sound J ρ hF (of_decide_eq_true h)
      rw [minF, eval_mkInb, tb_b] at this
      have := of_decide_eq_true this
      rw [m1, size_over]
      omega
  refine ⟨fn, gn, ft, vls J ρ as, adr J ρ sp, adr J ρ tp, ca, ua, cb, ub, hfn, hgn, hft, hft', tysOk_sound J ρ c7, ?_, ?_, ?_,
    ⟨?_, gA, gB⟩, hmin, fA', fB', sa, sb, ?_⟩
  · rw [m1, m2]; exact over_both ..
  · rw [m1]; exact ⟨by rw [size_over]; exact t1, by rw [size_over]; exact huge_sound J ρ hF c22⟩
  · rw [← Tm.eq_of_beq c14, w1] at w2; simpa using w2
  · rw [g1, g2, ← vl_z0 J ρ, ← vls_set, ← vls_set]; exact sameG_sound C.base c15
  · intro vs st1 st1' hden hden' hvs rel
    obtain ⟨_, r1, r2, r3, ⟨⟨ρ1, r4, r4'⟩, r5, r6⟩, r7, r8⟩ := rel
    generalize hcA : (Tm.node .call f (listS as) (.node .pair 0 s.mem (listS s.gs) .nil) s.w) = cA at *
    generalize hcB : (Tm.node .call (g + BB) (listS as) (.node .pair 0 t.mem (listS t.gs) .nil) t.w) = cB at *
    have evA : eval J ρ cA = .r (.ok vs st1) := by
      subst hcA
      simp only [eval, evalNode, listS_eval, d1.2.2.1, d1.2.2.2.2]
      rw [← d1.2.2.2.1]
      exact congrArg D.r (by simp only [itpT, if_pos hfB]; exact hden)
    have evB : eval J ρ cB = .r (.ok vs st1') := by
      subst hcB
      simp only [eval, evalNode, listS_eval, d2.2.2.1, d2.2.2.2.2]
      rw [← d2.2.2.2.1]
      exact congrArg D.r (by
        simp only [itpT, if_neg (show ¬ g + BB < BB by omega), Nat.add_sub_cancel]; exact hden')
    have eA : eval J ρ (.node .rmem 0 cA .nil .nil) = .m st1.mem := by simp only [eval, evalNode, evA]
    have eB : eval J ρ (.node .rmem 0 cB .nil .nil) = .m st1'.mem := by simp only [eval, evalNode, evB]
    obtain ⟨r2, r2'⟩ := r2
    have r2 : hi ≤ st1.mem.size := r2
    have sz' : hi ≤ st1'.mem.size := by rw [r1.1]; exact r2
    have hA2 := fA.2
    have hB2 := fB.2
    have hA1 := fA.1
    have hB1 := fB.1
    have oA : ∀ x, adr J ρ sp ≤ x → x < hi → st1.mem.byte x = (eval J ρ j).mem.byte x := by
      intro x hx1 hx2
      rw [r7 x hx1 hx2, m1, byte_over _ _ _ _ _ (by omega), if_pos ⟨by have := fA'.1; omega, hx2⟩]
    have oB : ∀ x, adr J ρ tp ≤ x → x < hi → st1'.mem.byte x = (eval J ρ j').mem.byte x := by
      intro x hx1 hx2
      rw [r8 x hx1 hx2, m2, byte_over _ _ _ _ _ (by omega), if_pos ⟨by have := fB'.1; omega, hx2⟩]
    have evr := rebase_sound J ρ eA hr (by omega) (by omega) (by omega) (by omega)
      (fun x h1 h2 => oA x (by omega) (by omega))
    have evr' := rebase_sound J ρ eB hr' (by omega) (by omega) (by omega) (by omega)
      (fun x h1 h2 => oB x (by omega) (by omega))
    have memA : eval J ρ (.node .os C.K (.node .rmem 0 cA .nil .nil) r S') = .m st1.mem := by
      rw [eval_os, eA, evr]; exact congrArg D.m (over_self ..)
    have memB : eval J ρ (.node .os C.K (.node .rmem 0 cA .nil .nil) r' T') = .m st1'.mem := by
      rw [eval_os, eA, evr']; exact congrArg D.m (over_eq r1)
    -- the globals
    have okG := hG
    simp only [Cert.okG, Bool.and_eq_true] at okG
    have zA : C.base.ga = C.base.ga := rfl
    obtain ⟨ga1, gb1⟩ := globs_after' C.base hG (I := J) (ρ := ρ) (ρ1 := ρ1) (c := cA) (vs := vs) (st := st1) (i := C.i) evA r4 c0
    have eqv : ∀ l : List Tm, (∀ t, t ∈ l → vl J (under J ρ (globS cA 0 C.base.ga)) t = vl J ρ1 t) →
        vls J ρ1 l = vls J ρ (l.map (inst (globS cA 0 C.base.ga))) := by
      intro l hl
      rw [vls_inst]
      exact (List.map_congr_left hl).symm
    have glA : st1.globals = vls J ρ ((C.base.ga.map (inst (globS cA 0 C.base.ga))).set C.i sp) := by
      rw [vls_set, ← eqv _ ga1, ← r4]
      exact (set_back (fun x hx => by rw [r5] at hx; rw [← Option.some.inj hx, vl_adr J ρ ty1])).symm
    have glB : st1'.globals = vls J ρ ((C.base.gb.map (inst (globS cA 0 C.base.ga))).set C.i' tp) := by
      rw [vls_set, ← eqv _ gb1, ← r4']
      exact (set_back (fun x hx => by rw [r6 x hx, vl_adr J ρ ty2])).symm
    have hrv : vls J ρ (rvalsS cA 0 ft.results) = vs := rvalsS_vls ρ cA st1 vs evA ft.results [] vs rfl hvs
    have dA := ka (rvalsS cA 0 ft.results) _ _ (.node .rworld 0 cA .nil .nil) st1 ⟨memA, glA, by simp only [eval, evalNode, evA]⟩
    have dB := kb (rvalsS cA 0 ft.results) _ _ (.node .rworld 0 cA .nil .nil) st1'
      ⟨memB, glB, by simp only [eval, evalNode, evA, r3]⟩
    rw [hrv] at dA dB
    subst hF'; subst hs'; subst ht'
    refine ⟨?_, dA, dB, ?_, ?_, ?_, ?_⟩
    · have ht := adr_TOP J ρ hI
      unfold adr at ht
      intro q hq
      simp only [List.mem_cons] at hq
      rcases hq with hq | hq | hq | hq
      · subst hq
        rw [huge, eval_mkInb, tb_b, eA, eval_cst]
        apply decide_eq_false
        simp only [D.bv_ofBv, BitVec.toNat_ofNat, Nat.zero_mod, mem_m]
        omega
      · subst hq
        rw [eval_mkInb, tb_b, eA, ht]
        exact decide_eq_true r2
      · subst hq
        rw [eval_mkInb, tb_b, eB, ht]
        exact decide_eq_true sz'
      · exact hF q hq
    · exact Agree.trans kA r7 (by omega)
    · exact Agree.trans kB r8 (by omega)
    · rw [← set_back (l := st1.globals) (i := C.i) (w := .i32 0#32) (v := .i32 (BitVec.ofNat 32 (adr J ρ sp)))
        (fun x hx => by rw [r5] at hx; exact (Option.some.inj hx).symm), r4, List.map_set, tysOk_sound J ρ1 okG.1.1]
      exact set_same_ty (fun x hx => by
        rw [← tysOk_sound J ρ1 okG.1.1, ← r4, List.getElem?_map, List.getElem?_set] at hx
        split at hx
        · rename_i hh; split at hx
          · exact (Option.some.inj hx).symm
          · simp at hx
        · rename_i hh; exact absurd rfl hh)
    · rw [← set_back (l := st1'.globals) (i := C.i') (w := .i32 0#32) (v := .i32 (BitVec.ofNat 32 (adr J ρ tp)))
        r6, r4', List.map_set, tysOk_sound J ρ1 okG.1.2]
      exact set_same_ty (fun x hx => by
        rw [← tysOk_sound J ρ1 okG.1.2, ← r4', List.getElem?_map, List.getElem?_set] at hx
        split at hx
        · rename_i hh; split at hx
          · exact (Option.some.inj hx).symm
          · simp at hx
        · rename_i hh; exact absurd rfl hh)

/-- **What an accepted script proves.** -/
theorem tcheck_sound (hG : C.base.okG = true) (hp : C.base.priv = true → host.indirect = none) (hI : hi < 2 ^ 32)
    (hV : nrOk C.base.A C.nr = true) (N : Nat) (hN : ∀ n, n < N → TCutOK C host lo hi n ∧ TPairOK C host lo hi n) :
    ∀ (p : FPrf) (S T : Tm) (F : Facts) (x y : SOut) (pa : Bool), tcheck C p S T F x y pa = true →
    ∀ ρ sA sB MA MB, Holds J ρ F → adr J ρ S = sA → adr J ρ T = sB →
    Fits C lo hi sA → Fits C lo hi sB →
    ∀ ox oy, DOut J ρ x ox → DOut J ρ y oy → (x ≠ .bad → OutK (Agree sA hi MA) ox) → (y ≠ .bad → OutK (Agree sB hi MB) oy) →
    ∀ n, n ≤ N → (pa = true → n < N) → TOK C host lo hi n sA sB MA MB ox oy
  | .a k p, S, T, F, x, y, pa, h, ρ, sA, sB, MA, MB, hF, hS, hT, fA, fB, ox, oy, hx, hy, kx, ky, n, hn, hpa => by
    simp only [tcheck] at h
    split at h
    · rename_i x' hx'
      intro r hr hq
      obtain ⟨o', h1, k1, a1, _, h2⟩ := advT_sound C host lo hi hF hp hI hS fA k hx' hx hq.1 kx
      obtain ⟨j, hj, hr'⟩ := h2 n r hr
      refine tcheck_sound hG hp hI hV N hN p S T F x' y _ h ρ sA sB MA MB hF hS hT fA fB o' oy h1 hy k1 ky j
        (by omega) ?_ r hr' ⟨a1 _ hq.1, hq.2.1, fun e => ⟨a1 _ (hq.2.2 e).1, (hq.2.2 e).2⟩⟩
      intro he
      simp only [Bool.or_eq_true] at he
      rcases he with he | he
      · have := hpa he; omega
      · have : 0 < k := Nat.le_of_ble_eq_true he
        omega
    · contradiction
  | .b k p, S, T, F, x, y, pa, h, ρ, sA, sB, MA, MB, hF, hS, hT, fA, fB, ox, oy, hx, hy, kx, ky, n, hn, hpa => by
    simp only [tcheck] at h
    split at h
    · rename_i y' hy'
      intro r hr hq
      obtain ⟨o', h1, k1, a1, h4, _⟩ := advT_sound C host lo hi hF hp hI hT fB k hy' hy hq.2.1 ky
      rcases tcheck_sound hG hp hI hV N hN p S T F x y' pa h ρ sA sB MA MB hF hS hT fA fB ox o' hx h1 kx k1 n hn hpa
        r hr ⟨hq.1, a1 _ hq.2.1, fun e => ⟨(hq.2.2 e).1, fun e' => a1 _ ((hq.2.2 e).2 e')⟩⟩ with h5 | ⟨r', h5, h6⟩
      · exact Or.inl h5
      · exact Or.inr ⟨r', h4 r' h5, h6⟩
    · contradiction
  | .sa p q, S, T, F, x, y, pa, h, ρ, sA, sB, MA, MB, hF, hS, hT, fA, fB, ox, oy, hx, hy, kx, ky, n, hn, hpa => by
    simp only [tcheck] at h
    split at h
    · rename_i t x1 x2 hr
      simp only [Bool.and_eq_true] at h
      have h1 := reduce_sound J ρ hF hx
      rw [hr] at h1
      have kx' := kx (reduce_bad (F := F) (by rw [hr]; simp))
      simp only [DOut] at h1
      cases ht : (eval J ρ t).tb with
      | true =>
        rw [ht] at h1
        exact tcheck_sound hG hp hI hV N hN p S T _ x1 y pa h.1 ρ sA sB MA MB (asm_sound J ρ hF ht) hS hT fA fB ox oy h1
          hy (fun _ => kx') ky n hn hpa
      | false =>
        rw [ht] at h1
        exact tcheck_sound hG hp hI hV N hN q S T _ x2 y pa h.2 ρ sA sB MA MB (asm_sound J ρ hF ht) hS hT fA fB ox oy h1
          hy (fun _ => kx') ky n hn hpa
    · contradiction
  | .sb p q, S, T, F, x, y, pa, h, ρ, sA, sB, MA, MB, hF, hS, hT, fA, fB, ox, oy, hx, hy, kx, ky, n, hn, hpa => by
    simp only [tcheck] at h
    split at h
    · rename_i t y1 y2 hr
      simp only [Bool.and_eq_true] at h
      have h1 := reduce_sound J ρ hF hy
      rw [hr] at h1
      have ky' := ky (reduce_bad (F := F) (by rw [hr]; simp))
      simp only [DOut] at h1
      cases ht : (eval J ρ t).tb with
      | true =>
        rw [ht] at h1
        exact tcheck_sound hG hp hI hV N hN p S T _ x y1 pa h.1 ρ sA sB MA MB (asm_sound J ρ hF ht) hS hT fA fB ox oy hx
          h1 kx (fun _ => ky') n hn hpa
      | false =>
        rw [ht] at h1
        exact tcheck_sound hG hp hI hV N hN q S T _ x y2 pa h.2 ρ sA sB MA MB (asm_sound J ρ hF ht) hS hT fA fB ox oy hx
          h1 kx (fun _ => ky') n hn hpa
    · contradiction
  | .eq u v p, S, T, F, x, y, pa, h, ρ, sA, sB, MA, MB, hF, hS, hT, fA, fB, ox, oy, hx, hy, kx, ky, n, hn, hpa => by
    simp only [tcheck, Bool.and_eq_true] at h
    have e := same_sound J ρ hF h.1
    refine tcheck_sound hG hp hI hV N hN p _ _ _ _ _ pa h.2 ρ sA sB MA MB (eqF_sound J ρ hF e) ?_ ?_ fA fB ox oy
      (mapO_sound J ρ (eval_repl J ρ e) hx) (mapO_sound J ρ (eval_repl J ρ e) hy) (fun hb => kx (mapO_bad hb))
      (fun hb => ky (mapO_bad hb)) n hn hpa
    · simp only [adr, eval_repl J ρ e]; exact hS
    · simp only [adr, eval_repl J ρ e]; exact hT
  | .tv t p, S, T, F, x, y, pa, h, ρ, sA, sB, MA, MB, hF, hS, hT, fA, fB, ox, oy, hx, hy, kx, ky, n, hn, hpa => by
    simp only [tcheck] at h
    split at h
    · rename_i b hb
      simp only [Bool.and_eq_true] at h
      have e : eval J ρ t = eval J ρ (cst .w32 (bif b then 1 else 0)) := by
        rw [isBool_sound J ρ h.1, known_sound J ρ hF hb, eval_cst]
        cases b <;> rfl
      refine tcheck_sound hG hp hI hV N hN p _ _ _ _ _ pa h.2 ρ sA sB MA MB hF ?_ ?_ fA fB ox oy
        (mapO_sound J ρ (eval_repl J ρ e) hx) (mapO_sound J ρ (eval_repl J ρ e) hy) (fun hb => kx (mapO_bad hb))
        (fun hb => ky (mapO_bad hb)) n hn hpa
      · simp only [adr, eval_repl J ρ e]; exact hS
      · simp only [adr, eval_repl J ρ e]; exact hT
    · contradiction
  | .cs t p q, S, T, F, x, y, pa, h, ρ, sA, sB, MA, MB, hF, hS, hT, fA, fB, ox, oy, hx, hy, kx, ky, n, hn, hpa => by
    simp only [tcheck, Bool.and_eq_true] at h
    cases ht : (eval J ρ t).tb with
    | true =>
      exact tcheck_sound hG hp hI hV N hN p S T _ x y pa h.1 ρ sA sB MA MB (asm_sound J ρ hF ht)
        hS hT fA fB ox oy hx hy kx ky n hn hpa
    | false =>
      exact tcheck_sound hG hp hI hV N hN q S T _ x y pa h.2 ρ sA sB MA MB (asm_sound J ρ hF ht)
        hS hT fA fB ox oy hx hy kx ky n hn hpa
  | .abs, S, T, F, x, y, pa, h, ρ, sA, sB, MA, MB, hF, hS, hT, fA, fB, ox, oy, hx, hy, kx, ky, n, hn, hpa => by
    simp only [tcheck] at h
    exact absurd hF (absurdF_sound J ρ h)
  | .cut k θ, S, T, F, x, y, pa, h, ρ, sA, sB, MA, MB, hF, hS, hT, fA, fB, ox, oy, hx, hy, kx, ky, n, hn, hpa => by
    simp only [tcheck] at h
    split at h
    · rename_i c p' s t hc hs ht
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h5⟩, h5'⟩, h4⟩ := h
      have hx' := reduce_sound J ρ hF hx
      have hy' := reduce_sound J ρ hF hy
      rw [hs] at hx'
      rw [ht] at hy'
      obtain ⟨a, e1, d1⟩ := hx'
      obtain ⟨b, e2, d2⟩ := hy'
      subst e1; subst e2
      have kx' := kx (reduce_bad (F := F) (by rw [hs]; simp))
      have ky' := ky (reduce_bad (F := F) (by rw [ht]; simp))
      rw [← beqS_sound h2] at d1
      rw [← beqS_sound h3] at d2
      refine (hN n (hpa h1)).1 k c p' hc (under J ρ _) a b sA sB MA MB ?_ ?_ ?_ fA fB kx' ky'
        (den_inst J ρ _ d1) (den_inst J ρ _ d2)
      · intro q hq
        have := of_decide_eq_true (List.all_eq_true.mp h4 q hq)
        have := known_sound J ρ hF this
        rw [eval_inst] at this
        exact this
      · rw [← Tm.eq_of_beq h5] at hS
        simp only [adr, eval_inst] at hS
        exact hS
      · rw [← Tm.eq_of_beq h5'] at hT
        simp only [adr, eval_inst] at hT
        exact hT
    · contradiction
  | .tr, S, T, F, x, y, pa, h, ρ, sA, sB, MA, MB, hF, hS, hT, fA, fB, ox, oy, hx, hy, kx, ky, n, hn, hpa => by
    simp only [tcheck, Bool.and_eq_true] at h
    obtain ⟨hd, h⟩ := h
    split at h
    · rename_i m g w h1
      have hx' := reduce_sound J ρ hF hx
      rw [h1] at hx'
      obtain ⟨st, o1, _⟩ := hx'
      subst o1
      intro r hr _
      have : r = .trap st := by cases n <;> simpa [run] using hr.symm
      subst this
      exact Or.inl ⟨hd, fun _ _ h => by cases h⟩
    · contradiction
  | .nr, S, T, F, x, y, pa, h, ρ, sA, sB, MA, MB, hF, hS, hT, fA, fB, ox, oy, hx, hy, kx, ky, n, hn, hpa => by
    simp only [tcheck, Bool.and_eq_true] at h
    obtain ⟨hd, h⟩ := h
    split at h
    · rename_i s h1
      have hx' := reduce_sound J ρ hF hx
      rw [h1] at hx'
      obtain ⟨c, o1, hc⟩ := hx'
      subst o1
      intro r hr _
      exact Or.inl ⟨hd, never_ok C.base.A host hV n _ r (goodSt_sound J ρ h hc) hr⟩
    · contradiction
  | .fin, S, T, F, x, y, pa, h, ρ, sA, sB, MA, MB, hF, hS, hT, fA, fB, ox, oy, hx, hy, kx, ky, n, hn, hpa => by
    simp only [tcheck] at h
    have hx' := reduce_sound J ρ hF hx
    have hy' := reduce_sound J ρ hF hy
    split at h
    · rename_i vs k m j S' g w vs' k' m' j' T' g' w' h1 h2
      have kx' := kx (reduce_bad (F := F) (by rw [h1]; simp))
      have ky' := ky (reduce_bad (F := F) (by rw [h2]; simp))
      rw [h1] at hx'
      rw [h2] at hy'
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨e1, e2⟩, e3⟩, e4⟩, e5⟩, e6⟩, e7⟩, e8⟩, e9⟩, e10⟩, e11⟩, e12⟩ := h
      have e12 := huge_sound J ρ hF (of_decide_eq_true e12)
      obtain ⟨st, o1, d1, d2, d3⟩ := hx'
      obtain ⟨st', o2, d1', d2', d3'⟩ := hy'
      subst o1; subst o2
      intro r hr _
      have : r = .ok (vls J ρ vs) st := by cases n <;> simpa [run] using hr.symm
      subst this
      have hsz := (topOk_sound J ρ hF e6 hI).1
      rw [eval_os] at d1 d1'
      rw [← Tm.eq_of_beq e4] at d1'
      have d1 := (D.m.inj d1).symm
      have d1' := (D.m.inj d1').symm
      refine Or.inr ⟨_, ⟨0, rfl⟩, by rw [beqL_sound e3], ?_, ?_, ?_, ⟨?_, ?_, ?_⟩, kx', ky'⟩
      · rw [d1, d1']; exact over_both ..
      · rw [d1]; exact ⟨by rw [size_over]; exact hsz, by rw [size_over]; exact e12⟩
      · rw [← Tm.eq_of_beq e5, d3] at d3'; simpa using d3'
      · rw [d2, d2', ← vl_z0 J ρ, ← vls_set, ← vls_set]; exact sameG_sound C.base e7
      · rw [d2, isAt_some J ρ e8, vl_adr J ρ e10, hS]
      · intro v hv
        rw [d2'] at hv
        rw [isAt_vls J ρ e9 v hv, vl_adr J ρ e11, hT]
    · rename_i k m j S' g w k' m' j' T' g' w' h1 h2
      rw [h1] at hx'
      rw [h2] at hy'
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨e2, e3⟩, e4⟩ := h
      obtain ⟨st, o1, d1, d2, d3⟩ := hx'
      obtain ⟨st', o2, d1', d2', d3'⟩ := hy'
      subst o1; subst o2
      intro r hr _
      have : r = .trap st := by cases n <;> simpa [run] using hr.symm
      subst this
      rw [eval_os] at d1 d1'
      rw [← Tm.eq_of_beq e2] at d1'
      have d1 := (D.m.inj d1).symm
      have d1' := (D.m.inj d1').symm
      refine Or.inr ⟨_, ⟨0, rfl⟩, ?_, ?_, ?_⟩
      · rw [d1, d1']; exact over_both ..
      · rw [← Tm.eq_of_beq e3, d3] at d3'; simpa using d3'
      · rw [d2, d2', ← vl_z0 J ρ, ← vls_set, ← vls_set]; exact sameG_sound C.base e4
    · contradiction
  | .call k p, S, T, F, x, y, pa, h, ρ, sA, sB, MA, MB, hF, hS, hT, fA, fB, ox, oy, hx, hy, kx, ky, n, hn, hpa => by
    simp only [tcheck] at h
    split at h <;> try contradiction
    rename_i f g p' s t hk hs ht
    split at h <;> try contradiction
    rename_i F' s' t' hm
    have hx' := reduce_sound J ρ hF hx
    have hy' := reduce_sound J ρ hF hy
    rw [hs] at hx'
    rw [ht] at hy'
    obtain ⟨a, e1, d1⟩ := hx'
    obtain ⟨b, e2, d2⟩ := hy'
    subst e1; subst e2
    have kx' := kx (reduce_bad (F := F) (by rw [hs]; simp))
    have ky' := ky (reduce_bad (F := F) (by rw [ht]; simp))
    have hne : C.pairs ≠ [] := by intro e; rw [e] at hk; simp at hk
    intro r hr hq
    obtain ⟨fn, gn, ft, args, sA', sB', ca, ua, cb, ub, hfn, hgn, hft, hft', hty, m1, m2, m3, m4, m5, m6, m7, sa, sb, go⟩ :=
      meet_sound C host lo hi hG hm hF hI hS hT fA fB d1 d2 kx' ky' (hq.2.2 hne).1.now (fun e => ((hq.2.2 hne).2 e).now)
    cases n with
    | zero => simp [run] at hr
    | succ n =>
      simp only [run] at hr
      rw [sa] at hr
      obtain ⟨n1, n2, r1, l1, l2, run1, run2⟩ := run_split C.base.A host (ca :: ua) n _ [] _ r hr
      have pA := (hq.2.2 hne).1.step
      have pO := hq.1.step
      have pB := hq.2.1.step
      have pB' := fun e => ((hq.2.2 hne).2 e).step
      rw [sa] at pA pO
      rw [sb] at pB pB'
      have lr : lastRts (start fn ft.results args a.store).fr [] = ft.results := rfl
      rw [lr] at run2
      have hden : den C.base.A host f args a.store = r1 := den_eq hfn hft ⟨n1, run1⟩
      have fail : Fails r1 → r = r1 := by
        intro hf
        rw [resume_done hf] at run2
        cases n2 <;> simpa [run] using run2.symm
      rcases (hN n1 (by omega)).2 k f g p' hk fn gn ft args a.store b.store sA' sB' hfn hgn hft hft' hty m1 m2 m3 m4 m5 m6 m7
        r1 run1 ⟨pO.inner (up := ca :: ua) (u := []), pB.inner (up := cb :: ub) (u := []), fun _ => ⟨pA.inner (up := ca :: ua) (u := []),
          fun e => (pB' e).inner (up := cb :: ub) (u := [])⟩⟩ with ⟨hd, hf⟩ | ⟨r1', ends1, rel1⟩
      · exact Or.inl ⟨hd, by rw [fail hf]; exact hf⟩
      obtain ⟨k1, run1'⟩ := ends1
      have hden' : den C.base.B host g args b.store = r1' := den_eq hgn hft' ⟨k1, run1'⟩
      have join : ∀ r', Ends C.base.B host (resume C.base.B.globalTypes r1' ft.results (cb :: ub)) r' →
          Ends C.base.B host (.next b) r' := by
        intro r' he
        apply Ends.step
        rw [sb]
        exact ends_join C.base.B host (cb :: ub) r' k1 _ [] _ r1' run1' he
      cases r1 with
      | ok vs st1 =>
        cases r1' with
        | ok vs' st1' =>
          have ev : vs = vs' := rel1.1
          subst ev
          cases hvs : decide (vs.map tyOf = ft.results) with
          | true =>
            have hvs := of_decide_eq_true hvs
            obtain ⟨hF', dA, dB, kA2, kB2, hgA, hgB⟩ := go vs st1 st1' hden hden' hvs rel1
            have aA : Always C.base.A host (Room C.i (lo + C.K)) (resume C.base.A.globalTypes (.ok vs st1) ft.results (ca :: ua)) :=
              Always.after (up := ca :: ua) n1 run1 pA
            have aO : Always C.base.A host (Outside C.own lo hi) (resume C.base.A.globalTypes (.ok vs st1) ft.results (ca :: ua)) :=
              Always.after (up := ca :: ua) n1 run1 pO
            have aB : Always C.base.B host (Outside C.own' lo hi)
                (resume C.base.B.globalTypes (.ok vs st1') ft.results (cb :: ub)) :=
              Always.after (up := cb :: ub) k1 run1' pB
            have aB' : C.rb = true → Always C.base.B host (Room C.i' (lo + C.K))
                (resume C.base.B.globalTypes (.ok vs st1') ft.results (cb :: ub)) :=
              fun e => Always.after (up := cb :: ub) k1 run1' (pB' e)
            rw [resume_ok _ _ _ _ _ _ hvs hgA] at run2 aA aO
            rw [resume_ok _ _ _ _ _ _ hvs hgB] at join aB aB'
            rcases tcheck_sound hG hp hI hV N hN p S T F' _ _ true h ρ sA sB MA MB hF' hS hT fA fB _ _ ⟨_, rfl, dA⟩
              ⟨_, rfl, dB⟩ (fun _ => kA2) (fun _ => kB2) n2 (by omega) (fun _ => by omega) r run2
              ⟨aO, aB, fun _ => ⟨aA, aB'⟩⟩ with h5 | ⟨r', e3, e4⟩
            · exact Or.inl h5
            · exact Or.inr ⟨r', join r' e3, e4⟩
          | false =>
            have hvs := of_decide_eq_false hvs
            have nd : decodeTuple ft.results vs = none := by
              cases hd : decodeTuple ft.results vs with
              | none => rfl
              | some z => exact absurd (by rw [← encodeTuple_dec _ _ _ hd]; exact map_tyOf_enc _ _) hvs
            have e1 : resume C.base.A.globalTypes (.ok vs st1) ft.results (ca :: ua) = .done .invalid := by
              simp only [resume, nd]
            have e2 : resume C.base.B.globalTypes (.ok vs st1') ft.results (cb :: ub) = .done .invalid := by
              simp only [resume, nd]
            rw [e1] at run2
            have : r = .invalid := by cases n2 <;> simpa [run] using run2.symm
            subst this
            refine Or.inr ⟨.invalid, join _ ?_, trivial⟩
            rw [e2]; exact ⟨0, rfl⟩
        | _ => exact absurd rel1 (by simp [TRel])
      | trap st1 =>
        cases r1' with
        | trap st1' =>
          have : r = .trap st1 := by cases n2 <;> simpa [run, resume] using run2.symm
          subst this
          exact Or.inr ⟨_, join _ ⟨0, rfl⟩, rel1⟩
        | _ => exact absurd rel1 (by simp [TRel])
      | invalid =>
        cases r1' with
        | invalid =>
          have : r = .invalid := by cases n2 <;> simpa [run, resume] using run2.symm
          subst this
          exact Or.inr ⟨_, join _ ⟨0, rfl⟩, rel1⟩
        | _ => exact absurd rel1 (by simp [TRel])
      | _ => cases r1' <;> exact absurd rel1 (by simp [TRel])

theorem layT_sound (I : Interp σ) (ρ : Nat → D σ) {b a : Tm} {M : Mem} (hb : eval I ρ b = .m M) : ∀ l, eval I ρ (layT b a l) = .m M
  | [] => hb
  | (op, p) :: l => by
    rw [layT, eval_mkSto, layT_sound I ρ hb l, eval_mkLd, hb, D.val, mem_m, wr_back]

/-- the values of the variables at the entry of a function; `ma` is the memory of the first build -/
def tρ (args : List Value) (ma : Mem) (st : Store σ) (ρg : Nat → D σ) : Nat → D σ :=
  entryρ args st (fun i => if i = 1002 then .m ma else ρg i)

theorem tρ_glob (I : Interp σ) (args : List Value) (ma : Mem) (st : Store σ) (ρg : Nat → D σ) {l : List Tm}
    (h : VarOrConst σ l) : vls I (tρ args ma st ρg) l = vls I ρg l := by
  apply List.map_congr_left
  intro t ht
  rcases h t ht with ⟨T, v, e, hv⟩ | h
  · subst e
    simp only [vl, eval, evalLeaf, D.val, tρ, entryρ]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  · simp only [vl]; rw [h I _ ρg]

theorem voc_set {l : List Tm} {i : Nat} {t : Tm} (h : VarOrConst σ l) (ht : VarOrConst σ [t]) : VarOrConst σ (l.set i t) := by
  intro x hx
  rcases List.mem_or_eq_of_mem_set hx with h1 | h1
  · exact h x h1
  · exact ht x (by rw [h1]; exact List.mem_singleton_self t)

theorem tentry_ok (hG : C.base.okG = true) (hp : C.base.priv = true → host.indirect = none) (hI : hi < 2 ^ 32)
    (hV : nrOk C.base.A C.nr = true) (n : Nat) (ih : ∀ k, k < n → TCutOK C host lo hi k ∧ TPairOK C host lo hi k)
    {ea eb : List Tm} {sa sb : Tm} (wA : VarOrConst σ ea) (wB : VarOrConst σ eb) (va : VarOrConst σ [sa])
    (vb : VarOrConst σ [sb]) (ta : isTy sa .i32 = true) (tb : isTy sb .i32 = true) {f g : Nat} {p : FPrf}
    (h : C.okEntry ea eb sa sb (f, g, p) = true) (fn gn : Func) (ft : FuncType) (args : List Value) (st st' : Store σ)
    (sA sB : Nat) (hfn : C.base.A.funcs[f - C.base.A.nImportedFuncs]? = some fn)
    (hgn : C.base.B.funcs[g - C.base.B.nImportedFuncs]? = some gn) (hft : C.base.A.funcType f = some ft)
    (hft' : C.base.B.funcType g = some ft) (hty : args.map tyOf = ft.params) (sm : Mem.EqOutside lo hi st.mem st'.mem)
    (hsz : Sized hi st.mem) (sw : st.world = st'.world) (ρg : Nat → D σ)
    (g1 : st.globals.set C.i (.i32 0#32) = vls J ρg ea) (g2 : st'.globals.set C.i' (.i32 0#32) = vls J ρg eb)
    (hA : adr J ρg sa = sA) (hB : adr J ρg sb = sB) (g3 : st.globals[C.i]? = some (.i32 (BitVec.ofNat 32 sA)))
    (g4 : ∀ v, st'.globals[C.i']? = some v → v = .i32 (BitVec.ofNat 32 sB)) (hmin : C.base.min ≤ st.mem.size)
    (fA : Fits C lo hi sA) (fB : Fits C lo hi sB) :
    TOK C host lo hi n sA sB st.mem st'.mem (.next (start fn ft.results args st)) (.next (start gn ft.results args st')) := by
  simp only [TCert.okEntry] at h
  split at h
  · rename_i s t hs ht
    simp only [hft, Bool.and_eq_true] at h
    obtain ⟨⟨_, hlen⟩, hchk⟩ := h
    have hlen := Nat.le_of_ble_eq_true hlen
    have hargs : vls J (tρ args st.mem st' ρg) (argsS ft.params 0) = args := by
      apply argsS_vls J _ ft.params 0 args hty
      intro j v hj
      have hj2 : j < args.length := (List.getElem?_eq_some_iff.mp hj).1
      have hl2 : args.length = ft.params.length := by rw [← hty, List.length_map]
      simp only [tρ, entryρ, Nat.zero_add]
      rw [if_pos (by omega), hj]
    have same : ∀ x, VarOrConst σ [x] → isTy x .i32 = true → adr J (tρ args st.mem st' ρg) x = adr J ρg x := by
      intro x hx tx
      have h1 := tρ_glob J args st.mem st' ρg hx
      simp only [vls, List.map_cons, List.map_nil, List.cons.injEq, and_true] at h1
      rw [vl_i32 J _ (of_decide_eq_true tx), vl_i32 J _ (of_decide_eq_true tx)] at h1
      exact congrArg BitVec.toNat (Value.i32.inj h1)
    have hA' := same sa va ta
    have hB' := same sb vb tb
    have eM : eval J (tρ args st.mem st' ρg) vM = .m st'.mem := rfl
    have eA : eval J (tρ args st.mem st' ρg) vA = .m st.mem := rfl
    have eW : eval J (tρ args st.mem st' ρg) vW = .w st'.world := rfl
    obtain ⟨hsz, hbig⟩ := hsz
    have szB : hi ≤ st'.mem.size := by rw [sm.1]; exact hsz
    have hbig' : st'.mem.size ≤ 2 ^ 32 := by rw [sm.1]; exact hbig
    have mA : eval J (tρ args st.mem st' ρg) (.node .os C.K vM (layT vA (fp C.K sa) C.lay) sa) = .m st.mem := by
      rw [eval_os, eM, layT_sound J _ eA]
      have := over_eq (lo := lo) (hi := hi) (M := st'.mem) (N := st.mem)
        (by obtain ⟨u1, u2, u3⟩ := sm; exact ⟨u1.symm, u2.symm, fun a ha => (u3 a ha).symm⟩)
      exact congrArg D.m this
    have mB : eval J (tρ args st.mem st' ρg) (.node .os C.K vM (layT vM (fp C.K sb) C.lay') sb) = .m st'.mem := by
      rw [eval_os, eM, layT_sound J _ eM]; exact congrArg D.m (over_self ..)
    have gA : st.globals = vls J (tρ args st.mem st' ρg) (ea.set C.i sa) := by
      rw [tρ_glob J args st.mem st' ρg (voc_set wA va), vls_set, ← g1, vl_adr J ρg ta, hA]
      exact (set_back (fun x hx => by rw [g3] at hx; exact (Option.some.inj hx).symm)).symm
    have gB : st'.globals = vls J (tρ args st.mem st' ρg) (eb.set C.i' sb) := by
      rw [tρ_glob J args st.mem st' ρg (voc_set wB vb), vls_set, ← g2, vl_adr J ρg tb, hB]
      exact (set_back g4).symm
    have hT := adr_TOP J (tρ args st.mem st' ρg) hI
    unfold adr at hT
    have hF : Holds J (tρ args st.mem st' ρg) C.entryF := by
      intro p hp
      simp only [TCert.entryF, List.mem_cons] at hp
      rcases hp with hp | hp | hp | hp
      · subst hp
        rw [huge, eval_mkInb, tb_b, eM, eval_cst]
        apply decide_eq_false
        simp only [D.bv_ofBv, BitVec.toNat_ofNat, Nat.zero_mod, mem_m]
        omega
      · subst hp
        rw [eval_mkInb, tb_b, eM, hT]; exact decide_eq_true szB
      · subst hp
        rw [eval_mkInb, tb_b, eA, hT]; exact decide_eq_true hsz
      · unfold Cert.entryF at hp
        cases hz : Nat.beq C.base.min 0 with
        | true => rw [hz] at hp; simp at hp
        | false =>
          rw [hz] at hp
          simp only [Bool.cond_false, List.mem_singleton] at hp
          subst hp
          simp only [minF, eval_mkInb, tb_b]
          apply decide_eq_true
          rw [eM, eval_cst]
          simp only [D.bv_ofBv, BitVec.toNat_ofNat, mem_m, Nat.zero_mod]
          have := sm.1
          omega
    -- `startS` with the memory of the entry
    have dA0 : DStore J (tρ args st.mem st' ρg) vM (ea.set C.i sa) vW ⟨st'.mem, st.globals, st.world⟩ := ⟨eM, gA, by rw [eW, sw]⟩
    have sA0 := start_sound C.base.A f (ea.set C.i sa) s fn ft _ J _ args hargs hs hfn hft dA0
    have dB0 : DStore J (tρ args st.mem st' ρg) vM (eb.set C.i' sb) vW st' := ⟨eM, gB, eW⟩
    have sB0 := start_sound C.base.B g (eb.set C.i' sb) t gn ft st' J _ args hargs ht hgn hft' dB0
    have denA : Den J (tρ args st.mem st' ρg) { s with mem := .node .os C.K vM (layT vA (fp C.K sa) C.lay) sa }
        (start fn ft.results args st) := ⟨sA0.1, sA0.2.1, mA, sA0.2.2.2.1, sA0.2.2.2.2⟩
    have denB : Den J (tρ args st.mem st' ρg) { t with mem := .node .os C.K vM (layT vM (fp C.K sb) C.lay') sb }
        (start gn ft.results args st') := ⟨sB0.1, sB0.2.1, mB, sB0.2.2.2⟩
    exact tcheck_sound C host lo hi hG hp hI hV n ih p sa sb C.entryF _ _ false hchk _ sA sB st.mem st'.mem hF
      (hA'.trans hA) (hB'.trans hB) fA fB _ _ ⟨_, rfl, denA⟩ ⟨_, rfl, denB⟩
      (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) n (Nat.le_refl _) (by simp)
  · contradiction

theorem lowVars_eq {l : List Tm} (h : lowVars l = true) (I : Interp σ) {ρ ρ' : Nat → D σ}
    (e : ∀ i, i < 1190 → ρ i = ρ' i) : vls I ρ l = vls I ρ' l := by
  unfold lowVars at h
  split at h
  · rename_i v hv
    apply List.map_congr_left
    intro t ht
    rcases varsG_mem (σ := σ) hv t ht with ⟨T, w, et, hm⟩ | hc
    · subst et
      have := Nat.le_of_ble_eq_true (List.all_eq_true.mp h _ hm)
      simp only [vl, eval, evalLeaf]
      rw [e w this]
    · simp only [vl, hc I ρ ρ']
  · contradiction

theorem all_tok (hC : C.ok = true) (hp : C.base.priv = true → host.indirect = none) (hI : hi < 2 ^ 32) :
    ∀ n, TCutOK C host lo hi n ∧ TPairOK C host lo hi n := by
  simp only [TCert.ok, TCert.okG, Bool.and_eq_true] at hC
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hG, _⟩, _⟩, lA⟩, lB⟩, _⟩, _⟩, hV⟩, _⟩, h1⟩, h2⟩ := hC
  obtain ⟨vA, vB⟩ := okG_var (σ := σ) C.base hG
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    constructor
    · intro k c p hk ρ a b sA sB MA MB hF hS hT fA fB kA kB da db
      have := List.all_eq_true.mp h2 (c, p) (List.mem_of_getElem? hk)
      exact tcheck_sound C host lo hi hG hp hI hV n ih p _ _ c.F _ _ false this ρ sA sB MA MB hF hS hT fA fB _ _
        ⟨a, rfl, da⟩ ⟨b, rfl, db⟩ (fun _ => kA) (fun _ => kB) n (Nat.le_refl _) (by simp)
    · intro k f g p hk fn gn ft args st st' sA sB hfn hgn hft hft' hty sm hsz sw hg hmin fA fB
      obtain ⟨⟨ρ1, g1, g2⟩, g3, g4⟩ := hg
      let ρg : Nat → D σ := fun i => if i = 1190 then .v (.i32 (BitVec.ofNat 32 sA)) else
        if i = 1191 then .v (.i32 (BitVec.ofNat 32 sB)) else ρ1 i
      have e : ∀ i, i < 1190 → ρ1 i = ρg i := by
        intro i hi'
        show _ = if i = 1190 then _ else _
        rw [if_neg (by omega), if_neg (by omega)]
      have a1 : adr J ρg vS = sA := by
        have : sA < 2 ^ 32 := by have := fA.2; omega
        show (BitVec.ofNat 32 sA).toNat = sA
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt this
      have a2 : adr J ρg vT = sB := by
        have : sB < 2 ^ 32 := by have := fB.2; omega
        show (BitVec.ofNat 32 sB).toNat = sB
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt this
      exact tentry_ok C host lo hi hG hp hI hV n ih vA vB
        (by intro t ht; rw [List.mem_singleton.mp ht]; exact Or.inl ⟨.i32, 1190, rfl, by omega⟩)
        (by intro t ht; rw [List.mem_singleton.mp ht]; exact Or.inl ⟨.i32, 1191, rfl, by omega⟩) rfl rfl
        (List.all_eq_true.mp h1 (f, g, p) (List.mem_of_getElem? hk)) fn gn ft args st st' sA sB hfn hgn hft hft' hty sm hsz sw ρg
        (by rw [g1]; exact lowVars_eq lA J e) (by rw [g2]; exact lowVars_eq lB J e) a1 a2 g3 g4 hmin fA fB

/-- **What an accepted certificate proves.** Take arguments of the declared types and two stores with the same
    memory and world and with globals as in the certificate, both with the stack pointer `hi`. Let `lo` be the lowest
    address of the stack that may be used, at least `K` below `hi`. Suppose the premises `Prem` about the two
    runs. If both invocations finish, each within its own budget, then they have the same outcome outside
    the stack; or the certificate is of class S4 and the first build does not return. -/
theorem TCert.finished (hC : C.ok = true) (hp : C.base.priv = true → host.indirect = none) {ft : FuncType}
    (hft : C.base.A.funcType C.f = some ft) (args : List Value) (hty : args.map tyOf = ft.params) (st st' : Store σ)
    (sm : st.mem = st'.mem) (sw : st.world = st'.world) (ρg : Nat → D σ)
    (g1 : st.globals.set C.i (.i32 0#32) = vls J ρg C.ea) (g2 : st'.globals.set C.i' (.i32 0#32) = vls J ρg C.eb)
    (hS : adr J ρg C.sa = hi) (g3 : st.globals[C.i]? = some (.i32 (BitVec.ofNat 32 hi)))
    (g4 : ∀ v, st'.globals[C.i']? = some v → v = .i32 (BitVec.ofNat 32 hi)) (hmin : C.base.min ≤ st.mem.size)
    (hK : lo + C.K ≤ hi) (hM : hi ≤ st.mem.size) (hM' : st.mem.size ≤ 2 ^ 32)
    (sep : ∀ fn, C.base.A.funcs[C.f - C.base.A.nImportedFuncs]? = some fn →
      Always C.base.A host (Outside C.own lo hi) (.next (start fn ft.results args st)))
    (sep' : ∀ gn, C.base.B.funcs[C.g - C.base.B.nImportedFuncs]? = some gn →
      Always C.base.B host (Outside C.own' lo hi) (.next (start gn ft.results args st')))
    (room : C.pairs ≠ [] → ∀ fn, C.base.A.funcs[C.f - C.base.A.nImportedFuncs]? = some fn →
      Always C.base.A host (Room C.i (lo + C.K)) (.next (start fn ft.results args st)))
    (room' : C.pairs ≠ [] → C.rb = true → ∀ gn, C.base.B.funcs[C.g - C.base.B.nImportedFuncs]? = some gn →
      Always C.base.B host (Room C.i' (lo + C.K)) (.next (start gn ft.results args st'))) (l r : Nat)
    (ha : invoke host l C.base.A C.f args st ≠ .oof) (hb : invoke host r C.base.B C.g args st' ≠ .oof) :
    (C.dbg = true ∧ Fails (invoke host l C.base.A C.f args st)) ∨
      TRel C J hi hi st.mem st'.mem (invoke host l C.base.A C.f args st) (invoke host r C.base.B C.g args st') := by
  have hI : hi < 2 ^ 32 := by rw [← hS]; exact adr_lt ..
  have hok := hC
  simp only [TCert.ok, TCert.okG, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hG, hE⟩, hSa⟩, _⟩, _⟩, _⟩, _⟩, hV⟩, h0⟩, _⟩, _⟩ := hok
  obtain ⟨vA0, vB0⟩ := okG_var (σ := σ) C.base hG
  have vAB : VarOrConst σ C.ea ∧ VarOrConst σ C.eb := by
    rcases Bool.or_eq_true _ _ ▸ hE with h | h
    · simp only [Bool.and_eq_true] at h
      rw [beqL_sound h.1, beqL_sound h.2]; exact ⟨vA0, vB0⟩
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨consts_var h.1, consts_var h.2⟩
  have vS' : VarOrConst σ [C.sa] ∧ isTy C.sa .i32 = true := by
    rcases Bool.or_eq_true _ _ ▸ hSa with h | h
    · rw [Tm.eq_of_beq h]
      exact ⟨by intro t ht; rw [List.mem_singleton.mp ht]; exact Or.inl ⟨.i32, 1190, rfl, by omega⟩, rfl⟩
    · simp only [Bool.and_eq_true] at h
      obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp h.1
      refine ⟨?_, h.2⟩
      intro t ht
      rw [List.mem_singleton.mp ht]
      exact Or.inr (fun I ρ ρ' => by rw [num_sound I ρ hn, num_sound I ρ' hn])
  have h1 := h0
  simp only [TCert.okEntry] at h1
  split at h1
  · rename_i s t hs ht
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    have hft' : C.base.B.funcType C.g = some ft := by rw [← h1.1.1]; exact hft
    obtain ⟨nf, fn, hfn⟩ := startS_defined hs
    obtain ⟨ng, gn, hgn⟩ := startS_defined ht
    obtain ⟨n, rA⟩ := invoke_run C.base.A host l C.f args st ft fn nf hft hfn ha
    have rB := invoke_run C.base.B host r C.g args st' ft gn ng hft' hgn hb
    have hf : Fits C lo hi hi := ⟨hK, Nat.le_refl _⟩
    rcases tentry_ok C host lo hi hG hp hI hV n (fun k _ => all_tok C host lo hi hC hp hI k) vAB.1 vAB.2 vS'.1 vS'.1 vS'.2 vS'.2
        h0 fn gn ft args st st' hi hi hfn hgn hft hft' hty ⟨by rw [sm], by rw [sm], fun _ _ => by rw [sm]⟩ ⟨hM, hM'⟩ sw ρg g1 g2 hS hS g3 g4
        hmin hf hf _ rA ⟨sep fn hfn, sep' gn hgn, fun e => ⟨room e fn hfn, fun e' => room' e e' gn hgn⟩⟩ with h | ⟨r', e1, e2⟩
    · exact Or.inl h
    · right; rw [Ends.unique rB e1]; exact e2
  · contradiction
end

/-! ### the same with equal globals -/

/-- **The premise of separation**: in this invocation of `f`, no load, store, fill or copy at a place outside `own`
    reads or writes an address `lo ≤ a < hi`. -/
def Separate (m : Module) (host : Host σ) (f : Nat) (args : List Value) (st : Store σ) (own : List (Nat × Nat))
    (lo hi : Nat) : Prop :=
  ∀ fn ft, m.funcs[f - m.nImportedFuncs]? = some fn → m.funcType f = some ft →
    Always m host (Outside own lo hi) (.next (start fn ft.results args st))

/-- **The premise of stack room**: whenever this invocation of `f` calls a function, global `i` is at least `b`. -/
def StackRoom (m : Module) (host : Host σ) (f : Nat) (args : List Value) (st : Store σ) (i b : Nat) : Prop :=
  ∀ fn ft, m.funcs[f - m.nImportedFuncs]? = some fn → m.funcType f = some ft →
    Always m host (Room i b) (.next (start fn ft.results args st))

/-- The same outcome outside the bytes `lo ≤ a < hi`: both return the same values or both trap, with the
    same bytes elsewhere, the same memory size, globals and world. At a trap, global `i` (the stack
    pointer) is not compared. -/
def SameButStack (i lo hi : Nat) : FRes σ → FRes σ → Prop
  | .ok vs st, .ok vs' st' =>
    vs = vs' ∧ Mem.EqOutside lo hi st.mem st'.mem ∧ st.world = st'.world ∧ st.globals = st'.globals
  | .trap st, .trap st' =>
    Mem.EqOutside lo hi st.mem st'.mem ∧ st.world = st'.world ∧
      st.globals.set i (.i32 0#32) = st'.globals.set i (.i32 0#32)
  | .invalid, .invalid => True
  | _, _ => False

theorem TRel.same {C : TCert} {I : Interp σ} {sB : Nat} {MA MB : Mem} (h : C.base.ga = C.base.gb) (h' : C.i' = C.i)
    {gts : List ValType} (e : C.base.ga = (argsS gts 1100).set C.i z0) :
    ∀ {r r' : FRes σ}, TRel C I sB sB MA MB r r' → SameButStack C.i I.lo I.hi r r'
  | .ok vs st, .ok vs' st', ⟨e1, e2, _, e3, ⟨⟨ρ, e4, e5⟩, e6, e7⟩, _⟩ => by
    refine ⟨e1, e2, e3, ?_⟩
    rw [h', ← h] at e5
    rw [h'] at e7
    have e8 := e4.trans e5.symm
    have hl : C.i < st'.globals.length := by
      have h1 := (List.getElem?_eq_some_iff.mp e6).1
      have h2 := congrArg List.length e8
      rw [List.length_set, List.length_set] at h2
      omega
    have b1 := set_back (l := st.globals) (i := C.i) (w := .i32 0#32) (v := .i32 (BitVec.ofNat 32 sB))
      (fun x hx => by rw [e6] at hx; exact (Option.some.inj hx).symm)
    have b2 := set_back (l := st'.globals) (i := C.i) (w := .i32 0#32) (v := .i32 (BitVec.ofNat 32 sB)) e7
    rw [← b1, ← b2, e8]
  | .trap st, .trap st', ⟨e2, e3, ρ, e4, e5⟩ => ⟨e2, e3, by rw [e4, ← h', e5, h]⟩
  | .invalid, .invalid, _ => trivial
  | .ok _ _, .trap _, e => e.elim
  | .ok _ _, .exit _ _, e => e.elim
  | .ok _ _, .oof, e => e.elim
  | .ok _ _, .invalid, e => e.elim
  | .ok _ _, .unsupported, e => e.elim
  | .trap _, .ok _ _, e => e.elim
  | .trap _, .exit _ _, e => e.elim
  | .trap _, .oof, e => e.elim
  | .trap _, .invalid, e => e.elim
  | .trap _, .unsupported, e => e.elim
  | .invalid, .ok _ _, e => e.elim
  | .invalid, .trap _, e => e.elim
  | .invalid, .exit _ _, e => e.elim
  | .invalid, .oof, e => e.elim
  | .invalid, .unsupported, e => e.elim
  | .exit _ _, r, e => by cases r <;> exact e.elim
  | .oof, r, e => by cases r <;> exact e.elim
  | .unsupported, r, e => by cases r <;> exact e.elim

/-- **Classes S3 and S4** for two builds with globals of the same types, started from the same store: `sp` is the
    value of the stack pointer, global `C.i`. -/
theorem TCert.outside (C : TCert) (host : Host σ) (gts : List ValType) (hC : C.ok = true)
    (hp : C.base.priv = true → host.indirect = none) (h1 : C.ea = (argsS gts 1100).set C.i z0) (h2 : C.eb = (argsS gts 1100).set C.i z0)
    (h3 : C.base.ga = C.base.gb) (h3' : C.base.ga = (argsS gts 1100).set C.i z0) (h4 : C.sa = vS) (h5 : C.i' = C.i) (h6 : C.base.min = 0)
    {ft : FuncType} (hft : C.base.A.funcType C.f = some ft) (args : List Value) (hty : args.map tyOf = ft.params)
    (hlow : gts.length ≤ 90)
    (st : Store σ) (hg : st.globals.map tyOf = gts) (sp : BitVec 32) (hsp : st.globals[C.i]? = some (.i32 sp)) (lo : Nat)
    (hK : lo + C.K ≤ sp.toNat) (hM : sp.toNat ≤ st.mem.size) (hM' : st.mem.size ≤ 2 ^ 32) 
    (sep : Separate C.base.A host C.f args st C.own lo sp.toNat) (sep' : Separate C.base.B host C.g args st C.own' lo sp.toNat)
    (room : C.pairs ≠ [] → StackRoom C.base.A host C.f args st C.i (lo + C.K))
    (room' : C.pairs ≠ [] → C.rb = true → StackRoom C.base.B host C.g args st C.i (lo + C.K)) (l r : Nat)
    (ha : invoke host l C.base.A C.f args st ≠ .oof) (hb : invoke host r C.base.B C.g args st ≠ .oof) :
    (C.dbg = true ∧ Fails (invoke host l C.base.A C.f args st)) ∨
      SameButStack C.i lo sp.toNat (invoke host l C.base.A C.f args st) (invoke host r C.base.B C.g args st) := by
  have e := fun (I : Interp σ) => globρ_vls I gts st.globals hg
  let ρg : Nat → D σ := fun i => if i = 1190 then .v (.i32 sp) else globρ st.globals i
  have eg : ∀ I : Interp σ, vls I ρg (argsS gts 1100) = st.globals := by
    intro I
    apply argsS_vls I _ gts 1100 _ hg
    intro j v hj
    have hj2 : j < st.globals.length := (List.getElem?_eq_some_iff.mp hj).1
    have hl2 : st.globals.length = gts.length := by rw [← hg, List.length_map]
    show (if 1100 + j = 1190 then _ else _) = _
    rw [if_neg (by omega)]
    simp only [globρ, Nat.add_sub_cancel_left, hj]
  have hsp' : some (Value.i32 sp) = some (.i32 (BitVec.ofNat 32 sp.toNat)) := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have gs : ∀ I : Interp σ, st.globals.set C.i (.i32 0#32) = vls I ρg ((argsS gts 1100).set C.i z0) := by
    intro I; rw [vls_set, eg I, vl_z0]
  rcases TCert.finished C host lo sp.toNat hC hp hft args hty st st rfl rfl ρg (by rw [h1]; exact gs _) (by rw [h2, h5]; exact gs _)
    (by rw [h4]; rfl) (hsp.trans hsp') (by
      intro v hv
      rw [h5, hsp, hsp'] at hv
      exact (Option.some.inj hv).symm) (by rw [h6]; exact Nat.zero_le _) hK hM hM'
    (fun fn hfn => sep fn ft hfn hft) (fun gn hgn => sep' gn ft hgn (by
      have := hC
      simp only [TCert.ok, TCert.okEntry, Bool.and_eq_true] at this
      have h0 := this.1.1.2
      split at h0
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h0
        rw [← h0.1.1]; exact hft
      · contradiction))
    (fun e fn hfn => room e fn ft hfn hft)
    (fun e e' gn hgn => by
      rw [h5]
      refine room' e e' gn ft hgn ?_
      have := hC
      simp only [TCert.ok, TCert.okEntry, Bool.and_eq_true] at this
      have h0 := this.1.1.2
      split at h0
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h0
        rw [← h0.1.1]; exact hft
      · contradiction) l r ha hb with h | h
  · exact Or.inl h
  · exact Or.inr (TRel.same h3 h5 h3' h)

theorem TCert.sure (C : TCert) (host : Host σ) (hd : C.dbg = false) {P : Prop} {r : FRes σ}
    (h : (C.dbg = true ∧ Fails r) ∨ P) : P := by
  rcases h with ⟨h, _⟩ | h
  · rw [hd] at h; contradiction
  · exact h
theorem TCert.or_fails (C : TCert) (host : Host σ) {P : Prop} {r : FRes σ}
    (h : (C.dbg = true ∧ Fails r) ∨ P) : Fails r ∨ P := by
  rcases h with ⟨_, h⟩ | h
  · exact Or.inl h
  · exact Or.inr h

end Sim
end Wasm2Lean
