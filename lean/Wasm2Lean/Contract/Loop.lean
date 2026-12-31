/-
  Wasm2Lean.Contract.Loop — assertions about Wasm code for any number of iterations of a loop.

  The executor of `Exec`/`Fast` needs regions of known length and unrolls every loop.  Here a state holds
  numbers that may be any Lean terms, and memory is a function from addresses to bytes: `ups f a vs` is `f`
  with some bytes stored, `fil f b n g` is `f` with the `n` bytes from `b` on replaced by `g 0, g 1, …`,
  where `n` may be any term.  `W C is s Q`: from every memory that `s` describes, the code `is` ends (with
  all fuel from some bound on, so it terminates) and its outcome satisfies `Q`.

  `WI.loop` is the only induction: the state at the head of iteration `i` is a function `S i`, and one run of
  the body leads from `S i` to `S (i+1)` or out of the loop, for every `i` below a bound that `i` never passes.
  Everything is proved against the semantics `execK`; `res_of_W` gives `Res`, the statement that the unrolling
  prover proves for each of its cases.  The tactic is in `LoopTac`.
-/
import Wasm2Lean.Contract.Glue
import Wasm2Lean.Contract.Norm
set_option linter.deprecated false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Wasm2Lean.Contract.Lp

/-! ### states -/

/-- a value given by a number, taken modulo the width -/
inductive AV
  | i32 (n : Nat)
  | i64 (n : Nat)
def AV.con : AV → Value
  | .i32 n => .i32 (.ofNat 32 n)
  | .i64 n => .i64 (.ofNat 64 n)
def mkAV (w : Bool) (n : Nat) : AV := match w with | true => .i64 n | false => .i32 n

structure St where
  stk : List AV
  loc : List AV
  glo : List AV
  mem : Nat → Nat
inductive Rs
  | ok (s : St)
  | br (l : Nat) (s : St)
  | ret (s : St)
def Rs.st : Rs → St
  | .ok s => s
  | .br _ s => s
  | .ret s => s

/-- what no instruction here changes: module, host, outside world, size and page limit of the memory -/
structure Cx (σ : Type) where
  m : Module
  host : Host σ
  w : World σ
  sz : Nat
  mp : Nat

variable {σ : Type} {C : Cx σ} {Q : Rs → Prop} {stk loc glo : List AV} {f : Nat → Nat}

/-- the function `f` describes the memory `μ` -/
structure IsM (C : Cx σ) (μ : Mem) (f : Nat → Nat) : Prop where
  size : μ.size = C.sz
  pages : μ.maxPages = C.mp
  byte : ∀ a, (μ.byte a).toNat = f a

def conc (C : Cx σ) (s : St) (μ : Mem) : Config σ := ⟨s.stk.map AV.con, s.loc.map AV.con, ⟨μ, s.glo.map AV.con, C.w⟩⟩
def concR (C : Cx σ) (r : Rs) (μ : Mem) : Wasm2Lean.Res σ := match r with
  | .ok s => .ok (conc C s μ)
  | .br l s => .br l (conc C s μ)
  | .ret s => .ret (conc C s μ)

def Runs (C : Cx σ) (code : Env σ → Config σ → Kont σ → FRes σ) (s : St) (Q : Rs → Prop) : Prop :=
  ∀ μ, IsM C μ s.mem → ∃ F r μ', Q r ∧ IsM C μ' r.st.mem ∧
    ∀ fuel, F ≤ fuel → ∀ k, code (mkEnv C.m C.host fuel) (conc C s μ) k = k (concR C r μ')
/-- the sequence `is` runs from `s` to an outcome with `Q` -/
def W (C : Cx σ) (is : Instrs) (s : St) (Q : Rs → Prop) : Prop := Runs C (execK is) s Q
/-- the same for one instruction -/
def WI (C : Cx σ) (i : Instr) (s : St) (Q : Rs → Prop) : Prop := Runs C (execInstrK i) s Q

/-! ### sequences and structured control -/

def seqQ (C : Cx σ) (is : Instrs) (Q : Rs → Prop) : Rs → Prop
  | .ok s => W C is s Q
  | .br l s => Q (.br l s)
  | .ret s => Q (.ret s)
def blkQ (nr : Nat) (below : List AV) (Q : Rs → Prop) : Rs → Prop
  | .ok s => Q (.ok ⟨s.stk.take nr ++ below, s.loc, s.glo, s.mem⟩)
  | .br 0 s => Q (.ok ⟨s.stk.take nr ++ below, s.loc, s.glo, s.mem⟩)
  | .br (l+1) s => Q (.br l s)
  | .ret s => Q (.ret s)
def loopQ (B : St → Prop) (nr : Nat) (below : List AV) (Q : Rs → Prop) : Rs → Prop
  | .ok s => Q (.ok ⟨s.stk.take nr ++ below, s.loc, s.glo, s.mem⟩)
  | .br 0 s => B s
  | .br (l+1) s => Q (.br l s)
  | .ret s => Q (.ret s)

theorem W.nil {s : St} (h : Q (.ok s)) : W C .nil s Q := fun μ hμ => ⟨0, .ok s, μ, h, hμ, fun _ _ _ => rfl⟩

theorem W.cons {i is} {s : St} (h : WI C i s (seqQ C is Q)) : W C (.cons i is) s Q := by
  intro μ hμ
  obtain ⟨F, r, μ', hq, hm, he⟩ := h μ hμ
  cases r with
  | ok s' =>
    obtain ⟨F', r', μ'', hq', hm', he'⟩ := hq μ' hm
    refine ⟨max F F', r', μ'', hq', hm', fun fuel hf k => ?_⟩
    have h1 := he fuel (Nat.le_trans (Nat.le_max_left ..) hf) (seqK (fun c' => execK is (mkEnv C.m C.host fuel) c' k) k)
    exact h1.trans (he' fuel (Nat.le_trans (Nat.le_max_right ..) hf) k)
  | br l s' => exact ⟨F, _, μ', hq, hm, fun fuel hf k => he fuel hf _⟩
  | ret s' => exact ⟨F, _, μ', hq, hm, fun fuel hf k => he fuel hf _⟩

theorem W.imp {is} {s : St} {P Q : Rs → Prop} (h : W C is s P) (hi : ∀ r, P r → Q r) : W C is s Q := fun μ hμ =>
  let ⟨F, r, μ', hq, hm, he⟩ := h μ hμ
  ⟨F, r, μ', hi r hq, hm, he⟩

/-- what follows a block: `blockK` on an outcome described by `r` -/
theorem blk_conc {nr : Nat} {below : List AV} {Q : Rs → Prop} {r : Rs} {μ : Mem} (hq : blkQ nr below Q r) (hm : IsM C μ r.st.mem) :
    ∃ r', Q r' ∧ IsM C μ r'.st.mem ∧ ∀ k : Kont σ, blockK nr (below.map AV.con) k (concR C r μ) = k (concR C r' μ) := by
  have key : ∀ (s : St) (k : Kont σ), k (.ok ⟨(s.stk.map AV.con).take nr ++ below.map AV.con, s.loc.map AV.con, ⟨μ, s.glo.map AV.con, C.w⟩⟩) =
      k (concR C (.ok ⟨s.stk.take nr ++ below, s.loc, s.glo, s.mem⟩) μ) := fun s k => by
    simp only [concR, conc, List.map_append, List.map_take]
  cases r with
  | ok s => exact ⟨_, hq, hm, key s⟩
  | br l s => cases l with
    | zero => exact ⟨_, hq, hm, key s⟩
    | succ l => exact ⟨_, hq, hm, fun _ => rfl⟩
  | ret s => exact ⟨_, hq, hm, fun _ => rfl⟩

theorem WI.block {bt body nr} {st1 st2 : List AV} (h1 : stk.take (C.m.blockParams bt) = st1) (h2 : stk.drop (C.m.blockParams bt) = st2)
    (h3 : C.m.blockResults bt = nr) (h : W C body ⟨st1, loc, glo, f⟩ (blkQ nr st2 Q)) : WI C (.block bt body) ⟨stk, loc, glo, f⟩ Q := by
  subst h1 h2 h3
  intro μ hμ
  obtain ⟨F, r, μ', hq, hm, he⟩ := h μ hμ
  obtain ⟨r', hq', hm', he'⟩ := blk_conc hq hm
  refine ⟨F, r', μ', hq', hm', fun fuel hf k => ?_⟩
  have := he fuel hf (blockK (C.m.blockResults bt) ((stk.drop (C.m.blockParams bt)).map AV.con) k)
  rw [he'] at this
  simp only [conc, List.map_take, List.map_drop] at this
  exact this

theorem isZero32 (q : Nat) : I32.isZero (.ofNat 32 q) = decide (q % 4294967296 = 0) := by
  rw [I32.isZero_eq]
  by_cases h : q % 4294967296 = 0
  · have : BitVec.ofNat 32 q = 0#32 := BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_ofNat]; exact h)
    rw [this]; simp [h]
  · have : BitVec.ofNat 32 q ≠ 0#32 := fun e => h (by have := congrArg BitVec.toNat e; simpa only [BitVec.toNat_ofNat] using this)
    simp [h, this]

theorem WI.ite {bt thn els nr q} {st1 st2 : List AV} (h1 : stk.take (C.m.blockParams bt) = st1) (h2 : stk.drop (C.m.blockParams bt) = st2)
    (h3 : C.m.blockResults bt = nr) (ht : q % 4294967296 ≠ 0 → W C thn ⟨st1, loc, glo, f⟩ (blkQ nr st2 Q))
    (he : q % 4294967296 = 0 → W C els ⟨st1, loc, glo, f⟩ (blkQ nr st2 Q)) : WI C (.ite bt thn els) ⟨.i32 q :: stk, loc, glo, f⟩ Q := by
  by_cases hq : q % 4294967296 = 0
  · intro μ hμ
    obtain ⟨F, r, μ', hq', hm, e⟩ := WI.block (Q := Q) h1 h2 h3 (he hq) μ hμ
    refine ⟨F, r, μ', hq', hm, fun fuel hf k => ?_⟩
    rw [← e fuel hf k]
    simp only [execInstrK, conc, List.map_cons, AV.con, isZero32, decide_eq_true hq, cond_true]
  · intro μ hμ
    obtain ⟨F, r, μ', hq', hm, e⟩ := WI.block (Q := Q) h1 h2 h3 (ht hq) μ hμ
    refine ⟨F, r, μ', hq', hm, fun fuel hf k => ?_⟩
    rw [← e fuel hf k]
    simp only [execInstrK, conc, List.map_cons, AV.con, isZero32, decide_eq_false hq, cond_false]

/-- **The loop rule.**  `S i t` is the state at the head of iteration `i`; `t` stands for whatever an iteration may leave there
    (locals that are written before they are read).  `N` bounds the iterations: the back edge must show `i + 1 < N`. -/
theorem WI.loop {τ : Type} (S : Nat → τ → St) (N : Nat) (t0 : τ) {bt body nr}
    (hp : C.m.blockParams bt = 0) (h3 : C.m.blockResults bt = nr)
    (hS : ∀ i t, (S i t).stk = []) (hl : (S 0 t0).loc = loc) (hg : (S 0 t0).glo = glo) (hm : (S 0 t0).mem = f) (hN : 0 < N)
    (hb : ∀ i t, i < N → W C body (S i t) (loopQ (fun s' => i + 1 < N ∧ ∃ t', s'.loc = (S (i+1) t').loc ∧ s'.glo = (S (i+1) t').glo ∧
      s'.mem = (S (i+1) t').mem) nr stk Q)) : WI C (.loop bt body) ⟨stk, loc, glo, f⟩ Q := by
  subst h3
  have key : ∀ n i t, N - i ≤ n → i < N → ∀ μ, IsM C μ (S i t).mem → ∃ F r μ', Q r ∧ IsM C μ' r.st.mem ∧
      ∀ fuel, F ≤ fuel → ∀ g, n ≤ g → ∀ k, loopK (fun c' k' => execK body (mkEnv C.m C.host fuel) c' k') 0 (C.m.blockResults bt) (stk.map AV.con) k g
        (conc C (S i t) μ) = k (concR C r μ') := by
    intro n
    induction n with
    | zero => intro i t h1 h2; omega
    | succ n ih =>
      intro i t h1 h2 μ hμ
      obtain ⟨F, r, μ', hq, hm', he⟩ := hb i t h2 μ hμ
      have fin : ∀ r', (∀ (again : Config σ → FRes σ) (k : Kont σ), loopStepK again 0 (C.m.blockResults bt) (stk.map AV.con) k (concR C r μ') = k (concR C r' μ')) →
          Q r' → IsM C μ' r'.st.mem → ∃ F r μ', Q r ∧ IsM C μ' r.st.mem ∧
            ∀ fuel, F ≤ fuel → ∀ g, n + 1 ≤ g → ∀ k, loopK (fun c' k' => execK body (mkEnv C.m C.host fuel) c' k') 0 (C.m.blockResults bt) (stk.map AV.con) k g
              (conc C (S i t) μ) = k (concR C r μ') := by
        intro r' hr hq' hmm
        refine ⟨F, r', μ', hq', hmm, fun fuel hf g hg k => ?_⟩
        obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
        exact (he fuel hf _).trans (hr _ k)
      cases r with
      | ok s =>
        refine fin (.ok ⟨s.stk.take (C.m.blockResults bt) ++ stk, s.loc, s.glo, s.mem⟩) (fun again k => ?_) hq hm'
        simp only [concR, conc, List.map_append, List.map_take]
      | ret s => exact fin _ (fun _ _ => rfl) hq hm'
      | br l s => cases l with
        | succ l => exact fin _ (fun _ _ => rfl) hq hm'
        | zero =>
          obtain ⟨h4, t', e1, e2, e3⟩ := hq
          have hm' : IsM C μ' (S (i+1) t').mem := e3 ▸ hm'
          obtain ⟨F', r', μ'', hq', hm'', he'⟩ := ih (i+1) t' (by omega) h4 μ' hm'
          refine ⟨max F F', r', μ'', hq', hm'', fun fuel hf g hg k => ?_⟩
          obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
          refine (he fuel (Nat.le_trans (Nat.le_max_left ..) hf) _).trans ?_
          have := he' fuel (Nat.le_trans (Nat.le_max_right ..) hf) g (by omega) k
          rw [← this]
          simp only [concR, conc, hS, e1, e2, List.map_nil]
          rfl
  intro μ hμ
  obtain ⟨F, r, μ', hq, hm', he⟩ := key N 0 t0 (by omega) hN μ (hm ▸ hμ)
  refine ⟨max F N, r, μ', hq, hm', fun fuel hf k => ?_⟩
  have := he fuel (Nat.le_trans (Nat.le_max_left ..) hf) fuel (Nat.le_trans (Nat.le_max_right ..) hf) k
  rw [← this]
  simp only [execInstrK, conc, hS, hl, hg, mkEnv, hp, List.take_zero, List.drop_zero, List.map_nil]

/-- a loop from `s` on, whatever the rest of its fuel, from some bound on -/
def WL (C : Cx σ) (body : Instrs) (nr : Nat) (stk : List AV) (s : St) (Q : Rs → Prop) : Prop :=
  ∀ μ, IsM C μ s.mem → ∃ F r μ', Q r ∧ IsM C μ' r.st.mem ∧ ∀ fuel, F ≤ fuel → ∀ g, F ≤ g → ∀ k,
    loopK (fun c' k' => execK body (mkEnv C.m C.host fuel) c' k') 0 nr (stk.map AV.con) k g ⟨[], s.loc.map AV.con, ⟨μ, s.glo.map AV.con, C.w⟩⟩ = k (concR C r μ')
theorem WI.unroll {bt body nr} (hp : C.m.blockParams bt = 0) (h3 : C.m.blockResults bt = nr) (h : WL C body nr stk ⟨[], loc, glo, f⟩ Q) :
    WI C (.loop bt body) ⟨stk, loc, glo, f⟩ Q := by
  subst h3
  intro μ hμ
  obtain ⟨F, r, μ', hq, hm, he⟩ := h μ hμ
  refine ⟨F, r, μ', hq, hm, fun fuel hf k => ?_⟩
  rw [← he fuel hf fuel hf k]
  simp only [execInstrK, conc, mkEnv, hp, List.take_zero, List.drop_zero]
/-- one round, unrolled -/
theorem WL.round {body nr} {s : St} (h : W C body ⟨[], s.loc, s.glo, s.mem⟩ (loopQ (fun s' => WL C body nr stk s' Q) nr stk Q)) : WL C body nr stk s Q := by
  intro μ hμ
  obtain ⟨F, r, μ', hq, hm, he⟩ := h μ hμ
  have fin : ∀ r', (∀ (again : Config σ → FRes σ) (k : Kont σ), loopStepK again 0 nr (stk.map AV.con) k (concR C r μ') = k (concR C r' μ')) →
      Q r' → IsM C μ' r'.st.mem → ∃ F r μ', Q r ∧ IsM C μ' r.st.mem ∧ ∀ fuel, F ≤ fuel → ∀ g, F ≤ g → ∀ k,
        loopK (fun c' k' => execK body (mkEnv C.m C.host fuel) c' k') 0 nr (stk.map AV.con) k g ⟨[], s.loc.map AV.con, ⟨μ, s.glo.map AV.con, C.w⟩⟩ = k (concR C r μ') := by
    intro r' hr hq' hmm
    refine ⟨F + 1, r', μ', hq', hmm, fun fuel hf g hg k => ?_⟩
    obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    exact (he fuel (by omega) _).trans (hr _ k)
  cases r with
  | ok s' =>
    refine fin (.ok ⟨s'.stk.take nr ++ stk, s'.loc, s'.glo, s'.mem⟩) (fun again k => ?_) hq hm
    simp only [concR, conc, List.map_append, List.map_take]
  | ret s' => exact fin _ (fun _ _ => rfl) hq hm
  | br l s' => cases l with
    | succ l => exact fin _ (fun _ _ => rfl) hq hm
    | zero =>
      obtain ⟨F', r', μ'', hq', hm', he'⟩ := hq μ' hm
      refine ⟨F + F' + 1, r', μ'', hq', hm', fun fuel hf g hg k => ?_⟩
      obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
      refine (he fuel (by omega) _).trans ?_
      rw [← he' fuel (by omega) g (by omega) k]
      rfl

/-! ### plain instructions -/

theorem WI.pure {i : Instr} {s s' : St} (hm : s'.mem = s.mem)
    (h : ∀ fuel μ k, execInstrK i (mkEnv C.m C.host fuel) (conc C s μ) k = k (.ok (conc C s' μ))) (hQ : Q (.ok s')) : WI C i s Q :=
  fun μ hμ => ⟨0, .ok s', μ, hQ, hm ▸ hμ, fun fuel _ k => h fuel μ k⟩

theorem WI.nop (h : Q (.ok ⟨stk, loc, glo, f⟩)) : WI C .nop ⟨stk, loc, glo, f⟩ Q := WI.pure rfl (fun _ _ _ => rfl) h
theorem WI.br {l} (h : Q (.br l ⟨stk, loc, glo, f⟩)) : WI C (.br l) ⟨stk, loc, glo, f⟩ Q :=
  fun μ hμ => ⟨0, _, μ, h, hμ, fun _ _ _ => rfl⟩
theorem WI.ret (h : Q (.ret ⟨stk, loc, glo, f⟩)) : WI C .ret ⟨stk, loc, glo, f⟩ Q :=
  fun μ hμ => ⟨0, _, μ, h, hμ, fun _ _ _ => rfl⟩
theorem WI.const32 {v n} (hn : v.toNat = n) (h : Q (.ok ⟨.i32 n :: stk, loc, glo, f⟩)) : WI C (.i32Const v) ⟨stk, loc, glo, f⟩ Q := by
  subst hn
  refine WI.pure (s' := ⟨.i32 v.toNat :: stk, loc, glo, f⟩) rfl (fun fuel μ k => ?_) h
  simp only [execInstrK, plainStep, conc, List.map_cons, AV.con, ofNat_self]
theorem WI.const64 {v n} (hn : v.toNat = n) (h : Q (.ok ⟨.i64 n :: stk, loc, glo, f⟩)) : WI C (.i64Const v) ⟨stk, loc, glo, f⟩ Q := by
  subst hn
  refine WI.pure (s' := ⟨.i64 v.toNat :: stk, loc, glo, f⟩) rfl (fun fuel μ k => ?_) h
  simp only [execInstrK, plainStep, conc, List.map_cons, AV.con, ofNat_self]
theorem WI.localGet {i x} (hx : loc[i]? = some x) (h : Q (.ok ⟨x :: stk, loc, glo, f⟩)) : WI C (.localGet i) ⟨stk, loc, glo, f⟩ Q := by
  refine WI.pure (s' := ⟨x :: stk, loc, glo, f⟩) rfl (fun fuel μ k => ?_) h
  simp only [execInstrK, plainStep, conc, List.getElem?_map, hx, Option.map_some, List.map_cons]
theorem WI.localSet {i x loc'} (hx : loc.set i x = loc') (h : Q (.ok ⟨stk, loc', glo, f⟩)) : WI C (.localSet i) ⟨x :: stk, loc, glo, f⟩ Q := by
  subst hx
  refine WI.pure (s' := ⟨stk, loc.set i x, glo, f⟩) rfl (fun fuel μ k => ?_) h
  simp only [execInstrK, plainStep, conc, List.map_set, List.map_cons]
theorem WI.localTee {i x loc'} (hx : loc.set i x = loc') (h : Q (.ok ⟨x :: stk, loc', glo, f⟩)) : WI C (.localTee i) ⟨x :: stk, loc, glo, f⟩ Q := by
  subst hx
  refine WI.pure (s' := ⟨x :: stk, loc.set i x, glo, f⟩) rfl (fun fuel μ k => ?_) h
  simp only [execInstrK, plainStep, conc, List.map_set, List.map_cons]
theorem WI.globalGet {i x} (hx : glo[i]? = some x) (h : Q (.ok ⟨x :: stk, loc, glo, f⟩)) : WI C (.globalGet i) ⟨stk, loc, glo, f⟩ Q := by
  refine WI.pure (s' := ⟨x :: stk, loc, glo, f⟩) rfl (fun fuel μ k => ?_) h
  simp only [execInstrK, plainStep, conc, List.getElem?_map, hx, Option.map_some, List.map_cons]
theorem WI.globalSet {i x glo'} (hx : glo.set i x = glo') (h : Q (.ok ⟨stk, loc, glo', f⟩)) : WI C (.globalSet i) ⟨x :: stk, loc, glo, f⟩ Q := by
  subst hx
  refine WI.pure (s' := ⟨stk, loc, glo.set i x, f⟩) rfl (fun fuel μ k => ?_) h
  simp only [execInstrK, plainStep, conc, List.map_set, List.map_cons]
theorem WI.drop {x} (h : Q (.ok ⟨stk, loc, glo, f⟩)) : WI C .drop ⟨x :: stk, loc, glo, f⟩ Q :=
  WI.pure (s' := ⟨stk, loc, glo, f⟩) rfl (fun _ _ _ => rfl) h

theorem WI.brIf {l q} (h1 : q % 4294967296 ≠ 0 → Q (.br l ⟨stk, loc, glo, f⟩)) (h2 : q % 4294967296 = 0 → Q (.ok ⟨stk, loc, glo, f⟩)) :
    WI C (.brIf l) ⟨.i32 q :: stk, loc, glo, f⟩ Q := by
  by_cases hq : q % 4294967296 = 0
  · refine WI.pure (s' := ⟨stk, loc, glo, f⟩) rfl (fun fuel μ k => ?_) (h2 hq)
    simp only [execInstrK, plainStep, conc, List.map_cons, AV.con, isZero32, decide_eq_true hq, cond_true]
  · intro μ hμ
    refine ⟨0, _, μ, h1 hq, hμ, fun fuel _ k => ?_⟩
    simp only [execInstrK, plainStep, conc, concR, List.map_cons, AV.con, isZero32, decide_eq_false hq, cond_false]

theorem ite_ne {P : Prop} [Decidable P] : (if P then 1 else 0 : Nat) % 4294967296 ≠ 0 ↔ P := by by_cases h : P <;> simp [h]
theorem ite_eq {P : Prop} [Decidable P] : (if P then 1 else 0 : Nat) % 4294967296 = 0 ↔ ¬ P := by by_cases h : P <;> simp [h]

theorem WI.select {t q} {x y : AV} (hk : (∃ a b, x = .i32 a ∧ y = .i32 b) ∨ (∃ a b, x = .i64 a ∧ y = .i64 b))
    (h1 : q % 4294967296 ≠ 0 → Q (.ok ⟨x :: stk, loc, glo, f⟩)) (h2 : q % 4294967296 = 0 → Q (.ok ⟨y :: stk, loc, glo, f⟩)) :
    WI C (.select t) ⟨.i32 q :: y :: x :: stk, loc, glo, f⟩ Q := by
  by_cases hq : q % 4294967296 = 0
  · refine WI.pure (s' := ⟨y :: stk, loc, glo, f⟩) rfl (fun fuel μ k => ?_) (h2 hq)
    rcases hk with ⟨a, b, rfl, rfl⟩ | ⟨a, b, rfl, rfl⟩ <;>
      simp only [execInstrK, plainStep, conc, List.map_cons, AV.con, selectV, isZero32, decide_eq_true hq, cond_true]
  · refine WI.pure (s' := ⟨x :: stk, loc, glo, f⟩) rfl (fun fuel μ k => ?_) (h1 hq)
    rcases hk with ⟨a, b, rfl, rfl⟩ | ⟨a, b, rfl, rfl⟩ <;>
      simp only [execInstrK, plainStep, conc, List.map_cons, AV.con, selectV, isZero32, decide_eq_false hq, cond_false]

/-- operators that never trap -/
def total : IBinOp → Bool
  | .divS | .divU | .remS | .remU => false
  | _ => true
theorem val32 {x : BitVec 32} {r : Nat} (h : x.toNat = r % 4294967296) : x = .ofNat 32 r :=
  BitVec.eq_of_toNat_eq (by rw [h, BitVec.toNat_ofNat])
theorem val64 {x : BitVec 64} {r : Nat} (h : x.toNat = r % 18446744073709551616) : x = .ofNat 64 r :=
  BitVec.eq_of_toNat_eq (by rw [h, BitVec.toNat_ofNat])

theorem WI.bin32 {op : IBinOp} {a b r} (ht : total op = true) (h : (bin32 op (.ofNat 32 a) (.ofNat 32 b)).toNat = r % 4294967296)
    (hQ : Q (.ok ⟨.i32 r :: stk, loc, glo, f⟩)) : WI C (.ibinop .w32 op) ⟨.i32 b :: .i32 a :: stk, loc, glo, f⟩ Q := by
  refine WI.pure (s' := ⟨.i32 r :: stk, loc, glo, f⟩) rfl (fun fuel μ k => ?_) hQ
  simp only [execInstrK, plainStep, conc, List.map_cons, AV.con]
  rw [← val32 h]
  cases op <;> first | rfl | cases ht
theorem WI.bin64 {op : IBinOp} {a b r} (ht : total op = true) (h : (bin64 op (.ofNat 64 a) (.ofNat 64 b)).toNat = r % 18446744073709551616)
    (hQ : Q (.ok ⟨.i64 r :: stk, loc, glo, f⟩)) : WI C (.ibinop .w64 op) ⟨.i64 b :: .i64 a :: stk, loc, glo, f⟩ Q := by
  refine WI.pure (s' := ⟨.i64 r :: stk, loc, glo, f⟩) rfl (fun fuel μ k => ?_) hQ
  simp only [execInstrK, plainStep, conc, List.map_cons, AV.con]
  rw [← val64 h]
  cases op <;> first | rfl | cases ht
/-- unsigned division and remainder by a number that is not zero -/
theorem WI.div32 {op : IBinOp} {a b r} (ho : op = .divU ∨ op = .remU) (hb : b % 4294967296 ≠ 0) (h : (Contract.bin32 op (.ofNat 32 a) (.ofNat 32 b)).toNat = r % 4294967296)
    (hQ : Q (.ok ⟨.i32 r :: stk, loc, glo, f⟩)) : WI C (.ibinop .w32 op) ⟨.i32 b :: .i32 a :: stk, loc, glo, f⟩ Q := by
  refine WI.pure (s' := ⟨.i32 r :: stk, loc, glo, f⟩) rfl (fun fuel μ k => ?_) hQ
  simp only [execInstrK, plainStep, conc, List.map_cons, AV.con]
  rw [← val32 h]
  rcases ho with rfl | rfl <;> simp only [I32.binopK, isZero32, decide_eq_false hb, cond_false, Contract.bin32]

/-- a comparison of two numbers read as words -/
def relP32 (op : IRelOp) (a b : Nat) : Prop := match op with
  | .eq => a % 4294967296 = b % 4294967296
  | .ne => a % 4294967296 ≠ b % 4294967296
  | .ltU => a % 4294967296 < b % 4294967296
  | .gtU => b % 4294967296 < a % 4294967296
  | .leU => a % 4294967296 ≤ b % 4294967296
  | .geU => b % 4294967296 ≤ a % 4294967296
  | .ltS => (if a % 4294967296 < 2147483648 then ((a % 4294967296 : Nat) : Int) else ((a % 4294967296 : Nat) : Int) - 4294967296) <
      (if b % 4294967296 < 2147483648 then ((b % 4294967296 : Nat) : Int) else ((b % 4294967296 : Nat) : Int) - 4294967296)
  | .gtS => (if b % 4294967296 < 2147483648 then ((b % 4294967296 : Nat) : Int) else ((b % 4294967296 : Nat) : Int) - 4294967296) <
      (if a % 4294967296 < 2147483648 then ((a % 4294967296 : Nat) : Int) else ((a % 4294967296 : Nat) : Int) - 4294967296)
  | .leS => (if a % 4294967296 < 2147483648 then ((a % 4294967296 : Nat) : Int) else ((a % 4294967296 : Nat) : Int) - 4294967296) ≤
      (if b % 4294967296 < 2147483648 then ((b % 4294967296 : Nat) : Int) else ((b % 4294967296 : Nat) : Int) - 4294967296)
  | .geS => (if b % 4294967296 < 2147483648 then ((b % 4294967296 : Nat) : Int) else ((b % 4294967296 : Nat) : Int) - 4294967296) ≤
      (if a % 4294967296 < 2147483648 then ((a % 4294967296 : Nat) : Int) else ((a % 4294967296 : Nat) : Int) - 4294967296)
theorem rel32_iff (op : IRelOp) (a b : Nat) : I32.rel op (.ofNat 32 a) (.ofNat 32 b) = true ↔ relP32 op a b := by
  cases op <;> first
    | (rw [r32_eq]; simp only [decide_eq_true_eq, relP32]; done)
    | (rw [r32_ne]; simp only [Bool.not_eq_true', decide_eq_false_iff_not, relP32, ne_eq]; done)
    | (rw [r32_ltS]; exact decide_eq_true_iff)
    | (rw [r32_gtS]; exact decide_eq_true_iff)
    | (rw [r32_leS]; exact decide_eq_true_iff)
    | (rw [r32_geS]; exact decide_eq_true_iff)
    | (rw [r32_ltU]; simp only [decide_eq_true_eq, relP32])
    | (rw [r32_gtU]; simp only [decide_eq_true_eq, relP32])
    | (rw [r32_leU]; simp only [decide_eq_true_eq, relP32])
    | (rw [r32_geU]; simp only [decide_eq_true_eq, relP32])

theorem ofBool_ite {b : Bool} {P : Prop} [Decidable P] (h : b = true ↔ P) : I32.ofBool b = .ofNat 32 (if P then 1 else 0) := by
  by_cases hp : P
  · rw [h.mpr hp, if_pos hp]; rfl
  · have : b = false := by cases b with | false => rfl | true => exact absurd (h.mp rfl) hp
    rw [this, if_neg hp]; rfl
theorem WI.rel32 {op a b} {P : Prop} [Decidable P] (h : relP32 op a b ↔ P)
    (hQ : Q (.ok ⟨.i32 (if P then 1 else 0) :: stk, loc, glo, f⟩)) : WI C (.irelop .w32 op) ⟨.i32 b :: .i32 a :: stk, loc, glo, f⟩ Q := by
  refine WI.pure (s' := ⟨.i32 (if P then 1 else 0) :: stk, loc, glo, f⟩) rfl (fun fuel μ k => ?_) hQ
  simp only [execInstrK, plainStep, conc, List.map_cons, AV.con]
  rw [ofBool_ite ((rel32_iff op a b).trans h)]
theorem WI.eqz32 {a} {P : Prop} [Decidable P] (h : a % 4294967296 = 0 ↔ P)
    (hQ : Q (.ok ⟨.i32 (if P then 1 else 0) :: stk, loc, glo, f⟩)) : WI C (.ieqz .w32) ⟨.i32 a :: stk, loc, glo, f⟩ Q := by
  refine WI.pure (s' := ⟨.i32 (if P then 1 else 0) :: stk, loc, glo, f⟩) rfl (fun fuel μ k => ?_) hQ
  simp only [execInstrK, plainStep, conc, List.map_cons, AV.con]
  rw [ofBool_ite (P := P)]
  rw [← I32.isZero_eq, isZero32, decide_eq_true_eq]; exact h
theorem WI.wrap {a r} (h : a % 4294967296 = r % 4294967296) (hQ : Q (.ok ⟨.i32 r :: stk, loc, glo, f⟩)) :
    WI C (.cvt .wrapI64) ⟨.i64 a :: stk, loc, glo, f⟩ Q := by
  refine WI.pure (s' := ⟨.i32 r :: stk, loc, glo, f⟩) rfl (fun fuel μ k => ?_) hQ
  simp only [execInstrK, plainStep, conc, List.map_cons, AV.con]
  rw [val32 (x := (BitVec.ofNat 64 a).setWidth 32) (r := r) (by simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega)]
theorem WI.extU {a r} (h : a % 4294967296 = r) (hQ : Q (.ok ⟨.i64 r :: stk, loc, glo, f⟩)) :
    WI C (.cvt .extendI32U) ⟨.i32 a :: stk, loc, glo, f⟩ Q := by
  refine WI.pure (s' := ⟨.i64 r :: stk, loc, glo, f⟩) rfl (fun fuel μ k => ?_) hQ
  simp only [execInstrK, plainStep, conc, List.map_cons, AV.con]
  rw [val64 (x := (BitVec.ofNat 32 a).setWidth 64) (r := r) (by simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega)]

/-! ### memory -/

/-- `f` with the bytes `vs` from `a` on -/
def ups (f : Nat → Nat) (a : Nat) (vs : List Nat) : Nat → Nat := fun x => if a ≤ x ∧ x < a + vs.length then vs.getD (x - a) 0 else f x
/-- `f` with the bytes `g 0`, …, `g (n-1)` from `b` on: a filled part of any length, the rest as before -/
def fil (f : Nat → Nat) (b n : Nat) (g : Nat → Nat) : Nat → Nat := fun x => if b ≤ x ∧ x < b + n then g (x - b) else f x
/-- `n` bytes from `a` on, lowest first -/
def rdB (f : Nat → Nat) : Nat → Nat → Nat
  | _, 0 => 0
  | a, n+1 => f a + 256 * rdB f (a+1) n
/-- `vs` are the low bytes of `x` -/
def BytesOf : Nat → List Nat → Prop
  | _, [] => True
  | x, v :: r => x % 256 = v ∧ BytesOf (x / 256) r

theorem ups_in {f : Nat → Nat} {a x j v : Nat} {vs : List Nat} (h : x = a + j) (hv : vs[j]? = some v) : ups f a vs x = v := by
  have hj : j < vs.length := (List.getElem?_eq_some_iff.mp hv).1
  unfold ups
  rw [if_pos (by omega), show x - a = j by omega, List.getD_eq_getElem?_getD, hv]; rfl
theorem ups_out {f : Nat → Nat} {a x n v : Nat} {vs : List Nat} (hn : vs.length = n) (h : x < a ∨ a + n ≤ x) (hv : f x = v) : ups f a vs x = v := by
  unfold ups; rw [if_neg (by omega)]; exact hv
theorem fil_in {f g : Nat → Nat} {b n x j v : Nat} (h : x = b + j) (hj : j < n) (hv : g j = v) : fil f b n g x = v := by
  unfold fil; rw [if_pos (by omega), show x - b = j by omega]; exact hv
theorem fil_out {f g : Nat → Nat} {b n x v : Nat} (h : x < b ∨ b + n ≤ x) (hv : f x = v) : fil f b n g x = v := by
  unfold fil; rw [if_neg (by omega)]; exact hv
theorem fil_nil {f g : Nat → Nat} {b n : Nat} (h : n = 0) : fil f b n g = f := by
  funext x; unfold fil; rw [if_neg (by omega)]
/-- the bytes stored by one iteration make the filled part longer -/
theorem fil_snoc {f g : Nat → Nat} {b n n' a : Nat} {vs : List Nat} (ha : a = b + n) (hn : n' = n + vs.length)
    (hv : ∀ j, j < vs.length → vs.getD j 0 = g (n + j)) : ups (fil f b n g) a vs = fil f b n' g := by
  funext x
  unfold ups fil
  by_cases h1 : a ≤ x ∧ x < a + vs.length
  · rw [if_pos h1, if_pos (by omega), hv _ (by omega)]; congr 1; omega
  · rw [if_neg h1]
    by_cases h2 : b ≤ x ∧ x < b + n
    · rw [if_pos h2, if_pos (by omega)]
    · rw [if_neg h2, if_neg (by omega)]
theorem ups_ups_comm {f : Nat → Nat} {a b : Nat} {vs ws : List Nat} (h : a + vs.length ≤ b ∨ b + ws.length ≤ a) :
    ups (ups f a vs) b ws = ups (ups f b ws) a vs := by
  funext x; unfold ups; try dsimp only
  by_cases h1 : b ≤ x ∧ x < b + ws.length
  · rw [if_pos h1, if_neg (by omega), if_pos h1]
  · rw [if_neg h1]
    by_cases h2 : a ≤ x ∧ x < a + vs.length
    · rw [if_pos h2, if_pos h2]
    · rw [if_neg h2, if_neg h2, if_neg h1]
theorem fil_ups_comm {f g : Nat → Nat} {b n a : Nat} {vs : List Nat} (h : a + vs.length ≤ b ∨ b + n ≤ a) :
    ups (fil f b n g) a vs = fil (ups f a vs) b n g := by
  funext x; unfold ups fil; try dsimp only
  by_cases h1 : a ≤ x ∧ x < a + vs.length
  · rw [if_pos h1, if_neg (by omega), if_pos h1]
  · rw [if_neg h1]
    by_cases h2 : b ≤ x ∧ x < b + n
    · rw [if_pos h2, if_pos h2]
    · rw [if_neg h2, if_neg h2, if_neg h1]
theorem fil_congr {f f' g g' : Nat → Nat} {b b' n n' : Nat} (hf : f = f') (hb : b = b') (hn : n = n') (hg : ∀ j, j < n → g j = g' j) :
    fil f b n g = fil f' b' n' g' := by
  subst hf hb hn
  funext x; unfold fil
  by_cases h : b ≤ x ∧ x < b + n
  · rw [if_pos h, if_pos h, hg _ (by omega)]
  · rw [if_neg h, if_neg h]

theorem readN_eq {μ : Mem} {f : Nat → Nat} (h : IsM C μ f) : ∀ n a, μ.readN a n = rdB f a n
  | 0, _ => rfl
  | n+1, a => by
    show (μ.byte a).toNat + 256 * μ.readN (a+1) n = _
    rw [readN_eq h n (a+1), h.byte]; rfl

/-- loads that extend with zeros: number of bytes, 64-bit result -/
def ldk : LoadOp → Option (Nat × Bool)
  | .i32 => some (4, false) | .i32_8u => some (1, false) | .i32_16u => some (2, false)
  | .i64 => some (8, true) | .i64_8u => some (1, true) | .i64_16u => some (2, true) | .i64_32u => some (4, true)
  | _ => none
theorem WI.load {op al off a n w A v} (hk : ldk op = some (n, w)) (hA : a % 4294967296 + off = A) (hs : A + n ≤ C.sz)
    (hv : rdB f A n = v) (hQ : Q (.ok ⟨mkAV w v :: stk, loc, glo, f⟩)) : WI C (.load op al off) ⟨.i32 a :: stk, loc, glo, f⟩ Q := by
  subst hA hv
  intro μ hμ
  refine ⟨0, .ok ⟨mkAV w (rdB f (a % 4294967296 + off) n) :: stk, loc, glo, f⟩, μ, hQ, hμ, fun fuel _ k => ?_⟩
  have hlt := μ.readN_lt (a % 4294967296 + off) n
  rw [← hμ.size] at hs
  rw [← readN_eq hμ]
  simp only [execInstrK, plainStep, conc, concR, List.map_cons, AV.con, BitVec.toNat_ofNat]
  cases op <;> simp only [ldk, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hk <;> obtain ⟨rfl, rfl⟩ := hk <;>
    simp only [loadK, mkAV, AV.con]
  · rw [Mem.load32_eq_some hs]; rfl
  · rw [Mem.load64_eq_some hs]; rfl
  · have e : (μ.read8 (a % 4294967296 + off)).setWidth 32 = .ofNat 32 (μ.readN (a % 4294967296 + off) 1) := by
      apply BitVec.eq_of_toNat_eq
      simp only [Mem.read8, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
    rw [Mem.load8_eq_some hs, ← e]; rfl
  · have e : (μ.read16 (a % 4294967296 + off)).setWidth 32 = .ofNat 32 (μ.readN (a % 4294967296 + off) 2) := by
      apply BitVec.eq_of_toNat_eq
      simp only [Mem.read16, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
    rw [Mem.load16_eq_some hs, ← e]; rfl
  · have e : (μ.read8 (a % 4294967296 + off)).setWidth 64 = .ofNat 64 (μ.readN (a % 4294967296 + off) 1) := by
      apply BitVec.eq_of_toNat_eq
      simp only [Mem.read8, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
    rw [Mem.load8_eq_some hs, ← e]; rfl
  · have e : (μ.read16 (a % 4294967296 + off)).setWidth 64 = .ofNat 64 (μ.readN (a % 4294967296 + off) 2) := by
      apply BitVec.eq_of_toNat_eq
      simp only [Mem.read16, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
    rw [Mem.load16_eq_some hs, ← e]; rfl
  · have e : (μ.read32 (a % 4294967296 + off)).setWidth 64 = .ofNat 64 (μ.readN (a % 4294967296 + off) 4) := by
      apply BitVec.eq_of_toNat_eq
      simp only [Mem.read32, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
    rw [Mem.load32_eq_some hs, ← e]; rfl

theorem bytesOf_get : ∀ {vs : List Nat} {x j : Nat}, BytesOf x vs → j < vs.length → vs.getD j 0 = x / 256 ^ j % 256
  | [], _, _, _, h => by simp at h
  | v :: r, x, 0, h, _ => by simp only [List.getD_cons_zero, Nat.pow_zero, Nat.div_one]; exact h.1.symm
  | v :: r, x, j+1, h, hj => by
    rw [List.getD_cons_succ, bytesOf_get h.2 (by simpa using hj), Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]

theorem isM_write {μ : Mem} (h : IsM C μ f) {A n x : Nat} {vs : List Nat} (hs : A + n ≤ C.sz) (hl : vs.length = n)
    (hv : ∀ j, j < n → vs.getD j 0 = x / 256 ^ j % 256) : IsM C (μ.writeN A n x) (ups f A vs) := by
  refine ⟨by rw [Mem.size_writeN, h.size], h.pages, fun a => ?_⟩
  rw [Mem.byte_writeN]
  unfold ups
  rw [hl, h.size]
  by_cases c : A ≤ a ∧ a < A + n
  · rw [if_pos (by omega), if_pos c, hv _ (by omega), UInt8.toNat_ofNat']
    exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))
  · rw [if_neg (by omega), if_neg c, h.byte]

/-- stores: number of bytes, 64-bit operand -/
def stk' : StoreOp → Option (Nat × Bool)
  | .i32 => some (4, false) | .i32_8 => some (1, false) | .i32_16 => some (2, false)
  | .i64 => some (8, true) | .i64_8 => some (1, true) | .i64_16 => some (2, true) | .i64_32 => some (4, true)
  | _ => none
theorem mod_byte {x M n j : Nat} (h : ∃ q, M = 256 ^ (n + q)) (hj : j < n) : x % M / 256 ^ j % 256 = x / 256 ^ j % 256 := by
  obtain ⟨q, rfl⟩ := h
  have : 256 ^ (n + q) = 256 ^ j * (256 * 256 ^ (n + q - j - 1)) := by rw [← Nat.pow_succ', ← Nat.pow_add]; congr 1; omega
  rw [this, Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod]
theorem WI.store {op al off a n w A x} {vs : List Nat} (hk : stk' op = some (n, w)) (hA : a % 4294967296 + off = A) (hs : A + n ≤ C.sz)
    (hl : vs.length = n) (hv : BytesOf x vs) (hQ : Q (.ok ⟨stk, loc, glo, ups f A vs⟩)) :
    WI C (.store op al off) ⟨mkAV w x :: .i32 a :: stk, loc, glo, f⟩ Q := by
  subst hA
  intro μ hμ
  have hs' : a % 4294967296 + off + n ≤ μ.size := by rw [hμ.size]; exact hs
  have fin : ∀ (y : Nat), (∀ j, j < n → y / 256 ^ j % 256 = x / 256 ^ j % 256) →
      IsM C (μ.writeN (a % 4294967296 + off) n y) (ups f (a % 4294967296 + off) vs) := fun y hy =>
    isM_write hμ hs hl fun j hj => by rw [bytesOf_get hv (by omega), hy j hj]
  have go : ∀ (y : Nat), (∀ j, j < n → y / 256 ^ j % 256 = x / 256 ^ j % 256) →
      (∀ (k : Kont σ) (tr inv : FRes σ) , storeK op μ (a % 4294967296 + off) (mkAV w x).con (fun m => k (.ok ⟨stk.map AV.con, loc.map AV.con, ⟨m, glo.map AV.con, C.w⟩⟩)) tr inv =
        k (.ok ⟨stk.map AV.con, loc.map AV.con, ⟨μ.writeN (a % 4294967296 + off) n y, glo.map AV.con, C.w⟩⟩)) →
      ∃ F r μ', Q r ∧ IsM C μ' r.st.mem ∧ ∀ fuel, F ≤ fuel → ∀ k,
        execInstrK (.store op al off) (mkEnv C.m C.host fuel) (conc C ⟨mkAV w x :: .i32 a :: stk, loc, glo, f⟩ μ) k = k (concR C r μ') := fun y hy hw =>
    ⟨0, .ok ⟨stk, loc, glo, ups f (a % 4294967296 + off) vs⟩, _, hQ, fin y hy, fun fuel _ k => by
      simp only [execInstrK, plainStep, conc, List.map_cons, AV.con, BitVec.toNat_ofNat]
      exact hw k _ _⟩
  cases op <;> simp only [stk', Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hk <;> obtain ⟨rfl, rfl⟩ := hk
  · refine go (BitVec.ofNat 32 x).toNat (fun j hj => ?_) fun k tr inv => ?_
    · rw [BitVec.toNat_ofNat]; exact mod_byte ⟨0, rfl⟩ hj
    · simp only [storeK, mkAV, AV.con]; rw [Mem.store32_eq_some hs']; rfl
  · refine go (BitVec.ofNat 64 x).toNat (fun j hj => ?_) fun k tr inv => ?_
    · rw [BitVec.toNat_ofNat]; exact mod_byte ⟨0, rfl⟩ hj
    · simp only [storeK, mkAV, AV.con]; rw [Mem.store64_eq_some hs']; rfl
  · refine go ((BitVec.ofNat 32 x).setWidth 8).toNat (fun j hj => ?_) fun k tr inv => ?_
    · rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, mod_byte ⟨0, rfl⟩ hj]; exact mod_byte ⟨3, rfl⟩ hj
    · simp only [storeK, mkAV, AV.con]; rw [Mem.store8_eq_some hs']; rfl
  · refine go ((BitVec.ofNat 32 x).setWidth 16).toNat (fun j hj => ?_) fun k tr inv => ?_
    · rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, mod_byte ⟨0, rfl⟩ hj]; exact mod_byte ⟨2, rfl⟩ hj
    · simp only [storeK, mkAV, AV.con]; rw [Mem.store16_eq_some hs']; rfl
  · refine go ((BitVec.ofNat 64 x).setWidth 8).toNat (fun j hj => ?_) fun k tr inv => ?_
    · rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, mod_byte ⟨0, rfl⟩ hj]; exact mod_byte ⟨7, rfl⟩ hj
    · simp only [storeK, mkAV, AV.con]; rw [Mem.store8_eq_some hs']; rfl
  · refine go ((BitVec.ofNat 64 x).setWidth 16).toNat (fun j hj => ?_) fun k tr inv => ?_
    · rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, mod_byte ⟨0, rfl⟩ hj]; exact mod_byte ⟨6, rfl⟩ hj
    · simp only [storeK, mkAV, AV.con]; rw [Mem.store16_eq_some hs']; rfl
  · refine go ((BitVec.ofNat 64 x).setWidth 32).toNat (fun j hj => ?_) fun k tr inv => ?_
    · rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, mod_byte ⟨0, rfl⟩ hj]; exact mod_byte ⟨4, rfl⟩ hj
    · simp only [storeK, mkAV, AV.con]; rw [Mem.store32_eq_some hs']; rfl

/-! ### calls -/

def tyA : List ValType → List AV → Bool
  | [], [] => true
  | .i32 :: ts, .i32 _ :: vs => tyA ts vs
  | .i64 :: ts, .i64 _ :: vs => tyA ts vs
  | _, _ => false
theorem tyA_ok : ∀ (ts : List ValType) (vs : List AV), tyA ts vs = true →
    ∃ p, decodeTuple ts (vs.map AV.con) = some p ∧ encodeTuple ts p = vs.map AV.con
  | [], [], _ => ⟨(), rfl, rfl⟩
  | [], _ :: _, h => by simp [tyA] at h
  | .i32 :: ts, .i32 n :: vs, h => by
    obtain ⟨p, h1, h2⟩ := tyA_ok ts vs h
    exact ⟨(BitVec.ofNat 32 n, p), by simp only [List.map_cons, AV.con, decodeTuple, decodeVal, h1], by simp only [encodeTuple, encodeVal, List.map_cons, AV.con, h2]⟩
  | .i64 :: ts, .i64 n :: vs, h => by
    obtain ⟨p, h1, h2⟩ := tyA_ok ts vs h
    exact ⟨(BitVec.ofNat 64 n, p), by simp only [List.map_cons, AV.con, decodeTuple, decodeVal, h1], by simp only [encodeTuple, encodeVal, List.map_cons, AV.con, h2]⟩
  | .i32 :: _, [], h | .i64 :: _, [], h | .f32 :: _, _, h | .f64 :: _, _, h | .v128 :: _, _, h | .funcref :: _, _, h | .externref :: _, _, h
  | .i32 :: _, .i64 _ :: _, h | .i64 :: _, .i32 _ :: _, h => by simp [tyA] at h

/-- the state after a call that left with `s` -/
def callQ (C : Cx σ) (rts : List ValType) (below loc : List AV) (Q : Rs → Prop) : Rs → Prop
  | .ok s | .br 0 s | .ret s => tyA rts (s.stk.take rts.length).reverse = true ∧ tyA C.m.globalTypes s.glo = true ∧
      Q (.ok ⟨s.stk.take rts.length ++ below, loc, s.glo, s.mem⟩)
  | .br (_+1) _ => False

theorem WI.call {g} {ft : FuncType} {fn : Func} {args zs below : List AV} (hi : C.m.nImportedFuncs ≤ g) (hf : C.m.funcType g = some ft)
    (hn : C.m.funcs[g - C.m.nImportedFuncs]? = some fn) (hr : C.m.nResults fn.type = ft.results.length)
    (ha : (stk.take ft.params.length).reverse = args) (hb : stk.drop ft.params.length = below) (hz : fn.locals.map ValType.zero = zs.map AV.con)
    (h : W C fn.body ⟨[], args ++ zs, glo, f⟩ (callQ C ft.results below loc Q)) : WI C (.call g) ⟨stk, loc, glo, f⟩ Q := by
  subst ha hb
  intro μ hμ
  obtain ⟨F, r, μ', hq, hm, he⟩ := h μ hμ
  -- the callee returns `s`
  have fin : ∀ s : St, (tyA ft.results (s.stk.take ft.results.length).reverse = true ∧ tyA C.m.globalTypes s.glo = true ∧
        Q (.ok ⟨s.stk.take ft.results.length ++ stk.drop ft.params.length, loc, s.glo, s.mem⟩)) → IsM C μ' s.mem →
      finishK (C.m.nResults fn.type) (concR C r μ') = .ok (((s.stk.map AV.con).take ft.results.length).reverse) ⟨μ', s.glo.map AV.con, C.w⟩ →
      ∃ F r μ', Q r ∧ IsM C μ' r.st.mem ∧ ∀ fuel, F ≤ fuel → ∀ k,
        execInstrK (.call g) (mkEnv C.m C.host fuel) (conc C ⟨stk, loc, glo, f⟩ μ) k = k (concR C r μ') := by
    intro s ⟨t1, t2, hQ⟩ hm hfin
    refine ⟨F + 1, _, μ', hQ, hm, fun fuel hf' k => ?_⟩
    obtain ⟨g', rfl⟩ : ∃ g', fuel = g' + 1 := ⟨fuel - 1, by omega⟩
    obtain ⟨p, p1, p2⟩ := tyA_ok _ _ t1
    obtain ⟨q, q1, q2⟩ := tyA_ok _ _ t2
    have hc : invoke C.host (g'+1) C.m g ((stk.take ft.params.length).reverse.map AV.con) ⟨μ, glo.map AV.con, C.w⟩ =
        .ok (((s.stk.map AV.con).take ft.results.length).reverse) ⟨μ', s.glo.map AV.con, C.w⟩ := by
      have e := he g' (by omega) (finishK (C.m.nResults fn.type))
      rw [hfin] at e
      rw [← e]
      simp only [invoke, if_neg (Nat.not_lt.mpr hi), hn, conc, List.map_append, List.map_nil, hz, mkEnv]
    have e1 : ((s.stk.map AV.con).take ft.results.length).reverse = ((s.stk.take ft.results.length).reverse).map AV.con := by
      rw [List.map_reverse, List.map_take]
    have e2 : (((stk.map AV.con).take ft.params.length).reverse) = ((stk.take ft.params.length).reverse).map AV.con := by
      rw [List.map_reverse, List.map_take]
    simp only [execInstrK, plainStep, conc, mkEnv, hf, callFn, if_neg (Nat.not_lt.mpr hi), e2, hc, e1, callRetK, p1, q1, p2, q2]
    simp only [concR, conc, List.map_append, List.map_reverse, List.reverse_reverse, List.map_take, List.map_drop]
  cases r with
  | ok s => exact fin s hq hm (by rw [hr]; rfl)
  | ret s => exact fin s hq hm (by rw [hr]; rfl)
  | br l s => cases l with
    | zero => exact fin s hq hm (by rw [hr]; rfl)
    | succ l => exact hq.elim

/-- a call through the function table of the module, at an entry that is known -/
theorem WI.callInd {ty g a} {ft : FuncType} (h1 : C.m.types[ty]? = some ft) (h2 : C.m.staticTable = true)
    (h3 : tableLookupImpl C.m.elems (a % 4294967296) = some g) (h4 : C.m.funcType g = some ft) (hh : C.host.indirect = none)
    (h : WI C (.call g) ⟨stk, loc, glo, f⟩ Q) : WI C (.callIndirect ty 0) ⟨.i32 a :: stk, loc, glo, f⟩ Q := by
  intro μ hμ
  obtain ⟨F, r, μ', hq, hm, he⟩ := h μ hμ
  refine ⟨F, r, μ', hq, hm, fun fuel hf k => ?_⟩
  rw [← he fuel hf k]
  simp only [execInstrK, plainStep, conc, List.map_cons, AV.con, mkEnv, h1, h4, callIndirectFn, hh, h2, tableLookup_eq, BitVec.toNat_ofNat, Nat.reducePow, h3,
    ne_eq, not_true_eq_false, Bool.true_eq_false, or_self, if_false, if_true]

/-! ### from the run to the statement -/

/-- arguments as numbers; `P k` is the address of region `k` -/
def argsA (P : Nat → Nat) : List PK → List (BitVec 64) → Nat → List AV
  | .sc w sg :: r, x :: xs, k =>
    (if w ≤ 32 then .i32 (if sg = true ∧ w < 32 then ((x.setWidth w).signExtend 32).toNat else x.toNat) else .i64 x.toNat) :: argsA P r xs k
  | .reg :: r, xs, k => .i32 (P k) :: argsA P r xs (k+1)
  | _, _, _ => []
/-- the globals: constants, and the unknown `G i` where nothing is assumed -/
def gloA (G : Nat → Nat) (keep : List Nat) : Nat → List Global → List AV
  | _, [] => []
  | i, g :: r => (match g.init with
      | .cons (.i32Const x) .nil => .i32 (bif freeG keep i g then G i else x.toNat)
      | .cons (.i64Const x) .nil => .i64 (bif freeG keep i g then G i else x.toNat)
      | _ => .i32 0) :: gloA G keep (i+1) r
def retA : Option Nat → List AV → Option (BitVec 64)
  | none, [] => some 0
  | some w, [.i32 v] => if w ≤ 32 then some (.ofNat 64 (v % 2 ^ w)) else none
  | some 64, [.i64 v] => some (.ofNat 64 v)
  | _, _ => none
/-- `n` bytes from `p` on -/
def outL (f : Nat → Nat) (p n : Nat) : Bs := (List.range n).map fun i => BitVec.ofNat 8 (f (p + i))
/-- the regions afterwards -/
def outR (f : Nat → Nat) (P : Nat → Nat) : List Bs → Nat → List Bs
  | [], _ => []
  | r :: rs, k => outL f (P k) r.length :: outR f P rs (k+1)

/-- what is known of the start: sizes, places and contents of the regions -/
structure Start (hb sz : Nat) (rs : List Bs) (P f0 : Nat → Nat) : Prop where
  low : hb ≤ sz
  top : sz ≤ 4294967296
  reg : ∀ k, k < rs.length → hb ≤ P k ∧ P k + (rs.getD k []).length ≤ sz ∧ P k < 4294967296
  apart : ∀ j k, j < rs.length → k < rs.length → j ≠ k → P j + (rs.getD j []).length ≤ P k ∨ P k + (rs.getD k []).length ≤ P j
  bytes : ∀ k i, k < rs.length → i < (rs.getD k []).length → f0 (P k + i) = ((rs.getD k []).getD i 0).toNat
  lt : ∀ a, f0 a < 256

/-- the obligation at a return -/
def FinP (own : List (Nat × Nat)) (ret : Option Nat) (nr : Nat) (post : List (BitVec 64) → List Bs → BitVec 64 → List Bs → Bool)
    (xs : List (BitVec 64)) (rs : List Bs) (P f0 : Nat → Nat) (g0 : List AV) (s : St) : Prop :=
  s.glo = g0 ∧ (∀ a, (∀ k, k < rs.length → a < P k ∨ P k + (rs.getD k []).length ≤ a) → (∀ r ∈ own, a < r.1 ∨ r.2 ≤ a) → s.mem a = f0 a) ∧
    ∃ r, retA ret (s.stk.take nr).reverse = some r ∧ post xs rs r (outR s.mem P rs 0) = true
def finQ (own : List (Nat × Nat)) (ret : Option Nat) (nr : Nat) (post : List (BitVec 64) → List Bs → BitVec 64 → List Bs → Bool)
    (xs : List (BitVec 64)) (rs : List Bs) (P f0 : Nat → Nat) (g0 : List AV) : Rs → Prop
  | .ok s | .br 0 s | .ret s => FinP own ret nr post xs rs P f0 g0 s
  | .br (_+1) _ => False

theorem length_outL (f p n) : (outL f p n).length = n := by simp only [outL, List.length_map, List.length_range]
theorem getD_outL {f p n i} (h : i < n) : (outL f p n).getD i 0 = BitVec.ofNat 8 (f (p + i)) := by
  rw [List.getD_eq_getElem?_getD, outL, List.getElem?_map, List.getElem?_range h]; rfl
theorem outR_get (f P) : ∀ (rs : List Bs) (k j : Nat), (outR f P rs k)[j]? = (rs[j]?).map fun r => outL f (P (k + j)) r.length
  | [], _, _ => rfl
  | r :: rs, k, 0 => rfl
  | r :: rs, k, j+1 => by
    show (outR f P rs (k+1))[j]? = _
    rw [outR_get f P rs (k+1) j, List.getElem?_cons_succ, show k + 1 + j = k + (j+1) by omega]
theorem length_outR (f P) : ∀ (rs : List Bs) (k : Nat), (outR f P rs k).length = rs.length
  | [], _ => rfl
  | r :: rs, k => by simp only [outR, List.length_cons, length_outR f P rs (k+1)]

theorem args_ok (ps : List (BitVec 32)) : ∀ (pk : List PK) (xs : List (BitVec 64)) (ps' : List (BitVec 32)) (k : Nat), Typed pk xs → ps'.length = nReg pk →
    (∀ j, ps'.getD j 0 = ps.getD (k + j) 0) → (argsA (fun k => (ps.getD k 0).toNat) pk xs k).map AV.con = callArgs pk xs ps'
  | [], xs, ps', k, _, _, _ => by cases xs <;> rfl
  | .reg :: r, xs, [], k, _, h, _ => by simp [nReg] at h
  | .reg :: r, xs, p :: ps', k, ht, hn, hp => by
    have ih := args_ok ps r xs ps' (k+1) (by simpa [Typed] using ht) (by simpa [nReg] using hn) (fun j => by
      have := hp (j+1); rw [show k + 1 + j = k + (j+1) by omega, ← this]; rfl)
    have h0 : p = ps.getD k 0 := by have := hp 0; simpa using this
    simp only [argsA, List.map_cons, ih, callArgs, AV.con, ← h0, ofNat_self]
  | .sc w sg :: r, [], ps', k, ht, _, _ => by simp [Typed] at ht
  | .sc w sg :: r, x :: xs, ps', k, ht, hn, hp => by
    have ih := args_ok ps r xs ps' k ht.2 (by simpa [nReg] using hn) hp
    simp only [argsA, List.map_cons, ih, callArgs]
    congr 1
    by_cases hw : w ≤ 32
    · rw [if_pos hw, if_pos hw]
      simp only [AV.con]
      by_cases hs : sg = true ∧ w < 32
      · rw [if_pos hs, if_pos hs, ofNat_self]
      · rw [if_neg hs, if_neg hs]
        exact congrArg Value.i32 (BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_ofNat, BitVec.toNat_setWidth]))
    · rw [if_neg hw, if_neg hw]; exact congrArg Value.i64 (ofNat_self _)

theorem gloA_ok (keep : List Nat) (G : Nat → Nat) : ∀ (l : List Global) (i : Nat) (vs : List Value),
    (l.all fun g => match g.init with
      | .cons (.i32Const _) .nil => true
      | .cons (.i64Const _) .nil => true
      | _ => false) = true → GloOk keep i l vs → (∀ j, G (i + j) = gnat vs j) → (gloA G keep i l).map AV.con = vs
  | [], _, [], _, _, _ => rfl
  | [], _, _ :: _, _, h, _ => h.elim
  | _ :: _, _, [], _, h, _ => h.elim
  | g :: r, i, w :: vs, h, hg, hv => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    have ih := gloA_ok keep G r (i+1) vs h.2 hg.2 fun j => by
      rw [show i + 1 + j = i + (j + 1) by omega, hv (j+1)]; simp only [gnat, List.getElem?_cons_succ]
    have h0 := hv 0
    simp only [Nat.add_zero, gnat, List.getElem?_cons_zero] at h0
    have g1 := hg.1
    have hk := h.1
    simp only [gloA, List.map_cons, ih]
    congr 1
    split at hk
    · rename_i x hx
      simp only [hx, constExpr] at g1 ⊢
      cases hf : freeG keep i g
      · rw [hf, if_neg (by decide)] at g1; subst g1
        simp only [AV.con, cond_false, ofNat_self]
      · rw [hf, if_pos rfl] at g1
        cases w <;> simp only [sameKind, reduceCtorEq] at g1
        simp only [AV.con, cond_true, h0, ofNat_self]
    · rename_i x hx
      simp only [hx, constExpr] at g1 ⊢
      cases hf : freeG keep i g
      · rw [hf, if_neg (by decide)] at g1; subst g1
        simp only [AV.con, cond_false, ofNat_self]
      · rw [hf, if_pos rfl] at g1
        cases w <;> simp only [sameKind, reduceCtorEq] at g1
        simp only [AV.con, cond_true, h0, ofNat_self]
    · cases hk

theorem retA_ok {ret : Option Nat} {l : List AV} {r : BitVec 64} (h : retA ret l = some r) : retVal ret (l.map AV.con) = some r := by
  unfold retA at h
  split at h
  · exact h
  · rename_i w v
    simp only [List.map_cons, List.map_nil, AV.con, retVal]
    by_cases hw : w ≤ 32
    · rw [if_pos hw] at h ⊢
      rw [← h]; congr 1
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      have : v % 2 ^ 32 % 2 ^ w = v % 2 ^ w := Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hw)
      rw [this]
    · rw [if_neg hw] at h; cases h
  · exact h
  · cases h

/-- one run described by `W`, for all places of the regions and all contents of the rest of the memory, gives the contract for the input -/
theorem res_of_W {m : Module} {f hb : Nat} {A : Assume} {own : List (Nat × Nat)} {pk : List PK} {ret : Option Nat}
    {post : List (BitVec 64) → List Bs → BitVec 64 → List Bs → Bool} (xs : List (BitVec 64)) (rs : List Bs) (fn : Func) (zs : List AV) (nr : Nat)
    (hglo : gloChk m = true) (hreg : nReg pk = rs.length) (hty : Typed pk xs)
    (hi : m.nImportedFuncs ≤ f) (hf : m.funcs[f - m.nImportedFuncs]? = some fn) (hr : m.nResults fn.type = nr)
    (hz : fn.locals.map ValType.zero = zs.map AV.con) (hdat : (m.datas.all fun d => d.bytes.all fun x => Nat.blt x 256) = true)
    (h : ∀ (σ : Type) (host : Host σ) (w : World σ) (sz mp : Nat) (P f0 G : Nat → Nat), Start hb sz rs P f0 → host.indirect = none →
      (∀ a b, romB (romA A m) a = some b → f0 a = b) →
      W ⟨m, host, w, sz, mp⟩ fn.body ⟨[], argsA P pk xs 0 ++ zs, gloA G A.glo 0 m.globals, f0⟩
        (finQ own ret nr post xs rs P f0 (gloA G A.glo 0 m.globals))) :
    Res m f hb A own pk ret post xs rs := by
  intro σ host st ps hind R Pl
  let P : Nat → Nat := fun k => (ps.getD k 0).toNat
  let f0 : Nat → Nat := fun a => (st.mem.byte a).toNat
  let G : Nat → Nat := gnat st.globals
  let C : Cx σ := ⟨m, host, st.world, st.mem.size, st.mem.maxPages⟩
  have eg : (gloA G A.glo 0 m.globals).map AV.con = st.globals := gloA_ok A.glo G m.globals 0 st.globals hglo R.globals fun j => by rw [Nat.zero_add]
  have ea : (argsA P pk xs 0).map AV.con = callArgs pk xs ps := args_ok ps pk xs ps 0 hty (by rw [Pl.len, hreg]) fun j => by rw [Nat.zero_add]
  have start : Start hb st.mem.size rs P f0 := by
    refine ⟨R.low, R.size, fun k hk => ⟨Pl.low k hk, Pl.fit k hk, BitVec.isLt _⟩, Pl.apart, fun k i hk hi => ?_, fun a => UInt8.toNat_lt _⟩
    rw [← Pl.bytes k i hk hi]; rfl
  have M0 : IsM C st.mem f0 := ⟨rfl, rfl, fun _ => rfl⟩
  have rom : ∀ a b, romB (romA A m) a = some b → f0 a = b := fun a b h => by
    cases hA : A.dat with
    | false => simp [romA, hA, romB] at h
    | true =>
      simp only [romA, hA, cond_true] at h
      exact romB_ok hA R m.datas (fun d h => h) hdat a b h
  obtain ⟨F, r, μ, hq, hm, he⟩ := h σ host st.world st.mem.size st.mem.maxPages P f0 G start hind rom st.mem M0
  have fin : ∀ s : St, FinP own ret nr post xs rs P f0 (gloA G A.glo 0 m.globals) s → IsM C μ s.mem →
      finishK nr (concR C r μ) = .ok (((s.stk.map AV.con).take nr).reverse) ⟨μ, s.glo.map AV.con, st.world⟩ →
      ∃ (F : Nat) (vs : List Value) (st' : Store σ) (r : BitVec 64) (rs' : List Bs),
        (∀ fuel, F ≤ fuel → invoke host fuel m f (callArgs pk xs ps) st = .ok vs st') ∧
        retVal ret vs = some r ∧ post xs rs r rs' = true ∧
        Placed hb st'.mem ps rs' ∧ rs'.map List.length = rs.map List.length ∧
        st'.globals = st.globals ∧ st'.world = st.world ∧
        st'.mem.size = st.mem.size ∧ st'.mem.maxPages = st.mem.maxPages ∧
        (∀ a, (∀ k, k < rs.length → a < (ps.getD k 0).toNat ∨ (ps.getD k 0).toNat + (rs.getD k []).length ≤ a) →
          (∀ r ∈ own, a < r.1 ∨ r.2 ≤ a) → st'.mem.byte a = st.mem.byte a) := by
    intro s ⟨e1, e2, v, e3, e4⟩ hm hfin
    have hget : ∀ k, k < rs.length → (outR s.mem P rs 0).getD k [] = outL s.mem (P k) (rs.getD k []).length := fun k hk => by
      rw [List.getD_eq_getElem?_getD, outR_get, List.getD_eq_getElem?_getD (l := rs), List.getElem?_eq_getElem hk, Nat.zero_add]; rfl
    refine ⟨F + 1, _, ⟨μ, st.globals, st.world⟩, v, outR s.mem P rs 0, fun fuel hfu => ?_, retA_ok e3, e4, ?_, ?_, rfl, rfl, hm.size, hm.pages, fun a h1 h2 => ?_⟩
    · obtain ⟨g', rfl⟩ : ∃ g', fuel = g' + 1 := ⟨fuel - 1, by omega⟩
      have e := he g' (by omega) (finishK nr)
      rw [hfin, e1, eg] at e
      have e5 : ((s.stk.map AV.con).take nr).reverse = ((s.stk.take nr).reverse).map AV.con := by rw [List.map_reverse, List.map_take]
      rw [e5] at e
      rw [← e]
      simp only [invoke, if_neg (Nat.not_lt.mpr hi), hf, conc, List.map_append, List.map_nil, hz, mkEnv, hr, ea, eg]
    · refine ⟨by rw [length_outR]; exact Pl.len, fun k hk => ?_, fun k hk => ?_, fun k i hk hi => ?_, fun j k hj hk hne => ?_⟩
      · rw [length_outR] at hk; exact Pl.low k hk
      · rw [length_outR] at hk; rw [hget k hk, length_outL]
        show _ ≤ μ.size
        rw [hm.size]; exact Pl.fit k hk
      · rw [length_outR] at hk; rw [hget k hk, length_outL] at hi; rw [hget k hk, getD_outL hi, ← hm.byte]
        exact (ofNat_self _).symm
      · rw [length_outR] at hj hk; rw [hget j hj, hget k hk, length_outL, length_outL]; exact Pl.apart j k hj hk hne
    · refine List.ext_getElem? fun k => ?_
      rw [List.getElem?_map, List.getElem?_map, outR_get]
      cases rs[k]? with
      | none => rfl
      | some r => simp only [Option.map_some, length_outL]
    · have := e2 a h1 h2
      rw [← hm.byte] at this
      exact UInt8.toNat_inj.mp this
  cases r with
  | ok s => exact fin s hq hm rfl
  | ret s => exact fin s hq hm rfl
  | br l s => cases l with
    | zero => exact fin s hq hm rfl
    | succ l => exact hq.elim

end Wasm2Lean.Contract.Lp
