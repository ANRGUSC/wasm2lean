/-
  Wasm2Lean.Contract.Sound3 — soundness for instruction sequences, loops and calls.
-/
import Wasm2Lean.Contract.Sound2
set_option linter.unusedVariables false
namespace Wasm2Lean.Contract
open T
variable {σ α : Type} {ρ : Nat → Nat} {C : Cfg} {m0 : Mem} {w : World σ}

theorem Good.stkTake {s : S} {m : Mem} (G : Good ρ C m0 s m) (n : Nat) (below : List SV) (hb : Ok ρ below) :
    Good ρ C m0 ⟨s.stk.take n ++ below, s.loc, s.glo, s.mem, s.dec⟩ m := ⟨(G.stk.take n).app hb, G.loc, G.glo, G.mem⟩
theorem cfg_take {s : S} {m : Mem} (n : Nat) (below : List SV) :
    cfg ρ w ⟨s.stk.take n ++ below, s.loc, s.glo, s.mem, s.dec⟩ m = ⟨(con ρ s.stk).take n ++ con ρ below, con ρ s.loc, ⟨m, con ρ s.glo, w⟩⟩ := by
  simp only [cfg, con_app, con_take]

theorem blockS_ok {Φ : FRes σ → α → Prop} {K : SR → Tree α} {k : Res σ → FRes σ} (hK : KR ρ C m0 w Φ K k)
    (n : Nat) {below : List SV} (hb : Ok ρ below) : KR ρ C m0 w Φ (blockS n below K) (blockK n (con ρ below) k) := by
  intro r r' h
  cases h with
  | ok G => have := hK _ _ (.ok (G.stkTake n below hb)); rw [cfg_take] at this; exact this
  | @br l s m G =>
    cases l with
    | zero => have := hK _ _ (.ok (G.stkTake n below hb)); rw [cfg_take] at this; exact this
    | succ l => exact hK _ _ (.br G)
  | ret G => exact hK _ _ (.ret G)

/-- `body` follows `ibody` whatever comes next -/
def BR (ρ : Nat → Nat) (C : Cfg) (m0 : Mem) (w : World σ) (body : S → (SR → Tree α) → Tree α) (ibody : Config σ → (Res σ → FRes σ) → FRes σ) : Prop :=
  ∀ (Φ : FRes σ → α → Prop) K k, KR ρ C m0 w Φ K k → ∀ s m, Good ρ C m0 s m → Sat ρ (body s K) (Φ (ibody (cfg ρ w s m) k))

theorem loopS_ok {body : S → (SR → Tree α) → Tree α} {ibody : Config σ → (Res σ → FRes σ) → FRes σ} (hB : BR ρ C m0 w body ibody)
    {Φ : FRes σ → α → Prop} {K : SR → Tree α} {k : Res σ → FRes σ} (hK : KR ρ C m0 w Φ K k)
    (np nr : Nat) {below : List SV} (hb : Ok ρ below) : ∀ F s m, Good ρ C m0 s m →
      Sat ρ (loopS body np nr below K F s) (Φ (loopK ibody np nr (con ρ below) k F (cfg ρ w s m)))
  | 0, _, _, _ => trivial
  | F+1, s, m, G => by
    refine hB Φ _ _ ?_ s m G
    intro r r' h
    cases h with
    | ok G => have := hK _ _ (.ok (G.stkTake nr below hb)); rw [cfg_take] at this; exact this
    | @br l s m G =>
      cases l with
      | zero =>
        have := loopS_ok hB hK np nr hb F ⟨s.stk.take np, s.loc, s.glo, s.mem, s.dec⟩ m ⟨G.stk.take np, G.loc, G.glo, G.mem⟩
        simp only [cfg, con_take] at this; exact this
      | succ l => exact hK _ _ (.br G)
    | ret G => exact hK _ _ (.ret G)

mutual
  theorem sx_ok (P : Place ρ C.L m0) {call : Nat → List SV → List SV → Tr → Dec → CK α → Tree α} {env : Env σ} {F : Nat}
      (E : EnvOk C env F) (hc : CR ρ C m0 w call env.call) : ∀ (is : Instrs),
      BR ρ C m0 w (sx is C F call) (execK is env)
    | .nil => fun Φ K k hK s m G => hK _ _ (.ok G)
    | .cons i is => fun Φ K k hK s m G => by
      refine sxI_ok P E hc i Φ _ _ ?_ s m G
      intro r r' h
      cases h with
      | ok G => exact sx_ok P E hc is Φ K k hK _ _ G
      | br G => exact hK _ _ (.br G)
      | ret G => exact hK _ _ (.ret G)

  theorem sxI_ok (P : Place ρ C.L m0) {call : Nat → List SV → List SV → Tr → Dec → CK α → Tree α} {env : Env σ} {F : Nat}
      (E : EnvOk C env F) (hc : CR ρ C m0 w call env.call) : ∀ (i : Instr),
      BR ρ C m0 w (sxI i C F call) (execInstrK i env)
    | .block bt body => fun Φ K k hK s m G => by
      obtain ⟨stk, loc, glo, t, dec⟩ := s
      have := sx_ok P E hc body Φ _ _ (blockS_ok hK (C.m.blockResults bt) (G.stk.drop (C.m.blockParams bt)))
        ⟨stk.take (C.m.blockParams bt), loc, glo, t, dec⟩ m ⟨G.stk.take _, G.loc, G.glo, G.mem⟩
      simp only [cfg, con_take, con_drop] at this
      simp only [sxI, execInstrK, cfg, E.m]; exact this
    | .loop bt body => fun Φ K k hK s m G => by
      obtain ⟨stk, loc, glo, t, dec⟩ := s
      have := loopS_ok (sx_ok P E hc body) hK (C.m.blockParams bt) (C.m.blockResults bt) (G.stk.drop (C.m.blockParams bt)) F
        ⟨stk.take (C.m.blockParams bt), loc, glo, t, dec⟩ m ⟨G.stk.take _, G.loc, G.glo, G.mem⟩
      simp only [cfg, con_take, con_drop] at this
      simp only [sxI, execInstrK, cfg, E.m, E.F]; exact this
    | .ite bt thn els => fun Φ K k hK s m G => by
      obtain ⟨stk, loc, glo, t, dec⟩ := s
      rcases stk with _ | ⟨(q | q | q | q), stk⟩ <;> try trivial
      have hq : ev ρ q < 2 ^ 32 := G.stk.hd
      have hs := G.stk.tl
      simp only [sxI, execInstrK, cfg, E.m, con, List.map_cons, SV.con, isZero_con hq]
      refine branch_ok (fun h d => ?_) (fun h d => ?_)
      · rw [decide_eq_false h, Bool.cond_false]
        have := sx_ok P E hc thn Φ _ _ (blockS_ok hK (C.m.blockResults bt) (hs.drop (C.m.blockParams bt)))
          ⟨stk.take (C.m.blockParams bt), loc, glo, t, d⟩ m ⟨hs.take _, G.loc, G.glo, G.mem⟩
        simp only [cfg, con_take, con_drop] at this; exact this
      · rw [decide_eq_true h, Bool.cond_true]
        have := sx_ok P E hc els Φ _ _ (blockS_ok hK (C.m.blockResults bt) (hs.drop (C.m.blockParams bt)))
          ⟨stk.take (C.m.blockParams bt), loc, glo, t, d⟩ m ⟨hs.take _, G.loc, G.glo, G.mem⟩
        simp only [cfg, con_take, con_drop] at this; exact this
    | .unreachable => fun Φ K k hK s m G => splain_ok P E hc hK (.unreachable) s m G
    | .nop => fun Φ K k hK s m G => splain_ok P E hc hK (.nop) s m G
    | .br x1 => fun Φ K k hK s m G => splain_ok P E hc hK (.br x1) s m G
    | .brIf x1 => fun Φ K k hK s m G => splain_ok P E hc hK (.brIf x1) s m G
    | .brTable x1 x2 => fun Φ K k hK s m G => splain_ok P E hc hK (.brTable x1 x2) s m G
    | .ret => fun Φ K k hK s m G => splain_ok P E hc hK (.ret) s m G
    | .call x1 => fun Φ K k hK s m G => splain_ok P E hc hK (.call x1) s m G
    | .callIndirect x1 x2 => fun Φ K k hK s m G => splain_ok P E hc hK (.callIndirect x1 x2) s m G
    | .drop => fun Φ K k hK s m G => splain_ok P E hc hK (.drop) s m G
    | .select x1 => fun Φ K k hK s m G => splain_ok P E hc hK (.select x1) s m G
    | .localGet x1 => fun Φ K k hK s m G => splain_ok P E hc hK (.localGet x1) s m G
    | .localSet x1 => fun Φ K k hK s m G => splain_ok P E hc hK (.localSet x1) s m G
    | .localTee x1 => fun Φ K k hK s m G => splain_ok P E hc hK (.localTee x1) s m G
    | .globalGet x1 => fun Φ K k hK s m G => splain_ok P E hc hK (.globalGet x1) s m G
    | .globalSet x1 => fun Φ K k hK s m G => splain_ok P E hc hK (.globalSet x1) s m G
    | .load x1 x2 x3 => fun Φ K k hK s m G => splain_ok P E hc hK (.load x1 x2 x3) s m G
    | .store x1 x2 x3 => fun Φ K k hK s m G => splain_ok P E hc hK (.store x1 x2 x3) s m G
    | .memorySize => fun Φ K k hK s m G => splain_ok P E hc hK (.memorySize) s m G
    | .memoryGrow => fun Φ K k hK s m G => splain_ok P E hc hK (.memoryGrow) s m G
    | .memoryCopy => fun Φ K k hK s m G => splain_ok P E hc hK (.memoryCopy) s m G
    | .memoryFill => fun Φ K k hK s m G => splain_ok P E hc hK (.memoryFill) s m G
    | .i32Const x1 => fun Φ K k hK s m G => splain_ok P E hc hK (.i32Const x1) s m G
    | .i64Const x1 => fun Φ K k hK s m G => splain_ok P E hc hK (.i64Const x1) s m G
    | .f32Const x1 => fun Φ K k hK s m G => splain_ok P E hc hK (.f32Const x1) s m G
    | .f64Const x1 => fun Φ K k hK s m G => splain_ok P E hc hK (.f64Const x1) s m G
    | .iunop x1 x2 => fun Φ K k hK s m G => splain_ok P E hc hK (.iunop x1 x2) s m G
    | .ibinop x1 x2 => fun Φ K k hK s m G => splain_ok P E hc hK (.ibinop x1 x2) s m G
    | .ieqz x1 => fun Φ K k hK s m G => splain_ok P E hc hK (.ieqz x1) s m G
    | .irelop x1 x2 => fun Φ K k hK s m G => splain_ok P E hc hK (.irelop x1 x2) s m G
    | .cvt x1 => fun Φ K k hK s m G => splain_ok P E hc hK (.cvt x1) s m G
    | .fnum x1 => fun Φ K k hK s m G => splain_ok P E hc hK (.fnum x1) s m G
    | .other x1 x2 x3 => fun Φ K k hK s m G => splain_ok P E hc hK (.other x1 x2 x3) s m G
end

theorem sfin_ok {Φ : FRes σ → α → Prop} {K : CK α} (n : Nat)
    (hK : ∀ rs glo' mem' dec' m', Ok ρ rs → Ok ρ glo' → MRel ρ C.L m0 mem' m' →
      Sat ρ (K rs glo' mem' dec') (Φ (.ok (con ρ rs) ⟨m', con ρ glo', w⟩))) :
    KR ρ C m0 w Φ (sfin n K) (finishK n) := by
  have key : ∀ s m, Good ρ C m0 s m → Sat ρ (K ((s.stk.take n).reverse) s.glo s.mem s.dec)
      (Φ (.ok (((cfg ρ w s m).stack.take n).reverse) (cfg ρ w s m).store)) := by
    intro s m G
    have := hK ((s.stk.take n).reverse) s.glo s.mem s.dec m (G.stk.take n).rev G.glo G.mem
    simp only [con_rev, con_take] at this; exact this
  intro r r' h
  cases h with
  | ok G => exact key _ _ G
  | @br l s m G =>
    cases l with
    | zero => exact key _ _ G
    | succ l => trivial
  | ret G => exact key _ _ G

/-- **The symbolic executor describes `invoke`.** -/
theorem sinv_ok (P : Place ρ C.L m0) {host : Host σ} (hi : host.indirect = none) : ∀ F,
    CR (α := α) ρ C m0 w (sinv C F) (invoke host F C.m)
  | 0 => fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial
  | F+1 => by
    intro f args glo t dec m Φ K h1 h2 h3 hK
    simp only [sinv, invoke]
    cases hf : Nat.blt f C.m.nImportedFuncs
    · have hf' : ¬ f < C.m.nImportedFuncs := fun h => by
        have : Nat.blt f C.m.nImportedFuncs = true := Nat.ble_eq_true_of_le h
        rw [hf] at this; cases this
      rw [if_neg hf', Bool.cond_false]
      show Sat ρ (match C.m.funcs[f - C.m.nImportedFuncs]? with | some fn => _ | none => _) _
      cases C.m.funcs[f - C.m.nImportedFuncs]? with
      | none => trivial
      | some fn =>
        simp only []
        cases hz : svZeros fn.locals with
        | none => trivial
        | some zs =>
          obtain ⟨e, o⟩ := svZeros_ok (ρ := ρ) hz
          have := sx_ok (α := α) (w := w) P (env := ⟨C.m, invoke host F C.m, host, F⟩) (F := F) ⟨rfl, rfl, hi⟩ (sinv_ok P hi F) fn.body Φ _ _
            (sfin_ok (C.m.nResults fn.type) hK) ⟨[], args ++ zs, glo, t, dec⟩ m ⟨.nil, h1.app o, h2, h3⟩
          simp only [cfg, con_app, ← e] at this
          exact this
    · trivial

end Wasm2Lean.Contract
