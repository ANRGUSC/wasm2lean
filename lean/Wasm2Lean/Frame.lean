/-
  Wasm2Lean.Frame — frame contracts by a verified static analysis.

  A *permission* says which state-changing instructions a piece of code may contain:
  memory writes, `memory.grow`, `global.set i`, calls to given functions, indirect
  calls.  A *policy* attaches to a permission a reflexive, transitive relation `R` on
  stores that every permitted instruction preserves.  The main theorem (`execK_sat`)
  is proved once against the reference interpreter:

      code within the permission, callees within the policy  ⟹
      every outcome of the code is `R`-related to the store it started from.

  `Frame.sound` lifts this to whole modules: given an effect for every function such
  that every body is within the permission of its effect (a syntactic check, decided
  by kernel evaluation per function), every invocation at every fuel satisfies the
  frame relation of its effect.  The lifter emits the effects and the checks; nothing
  here is trusted.
-/
import Wasm2Lean.Semantics
import Wasm2Lean.MemLemmas
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace Wasm2Lean
variable {σ : Type}

namespace Frame

/-! ### permissions and the syntactic check -/

structure Perm where
  /-- `store`, `memory.copy`, `memory.fill`, the vector stores -/
  wr : Bool
  /-- `memory.grow` -/
  gr : Bool
  /-- `global.set i` -/
  gs : Nat → Bool
  /-- `call f` -/
  call : Nat → Bool
  /-- `call_indirect` -/
  ind : Bool

def okPlain (p : Perm) : Instr → Bool
  | .store _ _ _ => p.wr
  | .memoryCopy => p.wr
  | .memoryFill => p.wr
  | .memoryGrow => p.gr
  | .globalSet i => p.gs i
  | .call f => p.call f
  | .callIndirect _ _ => p.ind
  | .other opc sub imms =>
    match VOp.ofOther opc sub imms with
    | some o => p.wr || !o.writes
    | none => true
  | _ => true

mutual
  def okInstrs (p : Perm) : Instrs → Bool
    | .nil => true
    | .cons i is => okInstr p i && okInstrs p is
  def okInstr (p : Perm) : Instr → Bool
    | .block _ body => okInstrs p body
    | .loop _ body => okInstrs p body
    | .ite _ thn els => okInstrs p thn && okInstrs p els
    | i => okPlain p i
end

/-! ### what a policy promises -/

/-- the outcome of an invocation is related to the store `s`.  A trap and an exit carry
    the store they stopped in, and the relation holds of that store as it does of the store
    of a return: a frame contract is not a statement about successful returns only. -/
def FSat (R : Store σ → Store σ → Prop) (s : Store σ) : FRes σ → Prop
  | .ok _ st => R s st
  | .trap st => R s st
  | .exit _ st => R s st
  | _ => True

/-- the outcome of an instruction sequence is related to the store `s` -/
def RSat (R : Store σ → Store σ → Prop) (s : Store σ) : Res σ → Prop
  | .ok c => R s c.store
  | .br _ c => R s c.store
  | .ret c => R s c.store
  | .trap st => R s st
  | .exit _ st => R s st
  | _ => True

/-- a continuation that maps related outcomes to related outcomes -/
def KOK (R : Store σ → Store σ → Prop) (s : Store σ) (k : Kont σ) : Prop := ∀ r, RSat R s r → FSat R s (k r)

structure Policy (σ : Type) (p : Perm) where
  R : Store σ → Store σ → Prop
  refl : ∀ s, R s s
  trans : ∀ a b c, R a b → R b c → R a c
  h_wr : p.wr = true → ∀ (s : Store σ) (m' : Mem), m'.size = s.mem.size → m'.maxPages = s.mem.maxPages →
    R s ⟨m', s.globals, s.world⟩
  h_gr : p.gr = true → ∀ (s : Store σ) (n : Nat), R s ⟨s.mem.grown n, s.globals, s.world⟩
  h_gs : ∀ i, p.gs i = true → ∀ (s : Store σ) (v : Value), R s ⟨s.mem, s.globals.set i v, s.world⟩

/-- the callees reachable under the permission keep the policy -/
structure EnvOK {p : Perm} (P : Policy σ p) (env : Env σ) : Prop where
  call : ∀ f, p.call f = true → ∀ args st, FSat P.R st (callFn env f args st)
  ind : p.ind = true → ∀ tb ft i args st, FSat P.R st (callIndirectFn env tb ft i args st)

/-! ### eliminators for the combinators of the semantics -/

theorem cond_elim {α : Type} (Q : α → Prop) (b : Bool) (x y : α) (hx : Q x) (hy : Q y) :
    Q (bif b then x else y) := by cases b <;> assumption

theorem optK_elim {α β : Type} (Q : α → Prop) (o : Option β) (f : β → α) (d : α)
    (hf : ∀ v, o = some v → Q (f v)) (hd : Q d) : Q (optK o f d) := by
  cases o with
  | none => exact hd
  | some v => exact hf v rfl

theorem brTableK_elim {α : Type} (Q : α → Prop) (i : BitVec 32) (d : Nat) (f : Nat → α) (h : ∀ l, Q (f l)) :
    ∀ (ls : List Nat) (j : Nat), Q (brTableK i d f ls j)
  | [], _ => h d
  | l :: ls, j => by
    simp only [brTableK]
    exact cond_elim Q _ _ _ (h l) (brTableK_elim Q i d f h ls (j + 1))

theorem i32binopK_elim {α : Type} (Q : α → Prop) (op : IBinOp) (a b : BitVec 32) (ok : BitVec 32 → α) (trap : α)
    (hok : ∀ r, Q (ok r)) (ht : Q trap) : Q (I32.binopK op a b ok trap) := by
  cases op <;> simp only [I32.binopK] <;>
    first
      | exact hok _
      | exact cond_elim Q _ _ _ ht (hok _)
      | exact cond_elim Q _ _ _ ht (cond_elim Q _ _ _ ht (hok _))

theorem i64binopK_elim {α : Type} (Q : α → Prop) (op : IBinOp) (a b : BitVec 64) (ok : BitVec 64 → α) (trap : α)
    (hok : ∀ r, Q (ok r)) (ht : Q trap) : Q (I64.binopK op a b ok trap) := by
  cases op <;> simp only [I64.binopK] <;>
    first
      | exact hok _
      | exact cond_elim Q _ _ _ ht (hok _)
      | exact cond_elim Q _ _ _ ht (cond_elim Q _ _ _ ht (hok _))

theorem loadK_elim {α : Type} (Q : α → Prop) (op : LoadOp) (m : Mem) (ea : Nat) (ok : Value → α) (trap : α)
    (hok : ∀ v, Q (ok v)) (ht : Q trap) : Q (loadK op m ea ok trap) := by
  cases op <;> simp only [loadK] <;> exact optK_elim Q _ _ _ (fun v _ => hok _) ht

theorem store8_elim {α : Type} (Q : α → Prop) (m : Mem) (ea : Nat) (x : BitVec 8) (ok : Mem → α) (trap : α)
    (hok : ∀ m', m'.size = m.size → m'.maxPages = m.maxPages → Q (ok m')) (ht : Q trap) :
    Q (optK (m.store8 ea x) ok trap) :=
  optK_elim Q _ _ _ (fun m' h => by
    have e := (Mem.store8_eq_some_iff.mp h).2
    subst e
    exact hok _ (Mem.size_write8 _ _ _) (Mem.maxPages_write8 _ _ _)) ht
theorem store16_elim {α : Type} (Q : α → Prop) (m : Mem) (ea : Nat) (x : BitVec 16) (ok : Mem → α) (trap : α)
    (hok : ∀ m', m'.size = m.size → m'.maxPages = m.maxPages → Q (ok m')) (ht : Q trap) :
    Q (optK (m.store16 ea x) ok trap) :=
  optK_elim Q _ _ _ (fun m' h => by
    have e := (Mem.store16_eq_some_iff.mp h).2
    subst e
    exact hok _ (Mem.size_write16 _ _ _) (Mem.maxPages_write16 _ _ _)) ht
theorem store32_elim {α : Type} (Q : α → Prop) (m : Mem) (ea : Nat) (x : BitVec 32) (ok : Mem → α) (trap : α)
    (hok : ∀ m', m'.size = m.size → m'.maxPages = m.maxPages → Q (ok m')) (ht : Q trap) :
    Q (optK (m.store32 ea x) ok trap) :=
  optK_elim Q _ _ _ (fun m' h => by
    have e := (Mem.store32_eq_some_iff.mp h).2
    subst e
    exact hok _ (Mem.size_write32 _ _ _) (Mem.maxPages_write32 _ _ _)) ht
theorem store64_elim {α : Type} (Q : α → Prop) (m : Mem) (ea : Nat) (x : BitVec 64) (ok : Mem → α) (trap : α)
    (hok : ∀ m', m'.size = m.size → m'.maxPages = m.maxPages → Q (ok m')) (ht : Q trap) :
    Q (optK (m.store64 ea x) ok trap) :=
  optK_elim Q _ _ _ (fun m' h => by
    have e := (Mem.store64_eq_some_iff.mp h).2
    subst e
    exact hok _ (Mem.size_write64 _ _ _) (Mem.maxPages_write64 _ _ _)) ht

theorem store128_elim {α : Type} (Q : α → Prop) (m : Mem) (ea : Nat) (x : BitVec 128) (ok : Mem → α) (trap : α)
    (hok : ∀ m', m'.size = m.size → m'.maxPages = m.maxPages → Q (ok m')) (ht : Q trap) :
    Q (optK (m.store128 ea x) ok trap) :=
  optK_elim Q _ _ _ (fun m' h => by
    have e := (Mem.store128_eq_some_iff.mp h).2
    subst e
    exact hok _ (Mem.size_write128 _ _ _) (Mem.maxPages_write128 _ _ _)) ht

theorem storeK_elim {α : Type} (Q : α → Prop) (op : StoreOp) (m : Mem) (ea : Nat) (v : Value)
    (ok : Mem → α) (trap invalid : α)
    (hok : ∀ m', m'.size = m.size → m'.maxPages = m.maxPages → Q (ok m')) (ht : Q trap) (hi : Q invalid) :
    Q (storeK op m ea v ok trap invalid) := by
  unfold storeK
  split
  · exact store32_elim Q _ _ _ _ _ hok ht
  · exact store64_elim Q _ _ _ _ _ hok ht
  · exact store32_elim Q _ _ _ _ _ hok ht
  · exact store64_elim Q _ _ _ _ _ hok ht
  · exact store8_elim Q _ _ _ _ _ hok ht
  · exact store16_elim Q _ _ _ _ _ hok ht
  · exact store8_elim Q _ _ _ _ _ hok ht
  · exact store16_elim Q _ _ _ _ _ hok ht
  · exact store32_elim Q _ _ _ _ _ hok ht
  · exact hi

theorem growK_elim {α : Type} (Q : α → Prop) (m : Mem) (n : BitVec 32) (k : Mem → BitVec 32 → α)
    (h1 : ∀ r, Q (k (m.grown n.toNat) r)) (h2 : ∀ r, Q (k m r)) : Q (growK m n k) := by
  simp only [growK]
  split
  · rename_i m' h
    have e := (Mem.grow_eq_some_iff.mp h).2
    subst e
    exact h1 _
  · exact h2 _

theorem encodeVal_decodeVal : ∀ (t : ValType) (v : Value) (x : t.denote), decodeVal t v = some x → encodeVal t x = v
  | .i32, .i32 _, _, h => by simp only [decodeVal] at h; cases h; rfl
  | .i64, .i64 _, _, h => by simp only [decodeVal] at h; cases h; rfl
  | .f32, .f32 _, _, h => by simp only [decodeVal] at h; cases h; rfl
  | .f64, .f64 _, _, h => by simp only [decodeVal] at h; cases h; rfl
  | .i32, .i64 _, _, h => by simp [decodeVal] at h
  | .i32, .f32 _, _, h => by simp [decodeVal] at h
  | .i32, .f64 _, _, h => by simp [decodeVal] at h
  | .i64, .i32 _, _, h => by simp [decodeVal] at h
  | .i64, .f32 _, _, h => by simp [decodeVal] at h
  | .i64, .f64 _, _, h => by simp [decodeVal] at h
  | .f32, .i32 _, _, h => by simp [decodeVal] at h
  | .f32, .i64 _, _, h => by simp [decodeVal] at h
  | .f32, .f64 _, _, h => by simp [decodeVal] at h
  | .f64, .i32 _, _, h => by simp [decodeVal] at h
  | .f64, .i64 _, _, h => by simp [decodeVal] at h
  | .f64, .f32 _, _, h => by simp [decodeVal] at h
  | .i32, .v128 _, _, h => by simp [decodeVal] at h
  | .i64, .v128 _, _, h => by simp [decodeVal] at h
  | .f32, .v128 _, _, h => by simp [decodeVal] at h
  | .f64, .v128 _, _, h => by simp [decodeVal] at h
  | .v128, .v128 _, _, h => by simp only [decodeVal] at h; cases h; rfl
  | .v128, .i32 _, _, h => by simp [decodeVal] at h
  | .v128, .i64 _, _, h => by simp [decodeVal] at h
  | .v128, .f32 _, _, h => by simp [decodeVal] at h
  | .v128, .f64 _, _, h => by simp [decodeVal] at h
  | .funcref, _, _, h => by simp [decodeVal] at h
  | .externref, _, _, h => by simp [decodeVal] at h

theorem encodeTuple_decodeTuple : ∀ (ts : List ValType) (vs : List Value) (x : Tuple ts),
    decodeTuple ts vs = some x → encodeTuple ts x = vs
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp [decodeTuple] at h
  | _ :: _, [], _, h => by simp [decodeTuple] at h
  | t :: ts, v :: vs, x, h => by
    rw [decodeTuple] at h
    split at h
    · rename_i a b ha hb
      cases h
      simp only [encodeTuple, encodeVal_decodeVal t v a ha, encodeTuple_decodeTuple ts vs b hb]
    · first | cases h | simp at h

theorem callRetK_elim {α : Type} (Q : α → Prop) (rts gts : List ValType) (r : FRes σ)
    (ok : Tuple rts → Mem → Tuple gts → World σ → α) (trap : Store σ → α)
    (exit : BitVec 32 → Store σ → α) (oof invalid unsupported : α)
    (hok : ∀ vs st rs gs, r = .ok vs st → encodeTuple gts gs = st.globals → Q (ok rs st.mem gs st.world))
    (ht : ∀ st, r = .trap st → Q (trap st)) (hx : ∀ x st, r = .exit x st → Q (exit x st))
    (ho : Q oof) (hi : Q invalid) (hu : Q unsupported) :
    Q (callRetK rts gts r ok trap exit oof invalid unsupported) := by
  cases r with
  | ok vs st =>
    simp only [callRetK]
    split
    · rename_i a b ha hb
      exact hok vs st a b rfl (encodeTuple_decodeTuple _ _ _ hb)
    · exact hi
  | trap w => exact ht w rfl
  | exit x w => exact hx x w rfl
  | oof => exact ho
  | invalid => exact hi
  | unsupported => exact hu

/-- whatever holds of every outcome of a float instruction holds of the instruction -/
theorem fopK_elim {α : Type} (Q : α → Prop) (nan : NanChoice) (o : FOp) (s : List Value)
    (ok : List Value → α) (trap invalid : α)
    (hok : ∀ stk, Q (ok stk)) (ht : Q trap) (hi : Q invalid) : Q (fopK nan o s ok trap invalid) := by
  cases o with
  | rel w op => cases w <;> simp only [fopK] <;> split <;> first | exact hok _ | exact hi
  | un w op => cases w <;> simp only [fopK] <;> split <;> first | exact hok _ | exact hi
  | bin w op => cases w <;> simp only [fopK] <;> split <;> first | exact hok _ | exact hi
  | trunc d s' sg =>
    cases d <;> cases s' <;> simp only [fopK] <;> split <;>
      first | exact hi | (apply optK_elim <;> first | (intro r _; exact hok _) | exact ht | (intro _; exact ht))
  | truncSat d s' sg => cases d <;> cases s' <;> simp only [fopK] <;> split <;> first | exact hok _ | exact hi
  | convert d s' sg => cases d <;> cases s' <;> simp only [fopK] <;> split <;> first | exact hok _ | exact hi
  | demote => simp only [fopK]; split <;> first | exact hok _ | exact hi
  | promote => simp only [fopK]; split <;> first | exact hok _ | exact hi

/-- the same for a vector instruction; a memory it hands on has the size of the old one, and
    only a store does that -/
theorem vopK_elim {α : Type} (Q : α → Prop) (nan : NanChoice) (o : VOp) (m : Mem) (s : List Value)
    (ok : List Value → α) (okm : List Value → Mem → α) (trap invalid : α)
    (hok : ∀ stk, Q (ok stk))
    (hokm : o.writes = true → ∀ stk m', m'.size = m.size → m'.maxPages = m.maxPages → Q (okm stk m'))
    (ht : Q trap) (hi : Q invalid) : Q (vopK nan o m s ok okm trap invalid) := by
  cases o with
  | const v => exact hok _
  | splat l => simp only [vopK]; split <;> first | exact hok _ | exact hi
  | extract l sg i => simp only [vopK]; split <;> first | exact hi | (cases l <;> exact hok _)
  | replace l i => simp only [vopK]; split <;> first | exact hok _ | exact hi
  | un op => simp only [vopK]; split <;> first | exact hok _ | exact hi
  | bin op => simp only [vopK]; split <;> first | exact hok _ | exact hi
  | bitselect => simp only [vopK]; split <;> first | exact hok _ | exact hi
  | shift op => simp only [vopK]; split <;> first | exact hok _ | exact hi
  | test op => simp only [vopK]; split <;> first | exact hok _ | exact hi
  | load op off =>
    simp only [vopK]
    split
    · rcases op with _ | _ | sh | w
      · exact optK_elim Q _ _ _ (fun _ _ => hok _) ht
      · exact optK_elim Q _ _ _ (fun _ _ => hok _) ht
      · cases sh <;> exact optK_elim Q _ _ _ (fun _ _ => hok _) ht
      · cases w <;> exact optK_elim Q _ _ _ (fun _ _ => hok _) ht
    · exact hi
  | loadLane sh off i =>
    simp only [vopK]
    split
    · cases sh <;> exact optK_elim Q _ _ _ (fun _ _ => hok _) ht
    · exact hi
  | store off =>
    simp only [vopK]
    split
    · exact store128_elim Q _ _ _ _ _ (hokm rfl _) ht
    · exact hi
  | storeLane sh off i =>
    simp only [vopK]
    split
    · cases sh
      · exact store8_elim Q _ _ _ _ _ (hokm rfl _) ht
      · exact store16_elim Q _ _ _ _ _ (hokm rfl _) ht
      · exact store32_elim Q _ _ _ _ _ (hokm rfl _) ht
      · exact store64_elim Q _ _ _ _ _ (hokm rfl _) ht
    · exact hi

/-! ### one instruction -/

-- an outcome without a store: nothing to show, or (a trap) the world is the current one
set_option hygiene false in
local macro "ktriv" : tactic => `(tactic| first | exact hk _ trivial | exact hk _ hc)

theorem plainStep_sat {p : Perm} (P : Policy σ p) {env : Env σ} (hE : EnvOK P env) (s₀ : Store σ)
    (i : Instr) (hi : okPlain p i = true) (c : Config σ) (k : Kont σ)
    (hc : P.R s₀ c.store) (hk : KOK P.R s₀ k) : FSat P.R s₀ (plainStep i env c k) := by
  cases i with
  | store op al off =>
    simp only [plainStep]
    split
    · apply storeK_elim
      · intro m' h1 h2
        exact hk _ (P.trans _ _ _ hc (P.h_wr hi c.store m' h1 h2))
      · ktriv
      · ktriv
    · ktriv
  | memoryCopy =>
    simp only [plainStep]
    split
    · apply optK_elim
      · intro m' h
        rw [Mem.copy_eq, Mem.copyImpl] at h
        split at h
        · rename_i hb
          have e : m' = c.store.mem.copied _ _ _ := (Option.some.inj h).symm
          subst e
          exact hk _ (P.trans _ _ _ hc (P.h_wr hi c.store _ (Mem.size_copied _ _ _ _ hb.1 hb.2) rfl))
        · cases h
      · ktriv
    · ktriv
  | memoryFill =>
    simp only [plainStep]
    split
    · apply optK_elim
      · intro m' h
        rw [Mem.fill_eq, Mem.fillImpl] at h
        split at h
        · have e : m' = c.store.mem.filled _ _ _ := (Option.some.inj h).symm
          subst e
          exact hk _ (P.trans _ _ _ hc (P.h_wr hi c.store _ (Mem.size_filled _ _ _ _) rfl))
        · cases h
      · ktriv
    · ktriv
  | memoryGrow =>
    simp only [plainStep]
    split
    · apply growK_elim
      · intro r
        exact hk _ (P.trans _ _ _ hc (P.h_gr hi c.store _))
      · intro r
        exact hk _ hc
    · ktriv
  | globalSet j =>
    simp only [plainStep]
    split
    · exact hk _ (P.trans _ _ _ hc (P.h_gs j hi c.store _))
    · ktriv
  | call f =>
    simp only [plainStep]
    split
    · apply callRetK_elim
      · intro vs st rs gs hr hg
        have h1 : FSat P.R c.store (FRes.ok vs st) := by rw [← hr]; exact hE.call f hi _ _
        rw [hg]
        exact hk _ (P.trans _ _ _ hc h1)
      · intro w hr
        have h1 : FSat P.R c.store (FRes.trap w) := by rw [← hr]; exact hE.call f hi _ _
        exact hk _ (P.trans _ _ _ hc h1)
      · intro x w hr
        have h1 : FSat P.R c.store (FRes.exit x w) := by rw [← hr]; exact hE.call f hi _ _
        exact hk _ (P.trans _ _ _ hc h1)
      · ktriv
      · ktriv
      · ktriv
    · ktriv
  | callIndirect ty tb =>
    simp only [plainStep]
    split
    · apply callRetK_elim
      · intro vs st rs gs hr hg
        have h1 : FSat P.R c.store (FRes.ok vs st) := by rw [← hr]; exact hE.ind hi _ _ _ _ _
        rw [hg]
        exact hk _ (P.trans _ _ _ hc h1)
      · intro w hr
        have h1 : FSat P.R c.store (FRes.trap w) := by rw [← hr]; exact hE.ind hi _ _ _ _ _
        exact hk _ (P.trans _ _ _ hc h1)
      · intro x w hr
        have h1 : FSat P.R c.store (FRes.exit x w) := by rw [← hr]; exact hE.ind hi _ _ _ _ _
        exact hk _ (P.trans _ _ _ hc h1)
      · ktriv
      · ktriv
      · ktriv
    · ktriv
  | load op al off =>
    simp only [plainStep]
    split
    · refine loadK_elim (FSat P.R s₀) _ _ _ _ _ ?_ ?_
      · intro v; exact hk _ hc
      · ktriv
    · ktriv
  | brTable ls d =>
    simp only [plainStep]
    split
    · refine brTableK_elim (FSat P.R s₀) _ _ _ ?_ _ _
      intro l; exact hk _ hc
    · ktriv
  | brIf l =>
    simp only [plainStep]
    split
    · refine cond_elim (FSat P.R s₀) _ _ _ ?_ ?_ <;> exact hk _ hc
    · ktriv
  | select =>
    simp only [plainStep]
    split
    · split
      · exact hk _ hc
      · ktriv
    · ktriv
  | ibinop w op =>
    cases w <;> simp only [plainStep] <;> split <;>
      first
        | ktriv
        | (refine i32binopK_elim (FSat P.R s₀) _ _ _ _ _ ?_ ?_
           · intro r; exact hk _ hc
           · ktriv)
        | (refine i64binopK_elim (FSat P.R s₀) _ _ _ _ _ ?_ ?_
           · intro r; exact hk _ hc
           · ktriv)
  | iunop w op => cases w <;> simp only [plainStep] <;> split <;> first | exact hk _ hc | ktriv
  | ieqz w => cases w <;> simp only [plainStep] <;> split <;> first | exact hk _ hc | ktriv
  | irelop w op => cases w <;> simp only [plainStep] <;> split <;> first | exact hk _ hc | ktriv
  | cvt op => cases op <;> simp only [plainStep] <;> split <;> first | exact hk _ hc | ktriv
  | fnum op =>
    simp only [plainStep]
    cases FOp.ofOpcode op with
    | none => ktriv
    | some o =>
      exact fopK_elim (FSat P.R s₀) _ _ _ _ _ _ (fun _ => hk _ hc) (by ktriv) (by ktriv)
  | other opc sub imms =>
    simp only [plainStep]
    cases FOp.ofOther opc sub imms with
    | none =>
      simp only []
      cases ho : VOp.ofOther opc sub imms with
      | none => ktriv
      | some o =>
        refine vopK_elim (FSat P.R s₀) _ _ _ _ _ _ _ _ (fun _ => hk _ hc) ?_ (by ktriv) (by ktriv)
        intro hw stk m' h1 h2
        simp only [okPlain, ho, hw, Bool.not_true, Bool.or_false] at hi
        exact hk _ (P.trans _ _ _ hc (P.h_wr hi c.store m' h1 h2))
    | some o =>
      exact fopK_elim (FSat P.R s₀) _ _ _ _ _ _ (fun _ => hk _ hc) (by ktriv) (by ktriv)
  | _ =>
    simp only [plainStep]
    first
      | exact hk _ hc
      | ktriv
      | (split <;> first | exact hk _ hc | ktriv)

/-! ### structured control -/

theorem blockK_ok (R : Store σ → Store σ → Prop) (s₀ : Store σ) (n : Nat) (below : List Value) (k : Kont σ)
    (hk : KOK R s₀ k) : KOK R s₀ (blockK n below k) := by
  intro r hr
  match r, hr with
  | .ok c, hr => exact hk _ hr
  | .br 0 c, hr => exact hk _ hr
  | .br (l+1) c, hr => exact hk _ hr
  | .ret c, hr => exact hk _ hr
  | .trap _, hr => exact hk _ hr
  | .exit _ _, hr => exact hk _ hr
  | .oof, _ => exact hk _ trivial
  | .invalid, _ => exact hk _ trivial
  | .unsupported, _ => exact hk _ trivial

theorem loopK_sat (R : Store σ → Store σ → Prop) (s₀ : Store σ) (body : Config σ → Kont σ → FRes σ)
    (np nr : Nat) (below : List Value) (k : Kont σ)
    (hbody : ∀ c k', R s₀ c.store → KOK R s₀ k' → FSat R s₀ (body c k'))
    (hk : KOK R s₀ k) : ∀ (n : Nat) (c : Config σ), R s₀ c.store → FSat R s₀ (loopK body np nr below k n c)
  | 0, _, _ => hk _ trivial
  | n+1, c, hc => by
    simp only [loopK]
    apply hbody c _ hc
    intro r hr
    match r, hr with
    | .ok c', hr => exact hk _ hr
    | .br 0 c', hr => exact loopK_sat R s₀ body np nr below k hbody hk n _ hr
    | .br (l+1) c', hr => exact hk _ hr
    | .ret c', hr => exact hk _ hr
    | .trap _, hr => exact hk _ hr
    | .exit _ _, hr => exact hk _ hr
    | .oof, _ => exact hk _ trivial
    | .invalid, _ => exact hk _ trivial
    | .unsupported, _ => exact hk _ trivial

theorem seqK_ok (R : Store σ → Store σ → Prop) (s₀ : Store σ) (cont : Config σ → FRes σ) (k : Kont σ)
    (hcont : ∀ c, R s₀ c.store → FSat R s₀ (cont c)) (hk : KOK R s₀ k) : KOK R s₀ (seqK cont k) := by
  intro r hr
  match r, hr with
  | .ok c, hr => exact hcont c hr
  | .br l c, hr => exact hk _ hr
  | .ret c, hr => exact hk _ hr
  | .trap _, hr => exact hk _ hr
  | .exit _ _, hr => exact hk _ hr
  | .oof, _ => exact hk _ trivial
  | .invalid, _ => exact hk _ trivial
  | .unsupported, _ => exact hk _ trivial

theorem execInstrK_plain (i : Instr) (env : Env σ) (c : Config σ) (k : Kont σ)
    (h : ∀ bt body, i ≠ .block bt body) (h' : ∀ bt body, i ≠ .loop bt body) (h'' : ∀ bt t e, i ≠ .ite bt t e) :
    execInstrK i env c k = plainStep i env c k := by
  cases i <;> first | rfl | exact absurd rfl (h _ _) | exact absurd rfl (h' _ _) | exact absurd rfl (h'' _ _ _)

theorem okInstr_plain (p : Perm) (i : Instr)
    (h : ∀ bt body, i ≠ .block bt body) (h' : ∀ bt body, i ≠ .loop bt body) (h'' : ∀ bt t e, i ≠ .ite bt t e) :
    okInstr p i = okPlain p i := by
  cases i <;> first | rfl | exact absurd rfl (h _ _) | exact absurd rfl (h' _ _) | exact absurd rfl (h'' _ _ _)

/-- The frame theorem for code, by induction on its size. -/
theorem sat_aux {p : Perm} (P : Policy σ p) {env : Env σ} (hE : EnvOK P env) (s₀ : Store σ) : ∀ (n : Nat),
    (∀ (code : Instrs), sizeOf code ≤ n → okInstrs p code = true → ∀ (c : Config σ) (k : Kont σ),
      P.R s₀ c.store → KOK P.R s₀ k → FSat P.R s₀ (execK code env c k)) ∧
    (∀ (i : Instr), sizeOf i ≤ n → okInstr p i = true → ∀ (c : Config σ) (k : Kont σ),
      P.R s₀ c.store → KOK P.R s₀ k → FSat P.R s₀ (execInstrK i env c k))
  | 0 => by
    constructor
    · intro code h; cases code <;> simp at h
    · intro i h; cases i <;> simp at h
  | n+1 => by
    have ih := sat_aux P hE s₀ n
    constructor
    · intro code hs hok c k hc hk
      cases code with
      | nil => exact hk _ hc
      | cons i is =>
        simp only [okInstrs, Bool.and_eq_true] at hok
        simp only [Instrs.cons.sizeOf_spec] at hs
        simp only [execK]
        apply ih.2 i (by omega) hok.1 c _ hc
        exact seqK_ok _ _ _ _ (fun c' hc' => ih.1 is (by omega) hok.2 c' k hc' hk) hk
    · intro i hs hok c k hc hk
      by_cases hb : ∃ bt body, i = .block bt body
      · obtain ⟨bt, body, e⟩ := hb
        subst e
        simp only [Instr.block.sizeOf_spec] at hs
        simp only [okInstr] at hok
        simp only [execInstrK]
        exact ih.1 body (by omega) hok _ _ hc (blockK_ok _ _ _ _ _ hk)
      · by_cases hl : ∃ bt body, i = .loop bt body
        · obtain ⟨bt, body, e⟩ := hl
          subst e
          simp only [Instr.loop.sizeOf_spec] at hs
          simp only [okInstr] at hok
          simp only [execInstrK]
          exact loopK_sat _ _ _ _ _ _ _
            (fun c' k' hc' hk' => ih.1 body (by omega) hok c' k' hc' hk') hk _ _ hc
        · by_cases ht : ∃ bt t e, i = .ite bt t e
          · obtain ⟨bt, thn, els, e⟩ := ht
            subst e
            simp only [Instr.ite.sizeOf_spec] at hs
            simp only [okInstr, Bool.and_eq_true] at hok
            simp only [execInstrK]
            split
            · exact cond_elim _ _ _ _
                (ih.1 els (by omega) hok.2 _ _ hc (blockK_ok _ _ _ _ _ hk))
                (ih.1 thn (by omega) hok.1 _ _ hc (blockK_ok _ _ _ _ _ hk))
            · exact hk _ trivial
          · have n1 : ∀ bt body, i ≠ .block bt body := fun bt body e => hb ⟨bt, body, e⟩
            have n2 : ∀ bt body, i ≠ .loop bt body := fun bt body e => hl ⟨bt, body, e⟩
            have n3 : ∀ bt t e, i ≠ .ite bt t e := fun bt t e' e => ht ⟨bt, t, e', e⟩
            rw [execInstrK_plain i env c k n1 n2 n3]
            rw [okInstr_plain p i n1 n2 n3] at hok
            exact plainStep_sat P hE s₀ i hok c k hc hk

/-- Code within the permission keeps the policy. -/
theorem execK_sat {p : Perm} (P : Policy σ p) {env : Env σ} (hE : EnvOK P env) (s₀ : Store σ)
    (code : Instrs) (hok : okInstrs p code = true) (c : Config σ) (k : Kont σ)
    (hc : P.R s₀ c.store) (hk : KOK P.R s₀ k) : FSat P.R s₀ (execK code env c k) :=
  (sat_aux P hE s₀ (sizeOf code)).1 code (Nat.le_refl _) hok c k hc hk

/-! ### effects: the frame contracts the lifter emits -/

/-- What a function may do.

    `imp`: the imports it may call, as a bit mask.  Every call that leaves the instance
    during a run is one of them, whatever else the function does.

    `top`: memory and globals may change in any way (an import without a contract, or
    code that reaches one).  Otherwise: memory contents only if `wr`, memory size only
    if `gr`, and of the globals only those whose bit is set in `gs`. -/
structure Eff where
  top : Bool
  wr : Bool
  gr : Bool
  gs : Nat
  imp : Nat
  deriving DecidableEq, Repr

namespace Eff

/-- the order on the part about memory and globals -/
def leF (a b : Eff) : Bool :=
  b.top || (!a.top && (!a.wr || b.wr) && (!a.gr || b.gr) && (a.gs &&& b.gs == a.gs))

def le (a b : Eff) : Bool := (a.imp &&& b.imp == a.imp) && leF a b

/-- the frame relation on memory and globals -/
def RF (e : Eff) (s s' : Store σ) : Prop :=
  e.top = true ∨
    (s'.mem.maxPages = s.mem.maxPages ∧
     (e.gr = false → s'.mem.size = s.mem.size) ∧
     (e.wr = false → ∀ a, s'.mem.byte a = s.mem.byte a) ∧
     s'.globals.length = s.globals.length ∧
     ∀ i, e.gs.testBit i = false → s'.globals[i]? = s.globals[i]?)

/-- the frame relation on the world: the trace grows by calls of imports in the mask
    only, and with an empty mask the host state is the same -/
def WR (imp : Nat) (w w' : World σ) : Prop :=
  (∃ evs, w'.trace = evs ++ w.trace ∧ ∀ ev, ev ∈ evs → ∃ f, ev.callee = .imp f ∧ imp.testBit f = true) ∧
  (imp = 0 → w'.hs = w.hs)

/-- the frame relation of an effect: `s'` is what a run started in `s` may leave -/
def R (e : Eff) (s s' : Store σ) : Prop := WR e.imp s.world s'.world ∧ e.RF s s'

theorem WR_refl (imp : Nat) (w : World σ) : WR imp w w :=
  ⟨⟨[], rfl, fun _ h => by cases h⟩, fun _ => rfl⟩

theorem WR_trans (imp : Nat) (a b c : World σ) (h1 : WR imp a b) (h2 : WR imp b c) : WR imp a c := by
  obtain ⟨⟨e1, t1, m1⟩, s1⟩ := h1
  obtain ⟨⟨e2, t2, m2⟩, s2⟩ := h2
  refine ⟨⟨e2 ++ e1, by rw [t2, t1, List.append_assoc], ?_⟩, fun h => (s2 h).trans (s1 h)⟩
  intro ev hev
  cases List.mem_append.mp hev with
  | inl h => exact m2 ev h
  | inr h => exact m1 ev h

theorem and_testBit {a b : Nat} (h : a &&& b = a) (i : Nat) (hi : a.testBit i = true) : b.testBit i = true := by
  have := Nat.testBit_and a b i
  rw [h, hi, Bool.true_and] at this
  exact this.symm

theorem WR_mono {a b : Nat} (h : a &&& b = a) {w w' : World σ} (hr : WR a w w') : WR b w w' := by
  obtain ⟨⟨evs, t, m⟩, hs⟩ := hr
  refine ⟨⟨evs, t, ?_⟩, ?_⟩
  · intro ev hev
    obtain ⟨f, e, hb⟩ := m ev hev
    exact ⟨f, e, and_testBit h f hb⟩
  · intro hb
    apply hs
    rw [← h, hb, Nat.and_zero]

theorem RF_refl (e : Eff) (s : Store σ) : e.RF s s :=
  Or.inr ⟨rfl, fun _ => rfl, fun _ _ => rfl, rfl, fun _ _ => rfl⟩

theorem RF_trans (e : Eff) (a b c : Store σ) (h1 : e.RF a b) (h2 : e.RF b c) : e.RF a c := by
  cases h1 with
  | inl h => exact Or.inl h
  | inr h1 =>
    cases h2 with
    | inl h => exact Or.inl h
    | inr h2 =>
      exact Or.inr ⟨h2.1.trans h1.1, fun g => (h2.2.1 g).trans (h1.2.1 g),
        fun w a => (h2.2.2.1 w a).trans (h1.2.2.1 w a), h2.2.2.2.1.trans h1.2.2.2.1,
        fun i hi => (h2.2.2.2.2 i hi).trans (h1.2.2.2.2 i hi)⟩

theorem R_refl (e : Eff) (s : Store σ) : e.R s s := ⟨WR_refl _ _, RF_refl _ _⟩

theorem R_trans (e : Eff) (a b c : Store σ) (h1 : e.R a b) (h2 : e.R b c) : e.R a c :=
  ⟨WR_trans _ _ _ _ h1.1 h2.1, RF_trans _ _ _ _ h1.2 h2.2⟩

theorem leF_spec {a b : Eff} (h : a.leF b = true) :
    b.top = true ∨ (a.top = false ∧ (a.wr = true → b.wr = true) ∧ (a.gr = true → b.gr = true) ∧
      a.gs &&& b.gs = a.gs) := by
  unfold leF at h
  cases hb : b.top with
  | true => exact Or.inl rfl
  | false =>
    rw [hb] at h
    simp only [Bool.false_or, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, beq_iff_eq] at h
    refine Or.inr ⟨h.1.1.1, ?_, ?_, h.2⟩
    · intro hw; cases h.1.1.2 with
      | inl x => rw [hw] at x; cases x
      | inr x => exact x
    · intro hg; cases h.1.2 with
      | inl x => rw [hg] at x; cases x
      | inr x => exact x

theorem leF_RF {a b : Eff} (h : a.leF b = true) {s s' : Store σ} (hr : a.RF s s') : b.RF s s' := by
  cases leF_spec h with
  | inl ht => exact Or.inl ht
  | inr hl =>
    cases hr with
    | inl ht => rw [hl.1] at ht; cases ht
    | inr hr =>
      refine Or.inr ⟨hr.1, ?_, ?_, hr.2.2.2.1, ?_⟩
      · intro hg
        apply hr.2.1
        cases ha : a.gr with
        | false => rfl
        | true => have := hl.2.2.1 ha; rw [hg] at this; cases this
      · intro hw
        apply hr.2.2.1
        cases ha : a.wr with
        | false => rfl
        | true => have := hl.2.1 ha; rw [hw] at this; cases this
      · intro i hi
        apply hr.2.2.2.2
        rw [← hl.2.2.2, Nat.testBit_and, hi, Bool.and_false]

theorem leF_refl (a : Eff) : a.leF a = true := by
  unfold leF
  cases a.top <;> cases a.wr <;> cases a.gr <;> simp [Nat.and_self]

theorem leF_trans {a b c : Eff} (h1 : a.leF b = true) (h2 : b.leF c = true) : a.leF c = true := by
  cases leF_spec h2 with
  | inl ht => unfold leF; rw [ht]; rfl
  | inr h2 =>
    cases leF_spec h1 with
    | inl ht => rw [h2.1] at ht; cases ht
    | inr h1 =>
      unfold leF
      have e : a.gs &&& c.gs = a.gs := by
        rw [← h1.2.2.2, Nat.and_assoc, h2.2.2.2]
      rw [h1.1, e]
      cases hw : a.wr <;> cases hg : a.gr <;> simp [h1.2.1, h1.2.2.1, h2.2.1, h2.2.2.1, hw, hg]

theorem le_spec {a b : Eff} (h : a.le b = true) : a.imp &&& b.imp = a.imp ∧ a.leF b = true := by
  simpa [le] using h

theorem le_R {a b : Eff} (h : a.le b = true) {s s' : Store σ} (hr : a.R s s') : b.R s s' :=
  ⟨WR_mono (le_spec h).1 hr.1, leF_RF (le_spec h).2 hr.2⟩

theorem le_refl (a : Eff) : a.le a = true := by
  simp [le, leF_refl, Nat.and_self]

theorem le_trans {a b c : Eff} (h1 : a.le b = true) (h2 : b.le c = true) : a.le c = true := by
  have e : a.imp &&& c.imp = a.imp := by
    rw [← (le_spec h1).1, Nat.and_assoc, (le_spec h2).1]
  simp [le, e, leF_trans (le_spec h1).2 (le_spec h2).2]

/-- the permission of an effect -/
def perm (call : Nat → Bool) (ind : Bool) (e : Eff) : Perm :=
  ⟨e.top || e.wr, e.top || e.gr, fun i => e.top || e.gs.testBit i, call, ind⟩

def policy (σ : Type) (call : Nat → Bool) (ind : Bool) (e : Eff) : Policy σ (perm call ind e) where
  R := e.R
  refl := R_refl e
  trans := R_trans e
  h_wr := by
    intro h s m' h1 h2
    refine ⟨WR_refl _ _, ?_⟩
    cases ht : e.top with
    | true => exact Or.inl ht
    | false =>
      have hw : e.wr = true := by simpa [perm, ht] using h
      refine Or.inr ⟨h2, fun _ => h1, ?_, rfl, fun _ _ => rfl⟩
      intro w; rw [hw] at w; cases w
  h_gr := by
    intro h s n
    refine ⟨WR_refl _ _, ?_⟩
    cases ht : e.top with
    | true => exact Or.inl ht
    | false =>
      have hg : e.gr = true := by simpa [perm, ht] using h
      refine Or.inr ⟨rfl, ?_, fun _ a => Mem.byte_grown _ _ a, rfl, fun _ _ => rfl⟩
      intro g; rw [hg] at g; cases g
  h_gs := by
    intro i h s v
    refine ⟨WR_refl _ _, ?_⟩
    cases ht : e.top with
    | true => exact Or.inl ht
    | false =>
      have hb : e.gs.testBit i = true := by simpa [perm, ht] using h
      refine Or.inr ⟨rfl, fun _ => rfl, fun _ _ => rfl, List.length_set, ?_⟩
      intro j hj
      have ne : i ≠ j := by
        intro e'; subst e'; rw [hb] at hj; cases hj
      exact List.getElem?_set_ne ne

/-! what a frame relation gives -/

theorem R_maxPages {e : Eff} (ht : e.top = false) {s s' : Store σ} (h : e.R s s') :
    s'.mem.maxPages = s.mem.maxPages := by
  cases h.2 with
  | inl x => rw [ht] at x; cases x
  | inr x => exact x.1
theorem R_size {e : Eff} (ht : e.top = false) (hg : e.gr = false) {s s' : Store σ} (h : e.R s s') :
    s'.mem.size = s.mem.size := by
  cases h.2 with
  | inl x => rw [ht] at x; cases x
  | inr x => exact x.2.1 hg
theorem R_byte {e : Eff} (ht : e.top = false) (hw : e.wr = false) {s s' : Store σ} (h : e.R s s') (a : Nat) :
    s'.mem.byte a = s.mem.byte a := by
  cases h.2 with
  | inl x => rw [ht] at x; cases x
  | inr x => exact x.2.2.1 hw a
/-- neither written nor grown: the memory is the same -/
theorem R_mem {e : Eff} (ht : e.top = false) (hw : e.wr = false) (hg : e.gr = false) {s s' : Store σ}
    (h : e.R s s') : s'.mem = s.mem :=
  Mem.ext_of_bytes (R_size ht hg h) (R_maxPages ht h) (fun a _ => R_byte ht hw h a)
theorem R_global {e : Eff} (ht : e.top = false) {s s' : Store σ} (h : e.R s s') (i : Nat)
    (hi : e.gs.testBit i = false) : s'.globals[i]? = s.globals[i]? := by
  cases h.2 with
  | inl x => rw [ht] at x; cases x
  | inr x => exact x.2.2.2.2 i hi
/-- no global written: the globals are the same -/
theorem R_globals {e : Eff} (ht : e.top = false) (h0 : e.gs = 0) {s s' : Store σ} (h : e.R s s') :
    s'.globals = s.globals := by
  apply List.ext_getElem?
  intro i
  exact R_global ht h i (by rw [h0]; exact Nat.zero_testBit i)

/-- no import in the mask: no call left the instance, and the host state is the same -/
theorem R_world {e : Eff} (h0 : e.imp = 0) {s s' : Store σ} (h : e.R s s') : s'.world = s.world := by
  obtain ⟨⟨evs, t, m⟩, hs⟩ := h.1
  have e0 : evs = [] := by
    cases evs with
    | nil => rfl
    | cons ev evs =>
      obtain ⟨f, _, hb⟩ := m ev List.mem_cons_self
      rw [h0, Nat.zero_testBit] at hb; cases hb
  subst e0
  have h1 := hs h0
  cases hw : s'.world with
  | mk hs' tr' =>
    cases hw0 : s.world with
    | mk hs0 tr0 =>
      rw [hw, hw0] at t h1
      simp only [List.nil_append] at t
      simp only at h1
      rw [t, h1]

/-- **Never calls import `i`.**  If the bit of import `i` is not set in the mask, the
    calls a run adds to the trace are all calls of other imports. -/
theorem R_never {e : Eff} (i : Nat) (hi : e.imp.testBit i = false) {s s' : Store σ} (h : e.R s s') :
    ∃ evs, s'.world.trace = evs ++ s.world.trace ∧ ∀ ev, ev ∈ evs → ev.callee ≠ .imp i := by
  obtain ⟨⟨evs, t, m⟩, _⟩ := h.1
  refine ⟨evs, t, ?_⟩
  intro ev hev heq
  obtain ⟨f, e1, hb⟩ := m ev hev
  rw [heq] at e1
  cases e1
  rw [hi] at hb; cases hb

end Eff

/-! ### whole modules -/

/-- the effects of all functions, as a search tree over function indices -/
inductive ETree
  | leaf (e : Eff)
  | node (pivot : Nat) (l r : ETree)

def ETree.get : ETree → Nat → Eff
  | .leaf e, _ => e
  | .node p l r, i => bif Nat.blt i p then l.get i else r.get i

/-- the body of a function with effect `e` stays within the permission of `e` -/
def checkFn (effs : Nat → Eff) (tsup : Eff) (e : Eff) (body : Instrs) : Bool :=
  okInstrs (Eff.perm (fun g => (effs g).le e) (tsup.le e) e) body

/-- the functions `fns`, numbered from `i`, pass `checkFn` -/
def CheckFrom (effs : Nat → Eff) (tsup : Eff) : Nat → List Func → Prop
  | _, [] => True
  | i, fn :: fns => checkFn effs tsup (effs i) fn.body = true ∧ CheckFrom effs tsup (i + 1) fns

theorem CheckFrom.nil (effs : Nat → Eff) (tsup : Eff) (i : Nat) : CheckFrom effs tsup i [] := trivial

theorem CheckFrom.cons {effs : Nat → Eff} {tsup : Eff} {i : Nat} (ty : Nat) (locals : List ValType)
    {body : Instrs} {fns : List Func} (h : checkFn effs tsup (effs i) body = true)
    (t : CheckFrom effs tsup (i + 1) fns) : CheckFrom effs tsup i (⟨ty, locals, body⟩ :: fns) := ⟨h, t⟩

theorem CheckFrom.append {effs : Nat → Eff} {tsup : Eff} : ∀ (a b : List Func) (i j : Nat),
    CheckFrom effs tsup i a → j = i + a.length → CheckFrom effs tsup j b → CheckFrom effs tsup i (a ++ b)
  | [], b, i, j, _, hj, hb => by
    have : j = i := by simpa using hj
    subst this; exact hb
  | fn :: a, b, i, j, ha, hj, hb =>
    ⟨ha.1, CheckFrom.append a b (i + 1) j ha.2 (by rw [hj, List.length_cons]; omega) hb⟩

theorem CheckFrom.get {effs : Nat → Eff} {tsup : Eff} : ∀ (fns : List Func) (i j : Nat) (fn : Func),
    CheckFrom effs tsup i fns → fns[j]? = some fn → checkFn effs tsup (effs (i + j)) fn.body = true
  | [], _, _, _, _, h => by simp at h
  | f0 :: fns, i, 0, fn, hc, h => by
    have e : f0 = fn := by simpa using h
    subst e; exact hc.1
  | f0 :: fns, i, j + 1, fn, hc, h => by
    have h' : fns[j]? = some fn := by simpa using h
    have := CheckFrom.get fns (i + 1) j fn hc.2 h'
    rwa [show i + 1 + j = i + (j + 1) by omega] at this

/-- every function in an element segment has an effect below `tsup` -/
def checkTable (effs : Nat → Eff) (tsup : Eff) (elems : List Elem) : Bool :=
  elems.all (fun e => e.funcs.all (fun o => match o with | some f => (effs f).le tsup | none => true))

theorem checkTable_mem {effs : Nat → Eff} {tsup : Eff} {elems : List Elem}
    (h : checkTable effs tsup elems = true) {e : Elem} (he : e ∈ elems) {f : Nat} (hf : some f ∈ e.funcs) :
    (effs f).le tsup = true := by
  simp only [checkTable, List.all_eq_true] at h
  exact h e he (some f) hf

theorem foldl_inv {α β : Type} (P : β → Prop) (f : β → α → β) :
    ∀ (l : List α) (b : β), P b → (∀ b a, a ∈ l → P b → P (f b a)) → P (l.foldl f b)
  | [], _, hb, _ => hb
  | a :: l, b, hb, hs =>
    foldl_inv P f l (f b a) (hs b a (List.mem_cons_self) hb)
      (fun b' a' ha' hb' => hs b' a' (List.mem_cons_of_mem _ ha') hb')

theorem tableLookup_mem {elems : List Elem} {i f : Nat} (h : tableLookup elems i = some f) :
    ∃ e, e ∈ elems ∧ some f ∈ e.funcs := by
  rw [tableLookup_eq, tableLookupImpl] at h
  revert h
  apply foldl_inv (fun acc => acc = some f → ∃ e, e ∈ elems ∧ some f ∈ e.funcs)
  · intro h; cases h
  · intro acc e he ih h
    split at h
    · split at h
      · split at h
        · rename_i g hg
          cases h
          exact ⟨e, he, List.mem_of_getElem? hg⟩
        · cases h
      · exact ih h
    · exact ih h

/-- The host keeps the frame relations of the imports, and the table of the instance is
    private.  (When the embedder manages the table, `call_indirect` can reach anything
    the embedder likes; no contract is derived for such a host.) -/
structure HostOK (m : Module) (effs : Nat → Eff) (host : Host σ) : Prop where
  call : ∀ f, f < m.nImportedFuncs → ∀ args st, FSat (effs f).R st (hostCall host f args st)
  priv : host.indirect = none

/-- every import `f` has effect `top` with `f` in its mask: no assumption on what the
    imports do is needed -/
def importsTop (effs : Nat → Eff) (n : Nat) : Bool :=
  (List.range n).all (fun f => (effs f).top && (effs f).imp.testBit f)

theorem hostOK_of_top (m : Module) (effs : Nat → Eff) (h : importsTop effs m.nImportedFuncs = true)
    (host : Host σ) (hp : host.indirect = none) : HostOK m effs host := by
  refine ⟨?_, hp⟩
  intro f hf args st
  have ht : (effs f).top = true ∧ (effs f).imp.testBit f = true := by
    simp only [importsTop, List.all_eq_true, List.mem_range, Bool.and_eq_true] at h
    exact h f hf
  have hw : ∀ (ev : Event) (hs : σ), ev.callee = .imp f →
      Eff.WR (effs f).imp st.world ⟨hs, ev :: st.world.trace⟩ := by
    intro ev hs he
    refine ⟨⟨[ev], rfl, ?_⟩, ?_⟩
    · intro ev' h'
      have : ev' = ev := by simpa using h'
      subst this
      exact ⟨f, he, ht.2⟩
    · intro h0
      have := ht.2
      rw [h0, Nat.zero_testBit] at this; cases this
  simp only [hostCall]
  cases host.call f args st.mem st.globals st.world.hs <;> simp only [hostRes] <;>
    first | trivial | exact ⟨hw _ _ rfl, Or.inl ht.1⟩

/-- **Soundness of the frame analysis.**  If every function body passes the check for its
    effect and the table is below `tsup`, every invocation, at every fuel, leaves a store
    related to the initial one by the frame relation of the function's effect. -/
theorem sound (m : Module) (effs : Nat → Eff) (tsup : Eff)
    (hf : CheckFrom effs tsup m.nImportedFuncs m.funcs) (ht : checkTable effs tsup m.elems = true)
    (host : Host σ) (hh : HostOK m effs host) :
    ∀ (fuel f : Nat) (args : List Value) (st : Store σ), FSat (effs f).R st (invoke host fuel m f args st)
  | 0, _, _, _ => trivial
  | fuel + 1, f, args, st => by
    have ih := sound m effs tsup hf ht host hh fuel
    simp only [invoke]
    split
    · rename_i hlt
      exact hh.call f hlt args st
    · rename_i hge
      split
      · rename_i fn hfn
        have hck := CheckFrom.get _ _ _ _ hf hfn
        rw [show m.nImportedFuncs + (f - m.nImportedFuncs) = f by omega] at hck
        have callOK : ∀ g, (effs g).le (effs f) = true → ∀ args' st',
            FSat (effs f).R st' (callFn ⟨m, invoke host fuel m, host, fuel⟩ g args' st') := by
          intro g hg args' st'
          simp only [callFn]
          split
          · rename_i hlt
            have := hh.call g hlt args' st'
            cases hr : hostCall host g args' st' <;> rw [hr] at this <;> first | trivial | exact Eff.le_R hg this
          · have := ih g args' st'
            cases hr : invoke host fuel m g args' st' <;> rw [hr] at this <;>
              first | trivial | exact Eff.le_R hg this
        refine execK_sat (Eff.policy σ _ _ (effs f)) ⟨callOK, ?_⟩ st fn.body hck _ _ (Eff.R_refl _ _) ?_
        · intro hi tb ft i args' st'
          simp only [callIndirectFn, hh.priv]
          split
          · trivial
          · split
            · exact Eff.R_refl _ _
            · rename_i g hg
              split
              · exact callOK g (Eff.le_trans (checkTable_mem ht (tableLookup_mem hg).choose_spec.1
                  (tableLookup_mem hg).choose_spec.2) hi) args' st'
              · exact Eff.R_refl _ _
        · intro r hr
          match r, hr with
          | .ok c, hr => exact hr
          | .br 0 c, hr => exact hr
          | .br (l+1) c, _ => trivial
          | .ret c, hr => exact hr
          | .trap w, hr => exact hr
          | .exit x w, hr => exact hr
          | .oof, _ => trivial
          | .invalid, _ => trivial
          | .unsupported, _ => trivial
      · trivial

/-- the number of functions below `n` whose effect is not `top` -/
def countFramed (effs : Nat → Eff) (n : Nat) : Nat := ((List.range n).filter (fun f => !(effs f).top)).length

/-- `sound` at one function whose effect is known -/
theorem sound_at (m : Module) (effs : Nat → Eff) (tsup : Eff)
    (hf : CheckFrom effs tsup m.nImportedFuncs m.funcs) (ht : checkTable effs tsup m.elems = true)
    (host : Host σ) (hh : HostOK m effs host) (f : Nat) (e : Eff) (he : effs f = e)
    (fuel : Nat) (args : List Value) (st : Store σ) : FSat e.R st (invoke host fuel m f args st) :=
  he ▸ sound m effs tsup hf ht host hh fuel f args st

end Frame
end Wasm2Lean
