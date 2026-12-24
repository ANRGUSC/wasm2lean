/-
  Wasm2Lean.SoundnessLink — a linked program of valid modules never reaches the outcome
  `invalid`.

  `Soundness` needs a host that keeps to its types.  Here the host is the rest of the program
  (`Link.host`), and the hypothesis is proved: from the validity of every module and from
  `typed l`, a check on what `link` computed (imports are bound to functions of the same type,
  the address of every global has the type the module declares).  What remains is a hypothesis
  on the outside (`ExtTyped`), empty for a program that imports nothing from it.
-/
import Wasm2Lean.Soundness
import Wasm2Lean.Link
namespace Wasm2Lean
namespace Link
open Sound Validate

variable {σ : Type}

/-- number of tables of the module, imports first -/
def nTables (m : Module) : Nat := (importedTables m ++ m.tables).length

/-- what `link` computed for one instance fits the types of its module -/
def typedInst (l : Layout) (it : Inst) : Bool :=
  decide (it.funcs.length = it.mod.nImportedFuncs) &&
  (List.range it.funcs.length).all (fun k =>
    match it.funcs[k]? with
    | some (.inst j g) =>
      match l.insts[j]? with
      | some jt => (it.mod.funcType k).isSome && decide (jt.mod.funcType g = it.mod.funcType k)
      | none => false
    | _ => true) &&
  decide (it.globals.map (fun a => l.globals[a]?) = it.mod.globalTypes.map some) &&
  decide (it.tables.length = nTables it.mod)

/-- **The layout fits the types of the modules**: decidable, and true of what `link` computes. -/
def typed (l : Layout) : Bool := l.insts.all (typedInst l)

/-- globals of the program have their types, and the state of the outside is inside `J` -/
def PInv (l : Layout) (J : σ → Prop) (ps : PState σ) : Prop := ps.globals.map tyOf = l.globals ∧ J ps.hs

/-- the outside answers the calls that leave the program with well-typed results -/
def ExtTyped (l : Layout) (J : σ → Prop) (ext : Nat → Host σ) : Prop :=
  ∀ i it f ft args mem g hs, l.insts[i]? = some it → it.funcs[f]? = some .ext → it.mod.funcType f = some ft →
    args.map tyOf = ft.params → g.map tyOf = it.mod.globalTypes → J hs → HGood it.mod J ft.results ((ext i).call f args mem g hs)

section
variable {l : Layout} {J : σ → Prop} {it jt : Inst}

theorem typed_globals (h : typedInst l it = true) : it.globals.map (fun a => l.globals[a]?) = it.mod.globalTypes.map some := by
  simp only [typedInst, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.2

theorem map_some_inj : ∀ {a b : List ValType}, a.map some = b.map some → a = b
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | x :: a, y :: b, h => by
    simp only [List.map_cons, List.cons.injEq, Option.some.injEq] at h
    rw [h.1, map_some_inj h.2]

theorem view_good (h : typedInst l it = true) {ps : PState σ} (hp : ps.globals.map tyOf = l.globals) :
    (it.globals.map fun a => ps.globals.getD a (.i32 0#32)).map tyOf = it.mod.globalTypes := by
  have hg := typed_globals h
  apply map_some_inj
  rw [← hg, List.map_map, List.map_map]
  apply List.map_congr_left
  intro a ha
  have hs : ∃ t, l.globals[a]? = some t := by
    have : l.globals[a]? ∈ it.mod.globalTypes.map some := hg ▸ List.mem_map_of_mem ha
    obtain ⟨t, _, ht⟩ := List.mem_map.mp this
    exact ⟨t, ht.symm⟩
  obtain ⟨t, ht⟩ := hs
  obtain ⟨v, hv, hvt⟩ := getElem?_ty hp ht
  simp only [Function.comp_apply, List.getD_eq_getElem?_getD, hv, Option.getD_some, hvt, ht]

theorem setGlobals_good : ∀ (as : List Nat) (vs : List Value) (g : List Value), as.map (fun a => l.globals[a]?) = (vs.map tyOf).map some →
    g.map tyOf = l.globals → (setGlobals as vs g).map tyOf = l.globals
  | [], _, g, _, hg => by simpa [setGlobals] using hg
  | a :: as, [], g, h, _ => by simp at h
  | a :: as, v :: vs, g, h, hg => by
    simp only [List.map_cons, List.cons.injEq] at h
    simp only [setGlobals]
    exact set_ty (setGlobals_good as vs g h.2 hg) h.1

theorem checkout_good (h : typedInst l it = true) {ps : PState σ} (hp : PInv l J ps) :
    (checkout it ps).2.1.map tyOf = it.mod.globalTypes ∧ PInv l J (checkout it ps).2.2 := by
  unfold checkout
  split
  · exact ⟨view_good h hp.1, hp⟩
  · exact ⟨view_good h hp.1, hp⟩

theorem commit_good (h : typedInst l it = true) {ps : PState σ} (hp : PInv l J ps) {g : List Value}
    (hg : g.map tyOf = it.mod.globalTypes) (mem : Mem) : PInv l J (commit it mem g ps) :=
  ⟨setGlobals_good _ _ _ (by rw [typed_globals h, hg]) hp.1, hp.2⟩

theorem enter_good (h : typedInst l it = true) (hj : typedInst l jt = true) {ps : PState σ} (hp : PInv l J ps) {g : List Value}
    (hg : g.map tyOf = it.mod.globalTypes) (mem : Mem) : StoreOK jt.mod (PInv l J) (enter it jt mem g ps) :=
  checkout_good hj (commit_good h hp hg mem)

theorem back_good (h : typedInst l it = true) (hj : typedInst l jt = true) {rs : List ValType} {r : FRes (PState σ)}
    (hr : FGood jt.mod (PInv l J) rs r) : HGood it.mod (PInv l J) rs (back jt it r) := by
  cases r with
  | ok vals st => exact ⟨hr.1, checkout_good h (commit_good hj hr.2.2 hr.2.1 _)⟩
  | trap st => exact checkout_good h (commit_good hj hr.2 hr.1 _)
  | exit c st => exact checkout_good h (commit_good hj hr.2 hr.1 _)
  | oof => trivial
  | unsupported => trivial
  | invalid => exact hr.elim

theorem table_addr (h : typedInst l it = true) {t : Nat} (ht : (it.mod.tableType t).isSome = true) : ∃ a, it.tables[t]? = some a := by
  simp only [typedInst, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [← tableType_ctx' it.mod t] at ht
  simp only [ctx, baseCtx, List.getElem?_map, Option.isSome_map] at ht
  have hlt : t < it.tables.length := by
    rw [h.2, nTables]
    exact (List.getElem?_eq_some_iff.mp (Option.some_get ht).symm).1
  exact ⟨_, List.getElem?_eq_getElem hlt⟩

theorem refVal_ty (hv : validate it.mod = .ok ()) {t : Nat} {ty : ValType} (ht : it.mod.tableType t = some ty) (r : Ref) :
    tyOf (refVal it t r) = ty := by
  have hr := validate_tables hv ht
  have hd : (tableDecl it.mod t).map (·.1) = it.mod.tableType t := by
    simp only [tableDecl, Module.tableType]
    rw [← List.getElem?_map]
    simp only [List.map_append, List.map_filterMap, List.map_map]
    congr 2
    exact filterMap_ext fun i => by cases i.desc <;> rfl
  rw [ht] at hd
  unfold refVal
  cases hx : tableDecl it.mod t with
  | none => rw [hx] at hd; cases hd
  | some p =>
    obtain ⟨a, b⟩ := p
    rw [hx] at hd; cases hd
    cases a <;> first | rfl | cases hr

theorem valRef_some (hv : validate it.mod = .ok ()) {t : Nat} {v : Value} (ht : it.mod.tableType t = some (tyOf v)) : ∃ r, valRef v = some r := by
  have := validate_tables hv ht
  cases v <;> first | exact ⟨_, rfl⟩ | cases this

theorem tableOp_good (h : typedInst l it = true) (hv : validate it.mod = .ok ()) (i : Nat) {o : TOp} {ft : FuncType}
    (hi : inScope it.mod o) (ho : o.sig it.mod = some ft) {args : List Value} (ha : args.map tyOf = ft.params) (mem : Mem) {g : List Value}
    (hg : g.map tyOf = it.mod.globalTypes) {ps : PState σ} (hp : PInv l J ps) :
    HGood it.mod (PInv l J) ft.results (tableOp it i o args mem g ps) := by
  cases o <;> simp only [TOp.sig, reduceCtorEq, Option.map_eq_some_iff, Option.some.injEq] at ho
  case tableGet t =>
    obtain ⟨r, hr, rfl⟩ := ho; operands ha; obtain ⟨_, _, rfl, ⟨x, rfl⟩, rfl⟩ := ha
    obtain ⟨a, hta⟩ := table_addr h hi
    simp only [tableOp, hta]
    split
    · exact ⟨by simp [refVal_ty hv hr], hg, hp⟩
    · exact ⟨hg, hp⟩
  case tableSet t =>
    obtain ⟨r, hr, rfl⟩ := ho; operands ha; obtain ⟨_, _, rfl, ⟨x, rfl⟩, v, _, rfl, rfl, rfl⟩ := ha
    obtain ⟨a, hta⟩ := table_addr h hi
    obtain ⟨w, hw⟩ := valRef_some hv hr
    simp only [tableOp, hta, hw]
    split
    · exact ⟨rfl, hg, hp⟩
    · exact ⟨hg, hp⟩
  case tableSize t =>
    subst ho; operands ha; subst ha
    obtain ⟨a, hta⟩ := table_addr h hi
    simp only [tableOp, hta]
    exact ⟨rfl, hg, hp⟩
  case tableGrow t =>
    obtain ⟨r, hr, rfl⟩ := ho; operands ha; obtain ⟨v, _, rfl, rfl, _, _, rfl, ⟨n, rfl⟩, rfl⟩ := ha
    obtain ⟨a, hta⟩ := table_addr h hi
    obtain ⟨w, hw⟩ := valRef_some hv hr
    simp only [tableOp, hta, hw]
    split <;> exact ⟨rfl, hg, hp⟩
  case tableFill t =>
    obtain ⟨r, hr, rfl⟩ := ho; operands ha; obtain ⟨_, _, rfl, ⟨d, rfl⟩, v, _, rfl, rfl, _, _, rfl, ⟨n, rfl⟩, rfl⟩ := ha
    obtain ⟨a, hta⟩ := table_addr h hi
    obtain ⟨w, hw⟩ := valRef_some hv hr
    simp only [tableOp, hta, hw]
    split
    · exact ⟨rfl, hg, hp⟩
    · exact ⟨hg, hp⟩
  case tableCopy t u =>
    subst ho; operands ha; obtain ⟨_, _, rfl, ⟨d, rfl⟩, _, _, rfl, ⟨s, rfl⟩, _, _, rfl, ⟨n, rfl⟩, rfl⟩ := ha
    obtain ⟨a, hta⟩ := table_addr h hi.1
    obtain ⟨b, htb⟩ := table_addr h hi.2
    simp only [tableOp, hta, htb]
    split
    · exact ⟨rfl, hg, hp⟩
    · exact ⟨hg, hp⟩
  case tableInit e t =>
    subst ho; operands ha; obtain ⟨_, _, rfl, ⟨d, rfl⟩, _, _, rfl, ⟨s, rfl⟩, _, _, rfl, ⟨n, rfl⟩, rfl⟩ := ha
    obtain ⟨a, hta⟩ := table_addr h hi.2
    simp only [tableOp, hta, liveElems, List.getElem?_eq_getElem hi.1]
    split
    · rename_i hx; split at hx <;> cases hx
    · split
      · exact ⟨rfl, hg, hp⟩
      · exact ⟨hg, hp⟩
  case elemDrop e =>
    subst ho; operands ha; subst ha
    exact ⟨rfl, hg, hp⟩
  case memoryInit d =>
    subst ho; operands ha; obtain ⟨_, _, rfl, ⟨a, rfl⟩, _, _, rfl, ⟨s, rfl⟩, _, _, rfl, ⟨n, rfl⟩, rfl⟩ := ha
    simp only [tableOp, liveData, List.getElem?_eq_getElem (show d < it.mod.datas.length from hi)]
    split
    · rename_i hx; split at hx <;> cases hx
    · split
      · exact ⟨rfl, hg, hp⟩
      · exact ⟨hg, hp⟩
  case dataDrop d =>
    subst ho; operands ha; subst ha
    exact ⟨rfl, hg, hp⟩

theorem outside_good {rs : List ValType} {r : HRes σ} {ps : PState σ} (hp : PInv l J ps) (h : HGood it.mod J rs r) (i f : Nat) (args : List Value) :
    HGood it.mod (PInv l J) rs (outside i f args ps r) := by
  cases r with
  | ok vals mem g hs => exact ⟨h.1, h.2.1, hp.1, h.2.2⟩
  | trap mem g hs => exact ⟨h.1, hp.1, h.2⟩
  | exit c mem g hs => exact ⟨h.1, hp.1, h.2⟩
  | oof => trivial
  | unsupported => trivial
  | invalid => exact h.elim

end

/-- **The rest of a valid program is a well-typed host for each of its instances.** -/
theorem host_typed {l : Layout} {J : σ → Prop} {ext : Nat → Host σ} (hl : typed l = true)
    (hv : ∀ it ∈ l.insts, validate it.mod = .ok ()) (he : ExtTyped l J ext) :
    ∀ (n i : Nat) (it : Inst), l.insts[i]? = some it → HostTyped it.mod (PInv l J) (host l.insts ext n i) := by
  have ht : ∀ {i : Nat} {it : Inst}, l.insts[i]? = some it → typedInst l it = true :=
    fun h => List.all_eq_true.mp hl _ (List.mem_of_getElem? h)
  intro n
  induction n with
  | zero =>
    intro i it hi
    refine ⟨fun _ _ _ _ _ _ _ _ _ _ _ => trivial, ?_, ?_⟩
    · intro k hk
      simp only [host, hostWith, hi] at hk
      split at hk
      · cases hk
      · cases hk; intros; trivial
    · intro _ o ft args mem g hs hsc hsig ha hg hp
      simp only [host, hostWith, hi]
      exact tableOp_good (ht hi) (hv it (List.mem_of_getElem? hi)) i hsc hsig ha mem hg hp
  | succ n ih =>
    intro i it hi
    have hti := ht hi
    have enterRun : ∀ {j : Nat} {jt : Inst} {g : Nat} {ft : FuncType} {args : List Value} {mem : Mem} {gs : List Value} {ps : PState σ},
        l.insts[j]? = some jt → jt.mod.funcType g = some ft → args.map tyOf = ft.params → gs.map tyOf = it.mod.globalTypes → PInv l J ps →
        HGood it.mod (PInv l J) ft.results (back jt it (invoke (host l.insts ext n j) n jt.mod g args (enter it jt mem gs ps))) :=
      fun hj hf ha hg hp => back_good hti (ht hj)
        (validate_sound (hv _ (List.mem_of_getElem? hj)) (ih _ _ hj) n _ _ _ _ hf ha (enter_good hti (ht hj) hp hg _))
    refine ⟨?_, ?_, ?_⟩
    · intro f ft args mem g ps hf hft ha hg hp
      have hti' := hti
      simp only [typedInst, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hti'
      obtain ⟨⟨⟨hlen, hall⟩, _⟩, _⟩ := hti'
      have hlt : f < it.funcs.length := by omega
      have hb := hall f hlt
      have hx := List.getElem?_eq_getElem hlt
      cases htg : it.funcs[f] with
      | ext =>
        rw [htg] at hx
        rw [host_call_ext _ _ _ _ _ _ hi hx]
        exact outside_good hp (he i it f ft args mem g ps.hs hi hx hft ha hg hp.2) _ _ _
      | inst j k =>
        rw [htg] at hx
        rw [hx] at hb
        simp only at hb
        cases hj : l.insts[j]? with
        | none => rw [hj] at hb; cases hb
        | some jt =>
          rw [hj] at hb
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
          rw [host_call_inst _ _ _ _ _ _ _ _ _ hi hx hj]
          exact enterRun hj (hb.2.trans hft) ha hg hp
    · intro k hk tb ft x args mem g ps htb ha hg hp
      simp only [host, hostWith, hi] at hk
      split at hk
      · cases hk
      · cases hk
        obtain ⟨a, hta⟩ := table_addr hti htb
        simp only [hta]
        · split
          · rename_i j g' _
            split
            · rename_i jt hj
              split
              · rename_i hf; exact enterRun hj hf ha hg hp
              · exact ⟨hg, hp⟩
            · trivial
          · exact ⟨hg, hp⟩
    · intro _ o ft args mem g hs hsc hsig ha hg hp
      simp only [host, hostWith, hi]
      exact tableOp_good hti (hv it (List.mem_of_getElem? hi)) i hsc hsig ha mem hg hp

/-! ### calls into a program, and its instantiation -/

/-- a well-typed outcome of a call into the program -/
def PGood (l : Layout) (J : σ → Prop) (rs : List ValType) : PRes σ → Prop
  | .ok vals ps => vals.map tyOf = rs ∧ PInv l J ps
  | .trap ps | .exit _ ps => PInv l J ps
  | .oof | .unsupported => True
  | .invalid => False

theorem PGood.not_invalid {l : Layout} {J : σ → Prop} {rs : List ValType} {r : PRes σ} (h : PGood l J rs r) : r ≠ .invalid := by
  intro he; rw [he] at h; exact h

section
variable {l : Layout} {J : σ → Prop} {ext : Nat → Host σ}

/-- **Calling a function of an instance of a valid program is well typed**, and leaves the program
    in a state from which the next call is. -/
theorem call_sound (hl : typed l = true) (hv : ∀ it ∈ l.insts, validate it.mod = .ok ()) (he : ExtTyped l J ext)
    (fuel i f : Nat) {it : Inst} (hi : l.insts[i]? = some it) {ft : FuncType} (hf : it.mod.funcType f = some ft)
    {args : List Value} (ha : args.map tyOf = ft.params) {ps : PState σ} (hp : PInv l J ps) :
    PGood l J ft.results (call l.insts ext fuel i f args ps) := by
  have hti : typedInst l it = true := List.all_eq_true.mp hl _ (List.mem_of_getElem? hi)
  obtain ⟨hg, hp'⟩ := checkout_good hti hp
  have h := validate_sound (hv it (List.mem_of_getElem? hi)) (host_typed hl hv he fuel i it hi) fuel f ft args
    ⟨(checkout it ps).1, (checkout it ps).2.1, ⟨(checkout it ps).2.2, []⟩⟩ hf ha ⟨hg, hp'⟩
  rw [call_inst _ _ _ _ _ _ _ it hi]
  cases hr : invoke (host l.insts ext fuel i) fuel it.mod f args
      ⟨(checkout it ps).1, (checkout it ps).2.1, ⟨(checkout it ps).2.2, []⟩⟩ with
  | ok vals st => rw [hr] at h; exact ⟨h.1, commit_good hti h.2.2 h.2.1 _⟩
  | trap st => rw [hr] at h; exact commit_good hti h.2 h.1 _
  | exit c st => rw [hr] at h; exact commit_good hti h.2 h.1 _
  | oof => trivial
  | unsupported => trivial
  | invalid => rw [hr] at h; exact h.elim

theorem initGlobals_good {it : Inst} (ht : typedInst l it = true) (i : Nat) : ∀ (gl : List Global) (c : Ctx) (ps : PState σ),
    c.globals.toList.map (·.1) ++ gl.map (·.type) = it.mod.globalTypes → Validate.globals c gl = .ok () → PInv l J ps →
    ∃ ps', initGlobals it i c.globals.size gl ps = some ps' ∧ PInv l J ps'
  | [], c, ps, _, _, hp => ⟨ps, rfl, hp⟩
  | g :: gl, c, ps, hc, h, hp => by
    simp only [Validate.globals, bind_ok] at h
    obtain ⟨_, h1, h2⟩ := h
    have hvw := view_good ht hp.1
    have hsee : ∀ (k : Nat) (t : ValType) (mu : Bool), c.globals[k]? = some (t, mu) →
        ∃ v, (view it ps)[k]? = some v ∧ tyOf v = t := by
      intro k t mu hk
      refine getElem?_ty hvw ?_
      have hlt : k < (c.globals.toList.map (·.1)).length := by
        simpa using (Array.getElem?_eq_some_iff.mp hk).1
      rw [← hc, List.getElem?_append_left hlt, List.getElem?_map, Array.getElem?_toList, hk]; rfl
    obtain ⟨v, hv, hvt⟩ := constVal_good hsee i h1
    have hty : it.mod.globalTypes[c.globals.size]? = some g.type := by
      rw [← hc, List.getElem?_append_right (by simp)]; simp
    have haddr : ∃ a, it.globals[c.globals.size]? = some a ∧ l.globals[a]? = some g.type := by
      have := congrArg (·[c.globals.size]?) (typed_globals ht)
      simp only [List.getElem?_map, hty, Option.map_some] at this
      cases ha : it.globals[c.globals.size]? with
      | none => rw [ha] at this; cases this
      | some a => rw [ha] at this; exact ⟨a, rfl, Option.some.inj this⟩
    obtain ⟨a, ha, hat⟩ := haddr
    simp only [initGlobals, hv, ha]
    have := initGlobals_good ht i gl { c with globals := c.globals.push (g.type, g.mutable) }
      { ps with globals := ps.globals.set a v } (by simpa using hc) h2 ⟨set_ty hp.1 (by rw [hvt]; exact hat), hp.2⟩
    simpa using this

/-- segments change tables and memories only -/
def SegGood (l : Layout) (J : σ → Prop) : Seg σ → Prop
  | .ok ps | .trap ps => PInv l J ps
  | .unsupported => True

theorem initElems_good (it : Inst) (i : Nat) : ∀ (es : List Elem) (ps : PState σ), PInv l J ps → SegGood l J (initElems it i es ps)
  | [], ps, hp => hp
  | e :: es, ps, hp => by
    simp only [initElems]
    split
    · split
      · split
        · exact initElems_good it i es _ hp
        · exact hp
      · trivial
    · exact initElems_good it i es _ hp

theorem initDatas_good (it : Inst) (i : Nat) : ∀ (ds : List Data) (ps : PState σ), PInv l J ps → SegGood l J (initDatas it i ds ps)
  | [], ps, hp => hp
  | d :: ds, ps, hp => by
    simp only [initDatas]
    split
    · split
      · split
        · exact initDatas_good it i ds _ hp
        · exact hp
      · trivial
    · exact initDatas_good it i ds _ hp

theorem initInst_good (hl : typed l = true) (hv : ∀ it ∈ l.insts, validate it.mod = .ok ()) (he : ExtTyped l J ext)
    (fuel i : Nat) {it : Inst} (hi : l.insts[i]? = some it) {ps : PState σ} (hp : PInv l J ps) :
    PGood l J [] (initInstWith invoke l.insts ext fuel i ps) := by
  have hti : typedInst l it = true := List.all_eq_true.mp hl _ (List.mem_of_getElem? hi)
  have hvi := hv it (List.mem_of_getElem? hi)
  have hb : (baseCtx it.mod).globals.toList.map (·.1) ++ it.mod.globals.map (·.type) = it.mod.globalTypes := by
    rw [← globals_ctx]; simp [baseCtx, ctx, List.map_map, Function.comp_def]
  have hk : it.globals.length - it.mod.globals.length = (baseCtx it.mod).globals.size := by
    have h1 := congrArg List.length (typed_globals hti)
    have h2 := congrArg List.length hb
    simp only [List.length_map, List.length_append, Array.length_toList] at h1 h2
    omega
  obtain ⟨ps1, h1, hp1⟩ := initGlobals_good hti i it.mod.globals (baseCtx it.mod) ps hb (validate_globals hvi) hp
  simp only [initInstWith, hi, hk, h1]
  have h2 := initElems_good (l := l) (J := J) it i it.mod.elems ps1 hp1
  cases hr : initElems it i it.mod.elems ps1 with
  | trap ps2 => rw [hr] at h2; exact h2
  | unsupported => trivial
  | ok ps2 =>
    rw [hr] at h2
    have h3 := initDatas_good (l := l) (J := J) it i it.mod.datas ps2 h2
    simp only
    cases hr3 : initDatas it i it.mod.datas ps2 with
    | trap ps3 => rw [hr3] at h3; exact h3
    | unsupported => trivial
    | ok ps3 =>
      rw [hr3] at h3
      simp only
      cases hs : it.mod.start with
      | none => exact ⟨rfl, h3⟩
      | some f =>
        obtain ⟨ft, hf, hps, hrs⟩ := validate_start hvi hs
        have := call_sound hl hv he fuel i f hi hf (args := []) (by rw [hps]; rfl) h3
        rw [hrs] at this
        exact this

theorem initFrom_good (hl : typed l = true) (hv : ∀ it ∈ l.insts, validate it.mod = .ok ()) (he : ExtTyped l J ext) (fuel : Nat) :
    ∀ (n i : Nat) (ps : PState σ), i + n ≤ l.insts.length → PInv l J ps → PGood l J [] (initFromWith invoke l.insts ext fuel n i ps)
  | 0, _, _, _, hp => ⟨rfl, hp⟩
  | n + 1, i, ps, hn, hp => by
    have h := initInst_good hl hv he fuel i (List.getElem?_eq_getElem (show i < l.insts.length by omega)) hp
    simp only [initFromWith]
    cases hr : initInstWith invoke l.insts ext fuel i ps with
    | ok vals ps' => rw [hr] at h; exact initFrom_good hl hv he fuel n (i + 1) ps' (by omega) h.2
    | trap ps' => rw [hr] at h; exact h
    | exit c ps' => rw [hr] at h; exact h
    | oof => trivial
    | unsupported => trivial
    | invalid => rw [hr] at h; exact h.elim

/-- **Instantiating a valid program is well typed**: it never answers `invalid`, and when it succeeds
    every call by `call_sound` can follow. -/
theorem instantiate_sound (hl : typed l = true) (hv : ∀ it ∈ l.insts, validate it.mod = .ok ()) (he : ExtTyped l J ext)
    (fuel : Nat) (hs : σ) (hj : J hs) : PGood l J [] (instantiate l ext fuel hs) :=
  initFrom_good hl hv he fuel _ _ _ (by omega)
    ⟨by simp only [PState.init, List.map_map]; exact (List.map_congr_left fun t _ => tyOf_zero t).trans (List.map_id _), hj⟩

/-- nothing in the program is bound to the outside -/
def closed (l : Layout) : Bool := l.insts.all fun it => it.funcs.all fun t => decide (t ≠ .ext)

theorem ExtTyped.of_closed (h : closed l = true) : ExtTyped l J ext := by
  intro i it f ft args mem g hs hi hf
  have := List.all_eq_true.mp (List.all_eq_true.mp h it (List.mem_of_getElem? hi)) _ (List.mem_of_getElem? hf)
  simp at this

end

end Link
end Wasm2Lean
