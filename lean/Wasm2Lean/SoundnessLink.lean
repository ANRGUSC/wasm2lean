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

end Link
end Wasm2Lean
