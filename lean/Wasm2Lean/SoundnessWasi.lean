/-
  Wasm2Lean.SoundnessWasi — a valid WASI program never reaches the outcome `invalid`.

  The host is the model `Wasi.host`.  Two things are proved about it.  Every function of the
  model writes only inside the ranges its contract declares (`call_covered`): the branch of
  `hcall` that answers `invalid` to a write outside the contract is never taken.  And on
  arguments of the types of the standard every function answers.  What remains is that the
  module imports the functions with the types of the standard: `Wasi.typed m`, a check.
-/
import Wasm2Lean.Soundness
import Wasm2Lean.Wasi
namespace Wasm2Lean
namespace Wasi
open Sound

/-! ### the writes of a call are inside its contract -/

theorem length_le (n v : Nat) : (le n v).length = n := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih => simp [le, ih]

theorem length_rngBytes (n x : Nat) : (rngBytes n x).1.length = n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp [rngBytes, ih]

theorem length_strAddrs (b : Nat) (l : List (List UInt8)) : (strAddrs b l).length = l.length := by
  induction l generalizing b with
  | nil => rfl
  | cons x r ih => simp [strAddrs, ih]

theorem length_flatMap_le (n : Nat) (l : List Nat) : (l.flatMap (le n)).length = n * l.length := by
  induction l with
  | nil => rfl
  | cons x r ih => simp [ih, length_le, Nat.mul_succ, Nat.add_comm]

theorem length_strs (l : List (List UInt8)) : (l.flatMap fun x => x ++ [0]).length = strsSize l := by
  induction l with
  | nil => rfl
  | cons x r ih => simp only [List.flatMap_cons, List.length_append, ih, strsSize, List.map_cons, List.sum_cons]; simp

/-- a write fits a range that starts at its address -/
theorem covered_of {a : Access} {p : Nat} {bs : List UInt8} {n : Nat} (h : (p, n) ∈ a.writes) (hl : bs.length ≤ n) :
    covered a (p, bs) = true := by
  simp only [covered, List.any_eq_true, decide_eq_true_eq]
  exact ⟨_, h, Nat.le_refl _, by simp only; omega⟩

theorem covered_scatter {a : Access} : ∀ (v : List (Nat × Nat)) (d : List UInt8), (∀ r ∈ v, r ∈ a.writes) →
    (scatter v d).all (covered a) = true
  | [], _, _ => rfl
  | (p, n) :: v, d, h => by
    simp only [scatter, List.all_cons, Bool.and_eq_true]
    exact ⟨covered_of (h _ List.mem_cons_self) (by simp; omega), covered_scatter v _ fun r hr => h r (List.mem_cons_of_mem _ hr)⟩

/-- **Every function of the model writes only where its contract says.** -/
theorem call_covered (fn : Fn) (args : List Value) (m : Mem) (s : State) (a : Access) (o : Out)
    (ha : access fn args m s = some a) (hk : a.ok m = true) (ho : call fn args m s = some o) : o.writes.all (covered a) = true := by
  have one : ∀ {p n : Nat} {bs : List UInt8}, (p, n) ∈ a.writes → bs.length = n → [(p, bs)].all (covered a) = true := by
    intro p n bs h hl
    simp only [List.all_cons, List.all_nil, Bool.and_true]
    exact covered_of h (by omega)
  have two : ∀ {p n q k : Nat} {bs cs : List UInt8}, (p, n) ∈ a.writes → bs.length ≤ n → (q, k) ∈ a.writes → cs.length ≤ k →
      [(p, bs), (q, cs)].all (covered a) = true := by
    intro p n q k bs cs h hl h' hl'
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
    exact ⟨covered_of h hl, covered_of h' hl'⟩
  have bad : ∀ {p n : Nat} {w : List Range}, a = { reads := [(p, n)], writes := w } → ¬ p + n ≤ m.size → False := by
    intro p n w h1 h2
    subst h1
    simp only [Access.ok, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, inBounds, decide_eq_true_eq] at hk
    exact h2 hk.1
  have rd : ∀ {p n nr : Nat} {d : List UInt8}, a.writes = iovecs m p n ++ [(nr, 4)] →
      (scatter (iovecs m p n) d ++ [(nr, le 4 d.length)]).all (covered a) = true := by
    intro p n nr d h
    rw [List.all_append, Bool.and_eq_true]
    exact ⟨covered_scatter _ _ fun r hr => by rw [h]; exact List.mem_append_left _ hr,
      one (by rw [h]; exact List.mem_append_right _ List.mem_cons_self) (length_le _ _)⟩
  unfold access at ha
  split at ha <;> simp only [call, Option.some.injEq] at ho <;> (try subst ho)
  all_goals first
    | cases ha; done
    | (cases ha
       simp only [stringsGet, sizesGet, clockResGet, clockTimeGet, fdNop, fdAllocate, fdFilestatSetSize, fdClose, fdFdstatGet, fdFdstatSetFlags,
         fdFilestatGet, fdPrestatGet, fdPrestatDirName, fdReaddir, fdRenumber, fdSeek, fdTell, pathCreateDirectory, pathFilestatGet, pathOpen,
         pathRemoveDirectory, pathRename, pathUnlinkFile, randomGet, fail, badEnum]
       (repeat' split) <;> first
         | rfl
         | exact one List.mem_cons_self (by simp [length_le, filestat, length_rngBytes])
         | exact two List.mem_cons_self (Nat.le_of_eq (by rw [length_flatMap_le, length_strAddrs])) (List.mem_cons_of_mem _ List.mem_cons_self)
             (Nat.le_of_eq (length_strs _))
         | exact two List.mem_cons_self (by simp [length_flatMap_le, length_strAddrs, length_le, Nat.min_le_left]) (List.mem_cons_of_mem _ List.mem_cons_self)
             (by simp [length_strs, length_le])
         | (simp only [List.all_cons, List.all_nil, Bool.and_true]; exact covered_of List.mem_cons_self (by omega)))
    | (split at ha
       · cases ha
         simp only [fdPread, fdPwrite, fdRead, fdWrite, fail]
         (repeat' split) <;> first
           | rfl
           | exact rd rfl
           | exact one List.mem_cons_self (length_le _ _)
       · rename_i hb; exact (bad (Option.some.inj ha).symm hb).elim)

/-! ### the types of the standard -/

/-- the type of each function; all but `proc_exit` return an error number -/
def Fn.sig : Fn → FuncType
  | .argsGet | .argsSizesGet | .environGet | .environSizesGet => ⟨[.i32, .i32], [.i32]⟩
  | .clockResGet => ⟨[.i32, .i32], [.i32]⟩
  | .clockTimeGet => ⟨[.i32, .i64, .i32], [.i32]⟩
  | .fdAdvise => ⟨[.i32, .i64, .i64, .i32], [.i32]⟩
  | .fdAllocate => ⟨[.i32, .i64, .i64], [.i32]⟩
  | .fdClose | .fdDatasync | .fdSync => ⟨[.i32], [.i32]⟩
  | .fdFdstatGet | .fdFdstatSetFlags | .fdFilestatGet | .fdPrestatGet | .fdRenumber | .fdTell => ⟨[.i32, .i32], [.i32]⟩
  | .fdFilestatSetSize => ⟨[.i32, .i64], [.i32]⟩
  | .fdPread | .fdPwrite => ⟨[.i32, .i32, .i32, .i64, .i32], [.i32]⟩
  | .fdPrestatDirName => ⟨[.i32, .i32, .i32], [.i32]⟩
  | .fdRead | .fdWrite => ⟨[.i32, .i32, .i32, .i32], [.i32]⟩
  | .fdReaddir => ⟨[.i32, .i32, .i32, .i64, .i32], [.i32]⟩
  | .fdSeek => ⟨[.i32, .i64, .i32, .i32], [.i32]⟩
  | .pathCreateDirectory | .pathRemoveDirectory | .pathUnlinkFile => ⟨[.i32, .i32, .i32], [.i32]⟩
  | .pathFilestatGet => ⟨[.i32, .i32, .i32, .i32, .i32], [.i32]⟩
  | .pathOpen => ⟨[.i32, .i32, .i32, .i32, .i32, .i64, .i64, .i32, .i32], [.i32]⟩
  | .pathRename => ⟨[.i32, .i32, .i32, .i32, .i32, .i32], [.i32]⟩
  | .procExit => ⟨[.i32], []⟩
  | .randomGet => ⟨[.i32, .i32], [.i32]⟩
  | .schedYield => ⟨[], [.i32]⟩

/-- **The module imports the functions of the standard with their types**: decidable. -/
def typed (m : Module) : Bool :=
  (List.range m.nImportedFuncs).all fun f =>
    match fnOf m f with
    | some fn => decide (m.funcType f = some fn.sig)
    | none => true

/-- on arguments of its types, every function other than `proc_exit` has a contract and an answer -/
theorem answers {fn : Fn} (hn : fn ≠ .procExit) {args : List Value} (ha : args.map tyOf = fn.sig.params) (m : Mem) (s : State) :
    (∃ a, access fn args m s = some a) ∧ ∃ o, call fn args m s = some o := by
  cases fn <;> first | exact absurd rfl hn | skip
  all_goals
    simp only [Fn.sig, map_eq_cons, List.map_eq_nil_iff, ty_i32, ty_i64] at ha
    repeat obtain ⟨_, _, rfl, ⟨_, rfl⟩, ha⟩ := ha
    try subst ha
    first
      | exact ⟨⟨_, rfl⟩, _, rfl⟩
      | (refine ⟨?_, _, rfl⟩; simp only [access]; split <;> exact ⟨_, rfl⟩)

theorem hcall_good (m : Module) (strict : Bool) {fn : Fn} {args : List Value} (ha : args.map tyOf = fn.sig.params) (mem : Mem)
    {g : List Value} (hg : g.map tyOf = m.globalTypes) (s : State) : HGood m (fun _ => True) fn.sig.results (hcall strict fn args mem g s) := by
  unfold hcall
  split
  · rename_i h; subst h
    simp only [Fn.sig] at ha
    operands ha
    obtain ⟨_, _, rfl, ⟨c, rfl⟩, rfl⟩ := ha
    exact ⟨hg, trivial⟩
  · rename_i hn
    obtain ⟨⟨a, h1⟩, o, h2⟩ := answers hn ha mem s
    have hr : fn.sig.results = [.i32] := by cases fn <;> first | rfl | exact absurd rfl hn
    rw [h1, hr]
    simp only [h2]
    split
    · rename_i hk
      rw [call_covered fn args mem s a o h1 hk h2]
      simp only [ite_true]
      split
      · exact ⟨hg, trivial⟩
      · exact ⟨rfl, hg, trivial⟩
    · split
      · exact ⟨hg, trivial⟩
      · exact ⟨rfl, hg, trivial⟩

/-- **The WASI model is a well-typed host** for every module that imports it with the types of the standard. -/
theorem host_typed {m : Module} (ht : typed m = true) (nan : NanChoice) (strict : Bool) :
    HostTyped m (fun _ => True) (host m nan strict) where
  call := by
    intro f ft args mem g hs hf hft ha hg _
    simp only [host]
    have := List.all_eq_true.mp ht f (List.mem_range.mpr hf)
    cases hfn : fnOf m f with
    | none => trivial
    | some fn =>
      rw [hfn] at this
      simp only [decide_eq_true_eq] at this
      rw [hft] at this
      cases this
      exact hcall_good m strict ha mem hg hs
  indirect := fun k hk => by cases hk
  table := fun h => by cases h

/-- **A valid WASI program never reaches `invalid`**: from its initial store, whatever function is
    called with arguments of its types, for every state of the system and every choice of NaN bits. -/
theorem wasi_sound {m : Module} (hv : validate m = .ok ()) (ht : typed m = true) (nan : NanChoice) (strict : Bool)
    (s : State) (fuel f : Nat) (ft : FuncType) (args : List Value) (hf : m.funcType f = some ft) (ha : args.map tyOf = ft.params) :
    FGood m (fun _ => True) ft.results (invoke (host m nan strict) fuel m f args (m.initStore s)) :=
  validate_sound hv (host_typed ht nan strict) fuel f ft args _ hf ha ⟨initStore_good hv s, trivial⟩

end Wasi
end Wasm2Lean
