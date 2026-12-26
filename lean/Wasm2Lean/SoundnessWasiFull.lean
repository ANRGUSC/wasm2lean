/-
  Wasm2Lean.SoundnessWasiFull — a valid WASI program never reaches the outcome `invalid`
  under the model with all 46 functions either.

  The counterpart of `Wasm2Lean.SoundnessWasi` for `WasiFull.host`: every function writes
  only inside the ranges its contract declares (`call_covered`), and every function answers
  arguments of the types of the standard (`answers`).
-/
import Wasm2Lean.SoundnessWasi
import Wasm2Lean.WasiFull
namespace Wasm2Lean
namespace WasiFull
open Wasi Sound

/-! ### the writes of a call are inside its contract -/

theorem length_stat (x : Stat) : x.bytes.length = 64 := by simp [Stat.bytes, length_le]

theorem length_fdStat (x : FdStat) : x.bytes.length = 24 := by simp [FdStat.bytes, length_le]

theorem done_covered (a : Access) (s : State) (r : Except Nat State) : (done s r).writes.all (covered a) = true := by
  cases r <;> rfl

theorem put_covered {α : Type} {a : Access} {enc : α → List UInt8} {n p : Nat} (hl : ∀ x, (enc x).length = n) (h : (p, n) ∈ a.writes)
    (s : State) (r : Except Nat (α × State)) : (put enc s p r).writes.all (covered a) = true := by
  cases r with
  | error e => rfl
  | ok x =>
    obtain ⟨y, s'⟩ := x
    simp only [put, List.all_cons, List.all_nil, Bool.and_true]
    exact covered_of h (Nat.le_of_eq (hl _))

theorem fill_covered {a : Access} {buf len used : Nat} (h : (buf, len) ∈ a.writes) (h' : (used, 4) ∈ a.writes) (s : State)
    (r : Except Nat (List UInt8 × State)) : (fill s buf len used r).writes.all (covered a) = true := by
  cases r with
  | error e => rfl
  | ok x =>
    obtain ⟨y, s'⟩ := x
    simp only [fill, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
    exact ⟨covered_of h (by simp only [List.length_take]; omega), covered_of h' (Nat.le_of_eq (length_le _ _))⟩

theorem onFd_covered (a : Access) (s : State) (fd e : Nat) : (onFd s fd e).writes.all (covered a) = true := by
  unfold onFd; split <;> rfl

theorem poll_covered {a : Access} {ev n ne : Nat} (h : (ev, 32 * n) ∈ a.writes) (h' : (ne, 4) ∈ a.writes) (m : Mem) (s : State) (subs : Nat) :
    (pollOneoff m s subs ev n ne).writes.all (covered a) = true := by
  unfold pollOneoff
  split
  · rfl
  · split
    · rfl
    · simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
      exact ⟨covered_of h (by simp only [List.length_take]; omega), covered_of h' (Nat.le_of_eq (length_le _ _))⟩

theorem viaBase_covered {a : Access} {f : Wasi.Fn} {args : List Value} {s : State} {o : Wasi.Out} (h : o.writes.all (covered a) = true) :
    (viaBase f args s o).writes.all (covered a) = true := by
  unfold viaBase
  split
  · rfl
  · simp only []
    split <;> exact h

theorem own_covered (f : Wasi.Fn) (args : List Value) (m : Mem) (s : State) (a : Access) (o : Out)
    (ha : Wasi.access f args m s.base = some a) (ho : own f args m s = some o) : o.writes.all (covered a) = true := by
  unfold own at ho
  split at ho
  all_goals first
    | (cases ho; done)
    | (simp only [Option.some.injEq] at ho
       subst ho
       simp only [Wasi.access, Option.some.injEq] at ha
       subst ha
       first
         | exact done_covered _ _ _
         | exact put_covered length_fdStat List.mem_cons_self _ _
         | exact put_covered length_stat List.mem_cons_self _ _
         | exact put_covered (length_le 4) List.mem_cons_self _ _
         | exact fill_covered List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self) _ _)

theorem richCall_covered (f : Wasi.Fn) (args : List Value) (m : Mem) (s : State) (a : Access) (o : Out)
    (ha : Wasi.access f args m s.base = some a) (hk : a.ok m = true) (ho : richCall f args m s = some o) :
    o.writes.all (covered a) = true := by
  unfold richCall at ho
  cases h : own f args m s with
  | some x =>
    rw [h] at ho
    cases ho
    exact own_covered f args m s a _ ha h
  | none =>
    rw [h] at ho
    cases hc : Wasi.call f args m s.base with
    | none => rw [hc] at ho; cases ho
    | some b =>
      rw [hc] at ho
      simp only [Option.map_some, Option.some.injEq] at ho
      subst ho
      exact viaBase_covered (Wasi.call_covered f args m s.base a b ha hk hc)

theorem extCall_covered (rich : Bool) (f : Ext) (args : List Value) (m : Mem) (s : State) (a : Access) (o : Out)
    (ha : extAccess f args = some a) (ho : extCall rich f args m s = some o) : o.writes.all (covered a) = true := by
  unfold extAccess at ha
  split at ha <;> simp only [extCall, Option.some.injEq, reduceCtorEq] at ho ha
  all_goals
    subst ho
    subst ha
    (repeat' split) <;> first
      | rfl
      | exact done_covered _ _ _
      | exact onFd_covered _ _ _ _
      | exact fill_covered List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self) _ _
      | exact poll_covered List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self) _ _ _

/-- **Every function writes only where its contract says.** -/
theorem call_covered (rich : Bool) (f : Fn) (args : List Value) (m : Mem) (s : State) (a : Access) (o : Out)
    (ha : access f args m s = some a) (hk : a.ok m = true) (ho : call rich f args m s = some o) : o.writes.all (covered a) = true := by
  cases f with
  | ext f => exact extCall_covered rich f args m s a o ha ho
  | base f =>
    cases rich with
    | true => exact richCall_covered f args m s a o ha hk ho
    | false =>
      simp only [call, Bool.false_eq_true, ite_false] at ho
      cases hc : Wasi.call f args m s.base with
      | none => rw [hc] at ho; cases ho
      | some b =>
        rw [hc] at ho
        simp only [Option.map_some, Option.some.injEq] at ho
        subst ho
        exact Wasi.call_covered f args m s.base a b ha hk hc

/-! ### the types of the standard -/

def Ext.sig : Ext → FuncType
  | .fdFdstatSetRights => ⟨[.i32, .i64, .i64], [.i32]⟩
  | .fdFilestatSetTimes => ⟨[.i32, .i64, .i64, .i32], [.i32]⟩
  | .pathFilestatSetTimes => ⟨[.i32, .i32, .i32, .i32, .i64, .i64, .i32], [.i32]⟩
  | .pathLink => ⟨[.i32, .i32, .i32, .i32, .i32, .i32, .i32], [.i32]⟩
  | .pathReadlink => ⟨[.i32, .i32, .i32, .i32, .i32, .i32], [.i32]⟩
  | .pathSymlink => ⟨[.i32, .i32, .i32, .i32, .i32], [.i32]⟩
  | .pollOneoff => ⟨[.i32, .i32, .i32, .i32], [.i32]⟩
  | .procRaise => ⟨[.i32], [.i32]⟩
  | .sockAccept => ⟨[.i32, .i32, .i32], [.i32]⟩
  | .sockRecv => ⟨[.i32, .i32, .i32, .i32, .i32, .i32], [.i32]⟩
  | .sockSend => ⟨[.i32, .i32, .i32, .i32, .i32], [.i32]⟩
  | .sockShutdown => ⟨[.i32, .i32], [.i32]⟩

def Fn.sig : Fn → FuncType
  | .base f => f.sig
  | .ext f => f.sig

/-- the module imports the functions of the standard with their types: decidable -/
def typed (m : Module) : Bool :=
  (List.range m.nImportedFuncs).all fun f =>
    match fnOf m f with
    | some fn => decide (m.funcType f = some fn.sig)
    | none => true

theorem richCall_isSome {f : Wasi.Fn} {args : List Value} {m : Mem} {s : State} (h : ∃ o, Wasi.call f args m s.base = some o) :
    ∃ o, richCall f args m s = some o := by
  unfold richCall
  cases own f args m s with
  | some o => exact ⟨_, rfl⟩
  | none => obtain ⟨o, h⟩ := h; rw [h]; exact ⟨_, rfl⟩

theorem answers (rich : Bool) {fn : Fn} (hn : fn ≠ .base .procExit) {args : List Value} (ha : args.map tyOf = fn.sig.params) (m : Mem) (s : State) :
    (∃ a, access fn args m s = some a) ∧ ∃ o, call rich fn args m s = some o := by
  cases fn with
  | base f =>
    obtain ⟨h1, h2⟩ := Wasi.answers (fun h => hn (congrArg Fn.base h)) ha m s.base
    refine ⟨h1, ?_⟩
    cases rich with
    | true => exact richCall_isSome h2
    | false =>
      obtain ⟨o, h2⟩ := h2
      simp only [call, Bool.false_eq_true, ite_false, h2]
      exact ⟨_, rfl⟩
  | ext f =>
    cases f <;>
      (simp only [Fn.sig, Ext.sig, map_eq_cons, List.map_eq_nil_iff, ty_i32, ty_i64] at ha
       repeat obtain ⟨_, _, rfl, ⟨_, rfl⟩, ha⟩ := ha
       try subst ha
       exact ⟨⟨_, rfl⟩, _, rfl⟩)

theorem hcall_good (m : Module) (rich strict : Bool) {fn : Fn} {args : List Value} (ha : args.map tyOf = fn.sig.params) (mem : Mem)
    {g : List Value} (hg : g.map tyOf = m.globalTypes) (s : State) :
    HGood m (fun _ => True) fn.sig.results (hcall rich strict fn args mem g s) := by
  unfold hcall
  split
  · rename_i h; subst h
    simp only [Fn.sig, Wasi.Fn.sig] at ha
    operands ha
    obtain ⟨_, _, rfl, ⟨c, rfl⟩, rfl⟩ := ha
    exact ⟨hg, trivial⟩
  · rename_i hn
    obtain ⟨⟨a, h1⟩, o, h2⟩ := answers rich hn ha mem s
    have hr : fn.sig.results = [.i32] := by
      cases fn with
      | base f => cases f <;> first | rfl | exact absurd rfl hn
      | ext f => cases f <;> rfl
    rw [h1, hr]
    simp only [h2]
    split
    · rename_i hk
      rw [call_covered rich fn args mem s a o h1 hk h2]
      simp only [ite_true]
      split
      · exact ⟨hg, trivial⟩
      · exact ⟨rfl, hg, trivial⟩
    · split
      · exact ⟨hg, trivial⟩
      · exact ⟨rfl, hg, trivial⟩

theorem host_typed {m : Module} (ht : typed m = true) (nan : NanChoice) (strict rich : Bool) :
    HostTyped m (fun _ => True) (host m nan strict rich) where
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
      exact hcall_good m rich strict ha mem hg hs
  indirect := fun k hk => by cases hk
  table := fun h => by cases h

/-- **A valid WASI program never reaches `invalid`**, with all 46 functions of preview 1, for
    every state of the system, both settings of `strict` and of `rich`, and every choice of
    NaN bits. -/
theorem wasi_sound {m : Module} (hv : validate m = .ok ()) (ht : typed m = true) (nan : NanChoice) (strict rich : Bool)
    (s : State) (fuel f : Nat) (ft : FuncType) (args : List Value) (hf : m.funcType f = some ft) (ha : args.map tyOf = ft.params) :
    FGood m (fun _ => True) ft.results (invoke (host m nan strict rich) fuel m f args (m.initStore s)) :=
  validate_sound hv (host_typed ht nan strict rich) fuel f ft args _ hf ha ⟨initStore_good hv s, trivial⟩

end WasiFull
end Wasm2Lean
