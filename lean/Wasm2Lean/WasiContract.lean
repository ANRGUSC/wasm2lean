/-
  Wasm2Lean.WasiContract — the interface contract of WASI preview 1 for an arbitrary
  host, and what follows from it for every module.

  `Wasi.Contract m host` says what a host has to respect when it answers the calls of
  module `m` to functions of the standard, whatever state it keeps and whatever it
  returns: it leaves the globals of the instance alone, it does not resize the memory,
  and a function that returns nothing through memory (`Fn.writes = false`) leaves the
  memory alone.  The same holds of a call that traps or exits: the store such a call
  leaves behind is part of the outcome of the program (`FRes.trap`, `FRes.exit`), so the
  contract speaks about it.  Nothing is assumed about results, error numbers, files or time.

  * `Wasi.host_contract`: the model of `Wasm2Lean.Wasi` satisfies the contract, in both
    of its modes.
  * `Wasi.Contract.hostOK`: a host that satisfies the contract keeps the frame relations
    that the frame analysis assigns to the imports (`Frame.HostOK`), so the frame
    contract of every function holds *for every host satisfying the contract* — not
    only for the model.

  Nothing here is trusted: the statements are about the reference semantics, the
  proofs are checked by the kernel.
-/
import Wasm2Lean.Wasi
import Wasm2Lean.Frame
namespace Wasm2Lean
namespace Wasi

variable {σ : Type}

/-- whether a function of the standard returns something through the memory of its caller -/
def Fn.writes : Fn → Bool
  | .fdAdvise | .fdAllocate | .fdClose | .fdDatasync | .fdFdstatSetFlags | .fdFilestatSetSize | .fdRenumber | .fdSync
  | .pathCreateDirectory | .pathRemoveDirectory | .pathRename | .pathUnlinkFile | .procExit | .schedYield => false
  | _ => true

/-- what a call of `fn` may do to the memory and the globals of its caller: globals,
    memory size and page limit are unchanged; a function that returns nothing through
    memory changes no byte -/
def Kept (fn : Fn) (mem : Mem) (globals : List Value) (mem' : Mem) (globals' : List Value) : Prop :=
  globals' = globals ∧ mem'.size = mem.size ∧ mem'.maxPages = mem.maxPages ∧
  (fn.writes = false → ∀ a, mem'.byte a = mem.byte a)

/-- **The interface contract of WASI preview 1, for an arbitrary host of module `m`.** -/
structure Contract (m : Module) (host : Host σ) : Prop where
  /-- the table of the instance is its own -/
  priv : host.indirect = none
  /-- a call of a function of the standard, whether it returns, traps or exits, keeps
      the memory and the globals of the caller as `Kept` says -/
  call : ∀ f fn, fnOf m f = some fn → ∀ args mem globals hs,
    match host.call f args mem globals hs with
    | .ok _ mem' globals' _ => Kept fn mem globals mem' globals'
    | .trap mem' globals' _ => Kept fn mem globals mem' globals'
    | .exit _ mem' globals' _ => Kept fn mem globals mem' globals'
    | _ => True

/-- a function that returns nothing through memory declares no range for writing -/
theorem access_writes_nil (fn : Fn) (args : List Value) (mem : Mem) (s : State) (a : Access)
    (ha : access fn args mem s = some a) (h : fn.writes = false) : a.writes = [] := by
  unfold access at ha
  split at ha <;> first
    | (simp [Fn.writes] at h; done)
    | (cases ha; rfl)
    | (cases ha)

theorem writeRanges_nil (fn : Fn) (args : List Value) (mem : Mem) (s : State) (h : fn.writes = false) :
    writeRanges fn args mem s = [] := by
  unfold writeRanges
  cases ha : access fn args mem s with
  | none => rfl
  | some a => exact access_writes_nil fn args mem s a ha h

/-- **The model satisfies the contract**, as a lenient and as a strict host. -/
theorem host_contract (m : Module) (nan : NanChoice) (strict : Bool) : Contract m (host m nan strict) where
  priv := rfl
  call := by
    intro f fn hfn args mem globals hs
    simp only [host, hfn]
    have h := hcall_contract strict fn args mem globals hs
    cases hr : hcall strict fn args mem globals hs <;> rw [hr] at h <;> try trivial
    · obtain ⟨hg, hsz, hmp, _, _, hbytes, _⟩ := h
      refine ⟨hg, hsz, hmp, fun hw a => hbytes a ?_⟩
      rw [writeRanges_nil fn args mem hs hw]
      intro r hr'
      cases hr'
    · obtain ⟨_, hm, hg, _⟩ := h
      exact ⟨hg, by rw [hm], by rw [hm], fun _ _ => by rw [hm]⟩
    · obtain ⟨_, hm, hg, _⟩ := h
      exact ⟨hg, by rw [hm], by rw [hm], fun _ _ => by rw [hm]⟩

/-! ### from the contract to frame contracts -/

/-- The effect the frame analysis assumes for import `f` is justified: `f` is in its
    own mask, and either nothing is assumed (`top`), or `f` is a function of the
    standard and the effect allows memory writes whenever the function has any. -/
def importOK (m : Module) (effs : Nat → Frame.Eff) (f : Nat) : Bool :=
  (effs f).imp.testBit f &&
  ((effs f).top ||
    match fnOf m f with
    | some fn => (effs f).wr || !fn.writes
    | none => false)

def importsOK (m : Module) (effs : Nat → Frame.Eff) (n : Nat) : Bool := (List.range n).all (importOK m effs)

/-- **A host that satisfies the contract keeps the frame relations of the imports.** -/
theorem Contract.hostOK {m : Module} {host : Host σ} (hc : Contract m host) (effs : Nat → Frame.Eff)
    (h : importsOK m effs m.nImportedFuncs = true) : Frame.HostOK m effs host := by
  refine ⟨?_, hc.priv⟩
  intro f hf args st
  have hi : importOK m effs f = true := by
    simp only [importsOK, List.all_eq_true, List.mem_range] at h
    exact h f hf
  simp only [importOK, Bool.and_eq_true] at hi
  obtain ⟨hbit, hrest⟩ := hi
  have hw : ∀ (ev : Event) (hs : σ), ev.callee = .imp f →
      Frame.Eff.WR (effs f).imp st.world ⟨hs, ev :: st.world.trace⟩ := by
    intro ev hs he
    refine ⟨⟨[ev], rfl, ?_⟩, ?_⟩
    · intro ev' h'
      have : ev' = ev := by simpa using h'
      subst this
      exact ⟨f, he, hbit⟩
    · intro h0
      rw [h0, Nat.zero_testBit] at hbit; cases hbit
  simp only [hostCall]
  by_cases htop : (effs f).top = true
  · cases host.call f args st.mem st.globals st.world.hs <;> simp only [hostRes] <;>
      first | trivial | exact ⟨hw _ _ rfl, Or.inl htop⟩
  · rw [Bool.or_eq_true] at hrest
    have hrest := hrest.resolve_left htop
    cases hfn : fnOf m f with
    | none => rw [hfn] at hrest; cases hrest
    | some fn =>
      rw [hfn] at hrest
      have hcall := hc.call f fn hfn args st.mem st.globals st.world.hs
      have keep : ∀ (mem' : Mem) (globals' : List Value) (w : World σ),
          Kept fn st.mem st.globals mem' globals' → (effs f).RF st ⟨mem', globals', w⟩ := by
        intro mem' globals' w hk
        obtain ⟨hg, hsz, hmp, hb⟩ := hk
        refine Or.inr ⟨hmp, fun _ => hsz, ?_, by rw [hg], fun i _ => by rw [hg]⟩
        intro hwf a
        refine hb ?_ a
        simp only [Bool.or_eq_true, Bool.not_eq_true'] at hrest
        cases hrest with
        | inl h1 => rw [h1] at hwf; cases hwf
        | inr h1 => exact h1
      cases hr : host.call f args st.mem st.globals st.world.hs <;> rw [hr] at hcall <;> simp only [hostRes]
      · exact ⟨hw _ _ rfl, keep _ _ _ hcall⟩
      · exact ⟨hw _ _ rfl, keep _ _ _ hcall⟩
      · exact ⟨hw _ _ rfl, keep _ _ _ hcall⟩
      · trivial
      · trivial
      · trivial

end Wasi
end Wasm2Lean
