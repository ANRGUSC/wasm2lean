/-
  Wasm2Lean.WasiFullContract — the interface contract of all 46 functions of WASI preview 1,
  for an arbitrary host.

  The counterpart of `Wasm2Lean.WasiContract` with the 12 functions that `Wasi.Fn` lacks.

  * `host_contract`: `WasiFull.host` satisfies the contract, with any switches.
  * `Contract.base`: a host that satisfies it satisfies `Wasi.Contract`.  So the frame
    contracts that the lifter emits (`wasi.frame`: "for every host that satisfies
    `Wasi.Contract`") hold under `WasiFull.host` as they are (`host_base_contract`).
  * `Contract.hostOK`: the frame relations of the imports, with the 12 functions counted.

  Nothing here is trusted.
-/
import Wasm2Lean.WasiContract
import Wasm2Lean.WasiFull
namespace Wasm2Lean
namespace WasiFull
open Wasi

variable {σ : Type}

/-- whether a function returns something through the memory of its caller (the sockets of an
    arbitrary host may, though the model has none) -/
def Ext.writes : Ext → Bool
  | .pathReadlink | .pollOneoff | .sockAccept | .sockRecv | .sockSend => true
  | _ => false

def Fn.writes : Fn → Bool
  | .base f => f.writes
  | .ext f => f.writes

/-- what a call of `fn` may do to the memory and the globals of its caller (`Wasi.Kept`) -/
def Kept (fn : Fn) (mem : Mem) (globals : List Value) (mem' : Mem) (globals' : List Value) : Prop :=
  globals' = globals ∧ mem'.size = mem.size ∧ mem'.maxPages = mem.maxPages ∧
  (fn.writes = false → ∀ a, mem'.byte a = mem.byte a)

/-- **The interface contract of WASI preview 1, for an arbitrary host of module `m`.** -/
structure Contract (m : Module) (host : Host σ) : Prop where
  priv : host.indirect = none
  call : ∀ f fn, fnOf m f = some fn → ∀ args mem globals hs,
    match host.call f args mem globals hs with
    | .ok _ mem' globals' _ => Kept fn mem globals mem' globals'
    | .trap mem' globals' _ => Kept fn mem globals mem' globals'
    | .exit _ mem' globals' _ => Kept fn mem globals mem' globals'
    | _ => True

theorem extAccess_writes_nil (f : Ext) (args : List Value) (a : Access) (ha : extAccess f args = some a) (h : f.writes = false) :
    a.writes = [] := by
  unfold extAccess at ha
  split at ha <;> first
    | (simp [Ext.writes] at h; done)
    | (cases ha; rfl)
    | (cases ha)

theorem writeRanges_nil (fn : Fn) (args : List Value) (mem : Mem) (s : State) (h : fn.writes = false) :
    writeRanges fn args mem s = [] := by
  unfold writeRanges
  cases ha : access fn args mem s with
  | none => rfl
  | some a =>
    cases fn with
    | base f => exact Wasi.access_writes_nil f args mem s.base a ha h
    | ext f => exact extAccess_writes_nil f args a ha h

/-- **The model satisfies the contract**, with any switches. -/
theorem host_contract (m : Module) (nan : NanChoice) (strict rich : Bool) : Contract m (host m nan strict rich) where
  priv := rfl
  call := by
    intro f fn hfn args mem globals hs
    simp only [host, hfn]
    have h := hcall_contract rich strict fn args mem globals hs
    cases hr : hcall rich strict fn args mem globals hs <;> rw [hr] at h <;> try trivial
    · obtain ⟨hg, hsz, hmp, _, _, hbytes, _⟩ := h
      refine ⟨hg, hsz, hmp, fun hw a => hbytes a ?_⟩
      rw [writeRanges_nil fn args mem hs hw]
      intro r hr'
      cases hr'
    · obtain ⟨_, hm, hg, _⟩ := h
      exact ⟨hg, by rw [hm], by rw [hm], fun _ _ => by rw [hm]⟩
    · obtain ⟨_, hm, hg, _⟩ := h
      exact ⟨hg, by rw [hm], by rw [hm], fun _ _ => by rw [hm]⟩

theorem fnOf_base {m : Module} {f : Nat} {fn : Wasi.Fn} (h : Wasi.fnOf m f = some fn) : fnOf m f = some (.base fn) := by
  simp only [Wasi.fnOf] at h
  simp only [fnOf]
  cases hi : (funcImports m)[f]? with
  | none => rw [hi] at h; cases h
  | some i =>
    rw [hi] at h
    simp only [Option.bind_some] at h ⊢
    simp only [Fn.ofImport, h]

/-- **A host that satisfies the contract of the 46 functions satisfies that of the 34.** -/
theorem Contract.base {m : Module} {host : Host σ} (hc : Contract m host) : Wasi.Contract m host where
  priv := hc.priv
  call := by
    intro f fn hfn args mem globals hs
    have h := hc.call f (.base fn) (fnOf_base hfn) args mem globals hs
    cases hr : host.call f args mem globals hs <;> rw [hr] at h <;> exact h

/-- the frame contracts that the lifter emits hold under this model -/
theorem host_base_contract (m : Module) (nan : NanChoice) (strict rich : Bool) : Wasi.Contract m (host m nan strict rich) :=
  (host_contract m nan strict rich).base

/-! ### from the contract to frame contracts (`Wasi.importOK`, `Wasi.Contract.hostOK`) -/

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

end WasiFull
end Wasm2Lean
