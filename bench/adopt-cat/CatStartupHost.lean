/- Only the two imports observed in the locale/applet startup helpers
   may return normally in this restricted host. A kernel proof against
   it transfers to the complete Preview 1 model for every stdin and
   prior trace. No claim is made about paths that call another import
   or about failure outcomes. -/
import Coreutils
import Showcase.WasiCatArguments
import Wasm2Lean.HostRefinement

open Wasm2Lean Wasm2Lean.Wasi Wasm2Lean.HostRefinement
namespace CatStartupHost
set_option maxRecDepth 100000
set_option maxHeartbeats 800000
attribute [local irreducible] Coreutils.module Wasi.hcall

def envArgs : List Value := [.i32 1047404#32, .i32 1047400#32]
def statArgs : List Value := [.i32 1#32, .i32 980936#32]

def envMem (m : Mem) : Mem :=
  writeBytes (writeBytes m 1047404 (le 4 0)) 1047400 (le 4 0)

def statMem (m : Mem) : Mem :=
  writeBytes m 980936 (le 2 0 ++ le 2 0 ++ le 4 0 ++ le 8 allRights ++ le 8 allRights)

/-- The reduced host explicitly rejects any call outside its two allowed
    concrete actions. In particular it cannot read or write standard I/O. -/
def restricted (nan : NanChoice) : Host Unit :=
  { call := fun f args mem globals _ =>
    if f = 4 ∧ args = envArgs ∧ 1047408 ≤ mem.size then
      .ok [.i32 0#32] (envMem mem) globals ()
    else if f = 6 ∧ args = statArgs ∧ 980960 ≤ mem.size then
      .ok [.i32 0#32] (statMem mem) globals ()
    else .unsupported
    nan := nan
    indirect := none }

def world (stdin : List UInt8) (prior : List Event) (w : World Unit) : World State :=
  ⟨catInitial stdin, w.trace ++ prior⟩

theorem imports (strict : Bool) (nan : NanChoice) (stdin : List UInt8) (prior : List Event)
    (f : Nat) (args : List Value) (st : Store Unit) :
    CallRelated (world stdin prior) (hostCallD (restricted nan) f args st)
      (hostCallD (Wasi.host Coreutils.module nan strict) f args (mapStore (world stdin prior) st)) := by
  obtain ⟨m, g, ⟨⟨⟩, trace⟩⟩ := st
  have envImport : fnOf Coreutils.module 4 = some .environSizesGet := by kernel_rfl
  have statImport : fnOf Coreutils.module 6 = some .fdFdstatGet := by kernel_rfl
  by_cases h : f = 4 ∧ args = envArgs ∧ 1047408 ≤ m.size
  · simp only [hostCallD, restricted, ite_eq_left h, mapStore, Wasi.host, world]
    obtain ⟨rfl, rfl, fit⟩ := h
    have ok := cat_environ_sizes_ok strict stdin m g 1047404#32 1047400#32
      (by simpa using fit) (by simp only [BitVec.reduceToNat]; omega)
    simp only [envArgs, envImport, ok, envMem, CallRelated, mapStore, world, List.cons_append, BitVec.reduceToNat]
  · by_cases h' : f = 6 ∧ args = statArgs ∧ 980960 ≤ m.size
    · simp only [hostCallD, restricted, ite_eq_right h, ite_eq_left h', mapStore, Wasi.host, world]
      obtain ⟨rfl, rfl, fit⟩ := h'
      have ok := cat_fdstat_stdio strict stdin m g 1#32 980936#32 (Or.inr rfl)
        (by simpa using fit)
      simp only [statArgs, statImport, ok, statMem, CallRelated, mapStore, world, List.cons_append, BitVec.reduceToNat]
    · simp only [hostCallD, restricted, ite_eq_right h, ite_eq_right h', CallRelated]

/-- One successful restricted-host trace proves the same helper return
    for arbitrary standard input, either WASI fault policy, and arbitrary
    preexisting trace. The input bytes are never examined by the helper. -/
theorem transfer (strict : Bool) (nan : NanChoice) (stdin : List UInt8) (prior : List Event)
    (fuel f : Nat) (args vals : List Value) (m m' : Mem) (g g' : List Value) (events : List Event)
    (ok : invoke (restricted nan) fuel Coreutils.module f args ⟨m, g, ⟨(), []⟩⟩ =
      .ok vals ⟨m', g', ⟨(), events⟩⟩) :
    invoke (Wasi.host Coreutils.module nan strict) fuel Coreutils.module f args
      ⟨m, g, ⟨catInitial stdin, prior⟩⟩ =
      .ok vals ⟨m', g', ⟨catInitial stdin, events ++ prior⟩⟩ := by
  exact invoke_ok (world stdin prior) Coreutils.module (restricted nan)
    (Wasi.host Coreutils.module nan strict) rfl rfl rfl rfl
    (imports strict nan stdin prior) fuel f args vals _ _ ok

#print axioms transfer
end CatStartupHost
