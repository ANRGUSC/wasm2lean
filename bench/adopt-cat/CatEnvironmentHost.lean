/- Empty LANG lookup in the exact canonical cat guest.  The memory effects
   include the WASI count/size writeback, environment pointer publication,
   nul-terminated scratch copy, and the returned None record. -/
import CatEnvironmentLift772
import CatEnvironmentLift795
import CatEnvironmentLift796
import Showcase.WasiCatArguments
import Showcase.AbstractCalls

open Wasm2Lean Coreutils Wasm2Lean.Wasi
open CatEnvironmentLift772 CatEnvironmentLift795 CatEnvironmentLift796
namespace CatEnvironmentHost
set_option maxHeartbeats 600000
set_option maxRecDepth 30000
set_option Elab.async false
set_option linter.unusedSimpArgs false

def sized (m : Mem) : Mem := (m.write32 1047404 0#32).write32 1047400 0#32
def initialized (m : Mem) : Mem := (sized m).write32 1623660 1624016#32
def trace (m : Mem) (es : List Event) : List Event :=
  ⟨.imp 4, [.i32 1047404#32, .i32 1047400#32], m.pages, some [.i32 0#32]⟩ :: es

private theorem writtenHost (m : Mem) (p : Nat) (fit : p+4 ≤ m.size) :
    writeBytes m p (le 4 0) = m.write32 p 0#32 := by
  exact (Option.some.inj ((stored_word_matches_host m p 0#32 fit).symm.trans (Mem.store32_eq_some fit)))

theorem environImport : Wasi.fnOf Coreutils.module 4 = some .environSizesGet := by kernel_rfl

attribute [local irreducible] Coreutils.module Mem.load32 Mem.load8 Mem.store32 Mem.store8
  f772 f796 f795
  Mem.write32 Mem.write8 Mem.copy

@[local congr] theorem lazyCond {α : Type} (b b' : Bool) (h : b = b') (x y : α) :
    (bif b then x else y) = (bif b' then x else y) := by rw [h]
@[local congr] theorem lazyOpt {α β : Type} (x x' : Option β) (h : x = x') (f : β → α) (e : α) :
    optK x f e = optK x' f e := by rw [h]
@[local congr] theorem lazyCall {σ α : Type} (rs gs : List ValType) (r r' : FRes σ) (h : r = r')
    (ok : Tuple rs → Mem → Tuple gs → World σ → α) (trap : Store σ → α)
    (exit : BitVec 32 → Store σ → α) (oof invalid unsupported : α) :
    callRetK rs gs r ok trap exit oof invalid unsupported =
      callRetK rs gs r' ok trap exit oof invalid unsupported := by rw [h]

local macro "env_step " hs:term,+ : tactic =>
  `(tactic| (abstract_calls [$[$hs:term],*]; as_aux_lemma =>
    simp only [*, callRetK, decodeTuple, decodeVal, optK, I32.isZero_eq, I32.ofBool,
      Bool.cond_true, Bool.cond_false, Nat.reduceAdd, Nat.add_zero, Nat.zero_add,
      BitVec.reduceToNat, BitVec.reduceSetWidth, BitVec.reduceAdd, BitVec.reduceSub,
      BitVec.reduceMul, BitVec.reduceBEq, BitVec.reduceBNe, BitVec.reduceAnd,
      BitVec.reduceOr, BitVec.reduceXOr, BitVec.reduceULE, BitVec.reduceULT]))

variable (strict : Bool) (nan : NanChoice) (fuel : Nat) (stdin : List UInt8) (es : List Event)

theorem sizes (m : Mem) (fit : 1638400 ≤ m.size) :
    f772 (Wasi.host Coreutils.module nan strict) (fuel+1) m ⟨catInitial stdin,es⟩
      1047392#32 0#32 1047404#32 1047400#32 =
    .ok [.i32 0#32] ⟨sized m, [.i32 1047392#32,.i32 0#32], ⟨catInitial stdin,trace m es⟩⟩ := by
  have h1 : 1047404+4 ≤ m.size := by omega
  have h2 : 1047400+4 ≤ m.size := by omega
  have ok := cat_environ_sizes_ok strict stdin m [.i32 1047392#32,.i32 0#32] 1047404#32 1047400#32 h1 h2
  have hostEq : hostCall (Wasi.host Coreutils.module nan strict) 4 [.i32 1047404#32,.i32 1047400#32]
      ⟨m,[.i32 1047392#32,.i32 0#32],⟨catInitial stdin,es⟩⟩ =
      .ok [.i32 0#32] ⟨sized m,[.i32 1047392#32,.i32 0#32],⟨catInitial stdin,trace m es⟩⟩ := by
    simp only [hostCall, Wasi.host, environImport, ok, hostRes, sized, trace, BitVec.reduceToNat]
    rw [writtenHost _ _ h1, writtenHost _ _ (by rw [Mem.size_write32]; omega)]
  env_step @env772.eq_succ, @env772.n0.eq, hostEq

theorem initializeEnv (m : Mem) (fit : 1638400 ≤ m.size) :
    f796 (Wasi.host Coreutils.module nan strict) (fuel+2) m ⟨catInitial stdin,es⟩ 1047408#32 0#32 =
    .ok [] ⟨initialized m,[.i32 1047408#32,.i32 0#32],⟨catInitial stdin,trace m es⟩⟩ := by
  have call := sizes strict nan fuel stdin es m fit
  have count : (sized m).load32 1047404 = some 0#32 := by
    rw [Mem.load32_eq_some (by simp only [sized, Mem.size_write32]; omega)]
    simp (disch := decide) only [sized, Mem.read32_write32_disjoint]
    rw [Mem.read32_write32_same (by omega)]
  have put : (sized m).store32 1623660 1624016#32 = some (initialized m) :=
    Mem.store32_eq_some (by simp only [sized, Mem.size_write32]; omega)
  env_step @env796.eq_succ, @env796.n0.eq, @env796.n3.eq, call, count, put

theorem initializeOnce (m : Mem) (fit : 1638400 ≤ m.size) (sentinel : m.load32 1623660 = some 4294967295#32) :
    f795 (Wasi.host Coreutils.module nan strict) (fuel+3) m ⟨catInitial stdin,es⟩ 1047408#32 0#32 =
    .ok [] ⟨initialized m,[.i32 1047408#32,.i32 0#32],⟨catInitial stdin,trace m es⟩⟩ := by
  have call := initializeEnv strict nan fuel stdin es m fit
  env_step @env795.eq_succ, @env795.n0.eq, @env795.n1.eq, sentinel, call


#print axioms initializeOnce
end CatEnvironmentHost
