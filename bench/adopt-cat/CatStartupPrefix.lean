/- Execute the canonical CRT initialization and empty constructor list. -/
import Coreutils
import CatInitialMachine
import Showcase.WasiFrameWrites

open Wasm2Lean
namespace CatStartupPrefix
open Wasi
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option linter.all false

def word (m : Mem) (a : Nat) (v : BitVec 32) : Mem := writeBytes m a (le 4 v.toNat)
theorem size_word (m : Mem) (a : Nat) (v : BitVec 32) : (word m a v).size = m.size :=
  size_writeBytes _ _ _

theorem wordStore (m : Mem) (a : Nat) (v : BitVec 32) (fits : a+4 ≤ m.size) :
    m.store32 a v = some (word m a v) := stored_word_matches_host _ _ _ fits

def initGuarded (m : Mem) : Mem := word m 1623672 1#32
def initAlloc (m : Mem) : Mem :=
  let m1 := word m 1624024 1624024#32
  let m2 := word m1 1624080 0#32
  let m3 := word m2 1624076 1048576#32
  let m4 := word m3 1624072 1048576#32
  let m5 := word m4 1624032 1624024#32
  let m6 := word m5 1624028 1624024#32
  let m7 := word m6 1624036 0#32
  word m7 1623664 1048576#32

/-- With the canonical stack pointer, deterministic bookkeeping initialization
    touches neither the host world nor global registers. -/
theorem initialise {σ : Type} (host : Host σ) (fuel : Nat) (m : Mem) (w : World σ)
    (fit : 1624084 ≤ m.size) (empty : m.load32 1624020 = some 0#32) :
    Coreutils.f794 host (fuel+1) m w 1048576#32 0#32 =
      .ok [] ⟨initAlloc m, [.i32 1048576#32, .i32 0#32], w⟩ := by
  let m1 := word m 1624024 1624024#32
  let m2 := word m1 1624080 0#32
  let m3 := word m2 1624076 1048576#32
  let m4 := word m3 1624072 1048576#32
  let m5 := word m4 1624032 1624024#32
  let m6 := word m5 1624028 1624024#32
  let m7 := word m6 1624036 0#32
  have h1 : m.store32 1624024 1624024#32 = some m1 := wordStore _ _ _ (by omega)
  have h2 : m1.store32 1624080 0#32 = some m2 := wordStore _ _ _ (by simp [m1, size_word]; omega)
  have h3 : m2.store32 1624076 1048576#32 = some m3 := wordStore _ _ _ (by simp [m1,m2,size_word]; omega)
  have h4 : m3.store32 1624072 1048576#32 = some m4 := wordStore _ _ _ (by simp [m1,m2,m3,size_word]; omega)
  have h5 : m4.store32 1624032 1624024#32 = some m5 := wordStore _ _ _ (by simp [m1,m2,m3,m4,size_word]; omega)
  have h6 : m5.store32 1624028 1624024#32 = some m6 := wordStore _ _ _ (by simp [m1,m2,m3,m4,m5,size_word]; omega)
  have h7 : m6.store32 1624036 0#32 = some m7 := wordStore _ _ _ (by simp [m1,m2,m3,m4,m5,m6,size_word]; omega)
  have h8 : m7.store32 1623664 1048576#32 = some (initAlloc m) :=
    wordStore _ _ _ (by simp [m1,m2,m3,m4,m5,m6,m7,size_word]; omega)
  have left (q : Mem) (a : Nat) (v : BitVec 32) (away : 1624024 ≤ a) :
      (word q a v).load32 1624020 = q.load32 1624020 :=
    load32_after_away _ _ _ _ (Or.inl (by omega))
  have load : m6.load32 1624020 = some 0#32 := by
    dsimp only [m6,m5,m4,m3,m2,m1]
    rw [left _ _ _ (by decide), left _ _ _ (by decide), left _ _ _ (by decide),
        left _ _ _ (by decide), left _ _ _ (by decide), left _ _ _ (by decide), empty]
  have small : BitVec.ult 1048576#32 8388608#32 = true := by decide
  rw [Coreutils.f794.eq_succ, Coreutils.f794.n0.eq]
  simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.reduceAdd,
    h1, h2, h3, h4, h5, h6, h7, h8, load, optK, I32.ofBool, I32.isZero_eq,
    BitVec.reduceBEq, BitVec.reduceSub, small, sealv_eq,
    Bool.cond_true, Bool.cond_false, Coreutils.f794.n2.eq]

theorem constructors {σ : Type} (host : Host σ) (fuel : Nat) (m : Mem) (w : World σ) (sp g1 : BitVec 32) :
    Coreutils.f14 host (fuel+1) m w sp g1 = .ok [] ⟨m, [.i32 sp, .i32 g1], w⟩ := by
  rw [Coreutils.f14.eq_succ, Coreutils.f14.n0.eq]

/-- Discharge the exact guard write and allocator initialization from the
    real instantiated guest memory and concrete argv/env/db of the WASI model. -/
theorem from_initial_memory (strict : Bool) (nan : NanChoice) (fuel : Nat) (input : List UInt8) :
    let m := (Coreutils.module.initStore (catInitial input)).mem
    let w : World State := ⟨catInitial input, []⟩
    m.load32 1623672 = some 0#32 ∧
    m.store32 1623672 1#32 = some (initGuarded m) ∧
    Coreutils.f794 (Wasi.host Coreutils.module nan strict) (fuel+1) (initGuarded m) w 1048576#32 0#32 =
      .ok [] ⟨initAlloc (initGuarded m), [.i32 1048576#32, .i32 0#32], w⟩ := by
  let m := (Coreutils.module.initStore (catInitial input)).mem
  have hsize : m.size = 1638400 := by
    rw [show m.size = _ from init_memory_size _ _, CatInitialMachine.exact_mem_pages]
    rfl
  dsimp only
  refine ⟨CatInitialMachine.guard_zero input, wordStore _ _ _ (by change 1623676 ≤ m.size; omega), ?_⟩
  apply initialise
  · change 1624084 ≤ (initGuarded m).size
    rw [initGuarded, size_word, hsize]; decide
  · change (initGuarded m).load32 1624020 = _
    rw [show (initGuarded m).load32 1624020 = m.load32 1624020 from
          load32_after_away _ _ _ _ (Or.inr (by decide))]
    exact CatInitialMachine.zero_load32_of_tail m 1624020 (by omega)
      (fun i hi => CatInitialMachine.zero_byte_after_data input i (by omega))

#print axioms initialise
#print axioms constructors
#print axioms from_initial_memory
end CatStartupPrefix
