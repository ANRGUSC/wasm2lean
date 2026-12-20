/- Exact compiled coreutils main entry on the initial argument Once-cell path. -/
import Coreutils
import Showcase.WasiWordBridge
import Showcase.WasiFrameWrites

open Wasm2Lean
namespace CatMainFirstStep
open Wasi

def argsCallback (m : Mem) : Mem := writeBytes m 1048512 (le 4 1623424)

theorem main_enters_initialized_arguments {σ : Type} (host : Host σ) (fuel : Nat)
    (m mi : Mem) (w wi : World σ) (g1 : BitVec 32)
    (startupFlag : m.load8 1623436 = some 0#8)
    (frame : 1048516 ≤ m.size)
    (initialized : Coreutils.f100 host fuel (argsCallback m) w 1048384#32 g1 1048512#32 =
      .ok [] ⟨mi, [.i32 1048384#32, .i32 g1], wi⟩) :
    Coreutils.f99 host (fuel+1) m w 1048560#32 g1 =
      Coreutils.f99.n1 host fuel mi wi 1048384#32 g1 1048384#32
        0#32 0#32 0#32 0#32 0#32 0#32 0#32 0#32 0#32 0#32 0#32 0#32 0#64 := by
  have cb := stored_word_matches_host m 1048512 1623424#32 frame
  rw [Coreutils.f99.eq_succ, Coreutils.f99.n0.eq]
  simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.zero_add, Nat.reduceAdd,
    BitVec.reduceSub, BitVec.reduceAdd, startupFlag, optK,
    (show BitVec.setWidth 32 0#8 = 0#32 from rfl), BitVec.reduceBEq,
    I32.ofBool, I32.isZero_eq, Bool.cond_true, Bool.cond_false, cb]
  change Coreutils.f100 _ _ (writeBytes m 1048512 (le 4 1623424)) _ _ _ _ = _ at initialized
  rw [initialized]
  simp only [callRetK, decodeTuple, decodeVal]

def oncePrepared (m : Mem) : Mem :=
  writeBytes (writeBytes m 1623436 [2]) 1048512 (le 4 0)

theorem argument_once_calls_init_node {σ : Type} (host : Host σ) (fuel : Nat)
    (m : Mem) (w : World σ) (g1 : BitVec 32)
    (flag : m.load8 1623436 = some 0#8)
    (callback : m.load32 1048512 = some 1623424#32)
    (fit : 1623440 ≤ m.size) :
    Coreutils.f100 host (fuel+1) m w 1048384#32 g1 1048512#32 =
      Coreutils.f100.n5 host fuel (oncePrepared m) w 1048368#32 g1
        1048512#32 1048368#32 0#32 1623424#32 := by
  let marked := writeBytes m 1623436 [UInt8.ofNat 2]
  have lock := byte_store_matches m 1623436 2#8 (by omega)
  have keep : marked.load32 1048512 = some 1623424#32 := by
    rw [show marked.load32 1048512 = m.load32 1048512 from load32_after_away _ _ _ _ (Or.inl (by decide))]
    exact callback
  have clear := stored_word_matches_host marked 1048512 0#32
    (by dsimp only [marked]; rw [size_writeBytes]; omega)
  rw [Coreutils.f100.eq_succ, Coreutils.f100.n0.eq]
  simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.zero_add, Nat.add_zero,
    flag, optK, BitVec.reduceSub, (show BitVec.setWidth 32 0#8 = 0#32 from rfl),
    (show BitVec.ult 0#32 2#32 = true from by decide), I32.ofBool, I32.isZero_eq,
    BitVec.reduceBEq, Bool.cond_false, Bool.cond_true, Coreutils.f100.n1.eq,
    (show BitVec.setWidth 8 2#32 = 2#8 from rfl), lock]
  dsimp only [marked] at keep clear
  rw [keep]
  simp only [optK, clear, I32.ofBool, I32.isZero_eq, BitVec.reduceBEq,
    (show (0#32 != 1#32) = true from by decide), Bool.cond_false, Bool.cond_true]
  rfl

#print axioms argument_once_calls_init_node
#print axioms main_enters_initialized_arguments
end CatMainFirstStep
