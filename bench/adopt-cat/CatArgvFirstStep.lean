/- First actual argv initialization step: the compiled thunk reaches allocation
with the argc and byte capacity written by the frozen WASI argument service. -/
import Coreutils
import Showcase.WasiCatArguments
import Showcase.WasiFrameWrites

open Wasm2Lean
namespace CatArgvFirstStep
open Wasi
set_option linter.all false

def lengths (m : Mem) : Mem :=
  writeBytes (writeBytes m 1048364 (le 4 1)) 1048352 (le 4 4)

def queried (m : Mem) (input : List UInt8) (tr : List Event) : World Wasi.State :=
  ⟨catInitial input, ⟨.imp 0, [.i32 1048364#32, .i32 1048352#32], m.pages, some [.i32 0#32]⟩ :: tr⟩

theorem reaches_vector_allocation (strict : Bool) (nan : NanChoice) (fuel : Nat)
    (m : Mem) (input : List UInt8) (tr : List Event) (g1 : BitVec 32) (fit : 1048368 ≤ m.size) :
    Coreutils.f658 (Wasi.host Coreutils.module nan strict) (fuel+1) m ⟨catInitial input, tr⟩
      1048368#32 g1 1048372#32 =
    Coreutils.f658.n3 (Wasi.host Coreutils.module nan strict) fuel (lengths m) (queried m input tr)
      1048352#32 g1 1048372#32 1048352#32 1#32 4#32 4#32
      0#32 0#32 0#32 0#32 0#32 0#32 0#32 0#32 0#32 0#64 := by
  have moduleImport : Wasi.fnOf Coreutils.module 0 = some .argsSizesGet := by kernel_rfl
  have ea : (1048364#32).toNat + 4 ≤ m.size := fit
  have eb : (1048352#32).toNat + 4 ≤ m.size := by change 1048356 ≤ m.size; omega
  have ok := cat_sizes_ok strict input m [.i32 1048352#32, .i32 g1] _ _ ea eb
  have called : hostCall (Wasi.host Coreutils.module nan strict) 0 [.i32 1048364#32, .i32 1048352#32]
      ⟨m, [.i32 1048352#32, .i32 g1], ⟨catInitial input, tr⟩⟩ =
    .ok [.i32 0#32] ⟨lengths m, [.i32 1048352#32, .i32 g1], queried m input tr⟩ := by
    simp only [hostCall, Wasi.host, moduleImport, ok]
    rfl
  have argc : (lengths m).load32 1048364 = some 1#32 := by
    unfold lengths
    rw [load32_after_away _ _ _ _ (Or.inr (by decide))]
    exact load_written_word _ _ 1#32 ea
  have chars : (lengths m).load32 1048352 = some 4#32 := by
    unfold lengths
    exact load_written_word _ _ 4#32 (by rw [size_writeBytes]; exact eb)
  rw [Coreutils.f658.eq_succ, Coreutils.f658.n0.eq]
  simp only [BitVec.reduceSub, BitVec.reduceAdd, called, callRetK, decodeTuple, decodeVal,
    I32.isZero_eq, BitVec.reduceBEq, Bool.cond_true, Bool.cond_false, BitVec.toNat_ofNat,
    Nat.reducePow, Nat.reduceMod, Nat.reduceAdd, Nat.add_zero, argc, chars, optK, I32.ofBool,
    show BitVec.ult 1073741823#32 1#32 = false from by decide,
    show I32.shl 1#32 2#32 = 4#32 from by decide,
    show BitVec.ule 2147483645#32 4#32 = false from by decide]

#print axioms reaches_vector_allocation
theorem argument_size_writes_preserve_heap_word (m : Mem) (a : Nat) (above : 1624084 ≤ a) :
    (lengths m).load32 a = m.load32 a := by
  have leave (q : Mem) (p v : Nat) (apart : p + 4 ≤ a) :
      (writeBytes q p (le 4 v)).load32 a = q.load32 a := by
    apply load32_after_away
    exact Or.inr (by simpa [le] using apart)
  unfold lengths
  rw [leave _ _ _ (by omega), leave _ _ _ (by omega)]

#print axioms argument_size_writes_preserve_heap_word
end CatArgvFirstStep
