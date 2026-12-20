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
attribute [local irreducible] Coreutils.f22 Coreutils.f658.n11 Coreutils.f658.n12 Coreutils.f658.n15
/-- Once args_get succeeds, the compiled one-element argv allocates exactly
one 12-byte Rust String slot and writes its vector builder header before processing it. -/
theorem one_item_vector_header {σ : Type} (host : Host σ) (fuel : Nat)
    (m ma m1 m2 m3 : Mem) (w : World σ) (g1 p b vec : BitVec 32)
    (nonzero : vec ≠ 0#32)
    (allocate : Coreutils.f22 host fuel m w 1048352#32 g1 12#32 4#32 =
      .ok [.i32 vec] ⟨ma, [.i32 1048352#32, .i32 g1], w⟩)
    (count : ma.store32 1048360 0#32 = some m1)
    (dataPtr : m1.store32 1048356 vec = some m2)
    (cap : m2.store32 1048352 1#32 = some m3) :
    Coreutils.f658.n9 host fuel m w 1048352#32 g1 1048372#32 1048352#32 1#32 4#32 4#32
      p 1#32 b 0#32 0#32 0#32 0#32 0#32 0#32 0#64 =
    Coreutils.f658.n15 host fuel fuel m3 w 1048352#32 g1 1048372#32 1048352#32 1#32 4#32 4#32
      p 1#32 b 0#32 8#32 vec p 0#32 0#32 0#64 := by
  have nz : (vec == 0#32) = false := beq_eq_false_iff_ne.mpr nonzero
  rw [Coreutils.f658.n9.eq]
  simp only [show BitVec.ule 178956971#32 1#32 = false from by decide,
    BitVec.reduceMul, I32.ofBool, I32.isZero_eq, BitVec.reduceBEq, Bool.cond_true, Bool.cond_false,
    Coreutils.f658.n11.eq, allocate, callRetK, decodeTuple, decodeVal, nz,
    Coreutils.f658.n12.eq, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.reduceAdd,
    Nat.add_zero, optK, count, dataPtr, cap]

#print axioms one_item_vector_header

attribute [local irreducible] Coreutils.f810 Coreutils.f813 Coreutils.f658.n17 Coreutils.f658.n18
/-- Actual first element construction reads the selected argument pointer,
takes the measured length three, and copies exactly those three bytes. -/
theorem copy_single_argument {σ : Type} (host : Host σ) (fuel loopFuel : Nat)
    (m ma mc : Mem) (w : World σ) (g1 p b vec payload : BitVec 32)
    (pointer : m.load32 p.toNat = some b) (nonzero : payload ≠ 0#32)
    (length : Coreutils.f810 host fuel m w 1048352#32 g1 b =
      .ok [.i32 3#32] ⟨m, [.i32 1048352#32, .i32 g1], w⟩)
    (allocated : Coreutils.f813 host fuel m w 1048352#32 g1 3#32 =
      .ok [.i32 payload] ⟨ma, [.i32 1048352#32, .i32 g1], w⟩)
    (copied : ma.copy payload.toNat b.toNat 3 = some mc) :
    Coreutils.f658.n15 host fuel (loopFuel+1) m w 1048352#32 g1
      1048372#32 1048352#32 1#32 4#32 4#32 p 1#32 b 0#32 8#32 vec p 0#32 0#32 0#64 =
    Coreutils.f658.n17 host fuel loopFuel mc w 1048352#32 g1
      1048372#32 1048352#32 3#32 4#32 4#32 p 1#32 b 0#32 8#32 vec p payload b 0#64 := by
  have nz : (payload == 0#32) = false := beq_eq_false_iff_ne.mpr nonzero
  rw [Coreutils.f658.n15.eq_succ]
  simp only [Nat.add_zero, pointer, optK, callRetK, decodeTuple, decodeVal, length,
    allocated, copied, I32.ofBool, I32.isZero_eq, BitVec.reduceBEq, Bool.cond_true,
    Bool.cond_false, nz, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]

#print axioms copy_single_argument

attribute [local irreducible] Coreutils.f332 Coreutils.f658.n14
/-- A single available vector slot prevents reallocation. The three Rust
String fields and one-item length are installed before the exact cleanup path. -/
theorem installs_single_string {σ : Type} (host : Host σ) (fuel lf : Nat)
    (m m1 m2 m3 m4 : Mem) (w : World σ) (g1 p b vec payload : BitVec 32)
    (header : m.load32 1048352 = some 1#32)
    (sLen : m.store32 (vec+8#32).toNat 3#32 = some m1)
    (sPtr : m1.store32 (vec+4#32).toNat payload = some m2)
    (sCap : m2.store32 vec.toNat 3#32 = some m3)
    (sCount : m3.store32 1048360 1#32 = some m4) :
    Coreutils.f658.n17 host fuel lf m w 1048352#32 g1
      1048372#32 1048352#32 3#32 4#32 4#32 p 1#32 b 0#32 8#32 vec p payload b 0#64 =
    Coreutils.f658.n14 host fuel m4 w 1048352#32 g1
      1048372#32 1048352#32 3#32 0#32 4#32 p 1#32 b 1#32 20#32 vec (p+4#32)
      payload (vec+8#32) 0#64 := by
  have q1 : (vec + 8#32) + 4294967292#32 = vec + 4#32 := by rw [BitVec.add_assoc]; rfl
  have q2 : (vec + 8#32) + 4294967288#32 = vec := by rw [BitVec.add_assoc]; simp
  rw [Coreutils.f658.n17.eq]
  simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.add_zero, header, optK,
    show ((0#32) != (1#32)) = true from by decide, I32.ofBool, I32.isZero_eq,
    BitVec.reduceBEq, Bool.cond_false, Bool.cond_true]
  rw [Coreutils.f658.n20.eq]
  simp only [q1, q2, Nat.add_zero, sLen, sPtr, sCap, sCount, optK,
    BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.reduceAdd, BitVec.reduceAdd,
    I32.isZero_eq, BitVec.reduceBEq, Bool.cond_true, Coreutils.f658.n23.eq]

#print axioms installs_single_string

end CatArgvFirstStep
