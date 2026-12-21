/- Concrete table targets in the canonical normalized uutils artifact.
   The applet selector's derivation from no-option argv is not assumed proved. -/
import Coreutils
open Wasm2Lean
namespace CatEntry

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option linter.all false

theorem table_static : Coreutils.module.staticTable = true := by kernel_rfl
theorem slot31 : tableLookup Coreutils.module.elems 31 = some 99 := by
  rw [tableLookup_eq]
  kernel_rfl
theorem slot96 : tableLookup Coreutils.module.elems 96 = some 17 := by
  rw [tableLookup_eq]
  kernel_rfl

theorem signature99 : Coreutils.module.funcType 99 = some ⟨[], [.i32]⟩ := by kernel_rfl
theorem signature17 : Coreutils.module.funcType 17 = some ⟨[.i32], [.i32]⟩ := by kernel_rfl
theorem notImported99 : ¬ 99 < Coreutils.module.nImportedFuncs := by
  have h : Coreutils.module.nImportedFuncs = 14 := by kernel_rfl
  rw [h]; decide
theorem notImported17 : ¬ 17 < Coreutils.module.nImportedFuncs := by
  have h : Coreutils.module.nImportedFuncs = 14 := by kernel_rfl
  rw [h]; decide

/-- Actual startup calls the Rust trampoline with the selector 31. This
    resolves its typed indirect call to the exact compiled coreutils main. -/
theorem main_slot (strict : Bool) (nan : NanChoice) (fuel : Nat) (st : Store Wasi.State) :
    callIndirectFn (mkEnv Coreutils.module (Wasi.host Coreutils.module nan strict) fuel)
      0 ⟨[], [.i32]⟩ 31#32 [] st =
    invoke (Wasi.host Coreutils.module nan strict) fuel Coreutils.module 99 [] st := by
  simp only [callIndirectFn, mkEnv, Wasi.host, table_static, slot31,
    signature99, callFn, notImported99, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
    Nat.not_lt_zero, Bool.false_eq_true, not_false_eq_true, false_or, ↓reduceIte]
  rfl

/-- The static applet table selects cat only when the dynamic caller supplies 96. -/
theorem applet_slot (strict : Bool) (nan : NanChoice) (fuel : Nat) (st : Store Wasi.State)
    (a : BitVec 32) :
    callIndirectFn (mkEnv Coreutils.module (Wasi.host Coreutils.module nan strict) fuel)
      0 ⟨[.i32], [.i32]⟩ 96#32 [.i32 a] st =
    invoke (Wasi.host Coreutils.module nan strict) fuel Coreutils.module 17 [.i32 a] st := by
  simp only [callIndirectFn, mkEnv, Wasi.host, table_static, slot96,
    signature17, callFn, notImported17, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
    Nat.not_lt_zero, Bool.false_eq_true, not_false_eq_true, false_or, ↓reduceIte]
  rfl

theorem trampoline_main (strict : Bool) (nan : NanChoice) (fuel : Nat)
    (m m' : Mem) (w w' : World Wasi.State) (g0 g1 g0' g1' result : BitVec 32)
    (hmain : invoke (Wasi.host Coreutils.module nan strict) fuel Coreutils.module 99 []
      ⟨m, [.i32 g0, .i32 g1], w⟩ = .ok [.i32 result] ⟨m', [.i32 g0', .i32 g1'], w'⟩) :
    Coreutils.f97 (Wasi.host Coreutils.module nan strict) (fuel+1) m w g0 g1 31#32 =
       .ok [.i32 result] ⟨m', [.i32 g0', .i32 g1'], w'⟩ := by
  rw [Coreutils.f97.eq_succ, Coreutils.f97.n0.eq, main_slot, hmain]
  rfl

#print axioms main_slot
#print axioms applet_slot
#print axioms trampoline_main
/-- A second start traps if the exact compiled one-time guard is already set. -/
theorem start_guard {σ : Type} (host : Host σ) (fuel : Nat) (m : Mem) (w : World σ)
    (g0 g1 : BitVec 32)
    (set : m.load32 (g1+1623672#32).toNat = some 1#32) :
    Coreutils.f16 host (fuel+1) m w g0 g1 = .trap ⟨m, [.i32 g0, .i32 g1], w⟩ := by
  rw [Coreutils.f16.eq_succ, Coreutils.f16.n0.eq]
  rw [Nat.add_zero, set]
  simp only [optK, I32.isZero_eq, BitVec.reduceBEq, Bool.cond_false, Bool.cond_true]
  exact Coreutils.f16.n1.eq _ _ _ _ _ _ _

/-- Exact normal-return root composition with explicit initialization,
    main, and destructor contracts. It does not discharge those contracts. -/
theorem start_zero_return {σ : Type} (host : Host σ) (fuel : Nat)
    (m m0 m1 m2 m3 m4 : Mem) (w w1 w2 w3 w4 : World σ) (g0 g1 : BitVec 32)
    (guard : m.load32 (g1+1623672#32).toNat = some 0#32)
    (mark : m.store32 (g1+1623672#32).toNat 1#32 = some m0)
    (init : Coreutils.f794 host fuel m0 w g0 g1 = .ok [] ⟨m1, [.i32 g0, .i32 g1], w1⟩)
    (ctors : Coreutils.f14 host fuel m1 w1 g0 g1 = .ok [] ⟨m2, [.i32 g0, .i32 g1], w2⟩)
    (run : Coreutils.f126 host fuel m2 w2 g0 g1 = .ok [.i32 0#32] ⟨m3, [.i32 g0, .i32 g1], w3⟩)
    (dtors : Coreutils.f799 host fuel m3 w3 g0 g1 = .ok [] ⟨m4, [.i32 g0, .i32 g1], w4⟩) :
    Coreutils.f16 host (fuel+1) m w g0 g1 = .ok [] ⟨m4, [.i32 g0, .i32 g1], w4⟩ := by
  rw [Coreutils.f16.eq_succ, Coreutils.f16.n0.eq]
  rw [Nat.add_zero, guard]
  simp only [optK, I32.isZero_eq, BitVec.reduceBEq, Bool.cond_true, mark,
    init, callRetK, decodeTuple, decodeVal, ctors, run, dtors]

#print axioms start_guard
#print axioms start_zero_return


/-- Exact argument-frame construction and typed call from the coreutils
    dispatch node when the selector is 96. Exposes all allocation and
    memory writes; does not assume they are irrelevant. -/
theorem dispatch_cat (strict : Bool) (nan : NanChoice) (fuel : Nat)
    (mem m2 m5 m6 m7 m8 m9 m10 m11 m12 m13 m15 : Mem)
    (w w4 w17 : World Wasi.State) (g0 g1 g0' g1' g0'' g1'' : BitVec 32)
    (l0 l1 l2 l3 l4 l5 l7 l8 l9 l10 l11 l12 : BitVec 32) (l13 : BitVec 64)
    (ptr code : BitVec 32)
    (nonzero : ptr ≠ 0#32) (validCode : code.toNat ≤ 255)
    (alloc : Coreutils.f813 (Wasi.host Coreutils.module nan strict) fuel mem w g0 g1 12#32 =
      .ok [.i32 ptr] ⟨m2, [.i32 g0', .i32 g1'], w4⟩)
    (s1 : m2.store32 (ptr.toNat+8) l8 = some m5)
    (s2 : m5.store32 (ptr.toNat+4) l7 = some m6)
    (s3 : m6.store32 ptr.toNat l8 = some m7)
    (s4 : m7.store32 (l0.toNat+148) l10 = some m8)
    (s5 : m8.store32 (l0.toNat+144) l9 = some m9)
    (s6 : m9.store32 (l0.toNat+136) 1#32 = some m10)
    (s7 : m10.store32 (l0.toNat+132) ptr = some m11)
    (s8 : m11.store32 (l0.toNat+128) ptr = some m12)
    (s9 : m12.store32 (l0.toNat+140) (ptr+12#32) = some m13)
    (cat : invoke (Wasi.host Coreutils.module nan strict) fuel Coreutils.module 17 [.i32 (l0+128#32)]
      ⟨m13, [.i32 g0', .i32 g1'], w4⟩ = .ok [.i32 code] ⟨m15, [.i32 g0'', .i32 g1''], w17⟩) :
    Coreutils.f99.n64 (Wasi.host Coreutils.module nan strict) fuel mem w g0 g1
      l0 l1 l2 l3 l4 l5 96#32 l7 l8 l9 l10 l11 l12 l13 =
    Coreutils.f99.n11 (Wasi.host Coreutils.module nan strict) fuel m15 w17 g0'' g1''
      l0 l1 l2 l3 l4 code 96#32 l7 l8 l9 l10 l11 l12 l13 := by
  rw [Coreutils.f99.n64.eq, alloc]
  have hptr : (ptr == 0#32) = false := beq_eq_false_iff_ne.mpr nonzero
  have hc : BitVec.ule code 255#32 = true := by
    simp [BitVec.ule, validCode]
  simp only [callRetK, decodeTuple, decodeVal, I32.ofBool, I32.isZero_eq, sealv_eq, hptr, BitVec.reduceBEq,
    Bool.cond_true, s1, s2, Nat.add_zero, s3, s4, s5, s6, s7, s8, s9, optK, Bool.cond_false]
  rw [applet_slot, cat]
  simp only [callRetK, decodeTuple, decodeVal, hc, I32.ofBool, I32.isZero_eq, sealv_eq,
    BitVec.reduceBEq, Bool.cond_false, Bool.cond_true]

#print axioms dispatch_cat

/-- Exact __main_void continuation once the thread ID is established.
    The flag-3 branch has no extra runtime cleanup call. -/
theorem main_ready_return (strict : Bool) (nan : NanChoice) (fuel : Nat)
    (m m0 m1 : Mem) (w w' : World Wasi.State) (g0 g1 g1' local0 : BitVec 32)
    (threadId scratch1 scratch2 : BitVec 64) (local4 code : BitVec 32)
    (save : m.store64 1623736 threadId = some m0)
    (mainResult : invoke (Wasi.host Coreutils.module nan strict) fuel Coreutils.module 99 []
       ⟨m0, [.i32 g0, .i32 g1], w⟩ =
       .ok [.i32 code] ⟨m1, [.i32 g0, .i32 g1'], w'⟩)
    (ready : m1.load8 1623768 = some 3#8) :
    Coreutils.f126.n1 (Wasi.host Coreutils.module nan strict) (fuel+1) m w g0 g1
      local0 threadId scratch1 scratch2 local4 =
    .ok [.i32 (code &&& 255#32)] ⟨m1, [.i32 (local0+16#32), .i32 g1'], w'⟩ := by
  rw [Coreutils.f126.n1.eq]
  have fromTrampoline := trampoline_main strict nan fuel m0 m1 w w' g0 g1 g0 g1' code mainResult
  simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.zero_add] at *
  rw [save]
  simp only [optK]
  rw [fromTrampoline]
  simp only [callRetK, decodeTuple, decodeVal, ready, (show BitVec.setWidth 32 3#8 = 3#32 from rfl), BitVec.reduceBEq,
    I32.ofBool, I32.isZero_eq, sealv_eq, Bool.cond_true, Bool.cond_false, Coreutils.f126.n3.eq]

#print axioms main_ready_return

/-- Compiled pre-dispatch node: read the exact cat selector from memory,
    execute linked localization, and proceed on its successful sentinel.
    The argv and localization implementation obligations are still explicit. -/
theorem select_cat_after_locale (strict : Bool) (nan : NanChoice) (fuel : Nat)
    (m m' : Mem) (w w' : World Wasi.State) (g0 g1 g0' g1' : BitVec 32)
    (l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 : BitVec 32) (l13 : BitVec 64)
    (select : m.load32 l5.toNat = some 96#32)
    (locale : Coreutils.f105 (Wasi.host Coreutils.module nan strict) fuel m w g0 g1 (l0+48#32) l2 l1 =
      .ok [] ⟨m', [.i32 g0', .i32 g1'], w'⟩)
    (sentinel : m'.load32 (l0.toNat+48) = some 4294967295#32) :
    Coreutils.f99.n52 (Wasi.host Coreutils.module nan strict) fuel m w g0 g1
      l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 =
    Coreutils.f99.n64 (Wasi.host Coreutils.module nan strict) fuel m' w' g0' g1'
      l0 l1 l2 l3 l4 4294967295#32 96#32 l7 l8 l9 l10 l11 l12 l13 := by
  rw [Coreutils.f99.n52.eq, Nat.add_zero, select]
  simp only [optK]
  rw [locale]
  simp only [callRetK, decodeTuple, decodeVal, optK, sentinel, beq_self_eq_true, I32.ofBool,
    I32.isZero_eq, sealv_eq, BitVec.reduceBEq, Bool.cond_true, Bool.cond_false]

#print axioms select_cat_after_locale

end CatEntry
