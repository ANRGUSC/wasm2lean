/- Empty LANG lookup in the exact canonical cat guest.  The memory effects
   include the WASI count/size writeback, environment pointer publication,
   nul-terminated scratch copy, and the returned None record. -/
import CatEnvironmentHost
import CatEnvironmentLift147
import CatEnvironmentLift797
import CatEnvironmentLift802
import Showcase.WasiCatArguments
import Showcase.AbstractCalls

open Wasm2Lean Coreutils Wasm2Lean.Wasi
open CatEnvironmentLift147 CatEnvironmentLift797 CatEnvironmentLift802
namespace CatEnvironment
set_option maxHeartbeats 600000
set_option maxRecDepth 30000
set_option Elab.async false
set_option linter.unusedSimpArgs false

structure Layout (m : Mem) : Prop where
  fit : 1638400 ≤ m.size
  pageCount : m.pages = 25
  l : m.byte 1613996 = 76
  a : m.byte 1613997 = 65
  n : m.byte 1613998 = 78
  g : m.byte 1613999 = 71
  sentinel : m.load32 1623660 = some 4294967295#32
  emptyVector : m.load32 1624016 = some 0#32

def copied (m : Mem) : Mem := m.copied 1047408 1613996 4
def prepared (m : Mem) : Mem := (copied m).write8 1047412 0#8
abbrev sized := CatEnvironmentHost.sized
abbrev initialized := CatEnvironmentHost.initialized
def after (m : Mem) : Mem :=
  (((initialized (prepared m)).write32 1047936 0#32).write32 1047932 1#32).write32 1047928 4294967295#32

abbrev trace := CatEnvironmentHost.trace
private theorem sizeCopied (m : Mem) (fit : 1638400 ≤ m.size) : (copied m).size = m.size :=
  Mem.size_copied _ _ _ _ (by omega) (by omega)

private theorem sizePrepared (m : Mem) (fit : 1638400 ≤ m.size) : (prepared m).size = m.size := by
  rw [prepared, Mem.size_write8, sizeCopied _ fit]

theorem sizeAfter (m : Mem) (fit : 1638400 ≤ m.size) : (after m).size = m.size := by
  simp only [after, initialized, sized, CatEnvironmentHost.initialized, CatEnvironmentHost.sized, Mem.size_write32, sizePrepared _ fit]

theorem resultTag (m : Mem) (fit : 1638400 ≤ m.size) :
    (after m).load32 1047928 = some 4294967295#32 := by
  rw [Mem.load32_eq_some (by rw [sizeAfter _ fit]; omega)]
  unfold after
  rw [Mem.read32_write32_same (by simp only [initialized, sized, CatEnvironmentHost.initialized, CatEnvironmentHost.sized, Mem.size_write32, sizePrepared _ fit]; omega)]

attribute [local irreducible] Coreutils.module Mem.load32 Mem.load8 Mem.store32 Mem.store8
  f797 f802 f147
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

private theorem zeroMask (x : BitVec 32) (h : x.toNat % 256 = 0) :
     ((((16843008#32-x) ||| x) &&& 2155905152#32) == 2155905152#32) = false := by
  have hz : (16843008#32 - x).toNat % 256 = 0 := by
    rw [BitVec.toNat_sub]
    have bound := x.isLt
    simp only [BitVec.reduceToNat, Nat.reducePow] at *
    omega
  apply Bool.eq_false_iff.mpr
  intro eq
  have q := congrArg (fun y : BitVec 32 => y.getLsbD 7) (beq_iff_eq.mp eq)
  have mask : (2155905152#32).getLsbD 7 = true := by decide
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, mask] at q
  have h1 : x.getLsbD 7 = false := by
    change x.toNat.testBit 7 = false
    rw [Nat.testBit_eq_decide_div_mod_eq]; simp only [Nat.reducePow, decide_eq_false_iff_not]; omega
  have h2 : (16843008#32-x).getLsbD 7 = false := by
    change (16843008#32-x).toNat.testBit 7 = false
    rw [Nat.testBit_eq_decide_div_mod_eq]; simp only [Nat.reducePow, decide_eq_false_iff_not]; omega
  rw [h1,h2] at q
  exact Bool.noConfusion q

/-- The five bytes include the terminator which the caller has just written.
    The actual strchrnul-style helper returns its address, skipping '='. -/
theorem keyEnd {σ : Type} (host : Host σ) (m : Mem) (w : World σ)
    (word : m.load32 1047408 = some 1196310860#32)
    (b0 : m.load8 1047408 = some 76#8) (b1 : m.load8 1047409 = some 65#8)
    (b2 : m.load8 1047410 = some 78#8) (b3 : m.load8 1047411 = some 71#8)
    (b4 : m.load8 1047412 = some 0#8) (z : BitVec 32) (zeroWord : m.load32 1047412 = some z)
    (lowZero : z.toNat % 256 = 0) :
    f802 host (fuel+7) m w 1047408#32 0#32 1047408#32 61#32 =
      .ok [.i32 1047412#32] ⟨m,[.i32 1047408#32,.i32 0#32],w⟩ := by
  have mask := zeroMask z lowZero
  env_step @env802.eq_succ, @env802.n0.eq, @env802.n2.eq, @env802.n5.eq_succ,
    @env802.n8.eq, @env802.n4.eq, @env802.n7.eq_succ, @env802.n10.eq,
    word, b0, b1, b2, b3, b4, zeroWord, mask


private theorem copiedByte (m : Mem) (h : Layout m) (i : Nat) (hi : i < 4) :
    (prepared m).byte (1047408+i) = m.byte (1613996+i) := by
  rw [prepared, Mem.byte_write8_of_disjoint (by omega), copied,
    Mem.byte_copied _ _ _ _ _ (by have := h.fit; omega) (by have := h.fit; omega),
    ite_eq_left (by omega)]
  rw [show 1613996 + (1047408+i - 1047408) = 1613996+i by omega]

private theorem copiedAway (m : Mem) (h : Layout m) (i : Nat) (hi : 1047413 ≤ i) :
    (prepared m).byte i = m.byte i := by
  rw [prepared, Mem.byte_write8_of_disjoint (by omega), copied,
    Mem.byte_copied _ _ _ _ _ (by have := h.fit; omega) (by have := h.fit; omega),
    ite_eq_right (by omega)]

private theorem keyByte (m : Mem) (_h : Layout m) (i : Nat) (hi : 1047408 ≤ i ∧ i ≤ 1047412) :
    (initialized (prepared m)).byte i = (prepared m).byte i := by
  simp (disch := omega) only [initialized, sized, CatEnvironmentHost.initialized, CatEnvironmentHost.sized, Mem.byte_write32_of_disjoint]

private theorem terminator (m : Mem) (h : Layout m) :
    (prepared m).byte 1047412 = 0 := by
  rw [prepared, Mem.write8]
  have fit : 1047412+1 ≤ (copied m).size := by rw [sizeCopied _ h.fit]; have := h.fit; omega
  have b := Mem.byte_writeN_in (copied m) 1047412 1 0 0 fit (by decide)
  simpa only [Nat.add_zero, BitVec.reduceToNat, Nat.reducePow, Nat.zero_div, Nat.zero_mod, show UInt8.ofNat 0 = 0 by decide] using b

private theorem preparedFacts (m : Mem) (h : Layout m) :
    (prepared m).load8 1047408 = some 76#8 ∧
    (prepared m).load8 1047409 = some 65#8 ∧
    (prepared m).load8 1047410 = some 78#8 ∧
    (prepared m).load8 1047411 = some 71#8 ∧
    (prepared m).load8 1047412 = some 0#8 := by
  have fit : (prepared m).size = m.size := sizePrepared m h.fit
  have b0 := (copiedByte m h 0 (by decide)).trans h.l
  have b1 := (copiedByte m h 1 (by decide)).trans h.a
  have b2 := (copiedByte m h 2 (by decide)).trans h.n
  have b3 := (copiedByte m h 3 (by decide)).trans h.g
  have b4 := terminator m h
  have mf := h.fit
  unfold Mem.byte at b0 b1 b2 b3 b4
  simp only [Nat.reduceAdd] at b0 b1 b2 b3 b4
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [Mem.load8_eq_some (by rw [fit]; omega)]
    simp only [Mem.read8, Mem.readN, Mem.readLE, Nat.mul_zero, Nat.add_zero,b0]
    rfl
  · rw [Mem.load8_eq_some (by rw [fit]; omega)]
    simp only [Mem.read8, Mem.readN, Mem.readLE, Nat.mul_zero, Nat.add_zero,b1]
    rfl
  · rw [Mem.load8_eq_some (by rw [fit]; omega)]
    simp only [Mem.read8, Mem.readN, Mem.readLE, Nat.mul_zero, Nat.add_zero,b2]
    rfl
  · rw [Mem.load8_eq_some (by rw [fit]; omega)]
    simp only [Mem.read8, Mem.readN, Mem.readLE, Nat.mul_zero, Nat.add_zero,b3]
    rfl
  · rw [Mem.load8_eq_some (by rw [fit]; omega)]
    simp only [Mem.read8, Mem.readN, Mem.readLE, Nat.mul_zero, Nat.add_zero,b4]
    rfl

private theorem initializedKeyFacts (m : Mem) (h : Layout m) :
    (initialized (prepared m)).load32 1047408 = some 1196310860#32 ∧
    (initialized (prepared m)).load8 1047408 = some 76#8 ∧
    (initialized (prepared m)).load8 1047409 = some 65#8 ∧
    (initialized (prepared m)).load8 1047410 = some 78#8 ∧
    (initialized (prepared m)).load8 1047411 = some 71#8 ∧
    (initialized (prepared m)).load8 1047412 = some 0#8 ∧
    ∃ z : BitVec 32, (initialized (prepared m)).load32 1047412 = some z ∧ z.toNat % 256 = 0 := by
  have fit : (initialized (prepared m)).size = m.size := by
    simp only [initialized, sized, CatEnvironmentHost.initialized, CatEnvironmentHost.sized, Mem.size_write32, sizePrepared _ h.fit]
  have mf := h.fit
  have b0 := (keyByte m h 1047408 (by decide)).trans ((copiedByte m h 0 (by decide)).trans h.l)
  have b1 := (keyByte m h 1047409 (by decide)).trans ((copiedByte m h 1 (by decide)).trans h.a)
  have b2 := (keyByte m h 1047410 (by decide)).trans ((copiedByte m h 2 (by decide)).trans h.n)
  have b3 := (keyByte m h 1047411 (by decide)).trans ((copiedByte m h 3 (by decide)).trans h.g)
  have b4 := (keyByte m h 1047412 (by decide)).trans (terminator m h)
  unfold Mem.byte at b0 b1 b2 b3 b4
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · rw [Mem.load32_eq_some (by rw [fit]; omega)]
    simp only [Mem.read32, Mem.readN, Mem.readLE, Nat.reduceAdd, b0,b1,b2,b3]
    rfl
  · rw [Mem.load8_eq_some (by rw [fit]; omega)]
    simp only [Mem.read8, Mem.readN, Mem.readLE, Nat.mul_zero, Nat.add_zero,b0]
    rfl
  · rw [Mem.load8_eq_some (by rw [fit]; omega)]
    simp only [Mem.read8, Mem.readN, Mem.readLE, Nat.mul_zero, Nat.add_zero,b1]
    rfl
  · rw [Mem.load8_eq_some (by rw [fit]; omega)]
    simp only [Mem.read8, Mem.readN, Mem.readLE, Nat.mul_zero, Nat.add_zero,b2]
    rfl
  · rw [Mem.load8_eq_some (by rw [fit]; omega)]
    simp only [Mem.read8, Mem.readN, Mem.readLE, Nat.mul_zero, Nat.add_zero,b3]
    rfl
  · rw [Mem.load8_eq_some (by rw [fit]; omega)]
    simp only [Mem.read8, Mem.readN, Mem.readLE, Nat.mul_zero, Nat.add_zero,b4]
    rfl
  · refine ⟨_, Mem.load32_eq_some (by rw [fit]; omega), ?_⟩
    simp only [Mem.read32, Mem.readN, Mem.readLE, Nat.reduceAdd, b4, UInt8.toNat_ofNat',
      Nat.zero_add, BitVec.toNat_ofNat, Nat.reducePow, show (0 : UInt8).toNat = 0 by rfl]
    omega

private theorem lookup (m : Mem) (h : Layout m) :
    f797 (Wasi.host Coreutils.module nan strict) (fuel+9) (prepared m) ⟨catInitial stdin,es⟩
      1047408#32 0#32 1047408#32 =
      .ok [.i32 0#32] ⟨initialized (prepared m), [.i32 1047408#32,.i32 0#32],
        ⟨catInitial stdin,trace (prepared m) es⟩⟩ := by
  have mf := h.fit
  have fit : 1638400 ≤ (prepared m).size := by rw [sizePrepared _ mf]; exact mf
  have fit' : 1638400 ≤ (initialized (prepared m)).size := by
    simp only [initialized, sized, CatEnvironmentHost.initialized, CatEnvironmentHost.sized, Mem.size_write32, sizePrepared _ mf]; exact mf
  have prior : (prepared m).load32 1623660 = some 4294967295#32 := by
    refine Mem.load32_eq_some_iff.mpr ⟨by omega, ?_⟩
    rw [Mem.read32_congr (m' := m) (fun i hi => copiedAway m h _ (by omega))]
    exact (Mem.load32_eq_some_iff.mp h.sentinel).2
  have call := CatEnvironmentHost.initializeOnce strict nan (fuel+5) stdin es _ fit prior
  obtain ⟨word,b0,b1,b2,b3,b4,z,zword,zlow⟩ := initializedKeyFacts m h
  have key := keyEnd (fuel := fuel+1) (Wasi.host Coreutils.module nan strict) _ ⟨catInitial stdin, trace (prepared m) es⟩ word b0 b1 b2 b3 b4 z zword zlow
  have pointer : (initialized (prepared m)).load32 1623660 = some 1624016#32 := by
    rw [Mem.load32_eq_some (by omega)]
    unfold initialized CatEnvironmentHost.initialized
    rw [Mem.read32_write32_same (by simp only [sized, CatEnvironmentHost.sized, Mem.size_write32]; omega)]
  have empty : (initialized (prepared m)).load32 1624016 = some 0#32 := by
    refine Mem.load32_eq_some_iff.mpr ⟨by omega, ?_⟩
    simp (disch := decide) only [initialized, sized, CatEnvironmentHost.initialized, CatEnvironmentHost.sized, Mem.read32_write32_disjoint]
    rw [Mem.read32_congr (m' := m) (fun i hi => copiedAway m h _ (by omega))]
    exact (Mem.load32_eq_some_iff.mp h.emptyVector).2
  env_step @env797.eq_succ, @env797.n0.eq, @env797.n1.eq, @env797.n2.eq, call, key, b4, pointer, empty

theorem emptyEnvironment (m : Mem) (h : Layout m) :
    f147 (Wasi.host Coreutils.module nan strict) (fuel+11) m ⟨catInitial stdin,es⟩
      1047792#32 0#32 1047928#32 1613996#32 4#32 =
      .ok [] ⟨after m,[.i32 1047792#32,.i32 0#32],
        ⟨catInitial stdin,trace m es⟩⟩ := by
  have mf := h.fit
  have copy : m.copy 1047408 1613996 4 = some (copied m) :=
    Mem.copy_eq_some (by omega) (by omega)
  have nul : (copied m).store8 1047412 0#8 = some (prepared m) :=
    Mem.store8_eq_some (by rw [sizeCopied _ mf]; omega)
  obtain ⟨b0,b1,b2,b3,b4⟩ := preparedFacts m h
  have call := lookup strict nan (fuel+1) stdin es m h
  have traceEq : trace (prepared m) es = trace m es := by
    have pages : (prepared m).pages = m.pages := by change (prepared m).size / Mem.pageSize = m.size / Mem.pageSize; rw [sizePrepared _ mf]
    simp only [trace, CatEnvironmentHost.trace, pages]
  rw [traceEq] at call
  let z := initialized (prepared m)
  have fit : 1638400 ≤ z.size := by simp only [z, initialized, sized, CatEnvironmentHost.initialized, CatEnvironmentHost.sized, Mem.size_write32, sizePrepared _ mf]; exact mf
  have p0 : z.store32 1047936 0#32 = some (z.write32 1047936 0#32) := Mem.store32_eq_some (by omega)
  have p1 : (z.write32 1047936 0#32).store32 1047932 1#32 = some ((z.write32 1047936 0#32).write32 1047932 1#32) :=
    Mem.store32_eq_some (by simp only [Mem.size_write32]; omega)
  have p2 : ((z.write32 1047936 0#32).write32 1047932 1#32).store32 1047928 4294967295#32 = some (after m) :=
    Mem.store32_eq_some (by simp only [Mem.size_write32]; omega)
  dsimp only [z] at p0 p1 p2
  env_step @env147.eq_succ, @env147.n0.eq, @env147.n1.eq, @env147.n2.eq, @env147.n6.eq,
    @env147.n11.eq, @env147.n7.eq, @env147.n13.eq, @env147.n18.eq, @env147.n10.eq,
    copy, nul, b0,b1,b2,b3,b4,call,p0,p1,p2

#print axioms emptyEnvironment
#print axioms resultTag
end CatEnvironment
