/- The canonical locale parser's en-US path (f455 and its f468 subtag helper). -/
import CatParse455Lift
import CatParse468Lift
import Showcase.AbstractCalls

open Wasm2Lean Coreutils CatParse455Lift CatParse468Lift

namespace CatParse

set_option maxHeartbeats 2000000
set_option maxRecDepth 100000
set_option Elab.async false
set_option linter.unusedSimpArgs false
attribute [local irreducible] Mem.writeN

/-- All that is read of the supplied locale string. -/
structure Layout (m : Mem) (p : Nat) : Prop where
  fit : 1638400 ≤ m.size
  b0 : m.read8 p = 101#8
  b1 : m.read8 (p+1) = 110#8
  b2 : m.read8 (p+2) = 45#8
  b3 : m.read8 (p+3) = 85#8
  b4 : m.read8 (p+4) = 83#8

private def src (heap : Bool) : Nat := bif heap then 1624928 else 1112780
private def ptr (heap : Bool) : BitVec 32 := BitVec.ofNat 32 (src heap)

private theorem packLanguage (m : Mem) (fit : 1047776 ≤ m.size) :
    (((m.write64 1047768 0#64).write8 1047768 101#8).write8 1047769 110#8).read64 1047768 = 28261#64 := by
  rw [← Mem.read64_write64_same (m := m) (a := 1047768) (v := 28261#64) fit]
  apply Mem.read64_congr
  intro i hi
  have casesI : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases casesI with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp (disch := omega) only [Mem.write8, Mem.write64, Mem.byte_writeN, Mem.size_writeN,
      BitVec.reduceToNat, Nat.reduceAdd, Nat.reduceSub, Nat.reducePow, Nat.reduceDiv,
      Nat.reduceMod, Nat.reduceLT, true_and, false_and, and_false, ite_eq_left, ite_eq_right, ite_false]

@[local congr] theorem lazyCond {α : Type} (b b' : Bool) (h : b = b') (x y : α) :
    (bif b then x else y) = (bif b' then x else y) := by rw [h]

@[local congr] theorem lazyOpt {α β : Type} (x x' : Option β) (h : x = x') (f : β → α) (e : α) :
    optK x f e = optK x' f e := by rw [h]

@[local congr] theorem lazyCall {σ α : Type} (rs gs : List ValType) (r r' : FRes σ) (h : r = r')
    (ok : Tuple rs → Mem → Tuple gs → World σ → α) (trap : Store σ → α)
    (exit : BitVec 32 → Store σ → α) (oof invalid unsupported : α) :
    callRetK rs gs r ok trap exit oof invalid unsupported =
      callRetK rs gs r' ok trap exit oof invalid unsupported := by rw [h]

local macro "parseFit" : tactic =>
  `(tactic| ((try simp only [Mem.size_write8, Mem.size_write16, Mem.size_write32,
             Mem.size_write64]); omega))

local macro "parseSimp " "[" hs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [*, callRetK, decodeTuple, decodeVal, optK,
    I32.isIdx_eq, I32.isZero_eq, I32.ofBool, I32.shl, I32.shrU,
    I64.shrU, I64.clz, Bool.cond_true, Bool.cond_false,
    Nat.reduceBEq, Nat.reduceAdd, Nat.add_zero, Nat.zero_add, BitVec.reduceToNat,
    BitVec.reduceHShiftLeft', BitVec.reduceHShiftRight', BitVec.reduceSetWidth,
    BitVec.reduceSignExtend, BitVec.reduceHShiftLeft, BitVec.reduceHShiftRight,
    BitVec.reduceAdd, BitVec.reduceSub, BitVec.reduceMul, BitVec.reduceBEq, BitVec.reduceBNe,
    BitVec.reduceAnd, BitVec.reduceOr, BitVec.reduceXOr, BitVec.reduceULE, BitVec.reduceULT,
    BitVec.reduceSLT, BitVec.reduceSLE, BitVec.reduceClz,
    $hs,*])

variable {σ : Type} (host : Host σ) (fuel : Nat) (m : Mem) (w : World σ)

/-- Two uppercase ASCII letters form the region field without changing memory. -/
theorem region (heap : Bool) (fit : 1638400 ≤ m.size)
    (b3 : m.read8 (src heap + 3) = 85#8)
    (b4 : m.read8 (src heap + 4) = 83#8) :
    f468 host (fuel+10) m w 1047760#32 0#32 (ptr heap + 3#32) 2#32 =
    .ok [.i32 21333#32] ⟨m, [.i32 1047760#32, .i32 0#32], w⟩ := by
  cases heap <;> simp only [src, ptr, Bool.cond_false, Bool.cond_true,
    Nat.reduceAdd, BitVec.reduceAdd] at *
  all_goals
    have load3 : m.load8 _ = some 85#8 := (Mem.load8_eq_some_iff.mpr ⟨by omega, b3⟩)
    have load4 : m.load8 _ = some 83#8 := (Mem.load8_eq_some_iff.mpr ⟨by omega, b4⟩)
    abstract_calls [@parse468.eq_succ, @parse468.n0.eq, @parse468.n1.eq, @parse468.n3.eq, load3, load4]
    as_aux_lemma => simp only [*, optK, I32.isIdx_eq, I32.isZero_eq, I32.ofBool,
      I32.shl, I32.shrU, Bool.cond_false, Bool.cond_true, Nat.reduceBEq, Nat.reduceAdd,
      Nat.add_zero, Nat.zero_add, BitVec.reduceToNat, BitVec.reduceHShiftLeft',
      BitVec.reduceHShiftRight', BitVec.reduceSetWidth, BitVec.reduceSignExtend,
      BitVec.reduceHShiftLeft, BitVec.reduceHShiftRight, BitVec.reduceAdd, BitVec.reduceSub,
      BitVec.reduceBEq, BitVec.reduceAnd, BitVec.reduceOr, BitVec.reduceXOr, BitVec.reduceSLT]

/-- Exact sequence of successful parser writes, including its own stack scratch. -/
def stage (m : Mem) : Mem :=
  let m := m.write64 1047768 0#64
  let m := m.write8 1047768 101#8
  let m := m.write8 1047769 110#8
  let m := m.write64 1047768 28261#64
  let m := m.write32 1047776 0#32
  let m := m.write64 1047768 4294967296#64
  let m := m.write32 1047784 0#32
  let m := m.write8 1047784 85#8
  m.write8 1047785 83#8

private def output (m : Mem) : Mem :=
  let m := m.write16 1048205 83#16
  let m := m.write16 1048201 0#16
  let m := m.write32 1048194 0#32
  let m := m.write32 1048212 21333#32
  let m := m.write32 1048208 0#32
  let m := m.write8 1048204 85#8
  let m := m.write8 1048200 255#8
  let m := m.write8 1048207 0#8
  let m := m.write8 1048203 0#8
  let m := m.write16 1048198 0#16
  let m := m.write8 1048192 101#8
  m.write8 1048193 110#8

def after (m : Mem) : Mem := output (stage m)

theorem size (m : Mem) : (after m).size = m.size := by
  simp only [after, output, stage, Mem.size_write8, Mem.size_write16, Mem.size_write32, Mem.size_write64]

private theorem zeroCapacity (m : Mem) (fit : 1638400 ≤ m.size) :
    (m.write64 1047768 4294967296#64).read32 1047768 = 0#32 := by
  rw [← Mem.read32_write32_same (m := m) (a := 1047768) (v := 0#32) (by omega)]
  apply Mem.read32_congr
  intro i hi
  have casesI : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases casesI with rfl | rfl | rfl | rfl
  all_goals
    simp (disch := omega) only [Mem.write32, Mem.write64, Mem.byte_writeN, Mem.size_writeN,
      BitVec.reduceToNat, Nat.reduceAdd, Nat.reduceSub, Nat.reducePow, Nat.reduceDiv,
      Nat.reduceMod, Nat.reduceLT, true_and, false_and, and_false, ite_eq_left, ite_eq_right, ite_false]

attribute [local irreducible] Coreutils.module f455 f468
  parse455.n0 parse455.n1 parse455.n2 parse455.n3 parse455.n4 parse455.n5 parse455.n6 parse455.n7
  parse455.n8 parse455.n9 parse455.n10 parse455.n11 parse455.n12 parse455.n13 parse455.n14 parse455.n15
  parse455.n16 parse455.n17 parse455.n18 parse455.n19 parse455.n20 parse455.n21 parse455.n22 parse455.n23
  parse455.n24 parse455.n25 parse455.n26 parse455.n27 parse455.n28 parse455.n29 parse455.n30 parse455.n31
  parse455.n32 parse455.n33 parse455.n34 parse455.n35 parse455.n36 parse455.n37 parse455.n38 parse455.n39
  parse455.n40 parse455.n41 parse455.n42 parse455.n43 parse455.n44 parse455.n45 parse455.n46 parse455.n47
  parse455.n48 parse455.n49 parse455.n50 parse455.n51 parse455.n52 parse455.n53

private theorem scanLanguage (p : BitVec 32) (m : Mem)
    (r0 : m.load8 p.toNat = some 101#8)
    (r1 : m.load8 (p + 1#32).toNat = some 110#8)
    (r2 : m.load8 (p + 2#32).toNat = some 45#8)
    : f455 host (fuel+11) m w 1047792#32 0#32 1048192#32 p 5#32 =
      parse455.n4 host (fuel+10) m w 1047760#32 0#32
            1048192#32 p 5#32 1047760#32 2#32 45#32 1#32 0#32 0#32 0#32 0#32 0#32
            0#64 0#64 0#32 0#32 0#32 0#32 0#32 0#32 0#32 0#32 := by
  abstract_calls [@parse455.eq_succ, @parse455.n0.eq, @parse455.n2.eq_succ, r0, r1, r2]
  as_aux_lemma => parseSimp [BitVec.add_zero]

private theorem copyLanguage (p : BitVec 32) (m m1 m2 m3 : Mem)
    (s1 : m.store64 1047768 0#64 = some m1)
    (r3 : m1.load8 p.toNat = some 101#8)
    (s2 : m1.store8 1047768 101#8 = some m2)
    (r4 : m2.load8 (p + 1#32).toNat = some 110#8)
    (s3 : m2.store8 1047769 110#8 = some m3)
    : parse455.n4 host (fuel+10) m w 1047760#32 0#32
            1048192#32 p 5#32 1047760#32 2#32 45#32 1#32 0#32 0#32 0#32 0#32 0#32
            0#64 0#64 0#32 0#32 0#32 0#32 0#32 0#32 0#32 0#32 =
      parse455.n9 host (fuel+10) m3 w 1047760#32 0#32
            1048192#32 p 2#32 1047760#32 2#32 1#32 0#32 (p + 3#32) 254#32 1#32 0#32 110#32
            0#64 0#64 0#32 0#32 0#32 0#32 0#32 0#32 0#32 0#32 := by
  abstract_calls [@parse455.n4.eq, @parse455.n6.eq, @parse455.n7.eq_succ, s1, r3, s2, r4, s3]
  as_aux_lemma => parseSimp [BitVec.add_zero]

private theorem normalizeLanguage (p : BitVec 32) (m3 m4 m5 m6 : Mem)
    (lang : m3.load64 1047768 = some 28261#64)
    (s4 : m3.store64 1047768 28261#64 = some m4)
    (s5 : m4.store32 1047776 0#32 = some m5)
    (s6 : m5.store64 1047768 4294967296#64 = some m6)
    : parse455.n9 host (fuel+10) m3 w 1047760#32 0#32
            1048192#32 p 2#32 1047760#32 2#32 1#32 0#32 (p + 3#32) 254#32 1#32 0#32 110#32
            0#64 0#64 0#32 0#32 0#32 0#32 0#32 0#32 0#32 0#32 =
      parse455.n15 host (fuel+10) (fuel+10) m6 w 1047760#32 0#32
            1048192#32 p 2#32 1047760#32 2#32 110#32 0#32 (p + 3#32) 254#32 1#32 1#32 110#32
            28261#64 2314885530818473573#64 28261#32 255#32 255#32 0#32 1#32 0#32 0#32 0#32 := by
  abstract_calls [@parse455.n9.eq, @parse455.n10.eq, @parse455.n11.eq, lang, s4, s5, s6]
  as_aux_lemma => parseSimp [BitVec.add_zero]

private theorem scanRegion (p : BitVec 32) (m6 : Mem)
    (r5 : m6.load8 (p + 3#32).toNat = some 85#8)
    (r6 : m6.load8 ((p + 3#32) + 1#32).toNat = some 83#8)
    : parse455.n15 host (fuel+10) (fuel+10) m6 w 1047760#32 0#32
            1048192#32 p 2#32 1047760#32 2#32 110#32 0#32 (p + 3#32) 254#32 1#32 1#32 110#32
            28261#64 2314885530818473573#64 28261#32 255#32 255#32 0#32 1#32 0#32 0#32 0#32 =
      parse455.n20 host (fuel+10) (fuel+9) m6 w 1047760#32 0#32
            1048192#32 83#32 2#32 1047760#32 2#32 110#32 1#32 (p + 3#32) 254#32 1#32 1#32 (p + 3#32)
            28261#64 2314885530818473573#64 28261#32 255#32 255#32 0#32 1#32 0#32 0#32 0#32 := by
  abstract_calls [@parse455.n15.eq_succ, @parse455.n17.eq, @parse455.n19.eq_succ, @parse455.n24.eq, @parse455.n18.eq, r5, r6]
  as_aux_lemma => parseSimp [BitVec.add_zero]

private theorem copyRegion (p : BitVec 32) (m6 m7 m8 m9 : Mem)
    (s7 : m6.store32 1047784 0#32 = some m7)
    (r7 : m7.load8 (p + 3#32).toNat = some 85#8)
    (s8 : m7.store8 1047784 85#8 = some m8)
    (r8 : m8.load8 ((p + 3#32) + 1#32).toNat = some 83#8)
    (s9 : m8.store8 1047785 83#8 = some m9)
    : parse455.n20 host (fuel+10) (fuel+9) m6 w 1047760#32 0#32
            1048192#32 83#32 2#32 1047760#32 2#32 110#32 1#32 (p + 3#32) 254#32 1#32 1#32 (p + 3#32)
            28261#64 2314885530818473573#64 28261#32 255#32 255#32 0#32 1#32 0#32 0#32 0#32 =
      parse455.n34 host (fuel+10) (fuel+9) m9 w 1047760#32 0#32
            1048192#32 1#32 2#32 1047760#32 2#32 110#32 1#32 (p + 3#32) 254#32 0#32 83#32 (p + 3#32)
            28261#64 2314885530818473573#64 28261#32 255#32 255#32 0#32 1#32 1#32 0#32 0#32 := by
  abstract_calls [@parse455.n20.eq, @parse455.n26.eq_succ, s7, r7, s8, r8, s9]
  as_aux_lemma => parseSimp [BitVec.add_zero]

private theorem decodeRegion (p : BitVec 32) (m9 : Mem)
    (subcall : f468 host (fuel+10) m9 w 1047760#32 0#32 (p+3#32) 2#32 = .ok [.i32 21333#32] ⟨m9, [.i32 1047760#32, .i32 0#32], w⟩)
    : parse455.n34 host (fuel+10) (fuel+9) m9 w 1047760#32 0#32
            1048192#32 1#32 2#32 1047760#32 2#32 110#32 1#32 (p + 3#32) 254#32 0#32 83#32 (p + 3#32)
            28261#64 2314885530818473573#64 28261#32 255#32 255#32 0#32 1#32 1#32 0#32 0#32 =
      parse455.n31 host (fuel+10) (fuel+9) m9 w 1047760#32 0#32
            1048192#32 21333#32 2#32 1047760#32 2#32 110#32 1#32 (p + 3#32) 254#32 0#32 83#32 (p + 3#32)
            28261#64 2314885530818473573#64 28261#32 255#32 255#32 0#32 1#32 1#32 0#32 0#32 := by
  abstract_calls [@parse455.n34.eq, @parse455.n25.eq, subcall]
  as_aux_lemma => parseSimp [BitVec.add_zero]

private theorem finishRegion (p : BitVec 32) (m9 : Mem)
    (capacity : m9.load32 1047768 = some 0#32)
    : parse455.n31 host (fuel+10) (fuel+9) m9 w 1047760#32 0#32
            1048192#32 21333#32 2#32 1047760#32 2#32 110#32 1#32 (p + 3#32) 254#32 0#32 83#32 (p + 3#32)
            28261#64 2314885530818473573#64 28261#32 255#32 255#32 0#32 1#32 1#32 0#32 0#32 =
      parse455.n16 host (fuel+10) m9 w 1047760#32 0#32
            1048192#32 21333#32 2#32 1047760#32 0#32 110#32 1#32 (p + 3#32) 254#32 0#32 3#32 (p + 3#32)
            28261#64 2314885530818473573#64 28261#32 255#32 21333#32 0#32 1#32 1#32 83#32 0#32 := by
  abstract_calls [@parse455.n31.eq, @parse455.n28.eq, @parse455.n36.eq, @parse455.n41.eq, @parse455.n45.eq, capacity]
  as_aux_lemma => parseSimp [BitVec.add_zero]

private theorem writeResult (p : BitVec 32) (m9 m10 m11 m12 m13 m14 m15 m16 m17 m18 m19 : Mem)
    (s10 : m9.store16 1048205 83#16 = some m10)
    (s11 : m10.store16 1048201 0#16 = some m11)
    (s12 : m11.store32 1048194 0#32 = some m12)
    (s13 : m12.store32 1048212 21333#32 = some m13)
    (s14 : m13.store32 1048208 0#32 = some m14)
    (s15 : m14.store8 1048204 85#8 = some m15)
    (s16 : m15.store8 1048200 255#8 = some m16)
    (s17 : m16.store8 1048207 0#8 = some m17)
    (s18 : m17.store8 1048203 0#8 = some m18)
    (s19 : m18.store16 1048198 0#16 = some m19)
    : parse455.n16 host (fuel+10) m9 w 1047760#32 0#32
            1048192#32 21333#32 2#32 1047760#32 0#32 110#32 1#32 (p + 3#32) 254#32 0#32 3#32 (p + 3#32)
            28261#64 2314885530818473573#64 28261#32 255#32 21333#32 0#32 1#32 1#32 83#32 0#32 =
      parse455.n3 host (fuel+10) m19 w 1047760#32 0#32
            1048192#32 21333#32 2#32 1047760#32 0#32 110#32 1#32 (p + 3#32) 28261#32 0#32 3#32 (p + 3#32)
            0#64 2314885530818473573#64 28261#32 255#32 21333#32 0#32 1#32 1#32 83#32 0#32 := by
  abstract_calls [@parse455.n16.eq, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]
  as_aux_lemma => parseSimp [BitVec.add_zero]

private theorem returnResult (p : BitVec 32) (m19 m20 m21 : Mem)
    (s20 : m19.store8 1048192 101#8 = some m20)
    (s21 : m20.store8 1048193 110#8 = some m21)
    : parse455.n3 host (fuel+10) m19 w 1047760#32 0#32
            1048192#32 21333#32 2#32 1047760#32 0#32 110#32 1#32 (p + 3#32) 28261#32 0#32 3#32 (p + 3#32)
            0#64 2314885530818473573#64 28261#32 255#32 21333#32 0#32 1#32 1#32 83#32 0#32 =
      .ok [] ⟨m21, [.i32 1047792#32, .i32 0#32], w⟩ := by
  abstract_calls [@parse455.n3.eq, s20, s21]
  as_aux_lemma => parseSimp [BitVec.add_zero]

theorem parse (heap : Bool) (h : Layout m (src heap)) :
    f455 host (fuel+11) m w 1047792#32 0#32 1048192#32 (ptr heap) 5#32 =
      .ok [] ⟨after m, [.i32 1047792#32, .i32 0#32], w⟩ := by
  obtain ⟨fit, b0, b1, b2, b3, b4⟩ := h
  let m1 := m.write64 1047768 0#64
  have fit1 : 1638400 ≤ m1.size := by simpa only [m1, Mem.size_write64] using fit
  have s1 : m.store64 1047768 0#64 = some m1 :=
    Mem.store64_eq_some (by omega)
  let m2 := m1.write8 1047768 101#8
  have fit2 : 1638400 ≤ m2.size := by simpa only [m2, Mem.size_write8] using fit1
  have s2 : m1.store8 1047768 101#8 = some m2 :=
    Mem.store8_eq_some (by omega)
  let m3 := m2.write8 1047769 110#8
  have fit3 : 1638400 ≤ m3.size := by simpa only [m3, Mem.size_write8] using fit2
  have s3 : m2.store8 1047769 110#8 = some m3 :=
    Mem.store8_eq_some (by omega)
  let m4 := m3.write64 1047768 28261#64
  have fit4 : 1638400 ≤ m4.size := by simpa only [m4, Mem.size_write64] using fit3
  have s4 : m3.store64 1047768 28261#64 = some m4 :=
    Mem.store64_eq_some (by omega)
  let m5 := m4.write32 1047776 0#32
  have fit5 : 1638400 ≤ m5.size := by simpa only [m5, Mem.size_write32] using fit4
  have s5 : m4.store32 1047776 0#32 = some m5 :=
    Mem.store32_eq_some (by omega)
  let m6 := m5.write64 1047768 4294967296#64
  have fit6 : 1638400 ≤ m6.size := by simpa only [m6, Mem.size_write64] using fit5
  have s6 : m5.store64 1047768 4294967296#64 = some m6 :=
    Mem.store64_eq_some (by omega)
  let m7 := m6.write32 1047784 0#32
  have fit7 : 1638400 ≤ m7.size := by simpa only [m7, Mem.size_write32] using fit6
  have s7 : m6.store32 1047784 0#32 = some m7 :=
    Mem.store32_eq_some (by omega)
  let m8 := m7.write8 1047784 85#8
  have fit8 : 1638400 ≤ m8.size := by simpa only [m8, Mem.size_write8] using fit7
  have s8 : m7.store8 1047784 85#8 = some m8 :=
    Mem.store8_eq_some (by omega)
  let m9 := m8.write8 1047785 83#8
  have fit9 : 1638400 ≤ m9.size := by simpa only [m9, Mem.size_write8] using fit8
  have s9 : m8.store8 1047785 83#8 = some m9 :=
    Mem.store8_eq_some (by omega)
  let m10 := m9.write16 1048205 83#16
  have fit10 : 1638400 ≤ m10.size := by simpa only [m10, Mem.size_write16] using fit9
  have s10 : m9.store16 1048205 83#16 = some m10 :=
    Mem.store16_eq_some (by omega)
  let m11 := m10.write16 1048201 0#16
  have fit11 : 1638400 ≤ m11.size := by simpa only [m11, Mem.size_write16] using fit10
  have s11 : m10.store16 1048201 0#16 = some m11 :=
    Mem.store16_eq_some (by omega)
  let m12 := m11.write32 1048194 0#32
  have fit12 : 1638400 ≤ m12.size := by simpa only [m12, Mem.size_write32] using fit11
  have s12 : m11.store32 1048194 0#32 = some m12 :=
    Mem.store32_eq_some (by omega)
  let m13 := m12.write32 1048212 21333#32
  have fit13 : 1638400 ≤ m13.size := by simpa only [m13, Mem.size_write32] using fit12
  have s13 : m12.store32 1048212 21333#32 = some m13 :=
    Mem.store32_eq_some (by omega)
  let m14 := m13.write32 1048208 0#32
  have fit14 : 1638400 ≤ m14.size := by simpa only [m14, Mem.size_write32] using fit13
  have s14 : m13.store32 1048208 0#32 = some m14 :=
    Mem.store32_eq_some (by omega)
  let m15 := m14.write8 1048204 85#8
  have fit15 : 1638400 ≤ m15.size := by simpa only [m15, Mem.size_write8] using fit14
  have s15 : m14.store8 1048204 85#8 = some m15 :=
    Mem.store8_eq_some (by omega)
  let m16 := m15.write8 1048200 255#8
  have fit16 : 1638400 ≤ m16.size := by simpa only [m16, Mem.size_write8] using fit15
  have s16 : m15.store8 1048200 255#8 = some m16 :=
    Mem.store8_eq_some (by omega)
  let m17 := m16.write8 1048207 0#8
  have fit17 : 1638400 ≤ m17.size := by simpa only [m17, Mem.size_write8] using fit16
  have s17 : m16.store8 1048207 0#8 = some m17 :=
    Mem.store8_eq_some (by omega)
  let m18 := m17.write8 1048203 0#8
  have fit18 : 1638400 ≤ m18.size := by simpa only [m18, Mem.size_write8] using fit17
  have s18 : m17.store8 1048203 0#8 = some m18 :=
    Mem.store8_eq_some (by omega)
  let m19 := m18.write16 1048198 0#16
  have fit19 : 1638400 ≤ m19.size := by simpa only [m19, Mem.size_write16] using fit18
  have s19 : m18.store16 1048198 0#16 = some m19 :=
    Mem.store16_eq_some (by omega)
  let m20 := m19.write8 1048192 101#8
  have fit20 : 1638400 ≤ m20.size := by simpa only [m20, Mem.size_write8] using fit19
  have s20 : m19.store8 1048192 101#8 = some m20 :=
    Mem.store8_eq_some (by omega)
  let m21 := m20.write8 1048193 110#8
  have fit21 : 1638400 ≤ m21.size := by simpa only [m21, Mem.size_write8] using fit20
  have s21 : m20.store8 1048193 110#8 = some m21 :=
    Mem.store8_eq_some (by omega)
  have srcFit : src heap + 5 ≤ 1638400 := by cases heap <;> decide
  have srcAway : 1047788 ≤ src heap := by cases heap <;> decide
  have r0 : m.load8 (src heap + 0) = some 101#8 := by
    apply Mem.load8_eq_some_iff.mpr
    refine ⟨by omega, ?_⟩
    simpa only [Nat.add_zero] using b0
  have r1 : m.load8 (src heap + 1) = some 110#8 := by
    apply Mem.load8_eq_some_iff.mpr
    refine ⟨by omega, ?_⟩
    exact b1
  have r2 : m.load8 (src heap + 2) = some 45#8 := by
    apply Mem.load8_eq_some_iff.mpr
    refine ⟨by omega, ?_⟩
    exact b2
  have r3 : m1.load8 (src heap + 0) = some 101#8 := by
    apply Mem.load8_eq_some_iff.mpr
    refine ⟨by omega, ?_⟩
    simp (disch := omega) only [m1, Mem.read8_write8_disjoint,
      Mem.read8_write32_disjoint, Mem.read8_write64_disjoint]
    simpa only [Nat.add_zero] using b0
  have r4 : m2.load8 (src heap + 1) = some 110#8 := by
    apply Mem.load8_eq_some_iff.mpr
    refine ⟨by omega, ?_⟩
    simp (disch := omega) only [m2, m1, Mem.read8_write8_disjoint,
      Mem.read8_write32_disjoint, Mem.read8_write64_disjoint]
    exact b1
  have r5 : m6.load8 (src heap + 3) = some 85#8 := by
    apply Mem.load8_eq_some_iff.mpr
    refine ⟨by omega, ?_⟩
    simp (disch := omega) only [m6, m5, m4, m3, m2, m1, Mem.read8_write8_disjoint,
      Mem.read8_write32_disjoint, Mem.read8_write64_disjoint]
    exact b3
  have r6 : m6.load8 (src heap + 4) = some 83#8 := by
    apply Mem.load8_eq_some_iff.mpr
    refine ⟨by omega, ?_⟩
    simp (disch := omega) only [m6, m5, m4, m3, m2, m1, Mem.read8_write8_disjoint,
      Mem.read8_write32_disjoint, Mem.read8_write64_disjoint]
    exact b4
  have r7 : m7.load8 (src heap + 3) = some 85#8 := by
    apply Mem.load8_eq_some_iff.mpr
    refine ⟨by omega, ?_⟩
    simp (disch := omega) only [m7, m6, m5, m4, m3, m2, m1, Mem.read8_write8_disjoint,
      Mem.read8_write32_disjoint, Mem.read8_write64_disjoint]
    exact b3
  have r8 : m8.load8 (src heap + 4) = some 83#8 := by
    apply Mem.load8_eq_some_iff.mpr
    refine ⟨by omega, ?_⟩
    simp (disch := omega) only [m8, m7, m6, m5, m4, m3, m2, m1, Mem.read8_write8_disjoint,
      Mem.read8_write32_disjoint, Mem.read8_write64_disjoint]
    exact b4
  have lang : m3.load64 1047768 = some 28261#64 := by
    rw [Mem.load64_eq_some (by omega)]
    exact congrArg some (packLanguage m (by omega))
  have capacity : m9.load32 1047768 = some 0#32 := by
    rw [Mem.load32_eq_some (by omega)]
    simp (disch := decide) only [m9, m8, m7, Mem.read32_write8_disjoint, Mem.read32_write32_disjoint]
    exact congrArg some (zeroCapacity m5 fit5)
  have region3 : m9.read8 (src heap + 3) = 85#8 := by
    simp (disch := omega) only [m9, m8, m7, m6, m5, m4, m3, m2, m1,
      Mem.read8_write8_disjoint, Mem.read8_write32_disjoint, Mem.read8_write64_disjoint]
    exact b3
  have region4 : m9.read8 (src heap + 4) = 83#8 := by
    simp (disch := omega) only [m9, m8, m7, m6, m5, m4, m3, m2, m1,
      Mem.read8_write8_disjoint, Mem.read8_write32_disjoint, Mem.read8_write64_disjoint]
    exact b4
  have subcall := region host fuel m9 w heap fit9 region3 region4
  let p := ptr heap
  change f455 host (fuel+11) m w 1047792#32 0#32 1048192#32 p 5#32 = .ok [] ⟨m21, [.i32 1047792#32, .i32 0#32], w⟩
  cases heap <;> simp only [src, ptr, Bool.cond_false, Bool.cond_true,
    Nat.reduceAdd, Nat.add_zero, BitVec.reduceAdd] at *
  all_goals
    exact (scanLanguage host fuel w p m r0 r1 r2).trans
      ((copyLanguage host fuel w p m m1 m2 m3 s1 r3 s2 r4 s3).trans
      ((normalizeLanguage host fuel w p m3 m4 m5 m6 lang s4 s5 s6).trans
      ((scanRegion host fuel w p m6 r5 r6).trans
      ((copyRegion host fuel w p m6 m7 m8 m9 s7 r7 s8 r8 s9).trans
      ((decodeRegion host fuel w p m9 subcall).trans
      ((finishRegion host fuel w p m9 capacity).trans
      ((writeResult host fuel w p m9 m10 m11 m12 m13 m14 m15 m16 m17 m18 m19
        s10 s11 s12 s13 s14 s15 s16 s17 s18 s19).trans
      (returnResult host fuel w p m19 m20 m21 s20 s21))))))))

/-- The parser preserves every byte outside its scratch frame and destination. -/
theorem frame (m : Mem) :
    Mem.EqOn (fun a => (a < 1047768 ∨ 1047788 ≤ a) ∧
        (a < 1048192 ∨ 1048216 ≤ a)) m (after m) := by
  refine ⟨size m, ?_, ?_⟩
  · simp only [after, output, stage, Mem.maxPages_write8, Mem.maxPages_write16,
      Mem.maxPages_write32, Mem.maxPages_write64]
  · intro a ha
    rcases ha with ⟨hs, hd⟩
    simp (disch := omega) only [after, output, stage, Mem.byte_write8_of_disjoint,
      Mem.byte_write16_of_disjoint, Mem.byte_write32_of_disjoint, Mem.byte_write64_of_disjoint]

private theorem outputWords (m : Mem) (fit : 1638400 ≤ m.size) :
    (output m).read64 1048192 = 28261#64 ∧
    (output m).read64 1048200 = 91624537325823#64 ∧
    (output m).read64 1048208 = 91624537325568#64 := by
  refine ⟨?_, ?_, ?_⟩
  all_goals first
    | rw [← Mem.read64_write64_same (m := m) (a := 1048192) (v := 28261#64) (by omega)]
    | rw [← Mem.read64_write64_same (m := m) (a := 1048200) (v := 91624537325823#64) (by omega)]
    | rw [← Mem.read64_write64_same (m := m) (a := 1048208) (v := 91624537325568#64) (by omega)]
  all_goals
    apply Mem.read64_congr
    intro i hi
    have casesI : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases casesI with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      simp (disch := omega) only [output, Mem.write8, Mem.write16, Mem.write32, Mem.write64,
        Mem.byte_writeN, Mem.size_writeN, BitVec.reduceToNat, Nat.reduceAdd, Nat.reduceSub,
        Nat.reducePow, Nat.reduceDiv, Nat.reduceMod, Nat.reduceLT, true_and, false_and,
        and_false, ite_eq_left, ite_eq_right, ite_false]

/-- The four load results used immediately by either f455 caller. -/
theorem post (m : Mem) (fit : 1638400 ≤ m.size) :
    (after m).load8 1048192 = some 101#8 ∧
    (after m).load64 1048192 = some 28261#64 ∧
    (after m).load64 1048200 = some 91624537325823#64 ∧
    (after m).load64 1048208 = some 91624537325568#64 := by
  have words := outputWords (stage m) (by
    simpa only [stage, Mem.size_write8, Mem.size_write32, Mem.size_write64] using fit)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Mem.load8_eq_some (by rw [size]; omega)]
    simp (disch := decide) only [after, output, stage, Mem.read8_write8_disjoint]
    congr 1
    apply Mem.read8_write8_same
    parseFit
  all_goals
    rw [Mem.load64_eq_some (by rw [size]; omega)]
    simp only [after, words.1, words.2.1, words.2.2]

theorem callHeap (h : Layout m 1624928) :
    f455 host (fuel+11) m w 1047792#32 0#32 1048192#32 1624928#32 5#32 =
      .ok [] ⟨after m, [.i32 1047792#32, .i32 0#32], w⟩ :=
  parse host fuel m w true h

theorem callStatic (h : Layout m 1112780) :
    f455 host (fuel+11) m w 1047792#32 0#32 1048192#32 1112780#32 5#32 =
      .ok [] ⟨after m, [.i32 1047792#32, .i32 0#32], w⟩ :=
  parse host fuel m w false h

#print axioms region
#print axioms callHeap
#print axioms callStatic
#print axioms post
#print axioms frame

end CatParse
