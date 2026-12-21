/- The compiled setup_localization success path for the selected utility.
   Helper-call results and memory observations are explicit premises. -/
import CatDefaultArguments
import Showcase.AbstractCalls

open Wasm2Lean Coreutils

local macro "followLocale " hs:term,+ : tactic =>
  `(tactic| (abstract_calls [$[$hs:term],*]; as_aux_lemma => simp only [*, callRetK, decodeTuple, decodeVal, optK, I32.isZero_eq, I32.ofBool,
    I32.isIdx_eq, I32.shl, I64.shl, I32.shrU, Bool.cond_false, Bool.cond_true,
    Nat.reduceBEq, Nat.reduceAdd, Nat.add_zero, Nat.zero_add, BitVec.reduceToNat,
    BitVec.reduceHShiftLeft', BitVec.reduceHShiftRight', BitVec.reduceSetWidth,
    BitVec.reduceHShiftLeft, BitVec.reduceHShiftRight,
    BitVec.reduceAdd, BitVec.reduceSub, BitVec.reduceMul, BitVec.reduceBEq, BitVec.reduceBNe,
    BitVec.reduceAnd, BitVec.reduceOr, BitVec.reduceXOr, BitVec.reduceULE, BitVec.reduceULT,
    BitVec.reduceSLT, BitVec.reduceSLE]))

namespace CatLocale
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
set_option Elab.async false

/-- Intermediate memories are indexed in program order. Every store, copy and
    helper call supplies the exact memory used by the next operation. -/
structure Inputs {σ : Type} (host : Host σ) (fuel : Nat) (found mem : Mem) (w w' : World σ) where
  snap : Nat → Mem
  store32_n0_0 : Mem.store32 found 1047804 3#32 = some (snap 1)
  store32_n0_1 : Mem.store32 (snap 1) 1047800 1624688#32 = some (snap 2)
  load32_n0_2 : Mem.load32 (snap 2) 1623952 = some 0#32
  store32_n0_3 : Mem.store32 (snap 2) 1623952 1#32 = some (snap 3)
  load32_n0_4 : Mem.load32 (snap 3) 1623652 = some 4294967295#32
  store32_n2_0 : Mem.store32 (snap 3) 1623952 0#32 = some (snap 4)
  load64_n4_0 : Mem.load64 (snap 4) 1112472 = some 4777962138238978#64
  store64_n4_1 : Mem.store64 (snap 4) 1047928 4777962138238978#64 = some (snap 5)
  store64_n4_2 : Mem.store64 (snap 5) 1048048 17180917112#64 = some (snap 6)
  f43_n4_3 : f43 host (fuel+11) (snap 6) w 1047792#32 0#32 1048192#32 1049237#32 1048048#32 =
    .ok [] ⟨snap 7, [.i32 1047792#32, .i32 0#32], w⟩
  load8_n4_4 : Mem.load8 (snap 7) 1047928 = some 2#8
  store32_n6_0 : Mem.store32 (snap 7) 1047808 7#32 = some (snap 8)
  load64_n6_1 : Mem.load64 (snap 8) 1048192 = some 6978462862540924#64
  store64_n6_2 : Mem.store64 (snap 8) 1047812 6978462862540924#64 = some (snap 9)
  load32_n6_3 : Mem.load32 (snap 9) 1048200 = some 71#32
  store32_n6_4 : Mem.store32 (snap 9) 1047820 71#32 = some (snap 10)
  load32_n6_5 : Mem.load32 (snap 10) 1623952 = some 0#32
  load32_n6_6 : Mem.load32 (snap 10) 1623652 = some 4294967295#32
  f147_n9_0 : f147 host (fuel+11) (snap 10) w 1047792#32 0#32 1047928#32 1613996#32 4#32 =
    .ok [] ⟨snap 11, [.i32 1047792#32, .i32 0#32], w'⟩
  load32_n9_1 : Mem.load32 (snap 11) 1047928 = some 4294967295#32
  f813_n13_0 : f813 host (fuel+11) (snap 11) w' 1047792#32 0#32 5#32 =
    .ok [.i32 1624704#32] ⟨snap 12, [.i32 1047792#32, .i32 0#32], w'⟩
  load8_n13_1 : Mem.load8 (snap 12) 1112784 = some 83#8
  store8_n13_2 : Mem.store8 (snap 12) 1624708 83#8 = some (snap 13)
  load32_n13_3 : Mem.load32 (snap 13) 1112780 = some 1429040741#32
  store32_n13_4 : Mem.store32 (snap 13) 1624704 1429040741#32 = some (snap 14)
  store16_n17_0 : Mem.store16 (snap 14) 1048228 1#16 = some (snap 15)
  store32_n17_1 : Mem.store32 (snap 15) 1048224 5#32 = some (snap 16)
  store32_n17_2 : Mem.store32 (snap 16) 1048220 0#32 = some (snap 17)
  store8_n17_3 : Mem.store8 (snap 17) 1048216 1#8 = some (snap 18)
  store32_n17_4 : Mem.store32 (snap 18) 1048212 46#32 = some (snap 19)
  store32_n17_5 : Mem.store32 (snap 19) 1048208 5#32 = some (snap 20)
  store32_n17_6 : Mem.store32 (snap 20) 1048204 0#32 = some (snap 21)
  store32_n17_7 : Mem.store32 (snap 21) 1048200 5#32 = some (snap 22)
  store32_n17_8 : Mem.store32 (snap 22) 1048196 1624704#32 = some (snap 23)
  store32_n17_9 : Mem.store32 (snap 23) 1048192 46#32 = some (snap 24)
  f86_n17_10 : f86 host (fuel+11) (snap 24) w' 1047792#32 0#32 1048048#32 1048192#32 =
    .ok [] ⟨snap 25, [.i32 1047792#32, .i32 0#32], w'⟩
  load32_n17_11 : Mem.load32 (snap 25) 1048048 = some 0#32
  load8_n19_0 : Mem.load8 (snap 25) 1048229 = some 0#8
  load8_n19_1 : Mem.load8 (snap 25) 1048228 = some 1#8
  load32_n19_2 : Mem.load32 (snap 25) 1048224 = some 5#32
  load32_n19_3 : Mem.load32 (snap 25) 1048220 = some 0#32
  load32_n23_0 : Mem.load32 (snap 25) 1048196 = some 1624704#32
  f813_n26_0 : f813 host (fuel+11) (snap 25) w' 1047792#32 0#32 5#32 =
    .ok [.i32 1624928#32] ⟨snap 26, [.i32 1047792#32, .i32 0#32], w'⟩
  copy_n28_0 : Mem.copy (snap 26) 1624928 1624704 5 = some (snap 27)
  store32_n27_0 : Mem.store32 (snap 27) 1048056 5#32 = some (snap 28)
  store32_n27_1 : Mem.store32 (snap 28) 1048052 1624928#32 = some (snap 29)
  store32_n27_2 : Mem.store32 (snap 29) 1048048 5#32 = some (snap 30)
  f816_n27_3 : f816 host (fuel+11) (snap 30) w' 1047792#32 0#32 1624704#32 =
    .ok [] ⟨snap 31, [.i32 1047792#32, .i32 0#32], w'⟩
  f455_n29_0 : f455 host (fuel+11) (snap 31) w' 1047792#32 0#32 1048192#32 1624928#32 5#32 =
    .ok [] ⟨snap 32, [.i32 1047792#32, .i32 0#32], w'⟩
  load8_n29_1 : Mem.load8 (snap 32) 1048192 = some 101#8
  load64_n30_0 : Mem.load64 (snap 32) 1048208 = some 91624537325568#64
  store64_n30_1 : Mem.store64 (snap 32) 1047900 91624537325568#64 = some (snap 33)
  load64_n30_2 : Mem.load64 (snap 33) 1048200 = some 91624537325823#64
  store64_n30_3 : Mem.store64 (snap 33) 1047892 91624537325823#64 = some (snap 34)
  load64_n30_4 : Mem.load64 (snap 34) 1048192 = some 28261#64
  store64_n30_5 : Mem.store64 (snap 34) 1047884 28261#64 = some (snap 35)
  store32_n31_0 : Mem.store32 (snap 35) 1047880 4294967295#32 = some (snap 36)
  load32_n31_1 : Mem.load32 (snap 36) 1048052 = some 1624928#32
  f816_n31_2 : f816 host (fuel+11) (snap 36) w' 1047792#32 0#32 1624928#32 =
    .ok [] ⟨snap 37, [.i32 1047792#32, .i32 0#32], w'⟩
  load64_n33_0 : Mem.load64 (snap 37) 1047900 = some 91624537325568#64
  store64_n33_1 : Mem.store64 (snap 37) 1047872 91624537325568#64 = some (snap 38)
  load64_n33_2 : Mem.load64 (snap 38) 1047892 = some 91624537325823#64
  store64_n33_3 : Mem.store64 (snap 38) 1047864 91624537325823#64 = some (snap 39)
  load64_n33_4 : Mem.load64 (snap 39) 1047884 = some 28261#64
  store64_n33_5 : Mem.store64 (snap 39) 1047856 28261#64 = some (snap 40)
  f455_n35_0 : f455 host (fuel+11) (snap 40) w' 1047792#32 0#32 1048192#32 1112780#32 5#32 =
    .ok [] ⟨snap 41, [.i32 1047792#32, .i32 0#32], w'⟩
  load8_n35_1 : Mem.load8 (snap 41) 1048192 = some 101#8
  load64_n36_0 : Mem.load64 (snap 41) 1048208 = some 91624537325568#64
  store64_n36_1 : Mem.store64 (snap 41) 1047944 91624537325568#64 = some (snap 42)
  load64_n36_2 : Mem.load64 (snap 42) 1048200 = some 91624537325823#64
  store64_n36_3 : Mem.store64 (snap 42) 1047936 91624537325823#64 = some (snap 43)
  load64_n36_4 : Mem.load64 (snap 43) 1048192 = some 28261#64
  store64_n36_5 : Mem.store64 (snap 43) 1047928 28261#64 = some (snap 44)
  load32_n36_6 : Mem.load32 (snap 44) 1047800 = some 1624688#32
  load32_n36_7 : Mem.load32 (snap 44) 1047804 = some 3#32
  f660_n36_8 : f660 host (fuel+11) (snap 44) w' 1047792#32 0#32 1048192#32 1047928#32 1624688#32 3#32 =
    .ok [] ⟨snap 45, [.i32 1047792#32, .i32 0#32], w'⟩
  load64_n36_9 : Mem.load64 (snap 45) 1048196 = some 4296592224#64
  store64_n36_10 : Mem.store64 (snap 45) 1048048 4296592224#64 = some (snap 46)
  load64_n36_11 : Mem.load64 (snap 46) 1048204 = some 7120849618337796#64
  store64_n36_12 : Mem.store64 (snap 46) 1048056 7120849618337796#64 = some (snap 47)
  load64_n36_13 : Mem.load64 (snap 47) 1048212 = some 121380070752258#64
  store64_n36_14 : Mem.store64 (snap 47) 1048064 121380070752258#64 = some (snap 48)
  load64_n36_15 : Mem.load64 (snap 48) 1048220 = some 1095216660480#64
  store64_n36_16 : Mem.store64 (snap 48) 1048072 1095216660480#64 = some (snap 49)
  load64_n36_17 : Mem.load64 (snap 49) 1048228 = some 21333#64
  store64_n36_18 : Mem.store64 (snap 49) 1048080 21333#64 = some (snap 50)
  load64_n36_19 : Mem.load64 (snap 50) 1048236 = some 1047928#64
  store64_n36_20 : Mem.store64 (snap 50) 1048088 1047928#64 = some (snap 51)
  load32_n36_21 : Mem.load32 (snap 51) 1048192 = some 1#32
  load32_n37_0 : Mem.load32 (snap 51) 1048284 = some 0#32
  store32_n37_1 : Mem.store32 (snap 51) 1048136 0#32 = some (snap 52)
  load64_n37_2 : Mem.load64 (snap 52) 1048276 = some 0#64
  store64_n37_3 : Mem.store64 (snap 52) 1048128 0#64 = some (snap 53)
  load64_n37_4 : Mem.load64 (snap 53) 1048268 = some 382252089367#64
  store64_n37_5 : Mem.store64 (snap 53) 1048120 382252089367#64 = some (snap 54)
  load64_n37_6 : Mem.load64 (snap 54) 1048260 = some 545462508896#64
  store64_n37_7 : Mem.store64 (snap 54) 1048112 545462508896#64 = some (snap 55)
  load64_n37_8 : Mem.load64 (snap 55) 1048252 = some 0#64
  store64_n37_9 : Mem.store64 (snap 55) 1048104 0#64 = some (snap 56)
  load64_n37_10 : Mem.load64 (snap 56) 1048244 = some 0#64
  store64_n37_11 : Mem.store64 (snap 56) 1048096 0#64 = some (snap 57)
  load64_n37_12 : Mem.load64 (snap 57) 1048048 = some 4296592224#64
  store64_n37_13 : Mem.store64 (snap 57) 1048144 4296592224#64 = some (snap 58)
  load64_n37_14 : Mem.load64 (snap 58) 1048056 = some 7120849618337796#64
  store64_n37_15 : Mem.store64 (snap 58) 1048152 7120849618337796#64 = some (snap 59)
  load64_n37_16 : Mem.load64 (snap 59) 1048064 = some 121380070752258#64
  store64_n37_17 : Mem.store64 (snap 59) 1048160 121380070752258#64 = some (snap 60)
  load64_n37_18 : Mem.load64 (snap 60) 1048072 = some 1095216660480#64
  store64_n37_19 : Mem.store64 (snap 60) 1048168 1095216660480#64 = some (snap 61)
  load64_n37_20 : Mem.load64 (snap 61) 1048080 = some 21333#64
  store64_n37_21 : Mem.store64 (snap 61) 1048176 21333#64 = some (snap 62)
  load64_n37_22 : Mem.load64 (snap 62) 1048088 = some 1047928#64
  store64_n37_23 : Mem.store64 (snap 62) 1048184 1047928#64 = some (snap 63)
  f661_n37_24 : f661 host (fuel+11) (snap 63) w' 1047792#32 0#32 1047856#32 1047928#32 =
    .ok [.i32 1#32] ⟨snap 64, [.i32 1047792#32, .i32 0#32], w'⟩
  load64_n39_0 : Mem.load64 (snap 64) 1048184 = some 1047928#64
  store64_n39_1 : Mem.store64 (snap 64) 1048040 1047928#64 = some (snap 65)
  load64_n39_2 : Mem.load64 (snap 65) 1048176 = some 21333#64
  store64_n39_3 : Mem.store64 (snap 65) 1048032 21333#64 = some (snap 66)
  load64_n39_4 : Mem.load64 (snap 66) 1048168 = some 1095216660480#64
  store64_n39_5 : Mem.store64 (snap 66) 1048024 1095216660480#64 = some (snap 67)
  load64_n39_6 : Mem.load64 (snap 67) 1048160 = some 121380070752258#64
  store64_n39_7 : Mem.store64 (snap 67) 1048016 121380070752258#64 = some (snap 68)
  load64_n39_8 : Mem.load64 (snap 68) 1048152 = some 7120849618337796#64
  store64_n39_9 : Mem.store64 (snap 68) 1048008 7120849618337796#64 = some (snap 69)
  load64_n39_10 : Mem.load64 (snap 69) 1048144 = some 4296592224#64
  store64_n39_11 : Mem.store64 (snap 69) 1048000 4296592224#64 = some (snap 70)
  load64_n39_12 : Mem.load64 (snap 70) 1048096 = some 0#64
  store64_n39_13 : Mem.store64 (snap 70) 1047952 0#64 = some (snap 71)
  load64_n39_14 : Mem.load64 (snap 71) 1048104 = some 0#64
  store64_n39_15 : Mem.store64 (snap 71) 1047960 0#64 = some (snap 72)
  load64_n39_16 : Mem.load64 (snap 72) 1048112 = some 545462508896#64
  store64_n39_17 : Mem.store64 (snap 72) 1047968 545462508896#64 = some (snap 73)
  load64_n39_18 : Mem.load64 (snap 73) 1048120 = some 382252089367#64
  store64_n39_19 : Mem.store64 (snap 73) 1047976 382252089367#64 = some (snap 74)
  load64_n39_20 : Mem.load64 (snap 74) 1048128 = some 0#64
  store64_n39_21 : Mem.store64 (snap 74) 1047984 0#64 = some (snap 75)
  load32_n39_22 : Mem.load32 (snap 75) 1048136 = some 0#32
  store32_n39_23 : Mem.store32 (snap 75) 1047992 0#32 = some (snap 76)
  load32_n41_0 : Mem.load32 (snap 76) 1623456 = some 0#32
  store32_n41_1 : Mem.store32 (snap 76) 1623456 4294967295#32 = some (snap 77)
  load32_n41_2 : Mem.load32 (snap 77) 1623460 = some 4294967295#32
  store32_n43_0 : Mem.store32 (snap 77) 1623460 1#32 = some (snap 78)
  load64_n43_1 : Mem.load64 (snap 78) 1048000 = some 4296592224#64
  store64_n43_2 : Mem.store64 (snap 78) 1623464 4296592224#64 = some (snap 79)
  load64_n43_3 : Mem.load64 (snap 79) 1048008 = some 7120849618337796#64
  store64_n43_4 : Mem.store64 (snap 79) 1623472 7120849618337796#64 = some (snap 80)
  load64_n43_5 : Mem.load64 (snap 80) 1048016 = some 121380070752258#64
  store64_n43_6 : Mem.store64 (snap 80) 1623480 121380070752258#64 = some (snap 81)
  load64_n43_7 : Mem.load64 (snap 81) 1048024 = some 1095216660480#64
  store64_n43_8 : Mem.store64 (snap 81) 1623488 1095216660480#64 = some (snap 82)
  load64_n43_9 : Mem.load64 (snap 82) 1048032 = some 21333#64
  store64_n43_10 : Mem.store64 (snap 82) 1623496 21333#64 = some (snap 83)
  load64_n43_11 : Mem.load64 (snap 83) 1048040 = some 1047928#64
  store64_n43_12 : Mem.store64 (snap 83) 1623504 1047928#64 = some (snap 84)
  load64_n43_13 : Mem.load64 (snap 84) 1047952 = some 0#64
  store64_n43_14 : Mem.store64 (snap 84) 1623512 0#64 = some (snap 85)
  load64_n43_15 : Mem.load64 (snap 85) 1047960 = some 0#64
  store64_n43_16 : Mem.store64 (snap 85) 1623520 0#64 = some (snap 86)
  load64_n43_17 : Mem.load64 (snap 86) 1047968 = some 545462508896#64
  store64_n43_18 : Mem.store64 (snap 86) 1623528 545462508896#64 = some (snap 87)
  load64_n43_19 : Mem.load64 (snap 87) 1047976 = some 382252089367#64
  store64_n43_20 : Mem.store64 (snap 87) 1623536 382252089367#64 = some (snap 88)
  load64_n43_21 : Mem.load64 (snap 88) 1047984 = some 0#64
  store64_n43_22 : Mem.store64 (snap 88) 1623544 0#64 = some (snap 89)
  load32_n43_23 : Mem.load32 (snap 89) 1047992 = some 0#32
  store32_n43_24 : Mem.store32 (snap 89) 1623552 0#32 = some (snap 90)
  store32_n43_25 : Mem.store32 (snap 90) 1623556 4294967295#32 = some (snap 91)
  copy_n43_26 : Mem.copy (snap 91) 1623560 1048288 92 = some (snap 92)
  load32_n43_27 : Mem.load32 (snap 92) 1623456 = some 4294967295#32
  store32_n43_28 : Mem.store32 (snap 92) 1623456 0#32 = some (snap 93)
  load32_n43_29 : Mem.load32 (snap 93) 1047944 = some 0#32
  load32_n46_0 : Mem.load32 (snap 93) 1623952 = some 0#32
  load32_n49_0 : Mem.load32 (snap 93) 1047804 = some 3#32
  load32_n49_1 : Mem.load32 (snap 93) 1047800 = some 1624688#32
  store32_n49_2 : Mem.store32 (snap 93) 1623952 4294967295#32 = some (snap 94)
  f813_n49_3 : f813 host (fuel+11) (snap 94) w' 1047792#32 0#32 3#32 =
    .ok [.i32 1624704#32] ⟨snap 95, [.i32 1047792#32, .i32 0#32], w'⟩
  copy_n53_0 : Mem.copy (snap 95) 1624704 1624688 3 = some (snap 96)
  load32_n52_0 : Mem.load32 (snap 96) 1623652 = some 4294967295#32
  store32_n56_0 : Mem.store32 (snap 96) 1623956 1624704#32 = some (snap 97)
  store32_n56_1 : Mem.store32 (snap 97) 1623652 3#32 = some (snap 98)
  store32_n56_2 : Mem.store32 (snap 98) 1623960 3#32 = some (snap 99)
  store32_n56_3 : Mem.store32 (snap 99) 1048432 4294967295#32 = some (snap 100)
  store32_n56_4 : Mem.store32 (snap 100) 1623952 0#32 = some (snap 101)
  load32_n56_5 : Mem.load32 (snap 101) 1047872 = some 0#32
  f637_n59_0 : f637 host (fuel+11) (snap 101) w' 1047792#32 0#32 1047808#32 =
    .ok [] ⟨mem, [.i32 1047792#32, .i32 0#32], w'⟩

variable {σ : Type} {host : Host σ} {fuel : Nat} {found mem : Mem} {w w' : World σ}

theorem step0 (h : Inputs host fuel found mem w w') :
    f105.n0 host (fuel+11) found w 1048384#32 0#32 1048432#32 1624688#32
      3#32 0#32 0#32 0#32 0#64 0#64 0#32 0#32 0#32 =
    f105.n2 host (fuel+11) (h.snap 3) w 1047792#32 0#32 1048432#32 1624688#32
      3#32 1047792#32 0#32 0#32 0#64 0#64 0#32 0#32 0#32 := by
  followLocale @f105.n0.eq, h.store32_n0_0, h.store32_n0_1, h.load32_n0_2,
    h.store32_n0_3, h.load32_n0_4

theorem step2 (h : Inputs host fuel found mem w w') :
    f105.n2 host (fuel+11) (h.snap 3) w 1047792#32 0#32 1048432#32 1624688#32
      3#32 1047792#32 0#32 0#32 0#64 0#64 0#32 0#32 0#32 =
    f105.n4 host (fuel+11) (h.snap 4) w 1047792#32 0#32 1048432#32 1624688#32
      3#32 1047792#32 0#32 0#32 0#64 0#64 0#32 0#32 0#32 := by
  followLocale @f105.n2.eq, h.store32_n2_0

theorem step4 (h : Inputs host fuel found mem w w') :
    f105.n4 host (fuel+11) (h.snap 4) w 1047792#32 0#32 1048432#32 1624688#32
      3#32 1047792#32 0#32 0#32 0#64 0#64 0#32 0#32 0#32 =
    f105.n6 host (fuel+11) (h.snap 7) w 1047792#32 0#32 1048432#32 1624688#32
      3#32 1047792#32 0#32 0#32 0#64 0#64 0#32 0#32 0#32 := by
  followLocale @f105.n4.eq, h.load64_n4_0, h.store64_n4_1, h.store64_n4_2,
    h.f43_n4_3, h.load8_n4_4

theorem step6 (h : Inputs host fuel found mem w w') :
    f105.n6 host (fuel+11) (h.snap 7) w 1047792#32 0#32 1048432#32 1624688#32
      3#32 1047792#32 0#32 0#32 0#64 0#64 0#32 0#32 0#32 =
    f105.n9 host (fuel+11) (h.snap 10) w 1047792#32 0#32 1048432#32 1624688#32
      3#32 1047792#32 0#32 0#32 0#64 0#64 0#32 0#32 0#32 := by
  followLocale @f105.n6.eq, h.store32_n6_0, h.load64_n6_1, h.store64_n6_2,
    h.load32_n6_3, h.store32_n6_4, h.load32_n6_5, h.load32_n6_6

theorem step9 (h : Inputs host fuel found mem w w') :
    f105.n9 host (fuel+11) (h.snap 10) w 1047792#32 0#32 1048432#32 1624688#32
      3#32 1047792#32 0#32 0#32 0#64 0#64 0#32 0#32 0#32 =
    f105.n13 host (fuel+11) (h.snap 11) w' 1047792#32 0#32 1048432#32 4294967295#32
      3#32 1047792#32 0#32 0#32 0#64 0#64 0#32 0#32 0#32 := by
  followLocale @f105.n9.eq, h.f147_n9_0, h.load32_n9_1

theorem step13 (h : Inputs host fuel found mem w w') :
    f105.n13 host (fuel+11) (h.snap 11) w' 1047792#32 0#32 1048432#32 4294967295#32
      3#32 1047792#32 0#32 0#32 0#64 0#64 0#32 0#32 0#32 =
    f105.n17 host (fuel+11) (h.snap 14) w' 1047792#32 0#32 1048432#32 4294967295#32
      5#32 1047792#32 1624704#32 0#32 0#64 0#64 0#32 0#32 0#32 := by
  followLocale @f105.n13.eq, h.f813_n13_0, h.load8_n13_1, h.store8_n13_2,
    h.load32_n13_3, h.store32_n13_4

theorem step17 (h : Inputs host fuel found mem w w') :
    f105.n17 host (fuel+11) (h.snap 14) w' 1047792#32 0#32 1048432#32 4294967295#32
      5#32 1047792#32 1624704#32 0#32 0#64 0#64 0#32 0#32 0#32 =
    f105.n19 host (fuel+11) (h.snap 25) w' 1047792#32 0#32 1048432#32 4294967295#32
      5#32 1047792#32 1624704#32 0#32 0#64 0#64 0#32 0#32 0#32 := by
  followLocale @f105.n17.eq, h.store16_n17_0, h.store32_n17_1, h.store32_n17_2,
    h.store8_n17_3, h.store32_n17_4, h.store32_n17_5, h.store32_n17_6,
    h.store32_n17_7, h.store32_n17_8, h.store32_n17_9, h.f86_n17_10,
    h.load32_n17_11

theorem step19 (h : Inputs host fuel found mem w w') :
    f105.n19 host (fuel+11) (h.snap 25) w' 1047792#32 0#32 1048432#32 4294967295#32
      5#32 1047792#32 1624704#32 0#32 0#64 0#64 0#32 0#32 0#32 =
    f105.n23 host (fuel+11) (h.snap 25) w' 1047792#32 0#32 1048432#32 4294967295#32
      0#32 1047792#32 1624704#32 0#32 0#64 0#64 5#32 0#32 0#32 := by
  followLocale @f105.n19.eq, h.load8_n19_0, h.load8_n19_1, h.load32_n19_2,
    h.load32_n19_3

theorem step23 (h : Inputs host fuel found mem w w') :
    f105.n23 host (fuel+11) (h.snap 25) w' 1047792#32 0#32 1048432#32 4294967295#32
      0#32 1047792#32 1624704#32 0#32 0#64 0#64 5#32 0#32 0#32 =
    f105.n20 host (fuel+11) (h.snap 25) w' 1047792#32 0#32 1048432#32 1624704#32
      5#32 1047792#32 1624704#32 0#32 0#64 0#64 5#32 0#32 0#32 := by
  followLocale @f105.n23.eq, h.load32_n23_0

theorem step20 (h : Inputs host fuel found mem w w') :
    f105.n20 host (fuel+11) (h.snap 25) w' 1047792#32 0#32 1048432#32 1624704#32
      5#32 1047792#32 1624704#32 0#32 0#64 0#64 5#32 0#32 0#32 =
    f105.n26 host (fuel+11) (h.snap 25) w' 1047792#32 0#32 1048432#32 1624704#32
      5#32 1047792#32 1624704#32 0#32 0#64 0#64 1624704#32 0#32 0#32 := by
  followLocale @f105.n20.eq

theorem step26 (h : Inputs host fuel found mem w w') :
    f105.n26 host (fuel+11) (h.snap 25) w' 1047792#32 0#32 1048432#32 1624704#32
      5#32 1047792#32 1624704#32 0#32 0#64 0#64 1624704#32 0#32 0#32 =
    f105.n28 host (fuel+11) (h.snap 26) w' 1047792#32 0#32 1048432#32 1624928#32
      5#32 1047792#32 1624704#32 0#32 0#64 0#64 1624704#32 0#32 0#32 := by
  followLocale @f105.n26.eq, h.f813_n26_0

theorem step28 (h : Inputs host fuel found mem w w') :
    f105.n28 host (fuel+11) (h.snap 26) w' 1047792#32 0#32 1048432#32 1624928#32
      5#32 1047792#32 1624704#32 0#32 0#64 0#64 1624704#32 0#32 0#32 =
    f105.n27 host (fuel+11) (h.snap 27) w' 1047792#32 0#32 1048432#32 1624928#32
      5#32 1047792#32 1624704#32 0#32 0#64 0#64 1624704#32 0#32 0#32 := by
  followLocale @f105.n28.eq, h.copy_n28_0

theorem step27 (h : Inputs host fuel found mem w w') :
    f105.n27 host (fuel+11) (h.snap 27) w' 1047792#32 0#32 1048432#32 1624928#32
      5#32 1047792#32 1624704#32 0#32 0#64 0#64 1624704#32 0#32 0#32 =
    f105.n29 host (fuel+11) (h.snap 31) w' 1047792#32 0#32 1048432#32 1624928#32
      5#32 1047792#32 1624704#32 0#32 0#64 0#64 1624704#32 0#32 0#32 := by
  followLocale @f105.n27.eq, h.store32_n27_0, h.store32_n27_1, h.store32_n27_2,
    h.f816_n27_3

theorem step29 (h : Inputs host fuel found mem w w') :
    f105.n29 host (fuel+11) (h.snap 31) w' 1047792#32 0#32 1048432#32 1624928#32
      5#32 1047792#32 1624704#32 0#32 0#64 0#64 1624704#32 0#32 0#32 =
    f105.n30 host (fuel+11) (h.snap 32) w' 1047792#32 0#32 1048432#32 1624928#32
      5#32 1047792#32 101#32 0#32 0#64 0#64 1624704#32 0#32 0#32 := by
  followLocale @f105.n29.eq, h.f455_n29_0, h.load8_n29_1

theorem step30 (h : Inputs host fuel found mem w w') :
    f105.n30 host (fuel+11) (h.snap 32) w' 1047792#32 0#32 1048432#32 1624928#32
      5#32 1047792#32 101#32 0#32 0#64 0#64 1624704#32 0#32 0#32 =
    f105.n31 host (fuel+11) (h.snap 35) w' 1047792#32 0#32 1048432#32 4294967295#32
      5#32 1047792#32 101#32 0#32 0#64 0#64 1624704#32 0#32 0#32 := by
  followLocale @f105.n30.eq, h.load64_n30_0, h.store64_n30_1, h.load64_n30_2,
    h.store64_n30_3, h.load64_n30_4, h.store64_n30_5

theorem step31 (h : Inputs host fuel found mem w w') :
    f105.n31 host (fuel+11) (h.snap 35) w' 1047792#32 0#32 1048432#32 4294967295#32
      5#32 1047792#32 101#32 0#32 0#64 0#64 1624704#32 0#32 0#32 =
    f105.n32 host (fuel+11) (h.snap 37) w' 1047792#32 0#32 1048432#32 4294967295#32
      5#32 1047792#32 101#32 0#32 0#64 0#64 1624704#32 0#32 0#32 := by
  followLocale @f105.n31.eq, h.store32_n31_0, h.load32_n31_1, h.f816_n31_2

theorem step32 (h : Inputs host fuel found mem w w') :
    f105.n32 host (fuel+11) (h.snap 37) w' 1047792#32 0#32 1048432#32 4294967295#32
      5#32 1047792#32 101#32 0#32 0#64 0#64 1624704#32 0#32 0#32 =
    f105.n33 host (fuel+11) (h.snap 37) w' 1047792#32 0#32 1048432#32 4294967295#32
      5#32 1047792#32 101#32 0#32 0#64 0#64 1624704#32 0#32 0#32 := by
  followLocale @f105.n32.eq

theorem step33 (h : Inputs host fuel found mem w w') :
    f105.n33 host (fuel+11) (h.snap 37) w' 1047792#32 0#32 1048432#32 4294967295#32
      5#32 1047792#32 101#32 0#32 0#64 0#64 1624704#32 0#32 0#32 =
    f105.n35 host (fuel+11) (h.snap 40) w' 1047792#32 0#32 1048432#32 4294967295#32
      5#32 1047792#32 101#32 0#32 0#64 0#64 1624704#32 0#32 0#32 := by
  followLocale @f105.n33.eq, h.load64_n33_0, h.store64_n33_1, h.load64_n33_2,
    h.store64_n33_3, h.load64_n33_4, h.store64_n33_5

theorem step35 (h : Inputs host fuel found mem w w') :
    f105.n35 host (fuel+11) (h.snap 40) w' 1047792#32 0#32 1048432#32 4294967295#32
      5#32 1047792#32 101#32 0#32 0#64 0#64 1624704#32 0#32 0#32 =
    f105.n36 host (fuel+11) (h.snap 41) w' 1047792#32 0#32 1048432#32 4294967295#32
      5#32 1047792#32 101#32 0#32 0#64 0#64 1624704#32 0#32 0#32 := by
  followLocale @f105.n35.eq, h.f455_n35_0, h.load8_n35_1

theorem step36 (h : Inputs host fuel found mem w w') :
    f105.n36 host (fuel+11) (h.snap 41) w' 1047792#32 0#32 1048432#32 4294967295#32
      5#32 1047792#32 101#32 0#32 0#64 0#64 1624704#32 0#32 0#32 =
    f105.n37 host (fuel+11) (h.snap 51) w' 1047792#32 0#32 1048432#32 4294967295#32
      5#32 1047792#32 101#32 1#32 0#64 0#64 1624704#32 0#32 0#32 := by
  followLocale @f105.n36.eq, h.load64_n36_0, h.store64_n36_1, h.load64_n36_2,
    h.store64_n36_3, h.load64_n36_4, h.store64_n36_5, h.load32_n36_6,
    h.load32_n36_7, h.f660_n36_8, h.load64_n36_9, h.store64_n36_10,
    h.load64_n36_11, h.store64_n36_12, h.load64_n36_13, h.store64_n36_14,
    h.load64_n36_15, h.store64_n36_16, h.load64_n36_17, h.store64_n36_18,
    h.load64_n36_19, h.store64_n36_20, h.load32_n36_21

theorem step37 (h : Inputs host fuel found mem w w') :
    f105.n37 host (fuel+11) (h.snap 51) w' 1047792#32 0#32 1048432#32 4294967295#32
      5#32 1047792#32 101#32 1#32 0#64 0#64 1624704#32 0#32 0#32 =
    f105.n39 host (fuel+11) (h.snap 64) w' 1047792#32 0#32 1048432#32 4294967295#32
      5#32 1047792#32 101#32 1#32 0#64 0#64 1624704#32 0#32 0#32 := by
  followLocale @f105.n37.eq, h.load32_n37_0, h.store32_n37_1, h.load64_n37_2,
    h.store64_n37_3, h.load64_n37_4, h.store64_n37_5, h.load64_n37_6,
    h.store64_n37_7, h.load64_n37_8, h.store64_n37_9, h.load64_n37_10,
    h.store64_n37_11, h.load64_n37_12, h.store64_n37_13, h.load64_n37_14,
    h.store64_n37_15, h.load64_n37_16, h.store64_n37_17, h.load64_n37_18,
    h.store64_n37_19, h.load64_n37_20, h.store64_n37_21, h.load64_n37_22,
    h.store64_n37_23, h.f661_n37_24

theorem step39 (h : Inputs host fuel found mem w w') :
    f105.n39 host (fuel+11) (h.snap 64) w' 1047792#32 0#32 1048432#32 4294967295#32
      5#32 1047792#32 101#32 1#32 0#64 0#64 1624704#32 0#32 0#32 =
    f105.n41 host (fuel+11) (h.snap 76) w' 1047792#32 0#32 1048432#32 4294967295#32
      5#32 1047792#32 101#32 1#32 0#64 0#64 4294967295#32 0#32 0#32 := by
  followLocale @f105.n39.eq, h.load64_n39_0, h.store64_n39_1, h.load64_n39_2,
    h.store64_n39_3, h.load64_n39_4, h.store64_n39_5, h.load64_n39_6,
    h.store64_n39_7, h.load64_n39_8, h.store64_n39_9, h.load64_n39_10,
    h.store64_n39_11, h.load64_n39_12, h.store64_n39_13, h.load64_n39_14,
    h.store64_n39_15, h.load64_n39_16, h.store64_n39_17, h.load64_n39_18,
    h.store64_n39_19, h.load64_n39_20, h.store64_n39_21, h.load32_n39_22,
    h.store32_n39_23

theorem step41 (h : Inputs host fuel found mem w w') :
    f105.n41 host (fuel+11) (h.snap 76) w' 1047792#32 0#32 1048432#32 4294967295#32
      5#32 1047792#32 101#32 1#32 0#64 0#64 4294967295#32 0#32 0#32 =
    f105.n43 host (fuel+11) (h.snap 77) w' 1047792#32 0#32 1048432#32 4294967295#32
      4294967295#32 1047792#32 101#32 1#32 0#64 0#64 4294967295#32 0#32 0#32 := by
  followLocale @f105.n41.eq, h.load32_n41_0, h.store32_n41_1, h.load32_n41_2

theorem step43 (h : Inputs host fuel found mem w w') :
    f105.n43 host (fuel+11) (h.snap 77) w' 1047792#32 0#32 1048432#32 4294967295#32
      4294967295#32 1047792#32 101#32 1#32 0#64 0#64 4294967295#32 0#32 0#32 =
    f105.n46 host (fuel+11) (h.snap 93) w' 1047792#32 0#32 1048432#32 4294967295#32
      0#32 1047792#32 101#32 1#32 0#64 0#64 4294967295#32 0#32 0#32 := by
  followLocale @f105.n43.eq, h.store32_n43_0, h.load64_n43_1, h.store64_n43_2,
    h.load64_n43_3, h.store64_n43_4, h.load64_n43_5, h.store64_n43_6,
    h.load64_n43_7, h.store64_n43_8, h.load64_n43_9, h.store64_n43_10,
    h.load64_n43_11, h.store64_n43_12, h.load64_n43_13, h.store64_n43_14,
    h.load64_n43_15, h.store64_n43_16, h.load64_n43_17, h.store64_n43_18,
    h.load64_n43_19, h.store64_n43_20, h.load64_n43_21, h.store64_n43_22,
    h.load32_n43_23, h.store32_n43_24, h.store32_n43_25, h.copy_n43_26,
    h.load32_n43_27, h.store32_n43_28, h.load32_n43_29

theorem step46 (h : Inputs host fuel found mem w w') :
    f105.n46 host (fuel+11) (h.snap 93) w' 1047792#32 0#32 1048432#32 4294967295#32
      0#32 1047792#32 101#32 1#32 0#64 0#64 4294967295#32 0#32 0#32 =
    f105.n49 host (fuel+11) (h.snap 93) w' 1047792#32 0#32 1048432#32 4294967295#32
      0#32 1047792#32 101#32 1#32 0#64 0#64 4294967295#32 0#32 0#32 := by
  followLocale @f105.n46.eq, h.load32_n46_0

theorem step49 (h : Inputs host fuel found mem w w') :
    f105.n49 host (fuel+11) (h.snap 93) w' 1047792#32 0#32 1048432#32 4294967295#32
      0#32 1047792#32 101#32 1#32 0#64 0#64 4294967295#32 0#32 0#32 =
    f105.n53 host (fuel+11) (h.snap 95) w' 1047792#32 0#32 1048432#32 1624688#32
      3#32 1047792#32 1624704#32 1#32 0#64 0#64 4294967295#32 0#32 0#32 := by
  followLocale @f105.n49.eq, h.load32_n49_0, h.load32_n49_1, h.store32_n49_2,
    h.f813_n49_3

theorem step53 (h : Inputs host fuel found mem w w') :
    f105.n53 host (fuel+11) (h.snap 95) w' 1047792#32 0#32 1048432#32 1624688#32
      3#32 1047792#32 1624704#32 1#32 0#64 0#64 4294967295#32 0#32 0#32 =
    f105.n52 host (fuel+11) (h.snap 96) w' 1047792#32 0#32 1048432#32 1624688#32
      3#32 1047792#32 1624704#32 1#32 0#64 0#64 4294967295#32 0#32 0#32 := by
  followLocale @f105.n53.eq, h.copy_n53_0

theorem step52 (h : Inputs host fuel found mem w w') :
    f105.n52 host (fuel+11) (h.snap 96) w' 1047792#32 0#32 1048432#32 1624688#32
      3#32 1047792#32 1624704#32 1#32 0#64 0#64 4294967295#32 0#32 0#32 =
    f105.n56 host (fuel+11) (h.snap 96) w' 1047792#32 0#32 1048432#32 1624688#32
      3#32 1047792#32 1624704#32 1#32 0#64 0#64 4294967295#32 0#32 0#32 := by
  followLocale @f105.n52.eq, h.load32_n52_0

theorem step56 (h : Inputs host fuel found mem w w') :
    f105.n56 host (fuel+11) (h.snap 96) w' 1047792#32 0#32 1048432#32 1624688#32
      3#32 1047792#32 1624704#32 1#32 0#64 0#64 4294967295#32 0#32 0#32 =
    f105.n59 host (fuel+11) (h.snap 101) w' 1047792#32 0#32 1048432#32 1624688#32
      0#32 1047792#32 1624704#32 1#32 0#64 0#64 4294967295#32 0#32 0#32 := by
  followLocale @f105.n56.eq, h.store32_n56_0, h.store32_n56_1, h.store32_n56_2,
    h.store32_n56_3, h.store32_n56_4, h.load32_n56_5

theorem step59 (h : Inputs host fuel found mem w w') :
    f105.n59 host (fuel+11) (h.snap 101) w' 1047792#32 0#32 1048432#32 1624688#32
      0#32 1047792#32 1624704#32 1#32 0#64 0#64 4294967295#32 0#32 0#32 =
    f105.n8 host (fuel+11) mem w' 1047792#32 0#32 1048432#32 1624688#32
      0#32 1047792#32 1624704#32 1#32 0#64 0#64 4294967295#32 0#32 0#32 := by
  followLocale @f105.n59.eq, h.f637_n59_0

theorem step8 (_h : Inputs host fuel found mem w w') :
    f105.n8 host (fuel+11) mem w' 1047792#32 0#32 1048432#32 1624688#32
      0#32 1047792#32 1624704#32 1#32 0#64 0#64 4294967295#32 0#32 0#32 =
    .ok [] ⟨mem, [.i32 1048384#32, .i32 0#32], w'⟩ := by
  followLocale @f105.n8.eq

/-- All calls except f147 preserve the world. This proves the exact
    f105 return and stack restoration, conditional on the individual calls,
    loads, stores and copies recorded in Inputs. -/
theorem locale (h : Inputs host fuel found mem w w') :
    f105 host (fuel+12) found w 1048384#32 0#32 1048432#32 1624688#32 3#32 =
    .ok [] ⟨mem, [.i32 1048384#32, .i32 0#32], w'⟩ := by
  rw [f105.eq_succ]
  calc
    _ = _ := step0 h
    _ = _ := step2 h
    _ = _ := step4 h
    _ = _ := step6 h
    _ = _ := step9 h
    _ = _ := step13 h
    _ = _ := step17 h
    _ = _ := step19 h
    _ = _ := step23 h
    _ = _ := step20 h
    _ = _ := step26 h
    _ = _ := step28 h
    _ = _ := step27 h
    _ = _ := step29 h
    _ = _ := step30 h
    _ = _ := step31 h
    _ = _ := step32 h
    _ = _ := step33 h
    _ = _ := step35 h
    _ = _ := step36 h
    _ = _ := step37 h
    _ = _ := step39 h
    _ = _ := step41 h
    _ = _ := step43 h
    _ = _ := step46 h
    _ = _ := step49 h
    _ = _ := step53 h
    _ = _ := step52 h
    _ = _ := step56 h
    _ = _ := step59 h
    _ = .ok [] ⟨mem, [.i32 1048384#32, .i32 0#32], w'⟩ := step8 h

#print axioms locale
end CatLocale
