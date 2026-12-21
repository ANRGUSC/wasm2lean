/- Clap ArgMatches.get_flag on the unmodified cat path. Read-only
   observations of the parser's output and static data suffice for all
   thirteen calls. The only writes are in f29's 80-byte stack frame. -/
import CatAppletCompare
import Coreutils
open Wasm2Lean Coreutils CatAppletCompare
namespace CatAppletFlags
set_option maxHeartbeats 1200000
set_option maxRecDepth 60000
set_option Elab.async false
set_option linter.all false
attribute [local irreducible] Coreutils.module Coreutils.f29 Coreutils.f801

abbrev Above := Mem.EqAbove 982368

theorem word {a b : Mem} (h : Above a b) (p : Nat) (high : 982368 ≤ p) :
    b.load32 p = a.load32 p := by
  by_cases fit : p+4 ≤ a.size
  · rw [Mem.load32_eq_some (by rw [h.size]; exact fit), Mem.load32_eq_some fit,
      Mem.EqAbove.read32 h high]
  rw [Mem.load32_eq_none (by rw [h.size]; omega), Mem.load32_eq_none (by omega)]

theorem long {a b : Mem} (h : Above a b) (p : Nat) (high : 982368 ≤ p) :
    b.load64 p = a.load64 p := by
  by_cases fit : p+8 ≤ a.size
  · rw [Mem.load64_eq_some (by rw [h.size]; exact fit), Mem.load64_eq_some fit,
      Mem.EqAbove.read64 h high]
  rw [Mem.load64_eq_none (by rw [h.size]; omega), Mem.load64_eq_none (by omega)]

theorem byte {a b : Mem} (h : Above a b) (p : Nat) (high : 982368 ≤ p) :
    b.load8 p = a.load8 p := by
  by_cases fit : p+1 ≤ a.size
  · rw [Mem.load8_eq_some (by rw [h.size]; exact fit), Mem.load8_eq_some fit,
      Mem.EqAbove.read8 h high]
  rw [Mem.load8_eq_none (by rw [h.size]; omega), Mem.load8_eq_none (by omega)]

def staged (m : Mem) (name len : BitVec 32) : Mem :=
  (m.write32 982292 len).write32 982288 name

def checked (m : Mem) (name len : BitVec 32) : Mem := boolTyped (staged m name len)

theorem enter (m : Mem) (name len : BitVec 32) : Above m (staged m name len) :=
  (Mem.EqAbove.write32 m len (a := 982292) (s := 982368) (by decide)).trans
    (Mem.EqAbove.write32 _ name (by decide))

theorem leave (m : Mem) : Above m (boolTyped m) :=
  (Mem.EqAbove.write64 m 4037831115624982270#64 (a := 982312) (s := 982368) (by decide)).trans
    (Mem.EqAbove.write64 _ 1403214430506635041#64 (by decide))

/-- The default ArgMatches has eleven keys, with "file" first and the
    unused -u option last. Only indices 1 through 9 are fetched as flags. -/
structure Layout (base : Mem) : Prop where
  at982400 : base.load32 982400 = some 1679296#32
  at982404 : base.load32 982404 = some 11#32
  at982412 : base.load32 982412 = some 1679440#32
  at982416 : base.load32 982416 = some 11#32
  at1060380 : base.load32 1060380 = some 1#32
  at1060384 : base.load32 1060384 = some 109#32
  at1060228 : base.load64 1060228 = some 1403214430506635041#64
  at1060236 : base.load64 1060236 = some 4037831115624982270#64
  at1111800 : base.load8 1111800 = some 101#8
  at1111801 : base.load8 1111801 = some 116#8
  at1111829 : base.load8 1111829 = some 115#8
  at1111830 : base.load8 1111830 = some 104#8
  at1111831 : base.load8 1111831 = some 111#8
  at1111832 : base.load8 1111832 = some 119#8
  at1111833 : base.load8 1111833 = some 45#8
  at1111834 : base.load8 1111834 = some 101#8
  at1111838 : base.load8 1111838 = some 115#8
  at1111839 : base.load8 1111839 = some 104#8
  at1111840 : base.load8 1111840 = some 111#8
  at1111841 : base.load8 1111841 = some 119#8
  at1111842 : base.load8 1111842 = some 45#8
  at1111843 : base.load8 1111843 = some 116#8
  -- file
  at1679300 : base.load32 1679300 = some 4#32
  -- show_all
  at1679304 : base.load32 1679304 = some 1111812#32
  at1679308 : base.load32 1679308 = some 8#32
  at1679500 : base.load32 1679500 = some 1#32
  at1679504 : base.load64 1679504 = some 1403214430506635041#64
  at1679512 : base.load64 1679512 = some 4037831115624982270#64
  at1679536 : base.load32 1679536 = some 1676448#32
  at1679540 : base.load32 1679540 = some 1#32
  at1676456 : base.load32 1676456 = some 1#32
  at1676452 : base.load32 1676452 = some 1676592#32
  at1676592 : base.load32 1676592 = some 1676576#32
  at1676596 : base.load32 1676596 = some 1060372#32
  at1676584 : base.load8 1676584 = some 0#8
  -- number_nonblank
  at1679312 : base.load32 1679312 = some 1111769#32
  at1679316 : base.load32 1679316 = some 15#32
  at1679560 : base.load32 1679560 = some 1#32
  at1679564 : base.load64 1679564 = some 1403214430506635041#64
  at1679572 : base.load64 1679572 = some 4037831115624982270#64
  at1679596 : base.load32 1679596 = some 1676816#32
  at1679600 : base.load32 1679600 = some 1#32
  at1676824 : base.load32 1676824 = some 1#32
  at1676820 : base.load32 1676820 = some 1676960#32
  at1676960 : base.load32 1676960 = some 1676944#32
  at1676964 : base.load32 1676964 = some 1060372#32
  at1676952 : base.load8 1676952 = some 0#8
  -- e
  at1679320 : base.load32 1679320 = some 1111800#32
  at1679324 : base.load32 1679324 = some 1#32
  at1679620 : base.load32 1679620 = some 1#32
  at1679624 : base.load64 1679624 = some 1403214430506635041#64
  at1679632 : base.load64 1679632 = some 4037831115624982270#64
  at1679656 : base.load32 1679656 = some 1677184#32
  at1679660 : base.load32 1679660 = some 1#32
  at1677192 : base.load32 1677192 = some 1#32
  at1677188 : base.load32 1677188 = some 1677328#32
  at1677328 : base.load32 1677328 = some 1677312#32
  at1677332 : base.load32 1677332 = some 1060372#32
  at1677320 : base.load8 1677320 = some 0#8
  -- show_ends
  at1679328 : base.load32 1679328 = some 1111829#32
  at1679332 : base.load32 1679332 = some 9#32
  at1679680 : base.load32 1679680 = some 1#32
  at1679684 : base.load64 1679684 = some 1403214430506635041#64
  at1679692 : base.load64 1679692 = some 4037831115624982270#64
  at1679716 : base.load32 1679716 = some 1675968#32
  at1679720 : base.load32 1679720 = some 1#32
  at1675976 : base.load32 1675976 = some 1#32
  at1675972 : base.load32 1675972 = some 1676112#32
  at1676112 : base.load32 1676112 = some 1676096#32
  at1676116 : base.load32 1676116 = some 1060372#32
  at1676104 : base.load8 1676104 = some 0#8
  -- number
  at1679336 : base.load32 1679336 = some 1111806#32
  at1679340 : base.load32 1679340 = some 6#32
  at1679740 : base.load32 1679740 = some 1#32
  at1679744 : base.load64 1679744 = some 1403214430506635041#64
  at1679752 : base.load64 1679752 = some 4037831115624982270#64
  at1679776 : base.load32 1679776 = some 1678192#32
  at1679780 : base.load32 1679780 = some 1#32
  at1678200 : base.load32 1678200 = some 1#32
  at1678196 : base.load32 1678196 = some 1678336#32
  at1678336 : base.load32 1678336 = some 1678320#32
  at1678340 : base.load32 1678340 = some 1060372#32
  at1678328 : base.load8 1678328 = some 0#8
  -- squeeze_blank
  at1679344 : base.load32 1679344 = some 1111756#32
  at1679348 : base.load32 1679348 = some 13#32
  at1679800 : base.load32 1679800 = some 1#32
  at1679804 : base.load64 1679804 = some 1403214430506635041#64
  at1679812 : base.load64 1679812 = some 4037831115624982270#64
  at1679836 : base.load32 1679836 = some 1678560#32
  at1679840 : base.load32 1679840 = some 1#32
  at1678568 : base.load32 1678568 = some 1#32
  at1678564 : base.load32 1678564 = some 1678704#32
  at1678704 : base.load32 1678704 = some 1678688#32
  at1678708 : base.load32 1678708 = some 1060372#32
  at1678696 : base.load8 1678696 = some 0#8
  -- t
  at1679352 : base.load32 1679352 = some 1111801#32
  at1679356 : base.load32 1679356 = some 1#32
  at1679860 : base.load32 1679860 = some 1#32
  at1679864 : base.load64 1679864 = some 1403214430506635041#64
  at1679872 : base.load64 1679872 = some 4037831115624982270#64
  at1679896 : base.load32 1679896 = some 1678928#32
  at1679900 : base.load32 1679900 = some 1#32
  at1678936 : base.load32 1678936 = some 1#32
  at1678932 : base.load32 1678932 = some 1679072#32
  at1679072 : base.load32 1679072 = some 1679056#32
  at1679076 : base.load32 1679076 = some 1060372#32
  at1679064 : base.load8 1679064 = some 0#8
  -- show_tabs
  at1679360 : base.load32 1679360 = some 1111838#32
  at1679364 : base.load32 1679364 = some 9#32
  at1679920 : base.load32 1679920 = some 1#32
  at1679924 : base.load64 1679924 = some 1403214430506635041#64
  at1679932 : base.load64 1679932 = some 4037831115624982270#64
  at1679956 : base.load32 1679956 = some 1677552#32
  at1679960 : base.load32 1679960 = some 1#32
  at1677560 : base.load32 1677560 = some 1#32
  at1677556 : base.load32 1677556 = some 1677696#32
  at1677696 : base.load32 1677696 = some 1677680#32
  at1677700 : base.load32 1677700 = some 1060372#32
  at1677688 : base.load8 1677688 = some 0#8
  -- show_nonprinting
  at1679368 : base.load32 1679368 = some 1111784#32
  at1679372 : base.load32 1679372 = some 16#32
  at1679980 : base.load32 1679980 = some 1#32
  at1679984 : base.load64 1679984 = some 1403214430506635041#64
  at1679992 : base.load64 1679992 = some 4037831115624982270#64
  at1680016 : base.load32 1680016 = some 1677920#32
  at1680020 : base.load32 1680020 = some 1#32
  at1677928 : base.load32 1677928 = some 1#32
  at1677924 : base.load32 1677924 = some 1680416#32
  at1680416 : base.load32 1680416 = some 1678048#32
  at1680420 : base.load32 1680420 = some 1060372#32
  at1678056 : base.load8 1678056 = some 0#8

private theorem Layout.fit {base : Mem} (h : Layout base) : 1624000 ≤ base.size :=
  Nat.le_trans (by decide) (Mem.load32_eq_some_iff.mp h.at1679300).1

private theorem typeid {base m : Mem} (h : Layout base) (f : Above base m) :
    m.load64 1060236 = some 4037831115624982270#64 ∧
    m.load64 1060228 = some 1403214430506635041#64 := by
  rw [long f 1060236 (by decide), long f 1060228 (by decide)]
  exact ⟨h.at1060236, h.at1060228⟩

private theorem letters {base m : Mem} (h : Layout base) (f : Above base m)
    {σ : Type} (host : Host σ) (fuel : Nat) (w : World σ) :
    f801 host (fuel+10) m w 982288#32 0#32 1111800#32 1111801#32 1#32 =
      .ok [.i32 4294967281#32] ⟨m, [.i32 982288#32, .i32 0#32], w⟩ := by
  apply letter_different
  · rw [byte f 1111800 (by decide)]; exact h.at1111800
  · rw [byte f 1111801 (by decide)]; exact h.at1111801

private theorem shows {base m : Mem} (h : Layout base) (f : Above base m)
    {σ : Type} (host : Host σ) (fuel : Nat) (w : World σ) :
    f801 host (fuel+10) m w 982288#32 0#32 1111829#32 1111838#32 9#32 =
      .ok [.i32 4294967281#32] ⟨m, [.i32 982288#32, .i32 0#32], w⟩ := by
  apply show_different
  · rw [byte f 1111829 (by decide)]; exact h.at1111829
  · rw [byte f 1111830 (by decide)]; exact h.at1111830
  · rw [byte f 1111831 (by decide)]; exact h.at1111831
  · rw [byte f 1111832 (by decide)]; exact h.at1111832
  · rw [byte f 1111833 (by decide)]; exact h.at1111833
  · rw [byte f 1111834 (by decide)]; exact h.at1111834
  · rw [byte f 1111838 (by decide)]; exact h.at1111838
  · rw [byte f 1111839 (by decide)]; exact h.at1111839
  · rw [byte f 1111840 (by decide)]; exact h.at1111840
  · rw [byte f 1111841 (by decide)]; exact h.at1111841
  · rw [byte f 1111842 (by decide)]; exact h.at1111842
  · rw [byte f 1111843 (by decide)]; exact h.at1111843

variable {base m : Mem} (strict : Bool) (nan : NanChoice) (fuel : Nat)
    (w : World Wasi.State) (layout : Layout base) (frame : Above base m)
    (enough : 7 ≤ fuel)

-- Do not unfold both sides of the key-search cycle in one simp pass.
-- Rewriting the back-edge separately keeps the comparison branch closed
-- until the field length and the memcmp result have been determined.
local macro "reduce_flag " "[" back:Lean.Parser.Tactic.simpLemma "," loop:ident "]" "[" hs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| repeat' first
      | simp only [$back]
      | simp (disch := decide) only [checked, callRetK, decodeTuple, decodeVal, optK, I32.isZero_eq, I32.ofBool,
      Bool.cond_true, Bool.cond_false, Nat.add_zero, Nat.zero_add, Nat.reduceAdd, BitVec.reduceToNat,
      BitVec.reduceAdd, BitVec.reduceSub, BitVec.reduceMul, BitVec.reduceAnd, BitVec.reduceXOr,
      BitVec.reduceOr, BitVec.reduceSetWidth, BitVec.reduceBEq, BitVec.reduceBNe, BitVec.reduceULE, show
      I32.shl 11#32 3#32 = 88#32 from by decide, $hs,*]
      | rw [($loop)])

include layout frame enough

theorem show_all :
    f29 (Wasi.host Coreutils.module nan strict) (fuel+11) m w 982368#32 0#32 982396#32 1111812#32 8#32 =
      .ok [.i32 0#32] ⟨checked m 1111812#32 8#32, [.i32 982368#32, .i32 0#32], w⟩ := by
  have fit : 1624000 ≤ m.size := by rw [frame.size]; exact layout.fit
  let u := staged m 1111812#32 8#32
  have s1 := Mem.store32_eq_some (m := m) (a := 982292) (v := 8#32) (by omega)
  have s2 : (m.write32 982292 8#32).store32 982288 1111812#32 = some u :=
    Mem.store32_eq_some (by rw [Mem.size_write32]; omega)
  have high : Above base u := frame.trans (enter _ _ _)
  have cmp : f801 (Wasi.host Coreutils.module nan strict) (fuel+10) u w 982288#32 0#32
      1111812#32 1111812#32 8#32 = .ok [.i32 0#32] ⟨u, [.i32 982288#32, .i32 0#32], w⟩ :=
    same _ (fuel+9) _ _ _ _ (by simp only [BitVec.reduceToNat]; omega)
      (by rw [high.size]; exact Nat.le_trans (by decide) layout.fit)
  have ty := typeid layout high
  have dyn := bool_type strict nan (fuel+9) u w 1676584#32 ty.1 ty.2
  have words := bool_words _ ty.1
  have last := (byte (high.trans (leave u)) 1676584 (by decide)).trans layout.at1676584
  have invoke := @f29.eq_succ Wasi.State
  have e0 := @f29.n0.eq Wasi.State
  have e2 := @f29.n2.eq_succ Wasi.State
  have e3 := @f29.n3.eq Wasi.State
  have e4 := @f29.n4.eq Wasi.State
  have e6 := @f29.n6.eq Wasi.State
  have e9 := @f29.n9.eq Wasi.State
  have e8 := @f29.n8.eq Wasi.State
  have e12 := @f29.n12.eq_succ Wasi.State
  have e14 := @f29.n14.eq Wasi.State
  generalize @f29 Wasi.State = getFlag, @f29.n0 Wasi.State = n0, @f29.n2 Wasi.State = n2,
    @f29.n3 Wasi.State = n3, @f29.n4 Wasi.State = n4, @f29.n6 Wasi.State = n6,
    @f29.n9 Wasi.State = n9, @f29.n8 Wasi.State = n8, @f29.n12 Wasi.State = n12,
    @f29.n14 Wasi.State = n14, @f801 Wasi.State = compare,
    @f29.n1 Wasi.State = n1, @f29.n5 Wasi.State = n5, @f29.n7 Wasi.State = n7,
    @f29.n10 Wasi.State = n10, @f29.n17 Wasi.State = n17,
    @callIndirectFn Wasi.State = dispatch, Coreutils.module = guest
    at dyn invoke e0 e2 e3 e4 e6 e9 e8 e12 e14 cmp ⊢
  as_aux_lemma =>
    reduce_flag [e3,e12] [invoke, e0, e2, e4, e6, e9, e8, e14, s1, s2, cmp,
      dyn, words.1, words.2, last, word high, long high, layout.at982400, layout.at982404, layout.at982412,
      layout.at982416, layout.at1060380, layout.at1060384, layout.at1679300, layout.at1679308,
      layout.at1679304, layout.at1679500, layout.at1679504, layout.at1679512, layout.at1679536,
      layout.at1679540, layout.at1676456, layout.at1676452, layout.at1676592, layout.at1676596] <;> simp only [u]

theorem number_nonblank :
    f29 (Wasi.host Coreutils.module nan strict) (fuel+11) m w 982368#32 0#32 982396#32 1111769#32 15#32 =
      .ok [.i32 0#32] ⟨checked m 1111769#32 15#32, [.i32 982368#32, .i32 0#32], w⟩ := by
  have fit : 1624000 ≤ m.size := by rw [frame.size]; exact layout.fit
  let u := staged m 1111769#32 15#32
  have s1 := Mem.store32_eq_some (m := m) (a := 982292) (v := 15#32) (by omega)
  have s2 : (m.write32 982292 15#32).store32 982288 1111769#32 = some u :=
    Mem.store32_eq_some (by rw [Mem.size_write32]; omega)
  have high : Above base u := frame.trans (enter _ _ _)
  have cmp : f801 (Wasi.host Coreutils.module nan strict) (fuel+10) u w 982288#32 0#32
      1111769#32 1111769#32 15#32 = .ok [.i32 0#32] ⟨u, [.i32 982288#32, .i32 0#32], w⟩ :=
    same _ (fuel+9) _ _ _ _ (by simp only [BitVec.reduceToNat]; omega)
      (by rw [high.size]; exact Nat.le_trans (by decide) layout.fit)
  have ty := typeid layout high
  have dyn := bool_type strict nan (fuel+9) u w 1676952#32 ty.1 ty.2
  have words := bool_words _ ty.1
  have last := (byte (high.trans (leave u)) 1676952 (by decide)).trans layout.at1676952
  have invoke := @f29.eq_succ Wasi.State
  have e0 := @f29.n0.eq Wasi.State
  have e2 := @f29.n2.eq_succ Wasi.State
  have e3 := @f29.n3.eq Wasi.State
  have e4 := @f29.n4.eq Wasi.State
  have e6 := @f29.n6.eq Wasi.State
  have e9 := @f29.n9.eq Wasi.State
  have e8 := @f29.n8.eq Wasi.State
  have e12 := @f29.n12.eq_succ Wasi.State
  have e14 := @f29.n14.eq Wasi.State
  generalize @f29 Wasi.State = getFlag, @f29.n0 Wasi.State = n0, @f29.n2 Wasi.State = n2,
    @f29.n3 Wasi.State = n3, @f29.n4 Wasi.State = n4, @f29.n6 Wasi.State = n6,
    @f29.n9 Wasi.State = n9, @f29.n8 Wasi.State = n8, @f29.n12 Wasi.State = n12,
    @f29.n14 Wasi.State = n14, @f801 Wasi.State = compare,
    @f29.n1 Wasi.State = n1, @f29.n5 Wasi.State = n5, @f29.n7 Wasi.State = n7,
    @f29.n10 Wasi.State = n10, @f29.n17 Wasi.State = n17,
    @callIndirectFn Wasi.State = dispatch, Coreutils.module = guest
    at dyn invoke e0 e2 e3 e4 e6 e9 e8 e12 e14 cmp ⊢
  as_aux_lemma =>
    reduce_flag [e3,e12] [invoke, e0, e2, e4, e6, e9, e8, e14, s1, s2, cmp,
      dyn, words.1, words.2, last, word high, long high, layout.at982400, layout.at982404, layout.at982412,
      layout.at982416, layout.at1060380, layout.at1060384, layout.at1679300, layout.at1679308,
      layout.at1679316, layout.at1679312, layout.at1679560, layout.at1679564, layout.at1679572,
      layout.at1679596, layout.at1679600, layout.at1676824, layout.at1676820, layout.at1676960,
      layout.at1676964] <;> simp only [u]

theorem e :
    f29 (Wasi.host Coreutils.module nan strict) (fuel+11) m w 982368#32 0#32 982396#32 1111800#32 1#32 =
      .ok [.i32 0#32] ⟨checked m 1111800#32 1#32, [.i32 982368#32, .i32 0#32], w⟩ := by
  have fit : 1624000 ≤ m.size := by rw [frame.size]; exact layout.fit
  let u := staged m 1111800#32 1#32
  have s1 := Mem.store32_eq_some (m := m) (a := 982292) (v := 1#32) (by omega)
  have s2 : (m.write32 982292 1#32).store32 982288 1111800#32 = some u :=
    Mem.store32_eq_some (by rw [Mem.size_write32]; omega)
  have high : Above base u := frame.trans (enter _ _ _)
  have cmp : f801 (Wasi.host Coreutils.module nan strict) (fuel+10) u w 982288#32 0#32
      1111800#32 1111800#32 1#32 = .ok [.i32 0#32] ⟨u, [.i32 982288#32, .i32 0#32], w⟩ :=
    same _ (fuel+9) _ _ _ _ (by simp only [BitVec.reduceToNat]; omega)
      (by rw [high.size]; exact Nat.le_trans (by decide) layout.fit)
  have ty := typeid layout high
  have dyn := bool_type strict nan (fuel+9) u w 1677320#32 ty.1 ty.2
  have words := bool_words _ ty.1
  have last := (byte (high.trans (leave u)) 1677320 (by decide)).trans layout.at1677320
  have invoke := @f29.eq_succ Wasi.State
  have e0 := @f29.n0.eq Wasi.State
  have e2 := @f29.n2.eq_succ Wasi.State
  have e3 := @f29.n3.eq Wasi.State
  have e4 := @f29.n4.eq Wasi.State
  have e6 := @f29.n6.eq Wasi.State
  have e9 := @f29.n9.eq Wasi.State
  have e8 := @f29.n8.eq Wasi.State
  have e12 := @f29.n12.eq_succ Wasi.State
  have e14 := @f29.n14.eq Wasi.State
  generalize @f29 Wasi.State = getFlag, @f29.n0 Wasi.State = n0, @f29.n2 Wasi.State = n2,
    @f29.n3 Wasi.State = n3, @f29.n4 Wasi.State = n4, @f29.n6 Wasi.State = n6,
    @f29.n9 Wasi.State = n9, @f29.n8 Wasi.State = n8, @f29.n12 Wasi.State = n12,
    @f29.n14 Wasi.State = n14, @f801 Wasi.State = compare,
    @f29.n1 Wasi.State = n1, @f29.n5 Wasi.State = n5, @f29.n7 Wasi.State = n7,
    @f29.n10 Wasi.State = n10, @f29.n17 Wasi.State = n17,
    @callIndirectFn Wasi.State = dispatch, Coreutils.module = guest
    at dyn invoke e0 e2 e3 e4 e6 e9 e8 e12 e14 cmp ⊢
  as_aux_lemma =>
    reduce_flag [e3,e12] [invoke, e0, e2, e4, e6, e9, e8, e14, s1, s2, cmp,
      dyn, words.1, words.2, last, word high, long high, layout.at982400, layout.at982404, layout.at982412,
      layout.at982416, layout.at1060380, layout.at1060384, layout.at1679300, layout.at1679308,
      layout.at1679316, layout.at1679324, layout.at1679320, layout.at1679620, layout.at1679624,
      layout.at1679632, layout.at1679656, layout.at1679660, layout.at1677192, layout.at1677188,
      layout.at1677328, layout.at1677332] <;> simp only [u]

theorem show_ends :
    f29 (Wasi.host Coreutils.module nan strict) (fuel+11) m w 982368#32 0#32 982396#32 1111829#32 9#32 =
      .ok [.i32 0#32] ⟨checked m 1111829#32 9#32, [.i32 982368#32, .i32 0#32], w⟩ := by
  have fit : 1624000 ≤ m.size := by rw [frame.size]; exact layout.fit
  let u := staged m 1111829#32 9#32
  have s1 := Mem.store32_eq_some (m := m) (a := 982292) (v := 9#32) (by omega)
  have s2 : (m.write32 982292 9#32).store32 982288 1111829#32 = some u :=
    Mem.store32_eq_some (by rw [Mem.size_write32]; omega)
  have high : Above base u := frame.trans (enter _ _ _)
  have cmp : f801 (Wasi.host Coreutils.module nan strict) (fuel+10) u w 982288#32 0#32
      1111829#32 1111829#32 9#32 = .ok [.i32 0#32] ⟨u, [.i32 982288#32, .i32 0#32], w⟩ :=
    same _ (fuel+9) _ _ _ _ (by simp only [BitVec.reduceToNat]; omega)
      (by rw [high.size]; exact Nat.le_trans (by decide) layout.fit)
  have ty := typeid layout high
  have dyn := bool_type strict nan (fuel+9) u w 1676104#32 ty.1 ty.2
  have words := bool_words _ ty.1
  have last := (byte (high.trans (leave u)) 1676104 (by decide)).trans layout.at1676104
  have invoke := @f29.eq_succ Wasi.State
  have e0 := @f29.n0.eq Wasi.State
  have e2 := @f29.n2.eq_succ Wasi.State
  have e3 := @f29.n3.eq Wasi.State
  have e4 := @f29.n4.eq Wasi.State
  have e6 := @f29.n6.eq Wasi.State
  have e9 := @f29.n9.eq Wasi.State
  have e8 := @f29.n8.eq Wasi.State
  have e12 := @f29.n12.eq_succ Wasi.State
  have e14 := @f29.n14.eq Wasi.State
  generalize @f29 Wasi.State = getFlag, @f29.n0 Wasi.State = n0, @f29.n2 Wasi.State = n2,
    @f29.n3 Wasi.State = n3, @f29.n4 Wasi.State = n4, @f29.n6 Wasi.State = n6,
    @f29.n9 Wasi.State = n9, @f29.n8 Wasi.State = n8, @f29.n12 Wasi.State = n12,
    @f29.n14 Wasi.State = n14, @f801 Wasi.State = compare,
    @f29.n1 Wasi.State = n1, @f29.n5 Wasi.State = n5, @f29.n7 Wasi.State = n7,
    @f29.n10 Wasi.State = n10, @f29.n17 Wasi.State = n17,
    @callIndirectFn Wasi.State = dispatch, Coreutils.module = guest
    at dyn invoke e0 e2 e3 e4 e6 e9 e8 e12 e14 cmp ⊢
  as_aux_lemma =>
    reduce_flag [e3,e12] [invoke, e0, e2, e4, e6, e9, e8, e14, s1, s2, cmp,
      dyn, words.1, words.2, last, word high, long high, layout.at982400, layout.at982404, layout.at982412,
      layout.at982416, layout.at1060380, layout.at1060384, layout.at1679300, layout.at1679308,
      layout.at1679316, layout.at1679324, layout.at1679332, layout.at1679328, layout.at1679680,
      layout.at1679684, layout.at1679692, layout.at1679716, layout.at1679720, layout.at1675976,
      layout.at1675972, layout.at1676112, layout.at1676116] <;> simp only [u]

theorem number :
    f29 (Wasi.host Coreutils.module nan strict) (fuel+11) m w 982368#32 0#32 982396#32 1111806#32 6#32 =
      .ok [.i32 0#32] ⟨checked m 1111806#32 6#32, [.i32 982368#32, .i32 0#32], w⟩ := by
  have fit : 1624000 ≤ m.size := by rw [frame.size]; exact layout.fit
  let u := staged m 1111806#32 6#32
  have s1 := Mem.store32_eq_some (m := m) (a := 982292) (v := 6#32) (by omega)
  have s2 : (m.write32 982292 6#32).store32 982288 1111806#32 = some u :=
    Mem.store32_eq_some (by rw [Mem.size_write32]; omega)
  have high : Above base u := frame.trans (enter _ _ _)
  have cmp : f801 (Wasi.host Coreutils.module nan strict) (fuel+10) u w 982288#32 0#32
      1111806#32 1111806#32 6#32 = .ok [.i32 0#32] ⟨u, [.i32 982288#32, .i32 0#32], w⟩ :=
    same _ (fuel+9) _ _ _ _ (by simp only [BitVec.reduceToNat]; omega)
      (by rw [high.size]; exact Nat.le_trans (by decide) layout.fit)
  have ty := typeid layout high
  have dyn := bool_type strict nan (fuel+9) u w 1678328#32 ty.1 ty.2
  have words := bool_words _ ty.1
  have last := (byte (high.trans (leave u)) 1678328 (by decide)).trans layout.at1678328
  have invoke := @f29.eq_succ Wasi.State
  have e0 := @f29.n0.eq Wasi.State
  have e2 := @f29.n2.eq_succ Wasi.State
  have e3 := @f29.n3.eq Wasi.State
  have e4 := @f29.n4.eq Wasi.State
  have e6 := @f29.n6.eq Wasi.State
  have e9 := @f29.n9.eq Wasi.State
  have e8 := @f29.n8.eq Wasi.State
  have e12 := @f29.n12.eq_succ Wasi.State
  have e14 := @f29.n14.eq Wasi.State
  generalize @f29 Wasi.State = getFlag, @f29.n0 Wasi.State = n0, @f29.n2 Wasi.State = n2,
    @f29.n3 Wasi.State = n3, @f29.n4 Wasi.State = n4, @f29.n6 Wasi.State = n6,
    @f29.n9 Wasi.State = n9, @f29.n8 Wasi.State = n8, @f29.n12 Wasi.State = n12,
    @f29.n14 Wasi.State = n14, @f801 Wasi.State = compare,
    @f29.n1 Wasi.State = n1, @f29.n5 Wasi.State = n5, @f29.n7 Wasi.State = n7,
    @f29.n10 Wasi.State = n10, @f29.n17 Wasi.State = n17,
    @callIndirectFn Wasi.State = dispatch, Coreutils.module = guest
    at dyn invoke e0 e2 e3 e4 e6 e9 e8 e12 e14 cmp ⊢
  as_aux_lemma =>
    reduce_flag [e3,e12] [invoke, e0, e2, e4, e6, e9, e8, e14, s1, s2, cmp,
      dyn, words.1, words.2, last, word high, long high, layout.at982400, layout.at982404, layout.at982412,
      layout.at982416, layout.at1060380, layout.at1060384, layout.at1679300, layout.at1679308,
      layout.at1679316, layout.at1679324, layout.at1679332, layout.at1679340, layout.at1679336,
      layout.at1679740, layout.at1679744, layout.at1679752, layout.at1679776, layout.at1679780,
      layout.at1678200, layout.at1678196, layout.at1678336, layout.at1678340] <;> simp only [u]

theorem squeeze_blank :
    f29 (Wasi.host Coreutils.module nan strict) (fuel+11) m w 982368#32 0#32 982396#32 1111756#32 13#32 =
      .ok [.i32 0#32] ⟨checked m 1111756#32 13#32, [.i32 982368#32, .i32 0#32], w⟩ := by
  have fit : 1624000 ≤ m.size := by rw [frame.size]; exact layout.fit
  let u := staged m 1111756#32 13#32
  have s1 := Mem.store32_eq_some (m := m) (a := 982292) (v := 13#32) (by omega)
  have s2 : (m.write32 982292 13#32).store32 982288 1111756#32 = some u :=
    Mem.store32_eq_some (by rw [Mem.size_write32]; omega)
  have high : Above base u := frame.trans (enter _ _ _)
  have cmp : f801 (Wasi.host Coreutils.module nan strict) (fuel+10) u w 982288#32 0#32
      1111756#32 1111756#32 13#32 = .ok [.i32 0#32] ⟨u, [.i32 982288#32, .i32 0#32], w⟩ :=
    same _ (fuel+9) _ _ _ _ (by simp only [BitVec.reduceToNat]; omega)
      (by rw [high.size]; exact Nat.le_trans (by decide) layout.fit)
  have ty := typeid layout high
  have dyn := bool_type strict nan (fuel+9) u w 1678696#32 ty.1 ty.2
  have words := bool_words _ ty.1
  have last := (byte (high.trans (leave u)) 1678696 (by decide)).trans layout.at1678696
  have invoke := @f29.eq_succ Wasi.State
  have e0 := @f29.n0.eq Wasi.State
  have e2 := @f29.n2.eq_succ Wasi.State
  have e3 := @f29.n3.eq Wasi.State
  have e4 := @f29.n4.eq Wasi.State
  have e6 := @f29.n6.eq Wasi.State
  have e9 := @f29.n9.eq Wasi.State
  have e8 := @f29.n8.eq Wasi.State
  have e12 := @f29.n12.eq_succ Wasi.State
  have e14 := @f29.n14.eq Wasi.State
  generalize @f29 Wasi.State = getFlag, @f29.n0 Wasi.State = n0, @f29.n2 Wasi.State = n2,
    @f29.n3 Wasi.State = n3, @f29.n4 Wasi.State = n4, @f29.n6 Wasi.State = n6,
    @f29.n9 Wasi.State = n9, @f29.n8 Wasi.State = n8, @f29.n12 Wasi.State = n12,
    @f29.n14 Wasi.State = n14, @f801 Wasi.State = compare,
    @f29.n1 Wasi.State = n1, @f29.n5 Wasi.State = n5, @f29.n7 Wasi.State = n7,
    @f29.n10 Wasi.State = n10, @f29.n17 Wasi.State = n17,
    @callIndirectFn Wasi.State = dispatch, Coreutils.module = guest
    at dyn invoke e0 e2 e3 e4 e6 e9 e8 e12 e14 cmp ⊢
  as_aux_lemma =>
    reduce_flag [e3,e12] [invoke, e0, e2, e4, e6, e9, e8, e14, s1, s2, cmp,
      dyn, words.1, words.2, last, word high, long high, layout.at982400, layout.at982404, layout.at982412,
      layout.at982416, layout.at1060380, layout.at1060384, layout.at1679300, layout.at1679308,
      layout.at1679316, layout.at1679324, layout.at1679332, layout.at1679340, layout.at1679348,
      layout.at1679344, layout.at1679800, layout.at1679804, layout.at1679812, layout.at1679836,
      layout.at1679840, layout.at1678568, layout.at1678564, layout.at1678704, layout.at1678708] <;> simp only [u]

theorem t :
    f29 (Wasi.host Coreutils.module nan strict) (fuel+11) m w 982368#32 0#32 982396#32 1111801#32 1#32 =
      .ok [.i32 0#32] ⟨checked m 1111801#32 1#32, [.i32 982368#32, .i32 0#32], w⟩ := by
  have fit : 1624000 ≤ m.size := by rw [frame.size]; exact layout.fit
  let u := staged m 1111801#32 1#32
  have s1 := Mem.store32_eq_some (m := m) (a := 982292) (v := 1#32) (by omega)
  have s2 : (m.write32 982292 1#32).store32 982288 1111801#32 = some u :=
    Mem.store32_eq_some (by rw [Mem.size_write32]; omega)
  have high : Above base u := frame.trans (enter _ _ _)
  have cmp : f801 (Wasi.host Coreutils.module nan strict) (fuel+10) u w 982288#32 0#32
      1111801#32 1111801#32 1#32 = .ok [.i32 0#32] ⟨u, [.i32 982288#32, .i32 0#32], w⟩ :=
    same _ (fuel+9) _ _ _ _ (by simp only [BitVec.reduceToNat]; omega)
      (by rw [high.size]; exact Nat.le_trans (by decide) layout.fit)
  have ty := typeid layout high
  have dyn := bool_type strict nan (fuel+9) u w 1679064#32 ty.1 ty.2
  have words := bool_words _ ty.1
  have last := (byte (high.trans (leave u)) 1679064 (by decide)).trans layout.at1679064
  have miss := letters layout high (Wasi.host Coreutils.module nan strict) fuel w
  have invoke := @f29.eq_succ Wasi.State
  have e0 := @f29.n0.eq Wasi.State
  have e2 := @f29.n2.eq_succ Wasi.State
  have e3 := @f29.n3.eq Wasi.State
  have e4 := @f29.n4.eq Wasi.State
  have e6 := @f29.n6.eq Wasi.State
  have e9 := @f29.n9.eq Wasi.State
  have e8 := @f29.n8.eq Wasi.State
  have e12 := @f29.n12.eq_succ Wasi.State
  have e14 := @f29.n14.eq Wasi.State
  generalize @f29 Wasi.State = getFlag, @f29.n0 Wasi.State = n0, @f29.n2 Wasi.State = n2,
    @f29.n3 Wasi.State = n3, @f29.n4 Wasi.State = n4, @f29.n6 Wasi.State = n6,
    @f29.n9 Wasi.State = n9, @f29.n8 Wasi.State = n8, @f29.n12 Wasi.State = n12,
    @f29.n14 Wasi.State = n14, @f801 Wasi.State = compare,
    @f29.n1 Wasi.State = n1, @f29.n5 Wasi.State = n5, @f29.n7 Wasi.State = n7,
    @f29.n10 Wasi.State = n10, @f29.n17 Wasi.State = n17,
    @callIndirectFn Wasi.State = dispatch, Coreutils.module = guest
    at dyn invoke e0 e2 e3 e4 e6 e9 e8 e12 e14 cmp miss ⊢
  as_aux_lemma =>
    reduce_flag [e3,e12] [invoke, e0, e2, e4, e6, e9, e8, e14, s1, s2, cmp,
      miss, dyn, words.1, words.2, last, word high, long high, layout.at982400, layout.at982404,
      layout.at982412, layout.at982416, layout.at1060380, layout.at1060384, layout.at1679300,
      layout.at1679308, layout.at1679316, layout.at1679324, layout.at1679320, layout.at1679332,
      layout.at1679340, layout.at1679348, layout.at1679356, layout.at1679352, layout.at1679860,
      layout.at1679864, layout.at1679872, layout.at1679896, layout.at1679900, layout.at1678936,
      layout.at1678932, layout.at1679072, layout.at1679076] <;> simp only [u]

theorem show_tabs :
    f29 (Wasi.host Coreutils.module nan strict) (fuel+11) m w 982368#32 0#32 982396#32 1111838#32 9#32 =
      .ok [.i32 0#32] ⟨checked m 1111838#32 9#32, [.i32 982368#32, .i32 0#32], w⟩ := by
  have fit : 1624000 ≤ m.size := by rw [frame.size]; exact layout.fit
  let u := staged m 1111838#32 9#32
  have s1 := Mem.store32_eq_some (m := m) (a := 982292) (v := 9#32) (by omega)
  have s2 : (m.write32 982292 9#32).store32 982288 1111838#32 = some u :=
    Mem.store32_eq_some (by rw [Mem.size_write32]; omega)
  have high : Above base u := frame.trans (enter _ _ _)
  have cmp : f801 (Wasi.host Coreutils.module nan strict) (fuel+10) u w 982288#32 0#32
      1111838#32 1111838#32 9#32 = .ok [.i32 0#32] ⟨u, [.i32 982288#32, .i32 0#32], w⟩ :=
    same _ (fuel+9) _ _ _ _ (by simp only [BitVec.reduceToNat]; omega)
      (by rw [high.size]; exact Nat.le_trans (by decide) layout.fit)
  have ty := typeid layout high
  have dyn := bool_type strict nan (fuel+9) u w 1677688#32 ty.1 ty.2
  have words := bool_words _ ty.1
  have last := (byte (high.trans (leave u)) 1677688 (by decide)).trans layout.at1677688
  have miss := shows layout high (Wasi.host Coreutils.module nan strict) fuel w
  have invoke := @f29.eq_succ Wasi.State
  have e0 := @f29.n0.eq Wasi.State
  have e2 := @f29.n2.eq_succ Wasi.State
  have e3 := @f29.n3.eq Wasi.State
  have e4 := @f29.n4.eq Wasi.State
  have e6 := @f29.n6.eq Wasi.State
  have e9 := @f29.n9.eq Wasi.State
  have e8 := @f29.n8.eq Wasi.State
  have e12 := @f29.n12.eq_succ Wasi.State
  have e14 := @f29.n14.eq Wasi.State
  generalize @f29 Wasi.State = getFlag, @f29.n0 Wasi.State = n0, @f29.n2 Wasi.State = n2,
    @f29.n3 Wasi.State = n3, @f29.n4 Wasi.State = n4, @f29.n6 Wasi.State = n6,
    @f29.n9 Wasi.State = n9, @f29.n8 Wasi.State = n8, @f29.n12 Wasi.State = n12,
    @f29.n14 Wasi.State = n14, @f801 Wasi.State = compare,
    @f29.n1 Wasi.State = n1, @f29.n5 Wasi.State = n5, @f29.n7 Wasi.State = n7,
    @f29.n10 Wasi.State = n10, @f29.n17 Wasi.State = n17,
    @callIndirectFn Wasi.State = dispatch, Coreutils.module = guest
    at dyn invoke e0 e2 e3 e4 e6 e9 e8 e12 e14 cmp miss ⊢
  as_aux_lemma =>
    reduce_flag [e3,e12] [invoke, e0, e2, e4, e6, e9, e8, e14, s1, s2, cmp,
      miss, dyn, words.1, words.2, last, word high, long high, layout.at982400, layout.at982404,
      layout.at982412, layout.at982416, layout.at1060380, layout.at1060384, layout.at1679300,
      layout.at1679308, layout.at1679316, layout.at1679324, layout.at1679332, layout.at1679328,
      layout.at1679340, layout.at1679348, layout.at1679356, layout.at1679364, layout.at1679360,
      layout.at1679920, layout.at1679924, layout.at1679932, layout.at1679956, layout.at1679960,
      layout.at1677560, layout.at1677556, layout.at1677696, layout.at1677700] <;> simp only [u]

theorem show_nonprinting :
    f29 (Wasi.host Coreutils.module nan strict) (fuel+11) m w 982368#32 0#32 982396#32 1111784#32 16#32 =
      .ok [.i32 0#32] ⟨checked m 1111784#32 16#32, [.i32 982368#32, .i32 0#32], w⟩ := by
  have fit : 1624000 ≤ m.size := by rw [frame.size]; exact layout.fit
  let u := staged m 1111784#32 16#32
  have s1 := Mem.store32_eq_some (m := m) (a := 982292) (v := 16#32) (by omega)
  have s2 : (m.write32 982292 16#32).store32 982288 1111784#32 = some u :=
    Mem.store32_eq_some (by rw [Mem.size_write32]; omega)
  have high : Above base u := frame.trans (enter _ _ _)
  have cmp : f801 (Wasi.host Coreutils.module nan strict) (fuel+10) u w 982288#32 0#32
      1111784#32 1111784#32 16#32 = .ok [.i32 0#32] ⟨u, [.i32 982288#32, .i32 0#32], w⟩ :=
    same _ (fuel+9) _ _ _ _ (by simp only [BitVec.reduceToNat]; omega)
      (by rw [high.size]; exact Nat.le_trans (by decide) layout.fit)
  have ty := typeid layout high
  have dyn := bool_type strict nan (fuel+9) u w 1678056#32 ty.1 ty.2
  have words := bool_words _ ty.1
  have last := (byte (high.trans (leave u)) 1678056 (by decide)).trans layout.at1678056
  have invoke := @f29.eq_succ Wasi.State
  have e0 := @f29.n0.eq Wasi.State
  have e2 := @f29.n2.eq_succ Wasi.State
  have e3 := @f29.n3.eq Wasi.State
  have e4 := @f29.n4.eq Wasi.State
  have e6 := @f29.n6.eq Wasi.State
  have e9 := @f29.n9.eq Wasi.State
  have e8 := @f29.n8.eq Wasi.State
  have e12 := @f29.n12.eq_succ Wasi.State
  have e14 := @f29.n14.eq Wasi.State
  generalize @f29 Wasi.State = getFlag, @f29.n0 Wasi.State = n0, @f29.n2 Wasi.State = n2,
    @f29.n3 Wasi.State = n3, @f29.n4 Wasi.State = n4, @f29.n6 Wasi.State = n6,
    @f29.n9 Wasi.State = n9, @f29.n8 Wasi.State = n8, @f29.n12 Wasi.State = n12,
    @f29.n14 Wasi.State = n14, @f801 Wasi.State = compare,
    @f29.n1 Wasi.State = n1, @f29.n5 Wasi.State = n5, @f29.n7 Wasi.State = n7,
    @f29.n10 Wasi.State = n10, @f29.n17 Wasi.State = n17,
    @callIndirectFn Wasi.State = dispatch, Coreutils.module = guest
    at dyn invoke e0 e2 e3 e4 e6 e9 e8 e12 e14 cmp ⊢
  as_aux_lemma =>
    reduce_flag [e3,e12] [invoke, e0, e2, e4, e6, e9, e8, e14, s1, s2, cmp,
      dyn, words.1, words.2, last, word high, long high, layout.at982400, layout.at982404, layout.at982412,
      layout.at982416, layout.at1060380, layout.at1060384, layout.at1679300, layout.at1679308,
      layout.at1679316, layout.at1679324, layout.at1679332, layout.at1679340, layout.at1679348,
      layout.at1679356, layout.at1679364, layout.at1679372, layout.at1679368, layout.at1679980,
      layout.at1679984, layout.at1679992, layout.at1680016, layout.at1680020, layout.at1677928,
      layout.at1677924, layout.at1680416, layout.at1680420] <;> simp only [u]

end CatAppletFlags
