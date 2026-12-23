/-
  Wasm2Lean.Simd — the 128-bit vector instructions (the fixed-width SIMD of WebAssembly 2.0).

  A vector is a `BitVec 128`; lane `i` of width `w` is bits `i·w … i·w+w-1` (lane 0 is the
  least significant, as in memory).  Every integer instruction is defined lane by lane with
  `BitVec` operations only, so that a proof can unfold it (`V128.bin_eq`, …) and hand the
  result to `bv_decide`.  Float lanes use the arithmetic of `Wasm2Lean.Float`.

  NaN results: every lane has its own oracle.  Lane `i` of a vector instruction asks the
  oracle of the host with the opcode of the scalar instruction tagged by the lane
  (`laneNan`), so two lanes, or a lane and a scalar instruction, may choose differently.

  The primitives `V128.un`, `V128.bin`, … are sealed as *functions*, like those of
  `Wasm2Lean.Float`: the kernel compares two applications argument by argument and never
  unfolds the lane arithmetic.

  Relaxed SIMD (sub-opcodes from 0x100) has no semantics here.
-/
import Wasm2Lean.Basic
import Wasm2Lean.Float
namespace Wasm2Lean

/-- shapes with integer lanes -/
inductive VShape | i8x16 | i16x8 | i32x4 | i64x2
  deriving DecidableEq, Repr, Inhabited

/-- lane types of `splat`, `extract_lane` and `replace_lane` -/
inductive VLane | i8x16 | i16x8 | i32x4 | i64x2 | f32x4 | f64x2
  deriving DecidableEq, Repr, Inhabited

def VShape.bits : VShape → Nat
  | .i8x16 => 8 | .i16x8 => 16 | .i32x4 => 32 | .i64x2 => 64
def VShape.count : VShape → Nat
  | .i8x16 => 16 | .i16x8 => 8 | .i32x4 => 4 | .i64x2 => 2
def VLane.count : VLane → Nat
  | .i8x16 => 16 | .i16x8 => 8 | .i32x4 => 4 | .i64x2 => 2 | .f32x4 => 4 | .f64x2 => 2

/-- one vector to one vector -/
inductive VUnOp
  | not
  | abs (s : VShape) | neg (s : VShape) | popcnt
  /-- `extend_low/high`: `s` is the shape of the result -/
  | extend (s : VShape) (high signed : Bool)
  | extadd (s : VShape) (signed : Bool)
  | float (w : Width) (op : FUnOp)
  /-- `f32x4.demote_f64x2_zero`, `f64x2.promote_low_f32x4` -/
  | demote | promote
  /-- `i32x4.trunc_sat_f32x4`, `i32x4.trunc_sat_f64x2_zero` -/
  | truncSat (src : Width) (signed : Bool)
  /-- `f32x4.convert_i32x4`, `f64x2.convert_low_i32x4` -/
  | convert (dst : Width) (signed : Bool)
  deriving DecidableEq, Repr, Inhabited

/-- two vectors to one vector -/
inductive VBinOp
  | and | andnot | or | xor
  | add (s : VShape) | sub (s : VShape) | mul (s : VShape)
  | addSat (s : VShape) (signed : Bool) | subSat (s : VShape) (signed : Bool)
  | min (s : VShape) (signed : Bool) | max (s : VShape) (signed : Bool)
  | avgr (s : VShape)
  | rel (s : VShape) (op : IRelOp)
  | frel (w : Width) (op : FRelOp)
  | float (w : Width) (op : FBinOp)
  | pmin (w : Width) | pmax (w : Width)
  /-- `s` is the shape of the result -/
  | narrow (s : VShape) (signed : Bool)
  | extmul (s : VShape) (high signed : Bool)
  | dot | q15mulr | swizzle
  | shuffle (lanes : List Nat)
  deriving DecidableEq, Repr, Inhabited

inductive VShiftOp | shl (s : VShape) | shr (s : VShape) (signed : Bool)
  deriving DecidableEq, Repr, Inhabited

/-- one vector to an `i32` -/
inductive VTestOp | anyTrue | allTrue (s : VShape) | bitmask (s : VShape)
  deriving DecidableEq, Repr, Inhabited

/-- the loads that produce a whole vector -/
inductive VLoadOp
  | full
  /-- `v128.load8x8_s` …: `s` is the shape of the result -/
  | extend (s : VShape) (signed : Bool)
  | splat (s : VShape)
  | zero (w : Width)
  deriving DecidableEq, Repr, Inhabited

/-- the vector instructions, with their immediates (alignment has no meaning) -/
inductive VOp
  | const (v : BitVec 128)
  | splat (l : VLane)
  /-- `signed` matters for `i8x16` and `i16x8` only -/
  | extract (l : VLane) (signed : Bool) (i : Nat)
  | replace (l : VLane) (i : Nat)
  | un (op : VUnOp)
  | bin (op : VBinOp)
  | bitselect
  | shift (op : VShiftOp)
  | test (op : VTestOp)
  | load (op : VLoadOp) (off : Nat)
  | loadLane (s : VShape) (off i : Nat)
  | store (off : Nat)
  | storeLane (s : VShape) (off i : Nat)
  deriving DecidableEq, Repr, Inhabited

namespace V128

/-! ### lanes -/

/-- lane `i` of width `w` -/
def lane (w i : Nat) (x : BitVec 128) : BitVec w := x.extractLsb' (i * w) w

/-- the vector with these lanes, lane 0 first -/
def ofLanes (w : Nat) : List (BitVec w) → BitVec 128
  | [] => 0#128
  | v :: vs => (ofLanes w vs <<< w) ||| v.setWidth 128

/-- the vector whose lane `i < n` is `f i` -/
def build (w n : Nat) (f : Nat → BitVec w) : BitVec 128 := ofLanes w ((List.range n).map f)

def replaceImpl (w i : Nat) (x : BitVec 128) (v : BitVec w) : BitVec 128 :=
  build w (128 / w) (fun j => if j = i then v else lane w j x)

/-! ### lane arithmetic -/

/-- extension to `w'` bits -/
def ext {w : Nat} (w' : Nat) (signed : Bool) (a : BitVec w) : BitVec w' :=
  bif signed then a.signExtend w' else a.setWidth w'

def absL {w : Nat} (a : BitVec w) : BitVec w := bif a.msb then -a else a

def addSatL {w : Nat} (signed : Bool) (a b : BitVec w) : BitVec w :=
  bif signed then
    bif BitVec.saddOverflow a b then (bif a.msb then BitVec.intMin w else BitVec.intMax w) else a + b
  else bif BitVec.uaddOverflow a b then BitVec.allOnes w else a + b

def subSatL {w : Nat} (signed : Bool) (a b : BitVec w) : BitVec w :=
  bif signed then
    bif BitVec.ssubOverflow a b then (bif a.msb then BitVec.intMin w else BitVec.intMax w) else a - b
  else bif BitVec.usubOverflow a b then 0#w else a - b

def ltL {w : Nat} (signed : Bool) (a b : BitVec w) : Bool := bif signed then a.slt b else a.ult b
def minL {w : Nat} (signed : Bool) (a b : BitVec w) : BitVec w := bif ltL signed b a then b else a
def maxL {w : Nat} (signed : Bool) (a b : BitVec w) : BitVec w := bif ltL signed a b then b else a

/-- rounding average, computed with one more bit -/
def avgrL {w : Nat} (a b : BitVec w) : BitVec w :=
  ((a.setWidth (w + 1) + b.setWidth (w + 1) + 1#(w + 1)) >>> 1).setWidth w

def relL {w : Nat} (op : IRelOp) (a b : BitVec w) : Bool :=
  match op with
  | .eq => a == b | .ne => a != b
  | .ltS => a.slt b | .ltU => a.ult b | .gtS => b.slt a | .gtU => b.ult a
  | .leS => a.sle b | .leU => a.ule b | .geS => b.sle a | .geU => b.ule a

/-- all ones for true, zero for false -/
def mask (w : Nat) (b : Bool) : BitVec w := bif b then BitVec.allOnes w else 0#w

/-- a signed value of `v` bits saturated to `w` bits, signed or unsigned -/
def satL {v : Nat} (w : Nat) (signed : Bool) (a : BitVec v) : BitVec w :=
  bif signed then
    bif a.slt ((BitVec.intMin w).signExtend v) then BitVec.intMin w
    else bif ((BitVec.intMax w).signExtend v).slt a then BitVec.intMax w
    else a.setWidth w
  else
    bif a.msb then 0#w
    else bif ((BitVec.allOnes w).setWidth v).slt a then BitVec.allOnes w
    else a.setWidth w

/-- `i16x8.q15mulr_sat_s` on one lane -/
def q15L (a b : BitVec 16) : BitVec 16 :=
  satL 16 true ((a.signExtend 32 * b.signExtend 32 + 0x4000#32).sshiftRight 15)

/-- lane `i` of `x` for a run-time index, 0 when it is out of range -/
def swizzleL (x : BitVec 128) (i : BitVec 8) : BitVec 8 :=
  bif i.ult 16#8 then (x >>> ((i.setWidth 128) <<< 3)).setWidth 8 else 0#8

/-- the oracle of lane `i` (see the header) -/
def laneNan (nan : NanChoice) (i : Nat) : NanChoice := fun op a b => nan (0x10000 * (i + 1) + op) a b

/-! ### the instructions -/

def unImpl (nan : NanChoice) (op : VUnOp) (x : BitVec 128) : BitVec 128 :=
  match op with
  | .not => ~~~x
  | .abs s => build s.bits s.count fun i => absL (lane s.bits i x)
  | .neg s => build s.bits s.count fun i => -(lane s.bits i x)
  | .popcnt => build 8 16 fun i => BitVec.cpop (lane 8 i x)
  | .extend s high sg => build s.bits s.count fun i =>
      ext s.bits sg (lane (s.bits / 2) (bif high then i + s.count else i) x)
  | .extadd s sg => build s.bits s.count fun i =>
      ext s.bits sg (lane (s.bits / 2) (2 * i) x) + ext s.bits sg (lane (s.bits / 2) (2 * i + 1) x)
  | .float .w32 op => build 32 4 fun i => F32.unopImpl (laneNan nan i) op (lane 32 i x)
  | .float .w64 op => build 64 2 fun i => F64.unopImpl (laneNan nan i) op (lane 64 i x)
  | .demote => build 32 2 fun i => F32.demoteImpl (laneNan nan i) (lane 64 i x)
  | .promote => build 64 2 fun i => F64.promoteImpl (laneNan nan i) (lane 32 i x)
  | .truncSat .w32 sg => build 32 4 fun i => F32.toI32SatImpl sg (lane 32 i x)
  | .truncSat .w64 sg => build 32 2 fun i => F64.toI32SatImpl sg (lane 64 i x)
  | .convert .w32 sg => build 32 4 fun i => F32.ofI32Impl sg (lane 32 i x)
  | .convert .w64 sg => build 64 2 fun i => F64.ofI32Impl sg (lane 32 i x)

def binImpl (nan : NanChoice) (op : VBinOp) (x y : BitVec 128) : BitVec 128 :=
  match op with
  | .and => x &&& y
  | .andnot => x &&& ~~~y
  | .or => x ||| y
  | .xor => x ^^^ y
  | .add s => build s.bits s.count fun i => lane s.bits i x + lane s.bits i y
  | .sub s => build s.bits s.count fun i => lane s.bits i x - lane s.bits i y
  | .mul s => build s.bits s.count fun i => lane s.bits i x * lane s.bits i y
  | .addSat s sg => build s.bits s.count fun i => addSatL sg (lane s.bits i x) (lane s.bits i y)
  | .subSat s sg => build s.bits s.count fun i => subSatL sg (lane s.bits i x) (lane s.bits i y)
  | .min s sg => build s.bits s.count fun i => minL sg (lane s.bits i x) (lane s.bits i y)
  | .max s sg => build s.bits s.count fun i => maxL sg (lane s.bits i x) (lane s.bits i y)
  | .avgr s => build s.bits s.count fun i => avgrL (lane s.bits i x) (lane s.bits i y)
  | .rel s op => build s.bits s.count fun i => mask s.bits (relL op (lane s.bits i x) (lane s.bits i y))
  | .frel .w32 op => build 32 4 fun i => mask 32 (F32.relImpl op (lane 32 i x) (lane 32 i y))
  | .frel .w64 op => build 64 2 fun i => mask 64 (F64.relImpl op (lane 64 i x) (lane 64 i y))
  | .float .w32 op => build 32 4 fun i => F32.binopImpl (laneNan nan i) op (lane 32 i x) (lane 32 i y)
  | .float .w64 op => build 64 2 fun i => F64.binopImpl (laneNan nan i) op (lane 64 i x) (lane 64 i y)
  | .pmin .w32 => build 32 4 fun i =>
      bif F32.relImpl .lt (lane 32 i y) (lane 32 i x) then lane 32 i y else lane 32 i x
  | .pmin .w64 => build 64 2 fun i =>
      bif F64.relImpl .lt (lane 64 i y) (lane 64 i x) then lane 64 i y else lane 64 i x
  | .pmax .w32 => build 32 4 fun i =>
      bif F32.relImpl .lt (lane 32 i x) (lane 32 i y) then lane 32 i y else lane 32 i x
  | .pmax .w64 => build 64 2 fun i =>
      bif F64.relImpl .lt (lane 64 i x) (lane 64 i y) then lane 64 i y else lane 64 i x
  | .narrow s sg => build s.bits s.count fun i =>
      if i < s.count / 2 then satL s.bits sg (lane (2 * s.bits) i x)
      else satL s.bits sg (lane (2 * s.bits) (i - s.count / 2) y)
  | .extmul s high sg => build s.bits s.count fun i =>
      ext s.bits sg (lane (s.bits / 2) (bif high then i + s.count else i) x) *
      ext s.bits sg (lane (s.bits / 2) (bif high then i + s.count else i) y)
  | .dot => build 32 4 fun i =>
      (lane 16 (2 * i) x).signExtend 32 * (lane 16 (2 * i) y).signExtend 32 +
      (lane 16 (2 * i + 1) x).signExtend 32 * (lane 16 (2 * i + 1) y).signExtend 32
  | .q15mulr => build 16 8 fun i => q15L (lane 16 i x) (lane 16 i y)
  | .swizzle => build 8 16 fun i => swizzleL x (lane 8 i y)
  | .shuffle ls => ofLanes 8 (ls.map fun j => if j < 16 then lane 8 j x else lane 8 (j - 16) y)

/-- `v128.bitselect`: the bits of `x` where `c` is one, of `y` where it is zero -/
def bitselectImpl (x y c : BitVec 128) : BitVec 128 := (x &&& c) ||| (y &&& ~~~c)

/-- the shift amount is taken modulo the lane width -/
def shiftImpl (op : VShiftOp) (x : BitVec 128) (n : BitVec 32) : BitVec 128 :=
  match op with
  | .shl s => build s.bits s.count fun i =>
      lane s.bits i x <<< (n &&& BitVec.ofNat 32 (s.bits - 1))
  | .shr s sg => build s.bits s.count fun i =>
      bif sg then (lane s.bits i x).sshiftRight' (n &&& BitVec.ofNat 32 (s.bits - 1))
      else lane s.bits i x >>> (n &&& BitVec.ofNat 32 (s.bits - 1))

/-- bit `i` of the result is the sign of lane `i` -/
def bitmaskFrom (w : Nat) (x : BitVec 128) : List Nat → BitVec 32
  | [] => 0#32
  | i :: is => (bitmaskFrom w x is <<< 1) ||| (bif (lane w i x).msb then 1#32 else 0#32)

def testImpl (op : VTestOp) (x : BitVec 128) : BitVec 32 :=
  match op with
  | .anyTrue => bif x == 0#128 then 0#32 else 1#32
  | .allTrue s => bif (List.range s.count).all (fun i => lane s.bits i x != 0) then 1#32 else 0#32
  | .bitmask s => bitmaskFrom s.bits x (List.range s.count)

def splatImpl (w : Nat) (v : BitVec w) : BitVec 128 := build w (128 / w) fun _ => v

/-- a 64-bit load extended lane by lane to shape `s` -/
def widenImpl (s : VShape) (signed : Bool) (v : BitVec 64) : BitVec 128 :=
  unImpl (fun _ _ _ => 0) (.extend s false signed) (v.setWidth 128)

/-! ### the sealed primitives -/

/-- one vector operand -/
def un : NanChoice → VUnOp → BitVec 128 → BitVec 128 := sealv unImpl
/-- two vector operands -/
def bin : NanChoice → VBinOp → BitVec 128 → BitVec 128 → BitVec 128 := sealv binImpl
def bitselect : BitVec 128 → BitVec 128 → BitVec 128 → BitVec 128 := sealv bitselectImpl
def shift : VShiftOp → BitVec 128 → BitVec 32 → BitVec 128 := sealv shiftImpl
def test : VTestOp → BitVec 128 → BitVec 32 := sealv testImpl
/-- every lane of width `w` is the argument -/
def splat : (w : Nat) → BitVec w → BitVec 128 := sealv splatImpl
/-- lane `i` of width `w` -/
def get : (w i : Nat) → BitVec 128 → BitVec w := sealv lane
/-- the vector with lane `i` of width `w` replaced -/
def set : (w i : Nat) → BitVec 128 → BitVec w → BitVec 128 := sealv replaceImpl
/-- the extending loads after the 64-bit read -/
def widen : VShape → Bool → BitVec 64 → BitVec 128 := sealv widenImpl

theorem un_eq (nan : NanChoice) (op : VUnOp) (x : BitVec 128) : un nan op x = unImpl nan op x := by
  unfold un; rw [sealv_eq]
theorem bin_eq (nan : NanChoice) (op : VBinOp) (x y : BitVec 128) :
    bin nan op x y = binImpl nan op x y := by unfold bin; rw [sealv_eq]
theorem bitselect_eq (x y c : BitVec 128) : bitselect x y c = bitselectImpl x y c := by
  unfold bitselect; rw [sealv_eq]
theorem shift_eq (op : VShiftOp) (x : BitVec 128) (n : BitVec 32) : shift op x n = shiftImpl op x n := by
  unfold shift; rw [sealv_eq]
theorem test_eq (op : VTestOp) (x : BitVec 128) : test op x = testImpl op x := by
  unfold test; rw [sealv_eq]
theorem splat_eq (w : Nat) (v : BitVec w) : splat w v = splatImpl w v := by unfold splat; rw [sealv_eq]
theorem get_eq (w i : Nat) (x : BitVec 128) : get w i x = lane w i x := by unfold get; rw [sealv_eq]
theorem set_eq (w i : Nat) (x : BitVec 128) (v : BitVec w) : set w i x v = replaceImpl w i x v := by
  unfold set; rw [sealv_eq]
theorem widen_eq (s : VShape) (signed : Bool) (v : BitVec 64) : widen s signed v = widenImpl s signed v := by
  unfold widen; rw [sealv_eq]

end V128

/-! ### the instructions by sub-opcode of prefix 0xFD

  Tables of 32 entries, so that a lookup is a short walk for the kernel. -/

namespace VOp

private def irels : List IRelOp := [.eq, .ne, .ltS, .ltU, .gtS, .gtU, .leS, .leU, .geS, .geU]
private def frels : List FRelOp := [.eq, .ne, .lt, .gt, .le, .ge]

/-- sub-opcodes 14–20 and 35–83 -/
def low (sub : Nat) : Option VOp :=
  if sub < 21 then
    [some (.bin .swizzle), some (.splat .i8x16), some (.splat .i16x8), some (.splat .i32x4),
     some (.splat .i64x2), some (.splat .f32x4), some (.splat .f64x2)].getD (sub - 14) none
  else if sub < 45 then (irels[sub - 35]?).map fun r => .bin (.rel .i8x16 r)
  else if sub < 55 then (irels[sub - 45]?).map fun r => .bin (.rel .i16x8 r)
  else if sub < 65 then (irels[sub - 55]?).map fun r => .bin (.rel .i32x4 r)
  else if sub < 71 then (frels[sub - 65]?).map fun r => .bin (.frel .w32 r)
  else if sub < 77 then (frels[sub - 71]?).map fun r => .bin (.frel .w64 r)
  else [some (.un .not), some (.bin .and), some (.bin .andnot), some (.bin .or), some (.bin .xor),
        some .bitselect, some (.test .anyTrue)].getD (sub - 77) none

/-- sub-opcodes 94–127 -/
def tab96 : List (Option VOp) :=
  [some (.un .demote), some (.un .promote),
   some (.un (.abs .i8x16)), some (.un (.neg .i8x16)), some (.un .popcnt), some (.test (.allTrue .i8x16)),
   some (.test (.bitmask .i8x16)), some (.bin (.narrow .i8x16 true)), some (.bin (.narrow .i8x16 false)),
   some (.un (.float .w32 .ceil)),
   some (.un (.float .w32 .floor)), some (.un (.float .w32 .trunc)), some (.un (.float .w32 .nearest)),
   some (.shift (.shl .i8x16)), some (.shift (.shr .i8x16 true)), some (.shift (.shr .i8x16 false)),
   some (.bin (.add .i8x16)), some (.bin (.addSat .i8x16 true)),
   some (.bin (.addSat .i8x16 false)), some (.bin (.sub .i8x16)), some (.bin (.subSat .i8x16 true)),
   some (.bin (.subSat .i8x16 false)), some (.un (.float .w64 .ceil)), some (.un (.float .w64 .floor)),
   some (.bin (.min .i8x16 true)), some (.bin (.min .i8x16 false)),
   some (.bin (.max .i8x16 true)), some (.bin (.max .i8x16 false)), some (.un (.float .w64 .trunc)),
   some (.bin (.avgr .i8x16)), some (.un (.extadd .i16x8 true)), some (.un (.extadd .i16x8 false)),
   some (.un (.extadd .i32x4 true)), some (.un (.extadd .i32x4 false))]

/-- sub-opcodes 128–159 -/
def tab128 : List (Option VOp) :=
  [some (.un (.abs .i16x8)), some (.un (.neg .i16x8)), some (.bin .q15mulr), some (.test (.allTrue .i16x8)),
   some (.test (.bitmask .i16x8)), some (.bin (.narrow .i16x8 true)), some (.bin (.narrow .i16x8 false)),
   some (.un (.extend .i16x8 false true)),
   some (.un (.extend .i16x8 true true)), some (.un (.extend .i16x8 false false)),
   some (.un (.extend .i16x8 true false)), some (.shift (.shl .i16x8)),
   some (.shift (.shr .i16x8 true)), some (.shift (.shr .i16x8 false)), some (.bin (.add .i16x8)),
   some (.bin (.addSat .i16x8 true)),
   some (.bin (.addSat .i16x8 false)), some (.bin (.sub .i16x8)), some (.bin (.subSat .i16x8 true)),
   some (.bin (.subSat .i16x8 false)),
   some (.un (.float .w64 .nearest)), some (.bin (.mul .i16x8)), some (.bin (.min .i16x8 true)),
   some (.bin (.min .i16x8 false)),
   some (.bin (.max .i16x8 true)), some (.bin (.max .i16x8 false)), none, some (.bin (.avgr .i16x8)),
   some (.bin (.extmul .i16x8 false true)), some (.bin (.extmul .i16x8 true true)),
   some (.bin (.extmul .i16x8 false false)), some (.bin (.extmul .i16x8 true false))]

/-- sub-opcodes 160–191 -/
def tab160 : List (Option VOp) :=
  [some (.un (.abs .i32x4)), some (.un (.neg .i32x4)), none, some (.test (.allTrue .i32x4)),
   some (.test (.bitmask .i32x4)), none, none, some (.un (.extend .i32x4 false true)),
   some (.un (.extend .i32x4 true true)), some (.un (.extend .i32x4 false false)),
   some (.un (.extend .i32x4 true false)), some (.shift (.shl .i32x4)),
   some (.shift (.shr .i32x4 true)), some (.shift (.shr .i32x4 false)), some (.bin (.add .i32x4)), none,
   none, some (.bin (.sub .i32x4)), none, none,
   none, some (.bin (.mul .i32x4)), some (.bin (.min .i32x4 true)), some (.bin (.min .i32x4 false)),
   some (.bin (.max .i32x4 true)), some (.bin (.max .i32x4 false)), some (.bin .dot), none,
   some (.bin (.extmul .i32x4 false true)), some (.bin (.extmul .i32x4 true true)),
   some (.bin (.extmul .i32x4 false false)), some (.bin (.extmul .i32x4 true false))]

/-- sub-opcodes 192–223 -/
def tab192 : List (Option VOp) :=
  [some (.un (.abs .i64x2)), some (.un (.neg .i64x2)), none, some (.test (.allTrue .i64x2)),
   some (.test (.bitmask .i64x2)), none, none, some (.un (.extend .i64x2 false true)),
   some (.un (.extend .i64x2 true true)), some (.un (.extend .i64x2 false false)),
   some (.un (.extend .i64x2 true false)), some (.shift (.shl .i64x2)),
   some (.shift (.shr .i64x2 true)), some (.shift (.shr .i64x2 false)), some (.bin (.add .i64x2)), none,
   none, some (.bin (.sub .i64x2)), none, none,
   none, some (.bin (.mul .i64x2)), some (.bin (.rel .i64x2 .eq)), some (.bin (.rel .i64x2 .ne)),
   some (.bin (.rel .i64x2 .ltS)), some (.bin (.rel .i64x2 .gtS)), some (.bin (.rel .i64x2 .leS)),
   some (.bin (.rel .i64x2 .geS)),
   some (.bin (.extmul .i64x2 false true)), some (.bin (.extmul .i64x2 true true)),
   some (.bin (.extmul .i64x2 false false)), some (.bin (.extmul .i64x2 true false))]

/-- sub-opcodes 224–255 -/
def tab224 : List (Option VOp) :=
  [some (.un (.float .w32 .abs)), some (.un (.float .w32 .neg)), none, some (.un (.float .w32 .sqrt)),
   some (.bin (.float .w32 .add)), some (.bin (.float .w32 .sub)), some (.bin (.float .w32 .mul)),
   some (.bin (.float .w32 .div)),
   some (.bin (.float .w32 .min)), some (.bin (.float .w32 .max)), some (.bin (.pmin .w32)),
   some (.bin (.pmax .w32)),
   some (.un (.float .w64 .abs)), some (.un (.float .w64 .neg)), none, some (.un (.float .w64 .sqrt)),
   some (.bin (.float .w64 .add)), some (.bin (.float .w64 .sub)), some (.bin (.float .w64 .mul)),
   some (.bin (.float .w64 .div)),
   some (.bin (.float .w64 .min)), some (.bin (.float .w64 .max)), some (.bin (.pmin .w64)),
   some (.bin (.pmax .w64)),
   some (.un (.truncSat .w32 true)), some (.un (.truncSat .w32 false)), some (.un (.convert .w32 true)),
   some (.un (.convert .w32 false)),
   some (.un (.truncSat .w64 true)), some (.un (.truncSat .w64 false)), some (.un (.convert .w64 true)),
   some (.un (.convert .w64 false))]

/-- the instructions without immediates -/
def simple (sub : Nat) : Option VOp :=
  if sub < 14 then none
  else if sub < 21 then low sub
  else if sub < 35 then none
  else if sub < 84 then low sub
  else if sub < 94 then none
  else if sub < 128 then tab96.getD (sub - 94) none
  else if sub < 160 then tab128.getD (sub - 128) none
  else if sub < 192 then tab160.getD (sub - 160) none
  else if sub < 224 then tab192.getD (sub - 192) none
  else tab224.getD (sub - 224) none

/-- `extract_lane` and `replace_lane` (21–34); a lane out of range is no instruction -/
def laneOp (sub i : Nat) : Option VOp :=
  match sub with
  | 21 => if i < 16 then some (.extract .i8x16 true i) else none
  | 22 => if i < 16 then some (.extract .i8x16 false i) else none
  | 23 => if i < 16 then some (.replace .i8x16 i) else none
  | 24 => if i < 8 then some (.extract .i16x8 true i) else none
  | 25 => if i < 8 then some (.extract .i16x8 false i) else none
  | 26 => if i < 8 then some (.replace .i16x8 i) else none
  | 27 => if i < 4 then some (.extract .i32x4 false i) else none
  | 28 => if i < 4 then some (.replace .i32x4 i) else none
  | 29 => if i < 2 then some (.extract .i64x2 false i) else none
  | 30 => if i < 2 then some (.replace .i64x2 i) else none
  | 31 => if i < 4 then some (.extract .f32x4 false i) else none
  | 32 => if i < 4 then some (.replace .f32x4 i) else none
  | 33 => if i < 2 then some (.extract .f64x2 false i) else none
  | 34 => if i < 2 then some (.replace .f64x2 i) else none
  | _ => none

/-- loads and stores of whole vectors (0–11, 92, 93) at static offset `off` -/
def memOp (sub off : Nat) : Option VOp :=
  match sub with
  | 0 => some (.load .full off)
  | 1 => some (.load (.extend .i16x8 true) off) | 2 => some (.load (.extend .i16x8 false) off)
  | 3 => some (.load (.extend .i32x4 true) off) | 4 => some (.load (.extend .i32x4 false) off)
  | 5 => some (.load (.extend .i64x2 true) off) | 6 => some (.load (.extend .i64x2 false) off)
  | 7 => some (.load (.splat .i8x16) off) | 8 => some (.load (.splat .i16x8) off)
  | 9 => some (.load (.splat .i32x4) off) | 10 => some (.load (.splat .i64x2) off)
  | 11 => some (.store off)
  | 92 => some (.load (.zero .w32) off) | 93 => some (.load (.zero .w64) off)
  | _ => none

/-- loads and stores of one lane (84–91) -/
def laneMemOp (sub off i : Nat) : Option VOp :=
  match sub with
  | 84 => if i < 16 then some (.loadLane .i8x16 off i) else none
  | 85 => if i < 8 then some (.loadLane .i16x8 off i) else none
  | 86 => if i < 4 then some (.loadLane .i32x4 off i) else none
  | 87 => if i < 2 then some (.loadLane .i64x2 off i) else none
  | 88 => if i < 16 then some (.storeLane .i8x16 off i) else none
  | 89 => if i < 8 then some (.storeLane .i16x8 off i) else none
  | 90 => if i < 4 then some (.storeLane .i32x4 off i) else none
  | 91 => if i < 2 then some (.storeLane .i64x2 off i) else none
  | _ => none

/-- little-endian value of a byte list -/
def leBytes : List Nat → Nat
  | [] => 0
  | b :: bs => b + 256 * leBytes bs

/-- `v128.const` (12) and `i8x16.shuffle` (13): sixteen immediate bytes -/
def bytesOp (sub : Nat) (bs : List Nat) : Option VOp :=
  if sub = 12 then some (.const (BitVec.ofNat 128 (leBytes bs)))
  else if sub = 13 then
    if bs.all (fun j => decide (j < 32)) && bs.length == 16 then some (.bin (.shuffle bs)) else none
  else none

/-- the vector instruction with prefix `opc`, sub-opcode `sub` and immediates `imms` as the
    decoder records them; `none` for everything that is not one -/
def ofOther (opc sub : Nat) (imms : List Nat) : Option VOp :=
  if opc = 0xFD then
    match imms with
    | [] => if sub < 256 then simple sub else none
    | [i] => laneOp sub i
    | [_, off] => memOp sub off
    | [_, off, i] => laneMemOp sub off i
    | bs => bytesOp sub bs
  else none

/-- does the instruction write memory? -/
def writes : VOp → Bool
  | .store _ => true
  | .storeLane _ _ _ => true
  | _ => false

end VOp
end Wasm2Lean
