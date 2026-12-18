/-
  Wasm2Lean.Float — IEEE 754 binary32 and binary64 arithmetic as WebAssembly uses it.

  Floats are raw bit patterns (`BitVec 32`, `BitVec 64`).  Every operation is defined
  by "compute the exact result, then round to nearest, ties to even" on natural
  numbers and integers (`Fp.Fmt.round`); nothing here uses machine floats.

  NaN results.  The specification leaves the sign and, when an operand is a
  non-canonical NaN, the payload of a NaN result open.  The choice is made by an
  oracle `NanChoice` that every operation takes as an argument:

    * all NaN operands canonical (or no NaN operand): the result is the canonical
      NaN whose sign is the sign bit of the oracle's answer;
    * otherwise: the result is the oracle's answer with the exponent and the
      quiet bit forced to one, that is, an arbitrary arithmetic NaN.

  For every oracle the result is one the specification allows, and every allowed
  result is produced by some oracle.  What the model fixes is that the choice is a
  function of the opcode and the operand bits.  A theorem that quantifies over the
  host quantifies over the oracle (`Host.nan`).

  The primitives `F32.*`, `F64.*` are sealed like the other primitives of the
  semantics; the `_eq` lemmas give their definitions.  Here the *function* is sealed
  (`sealv impl`, not `sealv (impl a b)`): two different applications of a primitive
  then have nothing the kernel could unfold, so a wrong claim about a float result is
  rejected at once instead of after an attempt to compare two unfolded softfloat
  computations.
-/
import Wasm2Lean.Basic
namespace Wasm2Lean

/-- NaN oracle: opcode, operands (zero-extended to 64 bits, 0 for a missing one) ↦ bits
    from which the sign and payload of a NaN result are taken. -/
abbrev NanChoice := Nat → BitVec 64 → BitVec 64 → BitVec 64

inductive FUnOp | abs | neg | ceil | floor | trunc | nearest | sqrt
  deriving DecidableEq, Repr, Inhabited

inductive FBinOp | add | sub | mul | div | min | max | copysign
  deriving DecidableEq, Repr, Inhabited

inductive FRelOp | eq | ne | lt | gt | le | ge
  deriving DecidableEq, Repr, Inhabited

def FUnOp.toNat : FUnOp → Nat
  | .abs => 0 | .neg => 1 | .ceil => 2 | .floor => 3 | .trunc => 4 | .nearest => 5 | .sqrt => 6

def FBinOp.toNat : FBinOp → Nat
  | .add => 0 | .sub => 1 | .mul => 2 | .div => 3 | .min => 4 | .max => 5 | .copysign => 6

namespace Fp

/-- floor of the square root, by Newton's iteration from above -/
def isqrtAux (n : Nat) : Nat → Nat → Nat
  | 0, x => x
  | fuel+1, x =>
    let y := (x + n / x) / 2
    if y < x then isqrtAux n fuel y else x

def isqrt (n : Nat) : Nat :=
  if n = 0 then 0 else isqrtAux n (n.log2 + 2) (2 ^ (n.log2 / 2 + 1))

/-- A binary interchange format: `ew` exponent bits, `sw` fraction bits. -/
structure Fmt where
  ew : Nat
  sw : Nat

namespace Fmt
variable (f : Fmt)

def bias : Nat := 2 ^ (f.ew - 1) - 1
/-- the biased exponent of infinities and NaNs -/
def emax : Nat := 2 ^ f.ew - 1
def signBit : Nat := 2 ^ (f.ew + f.sw)
def sign (x : Nat) : Bool := x / f.signBit % 2 == 1
def expo (x : Nat) : Nat := x / 2 ^ f.sw % 2 ^ f.ew
def frac (x : Nat) : Nat := x % 2 ^ f.sw
/-- the quiet bit; also the payload of the canonical NaN -/
def quiet : Nat := 2 ^ (f.sw - 1)
def isNaN (x : Nat) : Bool := f.expo x == f.emax && f.frac x != 0
def isInf (x : Nat) : Bool := f.expo x == f.emax && f.frac x == 0
def isZero (x : Nat) : Bool := f.expo x == 0 && f.frac x == 0
def isCanon (x : Nat) : Bool := f.expo x == f.emax && f.frac x == f.quiet
/-- not a NaN, or a canonical one -/
def canonIn (x : Nat) : Bool := !f.isNaN x || f.isCanon x
def zero (s : Bool) : Nat := bif s then f.signBit else 0
def inf (s : Bool) : Nat := f.zero s + f.emax * 2 ^ f.sw

/-- A finite `x` has the value `(-1)^sign · mant · 2^exp2`. -/
def mant (x : Nat) : Nat := if f.expo x = 0 then f.frac x else 2 ^ f.sw + f.frac x
def exp2 (x : Nat) : Int := ((max (f.expo x) 1 : Nat) : Int) - ((f.bias + f.sw : Nat) : Int)

/-- The NaN an operator returns (see the header). -/
def nan (allCanon : Bool) (choice : Nat) : Nat :=
  let s := f.sign (choice % (2 * f.signBit))
  if allCanon then f.inf s + f.quiet
  else f.inf s + (f.quiet ||| f.frac choice)

/-- `(-1)^s · m · 2^e` rounded to nearest, ties to even; overflow gives an infinity. -/
def round (s : Bool) (m : Nat) (e : Int) : Nat :=
  if m = 0 then f.zero s else
  let qmin : Int := 1 - ((f.bias + f.sw : Nat) : Int)
  let q0 : Int := (m.log2 : Int) + e - (f.sw : Int)
  -- exponent of the unit in the last place of the result
  let q : Int := if q0 < qmin then qmin else q0
  let sh : Int := q - e
  let m1 : Nat :=
    if sh ≤ 0 then m * 2 ^ (-sh).toNat
    else
      let d := sh.toNat
      let t := m / 2 ^ d
      let r := m % 2 ^ d
      let h := 2 ^ (d - 1)
      if r > h || (r == h && t % 2 == 1) then t + 1 else t
  let carry : Bool := m1 == 2 ^ (f.sw + 1)
  let m2 : Nat := if carry then 2 ^ f.sw else m1
  let q2 : Int := if carry then q + 1 else q
  if m2 < 2 ^ f.sw then f.zero s + m2
  else
    let be : Nat := (q2 + ((f.bias + f.sw : Nat) : Int)).toNat
    if be ≥ f.emax then f.inf s else f.zero s + be * 2 ^ f.sw + (m2 - 2 ^ f.sw)

def neg (x : Nat) : Nat := if f.sign x then x - f.signBit else x + f.signBit
def abs (x : Nat) : Nat := if f.sign x then x - f.signBit else x
def copysign (x y : Nat) : Nat := f.abs x + f.zero (f.sign y)

def addFin (x y : Nat) : Nat :=
  let ex := f.exp2 x
  let ey := f.exp2 y
  let e := if ex ≤ ey then ex else ey
  let vx : Int := ((f.mant x * 2 ^ (ex - e).toNat : Nat) : Int)
  let vy : Int := ((f.mant y * 2 ^ (ey - e).toNat : Nat) : Int)
  let v : Int := (if f.sign x then -vx else vx) + (if f.sign y then -vy else vy)
  if v = 0 then f.zero (f.sign x && f.sign y)
  else f.round (decide (v < 0)) v.natAbs e

/-- addition of two values that are not NaN -/
def addNum (c x y : Nat) : Nat :=
  if f.isInf x then (if f.isInf y && (f.sign x != f.sign y) then f.nan true c else x)
  else if f.isInf y then y
  else f.addFin x y

def add (c x y : Nat) : Nat :=
  if f.isNaN x || f.isNaN y then f.nan (f.canonIn x && f.canonIn y) c
  else f.addNum c x y

def sub (c x y : Nat) : Nat :=
  if f.isNaN x || f.isNaN y then f.nan (f.canonIn x && f.canonIn y) c
  else f.addNum c x (f.neg y)

def mul (c x y : Nat) : Nat :=
  let s := f.sign x != f.sign y
  if f.isNaN x || f.isNaN y then f.nan (f.canonIn x && f.canonIn y) c
  else if f.isInf x || f.isInf y then
    (if f.isZero x || f.isZero y then f.nan true c else f.inf s)
  else f.round s (f.mant x * f.mant y) (f.exp2 x + f.exp2 y)

def div (c x y : Nat) : Nat :=
  let s := f.sign x != f.sign y
  if f.isNaN x || f.isNaN y then f.nan (f.canonIn x && f.canonIn y) c
  else if f.isInf x then (if f.isInf y then f.nan true c else f.inf s)
  else if f.isInf y then f.zero s
  else if f.isZero y then (if f.isZero x then f.nan true c else f.inf s)
  else
    -- quotient with `sw + 3` or more significant bits, and a sticky bit below it
    let k := 2 * f.sw + 3
    let n := f.mant x * 2 ^ k
    let q := n / f.mant y
    let st := if n % f.mant y = 0 then 0 else 1
    f.round s (2 * q + st) (f.exp2 x - f.exp2 y - ((k + 1 : Nat) : Int))

def sqrt (c x : Nat) : Nat :=
  if f.isNaN x then f.nan (f.canonIn x) c
  else if f.isZero x then x
  else if f.sign x then f.nan true c
  else if f.isInf x then x
  else
    let e := f.exp2 x
    let t0 : Nat := 2 * f.sw + 6
    let t : Nat := if (e - (t0 : Int)) % 2 = 0 then t0 else t0 + 1
    let n := f.mant x * 2 ^ t
    let r := isqrt n
    let st := if r * r = n then 0 else 1
    f.round false (2 * r + st) ((e - (t : Int)) / 2 - 1)

/-- order-preserving integer key of a value that is not NaN (both zeros map to 0) -/
def key (x : Nat) : Int := if f.sign x then -((x - f.signBit : Nat) : Int) else (x : Int)

def eq (x y : Nat) : Bool := !f.isNaN x && !f.isNaN y && f.key x == f.key y
def lt (x y : Nat) : Bool := !f.isNaN x && !f.isNaN y && decide (f.key x < f.key y)
def le (x y : Nat) : Bool := !f.isNaN x && !f.isNaN y && decide (f.key x ≤ f.key y)

def min (c x y : Nat) : Nat :=
  if f.isNaN x || f.isNaN y then f.nan (f.canonIn x && f.canonIn y) c
  else if f.key x < f.key y then x
  else if f.key y < f.key x then y
  else if f.sign x then x else y

def max (c x y : Nat) : Nat :=
  if f.isNaN x || f.isNaN y then f.nan (f.canonIn x && f.canonIn y) c
  else if f.key x < f.key y then y
  else if f.key y < f.key x then x
  else if f.sign x then y else x

/-- `ceil`, `floor`, `trunc`, `nearest`: `up s r h odd` says whether the integer part
    is incremented, given the sign, the remainder, half a unit and its parity. -/
def rint (up : Bool → Nat → Nat → Bool → Bool) (c x : Nat) : Nat :=
  if f.isNaN x then f.nan (f.canonIn x) c
  else if f.isInf x || f.isZero x then x
  else
    let e := f.exp2 x
    if e ≥ 0 then x else
    let d := (-e).toNat
    let ip := f.mant x / 2 ^ d
    let r := f.mant x % 2 ^ d
    f.round (f.sign x) (if up (f.sign x) r (2 ^ (d - 1)) (ip % 2 == 1) then ip + 1 else ip) 0

def ceil := f.rint (fun s r _ _ => !s && r != 0)
def floor := f.rint (fun s r _ _ => s && r != 0)
def trunc := f.rint (fun _ _ _ _ => false)
def nearest := f.rint (fun _ r h odd => decide (r > h) || (r == h && odd))

/-- a finite value truncated toward zero -/
def toInt (x : Nat) : Int :=
  let e := f.exp2 x
  let a : Nat := if e ≥ 0 then f.mant x * 2 ^ e.toNat else f.mant x / 2 ^ (-e).toNat
  if f.sign x then -(a : Int) else (a : Int)

/-- truncation to an integer in `[lo, hi]`; `none` (a trap) for NaN, infinities and
    values out of range -/
def truncTo (lo hi : Int) (x : Nat) : Option Int :=
  if f.isNaN x || f.isInf x then none
  else if lo ≤ f.toInt x ∧ f.toInt x ≤ hi then some (f.toInt x) else none

/-- saturating truncation: NaN gives 0, out of range gives the nearest bound -/
def truncSat (lo hi : Int) (x : Nat) : Int :=
  if f.isNaN x then 0
  else if f.isInf x then (if f.sign x then lo else hi)
  else if f.toInt x < lo then lo
  else if hi < f.toInt x then hi
  else f.toInt x

def ofInt (i : Int) : Nat := f.round (decide (i < 0)) i.natAbs 0

/-- conversion from format `f` to format `g` (`promote`, `demote`) -/
def conv (g : Fmt) (c x : Nat) : Nat :=
  if f.isNaN x then g.nan (f.canonIn x) c
  else if f.isInf x then g.inf (f.sign x)
  else g.round (f.sign x) (f.mant x) (f.exp2 x)

def unop (op : FUnOp) (c x : Nat) : Nat :=
  match op with
  | .abs => f.abs x | .neg => f.neg x
  | .ceil => f.ceil c x | .floor => f.floor c x | .trunc => f.trunc c x
  | .nearest => f.nearest c x | .sqrt => f.sqrt c x

def binop (op : FBinOp) (c x y : Nat) : Nat :=
  match op with
  | .add => f.add c x y | .sub => f.sub c x y | .mul => f.mul c x y | .div => f.div c x y
  | .min => f.min c x y | .max => f.max c x y | .copysign => f.copysign x y

def rel (op : FRelOp) (x y : Nat) : Bool :=
  match op with
  | .eq => f.eq x y | .ne => !f.eq x y
  | .lt => f.lt x y | .gt => f.lt y x | .le => f.le x y | .ge => f.le y x

end Fmt

def binary32 : Fmt := ⟨8, 23⟩
def binary64 : Fmt := ⟨11, 52⟩

/-- bounds of the integer types, by signedness and width -/
def intLo (signed : Bool) (bits : Nat) : Int := if signed then -(2 ^ (bits - 1) : Int) else 0
def intHi (signed : Bool) (bits : Nat) : Int :=
  if signed then (2 ^ (bits - 1) : Int) - 1 else (2 ^ bits : Int) - 1

end Fp

/-! ### the primitives of the semantics -/

namespace F32
open Fp

def unopImpl (nan : NanChoice) (op : FUnOp) (a : BitVec 32) : BitVec 32 :=
  BitVec.ofNat 32 (binary32.unop op (nan (0x8B + op.toNat) (a.setWidth 64) 0#64).toNat a.toNat)
def binopImpl (nan : NanChoice) (op : FBinOp) (a b : BitVec 32) : BitVec 32 :=
  BitVec.ofNat 32
    (binary32.binop op (nan (0x92 + op.toNat) (a.setWidth 64) (b.setWidth 64)).toNat a.toNat b.toNat)
def relImpl (op : FRelOp) (a b : BitVec 32) : Bool := binary32.rel op a.toNat b.toNat
def toI32Impl (signed : Bool) (a : BitVec 32) : Option (BitVec 32) :=
  (binary32.truncTo (intLo signed 32) (intHi signed 32) a.toNat).map (BitVec.ofInt 32)
def toI64Impl (signed : Bool) (a : BitVec 32) : Option (BitVec 64) :=
  (binary32.truncTo (intLo signed 64) (intHi signed 64) a.toNat).map (BitVec.ofInt 64)
def toI32SatImpl (signed : Bool) (a : BitVec 32) : BitVec 32 :=
  BitVec.ofInt 32 (binary32.truncSat (intLo signed 32) (intHi signed 32) a.toNat)
def toI64SatImpl (signed : Bool) (a : BitVec 32) : BitVec 64 :=
  BitVec.ofInt 64 (binary32.truncSat (intLo signed 64) (intHi signed 64) a.toNat)
def ofI32Impl (signed : Bool) (a : BitVec 32) : BitVec 32 :=
  BitVec.ofNat 32 (binary32.ofInt (if signed then a.toInt else (a.toNat : Int)))
def ofI64Impl (signed : Bool) (a : BitVec 64) : BitVec 32 :=
  BitVec.ofNat 32 (binary32.ofInt (if signed then a.toInt else (a.toNat : Int)))
def demoteImpl (nan : NanChoice) (a : BitVec 64) : BitVec 32 :=
  BitVec.ofNat 32 (binary64.conv binary32 (nan 0xB6 a 0#64).toNat a.toNat)

/-- `f32.abs` … `f32.sqrt` -/
def unop : NanChoice → FUnOp → BitVec 32 → BitVec 32 := sealv unopImpl
/-- `f32.add` … `f32.copysign` -/
def binop : NanChoice → FBinOp → BitVec 32 → BitVec 32 → BitVec 32 := sealv binopImpl
/-- `f32.eq` … `f32.ge` -/
def rel : FRelOp → BitVec 32 → BitVec 32 → Bool := sealv relImpl
/-- `i32.trunc_f32_s/u`; `none` is a trap -/
def toI32 : Bool → BitVec 32 → Option (BitVec 32) := sealv toI32Impl
/-- `i64.trunc_f32_s/u`; `none` is a trap -/
def toI64 : Bool → BitVec 32 → Option (BitVec 64) := sealv toI64Impl
/-- `i32.trunc_sat_f32_s/u` -/
def toI32Sat : Bool → BitVec 32 → BitVec 32 := sealv toI32SatImpl
/-- `i64.trunc_sat_f32_s/u` -/
def toI64Sat : Bool → BitVec 32 → BitVec 64 := sealv toI64SatImpl
/-- `f32.convert_i32_s/u` -/
def ofI32 : Bool → BitVec 32 → BitVec 32 := sealv ofI32Impl
/-- `f32.convert_i64_s/u` -/
def ofI64 : Bool → BitVec 64 → BitVec 32 := sealv ofI64Impl
/-- `f32.demote_f64` -/
def demote : NanChoice → BitVec 64 → BitVec 32 := sealv demoteImpl

theorem unop_eq (nan : NanChoice) (op : FUnOp) (a : BitVec 32) : unop nan op a = unopImpl nan op a := by unfold unop; rw [sealv_eq]
theorem binop_eq (nan : NanChoice) (op : FBinOp) (a b : BitVec 32) :
    binop nan op a b = binopImpl nan op a b := by unfold binop; rw [sealv_eq]
theorem rel_eq (op : FRelOp) (a b : BitVec 32) : rel op a b = relImpl op a b := by unfold rel; rw [sealv_eq]
theorem toI32_eq (signed : Bool) (a : BitVec 32) : toI32 signed a = toI32Impl signed a := by unfold toI32; rw [sealv_eq]
theorem toI64_eq (signed : Bool) (a : BitVec 32) : toI64 signed a = toI64Impl signed a := by unfold toI64; rw [sealv_eq]
theorem toI32Sat_eq (signed : Bool) (a : BitVec 32) : toI32Sat signed a = toI32SatImpl signed a := by unfold toI32Sat; rw [sealv_eq]
theorem toI64Sat_eq (signed : Bool) (a : BitVec 32) : toI64Sat signed a = toI64SatImpl signed a := by unfold toI64Sat; rw [sealv_eq]
theorem ofI32_eq (signed : Bool) (a : BitVec 32) : ofI32 signed a = ofI32Impl signed a := by unfold ofI32; rw [sealv_eq]
theorem ofI64_eq (signed : Bool) (a : BitVec 64) : ofI64 signed a = ofI64Impl signed a := by unfold ofI64; rw [sealv_eq]
theorem demote_eq (nan : NanChoice) (a : BitVec 64) : demote nan a = demoteImpl nan a := by unfold demote; rw [sealv_eq]
end F32

namespace F64
open Fp

def unopImpl (nan : NanChoice) (op : FUnOp) (a : BitVec 64) : BitVec 64 :=
  BitVec.ofNat 64 (binary64.unop op (nan (0x99 + op.toNat) a 0#64).toNat a.toNat)
def binopImpl (nan : NanChoice) (op : FBinOp) (a b : BitVec 64) : BitVec 64 :=
  BitVec.ofNat 64 (binary64.binop op (nan (0xA0 + op.toNat) a b).toNat a.toNat b.toNat)
def relImpl (op : FRelOp) (a b : BitVec 64) : Bool := binary64.rel op a.toNat b.toNat
def toI32Impl (signed : Bool) (a : BitVec 64) : Option (BitVec 32) :=
  (binary64.truncTo (intLo signed 32) (intHi signed 32) a.toNat).map (BitVec.ofInt 32)
def toI64Impl (signed : Bool) (a : BitVec 64) : Option (BitVec 64) :=
  (binary64.truncTo (intLo signed 64) (intHi signed 64) a.toNat).map (BitVec.ofInt 64)
def toI32SatImpl (signed : Bool) (a : BitVec 64) : BitVec 32 :=
  BitVec.ofInt 32 (binary64.truncSat (intLo signed 32) (intHi signed 32) a.toNat)
def toI64SatImpl (signed : Bool) (a : BitVec 64) : BitVec 64 :=
  BitVec.ofInt 64 (binary64.truncSat (intLo signed 64) (intHi signed 64) a.toNat)
def ofI32Impl (signed : Bool) (a : BitVec 32) : BitVec 64 :=
  BitVec.ofNat 64 (binary64.ofInt (if signed then a.toInt else (a.toNat : Int)))
def ofI64Impl (signed : Bool) (a : BitVec 64) : BitVec 64 :=
  BitVec.ofNat 64 (binary64.ofInt (if signed then a.toInt else (a.toNat : Int)))
def promoteImpl (nan : NanChoice) (a : BitVec 32) : BitVec 64 :=
  BitVec.ofNat 64 (binary32.conv binary64 (nan 0xBB (a.setWidth 64) 0#64).toNat a.toNat)

/-- `f64.abs` … `f64.sqrt` -/
def unop : NanChoice → FUnOp → BitVec 64 → BitVec 64 := sealv unopImpl
/-- `f64.add` … `f64.copysign` -/
def binop : NanChoice → FBinOp → BitVec 64 → BitVec 64 → BitVec 64 := sealv binopImpl
/-- `f64.eq` … `f64.ge` -/
def rel : FRelOp → BitVec 64 → BitVec 64 → Bool := sealv relImpl
/-- `i32.trunc_f64_s/u`; `none` is a trap -/
def toI32 : Bool → BitVec 64 → Option (BitVec 32) := sealv toI32Impl
/-- `i64.trunc_f64_s/u`; `none` is a trap -/
def toI64 : Bool → BitVec 64 → Option (BitVec 64) := sealv toI64Impl
/-- `i32.trunc_sat_f64_s/u` -/
def toI32Sat : Bool → BitVec 64 → BitVec 32 := sealv toI32SatImpl
/-- `i64.trunc_sat_f64_s/u` -/
def toI64Sat : Bool → BitVec 64 → BitVec 64 := sealv toI64SatImpl
/-- `f64.convert_i32_s/u` -/
def ofI32 : Bool → BitVec 32 → BitVec 64 := sealv ofI32Impl
/-- `f64.convert_i64_s/u` -/
def ofI64 : Bool → BitVec 64 → BitVec 64 := sealv ofI64Impl
/-- `f64.promote_f32` -/
def promote : NanChoice → BitVec 32 → BitVec 64 := sealv promoteImpl

theorem unop_eq (nan : NanChoice) (op : FUnOp) (a : BitVec 64) : unop nan op a = unopImpl nan op a := by unfold unop; rw [sealv_eq]
theorem binop_eq (nan : NanChoice) (op : FBinOp) (a b : BitVec 64) :
    binop nan op a b = binopImpl nan op a b := by unfold binop; rw [sealv_eq]
theorem rel_eq (op : FRelOp) (a b : BitVec 64) : rel op a b = relImpl op a b := by unfold rel; rw [sealv_eq]
theorem toI32_eq (signed : Bool) (a : BitVec 64) : toI32 signed a = toI32Impl signed a := by unfold toI32; rw [sealv_eq]
theorem toI64_eq (signed : Bool) (a : BitVec 64) : toI64 signed a = toI64Impl signed a := by unfold toI64; rw [sealv_eq]
theorem toI32Sat_eq (signed : Bool) (a : BitVec 64) : toI32Sat signed a = toI32SatImpl signed a := by unfold toI32Sat; rw [sealv_eq]
theorem toI64Sat_eq (signed : Bool) (a : BitVec 64) : toI64Sat signed a = toI64SatImpl signed a := by unfold toI64Sat; rw [sealv_eq]
theorem ofI32_eq (signed : Bool) (a : BitVec 32) : ofI32 signed a = ofI32Impl signed a := by unfold ofI32; rw [sealv_eq]
theorem ofI64_eq (signed : Bool) (a : BitVec 64) : ofI64 signed a = ofI64Impl signed a := by unfold ofI64; rw [sealv_eq]
theorem promote_eq (nan : NanChoice) (a : BitVec 32) : promote nan a = promoteImpl nan a := by unfold promote; rw [sealv_eq]
end F64

/-! ### the float instructions, by opcode -/

/-- A float numeric instruction (`Instr.fnum`, and `Instr.other 0xFC` for the saturating
    truncations).  Float widths reuse `Width` (`w32` is `f32`). -/
inductive FOp
  | rel (w : Width) (op : FRelOp)
  | un (w : Width) (op : FUnOp)
  | bin (w : Width) (op : FBinOp)
  /-- trapping truncation, float of width `src` to integer of width `dst` -/
  | trunc (dst src : Width) (signed : Bool)
  | truncSat (dst src : Width) (signed : Bool)
  /-- integer of width `src` to float of width `dst` -/
  | convert (dst src : Width) (signed : Bool)
  | demote
  | promote
  deriving DecidableEq, Repr, Inhabited

/-- one-byte opcodes 0x5B–0x66, 0x8B–0xA6, 0xA8–0xAB, 0xAE–0xBB -/
def FOp.ofOpcode : Nat → Option FOp
  | 0x5B => some (.rel .w32 .eq) | 0x5C => some (.rel .w32 .ne) | 0x5D => some (.rel .w32 .lt)
  | 0x5E => some (.rel .w32 .gt) | 0x5F => some (.rel .w32 .le) | 0x60 => some (.rel .w32 .ge)
  | 0x61 => some (.rel .w64 .eq) | 0x62 => some (.rel .w64 .ne) | 0x63 => some (.rel .w64 .lt)
  | 0x64 => some (.rel .w64 .gt) | 0x65 => some (.rel .w64 .le) | 0x66 => some (.rel .w64 .ge)
  | 0x8B => some (.un .w32 .abs) | 0x8C => some (.un .w32 .neg) | 0x8D => some (.un .w32 .ceil)
  | 0x8E => some (.un .w32 .floor) | 0x8F => some (.un .w32 .trunc) | 0x90 => some (.un .w32 .nearest)
  | 0x91 => some (.un .w32 .sqrt)
  | 0x92 => some (.bin .w32 .add) | 0x93 => some (.bin .w32 .sub) | 0x94 => some (.bin .w32 .mul)
  | 0x95 => some (.bin .w32 .div) | 0x96 => some (.bin .w32 .min) | 0x97 => some (.bin .w32 .max)
  | 0x98 => some (.bin .w32 .copysign)
  | 0x99 => some (.un .w64 .abs) | 0x9A => some (.un .w64 .neg) | 0x9B => some (.un .w64 .ceil)
  | 0x9C => some (.un .w64 .floor) | 0x9D => some (.un .w64 .trunc) | 0x9E => some (.un .w64 .nearest)
  | 0x9F => some (.un .w64 .sqrt)
  | 0xA0 => some (.bin .w64 .add) | 0xA1 => some (.bin .w64 .sub) | 0xA2 => some (.bin .w64 .mul)
  | 0xA3 => some (.bin .w64 .div) | 0xA4 => some (.bin .w64 .min) | 0xA5 => some (.bin .w64 .max)
  | 0xA6 => some (.bin .w64 .copysign)
  | 0xA8 => some (.trunc .w32 .w32 true) | 0xA9 => some (.trunc .w32 .w32 false)
  | 0xAA => some (.trunc .w32 .w64 true) | 0xAB => some (.trunc .w32 .w64 false)
  | 0xAE => some (.trunc .w64 .w32 true) | 0xAF => some (.trunc .w64 .w32 false)
  | 0xB0 => some (.trunc .w64 .w64 true) | 0xB1 => some (.trunc .w64 .w64 false)
  | 0xB2 => some (.convert .w32 .w32 true) | 0xB3 => some (.convert .w32 .w32 false)
  | 0xB4 => some (.convert .w32 .w64 true) | 0xB5 => some (.convert .w32 .w64 false)
  | 0xB6 => some .demote
  | 0xB7 => some (.convert .w64 .w32 true) | 0xB8 => some (.convert .w64 .w32 false)
  | 0xB9 => some (.convert .w64 .w64 true) | 0xBA => some (.convert .w64 .w64 false)
  | 0xBB => some .promote
  | _ => none

/-- sub-opcodes 0–7 of prefix 0xFC -/
def FOp.ofSat : Nat → Option FOp
  | 0 => some (.truncSat .w32 .w32 true) | 1 => some (.truncSat .w32 .w32 false)
  | 2 => some (.truncSat .w32 .w64 true) | 3 => some (.truncSat .w32 .w64 false)
  | 4 => some (.truncSat .w64 .w32 true) | 5 => some (.truncSat .w64 .w32 false)
  | 6 => some (.truncSat .w64 .w64 true) | 7 => some (.truncSat .w64 .w64 false)
  | _ => none

/-- the float instructions among the prefixed ones: `0xFC 0` … `0xFC 7` -/
def FOp.ofOther : Nat → Nat → List Nat → Option FOp
  | 0xFC, sub, [] => FOp.ofSat sub
  | _, _, _ => none

end Wasm2Lean
