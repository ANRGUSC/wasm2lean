/-
  Wasm2Lean.Numeric — integer numeric operators.
  Operators that can trap are written in continuation style (`binopK`) so that
  a lifted summary and the semantics have literally the same shape.
-/
import Wasm2Lean.Basic
namespace Wasm2Lean

namespace I32
def ofBool (b : Bool) : BitVec 32 := bif b then 1#32 else 0#32
def shl (a b : BitVec 32) : BitVec 32 := a <<< (b &&& 31#32)
def shrU (a b : BitVec 32) : BitVec 32 := a >>> (b &&& 31#32)
def shrS (a b : BitVec 32) : BitVec 32 := a.sshiftRight' (b &&& 31#32)
def rotl (a b : BitVec 32) : BitVec 32 := (a <<< (b &&& 31#32)) ||| (a >>> ((0#32 - b) &&& 31#32))
def rotr (a b : BitVec 32) : BitVec 32 := (a >>> (b &&& 31#32)) ||| (a <<< ((0#32 - b) &&& 31#32))
def clz (a : BitVec 32) : BitVec 32 := BitVec.clz a
def ctz (a : BitVec 32) : BitVec 32 := BitVec.ctz a
def popcnt (a : BitVec 32) : BitVec 32 := BitVec.cpop a
def ext8s (a : BitVec 32) : BitVec 32 := (a.setWidth 8).signExtend 32
def ext16s (a : BitVec 32) : BitVec 32 := (a.setWidth 16).signExtend 32
/-- `INT_MIN / -1`, the only overflowing signed division. -/
def divSOvf (a b : BitVec 32) : Bool := a == 0x80000000#32 && b == 0xFFFFFFFF#32

def unop (op : IUnOp) (a : BitVec 32) : BitVec 32 :=
  match op with
  | .clz => clz a | .ctz => ctz a | .popcnt => popcnt a
  | .ext8s => ext8s a | .ext16s => ext16s a | .ext32s => a

def rel (op : IRelOp) (a b : BitVec 32) : Bool :=
  match op with
  | .eq => a == b | .ne => a != b
  | .ltS => a.slt b | .ltU => a.ult b | .gtS => b.slt a | .gtU => b.ult a
  | .leS => a.sle b | .leU => a.ule b | .geS => b.sle a | .geU => b.ule a

def binopK {α : Type} (op : IBinOp) (a b : BitVec 32) (ok : BitVec 32 → α) (trap : α) : α :=
  match op with
  | .add => ok (a + b) | .sub => ok (a - b) | .mul => ok (a * b)
  | .divS => if b = 0#32 then trap else if divSOvf a b then trap else ok (a.sdiv b)
  | .divU => if b = 0#32 then trap else ok (a / b)
  | .remS => if b = 0#32 then trap else ok (a.srem b)
  | .remU => if b = 0#32 then trap else ok (a % b)
  | .and => ok (a &&& b) | .or => ok (a ||| b) | .xor => ok (a ^^^ b)
  | .shl => ok (shl a b) | .shrS => ok (shrS a b) | .shrU => ok (shrU a b)
  | .rotl => ok (rotl a b) | .rotr => ok (rotr a b)
end I32

namespace I64
def shl (a b : BitVec 64) : BitVec 64 := a <<< (b &&& 63#64)
def shrU (a b : BitVec 64) : BitVec 64 := a >>> (b &&& 63#64)
def shrS (a b : BitVec 64) : BitVec 64 := a.sshiftRight' (b &&& 63#64)
def rotl (a b : BitVec 64) : BitVec 64 := (a <<< (b &&& 63#64)) ||| (a >>> ((0#64 - b) &&& 63#64))
def rotr (a b : BitVec 64) : BitVec 64 := (a >>> (b &&& 63#64)) ||| (a <<< ((0#64 - b) &&& 63#64))
def clz (a : BitVec 64) : BitVec 64 := BitVec.clz a
def ctz (a : BitVec 64) : BitVec 64 := BitVec.ctz a
def popcnt (a : BitVec 64) : BitVec 64 := BitVec.cpop a
def ext8s (a : BitVec 64) : BitVec 64 := (a.setWidth 8).signExtend 64
def ext16s (a : BitVec 64) : BitVec 64 := (a.setWidth 16).signExtend 64
def ext32s (a : BitVec 64) : BitVec 64 := (a.setWidth 32).signExtend 64
def divSOvf (a b : BitVec 64) : Bool := a == 0x8000000000000000#64 && b == 0xFFFFFFFFFFFFFFFF#64

def unop (op : IUnOp) (a : BitVec 64) : BitVec 64 :=
  match op with
  | .clz => clz a | .ctz => ctz a | .popcnt => popcnt a
  | .ext8s => ext8s a | .ext16s => ext16s a | .ext32s => ext32s a

def rel (op : IRelOp) (a b : BitVec 64) : Bool :=
  match op with
  | .eq => a == b | .ne => a != b
  | .ltS => a.slt b | .ltU => a.ult b | .gtS => b.slt a | .gtU => b.ult a
  | .leS => a.sle b | .leU => a.ule b | .geS => b.sle a | .geU => b.ule a

def binopK {α : Type} (op : IBinOp) (a b : BitVec 64) (ok : BitVec 64 → α) (trap : α) : α :=
  match op with
  | .add => ok (a + b) | .sub => ok (a - b) | .mul => ok (a * b)
  | .divS => if b = 0#64 then trap else if divSOvf a b then trap else ok (a.sdiv b)
  | .divU => if b = 0#64 then trap else ok (a / b)
  | .remS => if b = 0#64 then trap else ok (a.srem b)
  | .remU => if b = 0#64 then trap else ok (a % b)
  | .and => ok (a &&& b) | .or => ok (a ||| b) | .xor => ok (a ^^^ b)
  | .shl => ok (shl a b) | .shrS => ok (shrS a b) | .shrU => ok (shrU a b)
  | .rotl => ok (rotl a b) | .rotr => ok (rotr a b)
end I64

end Wasm2Lean
