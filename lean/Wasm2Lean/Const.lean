/-
  Wasm2Lean.Const — the value of a constant expression (initial values of globals, offsets of
  segments), extended constant expressions included.  One definition for the linking semantics
  and for the runners of a module on its own.
-/
import Wasm2Lean.Semantics
namespace Wasm2Lean

/-- run a constant expression of instance `i` on a stack; `gs` is what it sees of the globals -/
def constRun (i : Nat) (gs : List Value) : Instrs → List Value → Option (List Value)
  | .nil, s => some s
  | .cons (.i32Const v) r, s => constRun i gs r (.i32 v :: s)
  | .cons (.i64Const v) r, s => constRun i gs r (.i64 v :: s)
  | .cons (.f32Const v) r, s => constRun i gs r (.f32 v :: s)
  | .cons (.f64Const v) r, s => constRun i gs r (.f64 v :: s)
  | .cons (.other 0xFD 12 bs) r, s => constRun i gs r (.v128 (BitVec.ofNat 128 (VOp.leBytes bs)) :: s)
  | .cons (.other 0xD0 _ [t]) r, s => constRun i gs r ((bif t == 0x6F then .externref none else .funcref none) :: s)
  | .cons (.other 0xD2 _ [f]) r, s => constRun i gs r (.funcref (some (i, f)) :: s)
  | .cons (.globalGet g) r, s => match gs[g]? with | some v => constRun i gs r (v :: s) | none => none
  | .cons (.ibinop .w32 .add) r, .i32 b :: .i32 a :: s => constRun i gs r (.i32 (a + b) :: s)
  | .cons (.ibinop .w32 .sub) r, .i32 b :: .i32 a :: s => constRun i gs r (.i32 (a - b) :: s)
  | .cons (.ibinop .w32 .mul) r, .i32 b :: .i32 a :: s => constRun i gs r (.i32 (a * b) :: s)
  | .cons (.ibinop .w64 .add) r, .i64 b :: .i64 a :: s => constRun i gs r (.i64 (a + b) :: s)
  | .cons (.ibinop .w64 .sub) r, .i64 b :: .i64 a :: s => constRun i gs r (.i64 (a - b) :: s)
  | .cons (.ibinop .w64 .mul) r, .i64 b :: .i64 a :: s => constRun i gs r (.i64 (a * b) :: s)
  | _, _ => none

/-- the value of a constant expression -/
def constVal (i : Nat) (gs : List Value) (e : Instrs) : Option Value :=
  match constRun i gs e [] with
  | some [v] => some v
  | _ => none

end Wasm2Lean
