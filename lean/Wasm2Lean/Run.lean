/-
  Wasm2Lean.Run — instantiation and a batch runner, used to test the reference
  semantics against a production engine (differential testing).
  Not part of any proof.
-/
import Wasm2Lean.Semantics
import Wasm2Lean.Decode
namespace Wasm2Lean

def constExpr (globals : List Value) : Instrs → Value
  | .cons (.i32Const v) .nil => .i32 v
  | .cons (.i64Const v) .nil => .i64 v
  | .cons (.f32Const v) .nil => .f32 v
  | .cons (.f64Const v) .nil => .f64 v
  | .cons (.globalGet i) .nil => globals.getD i (.i32 0#32)
  | _ => .i32 0#32

def Module.memLimits (m : Module) : Limits :=
  match m.imports.filterMap (fun i => match i.desc with | .mem l => some l | _ => none) ++ m.mems with
  | l :: _ => l
  | [] => ⟨0, some 0⟩

def Module.initStore (m : Module) : Store :=
  let lim := m.memLimits
  let bytes0 := ByteArray.mk (Array.replicate (lim.min * Mem.pageSize) 0)
  let imported := m.importedGlobalTypes.map ValType.zero
  let globals := m.globals.foldl (fun gs g => gs ++ [constExpr gs g.init]) imported
  let bytes := m.datas.foldl (fun (b : ByteArray) d =>
    match d.mode with
    | .active _ off =>
      let o := match constExpr globals off with | .i32 v => v.toNat | _ => 0
      (d.bytes.foldl (fun (acc : ByteArray × Nat) x => (acc.1.set! acc.2 (UInt8.ofNat x), acc.2 + 1)) (b, o)).1
    | _ => b) bytes0
  ⟨⟨bytes, lim.max.getD 65536⟩, globals⟩

def fnv32 (b : ByteArray) : UInt32 :=
  b.foldl (fun h x => (h ^^^ x.toUInt32) * 16777619) 2166136261

def Value.show : Value → String
  | .i32 v => s!"i32:{v.toNat}"
  | .i64 v => s!"i64:{v.toNat}"
  | .f32 v => s!"f32:{v.toNat}"
  | .f64 v => s!"f64:{v.toNat}"

def parseValue (s : String) : Option Value :=
  match s.splitOn ":" with
  | ["i32", n] => n.toNat?.map fun x => .i32 (BitVec.ofNat 32 x)
  | ["i64", n] => n.toNat?.map fun x => .i64 (BitVec.ofNat 64 x)
  | ["f32", n] => n.toNat?.map fun x => .f32 (BitVec.ofNat 32 x)
  | ["f64", n] => n.toNat?.map fun x => .f64 (BitVec.ofNat 64 x)
  | _ => none

def hexVal (c : Char) : Nat :=
  if '0' ≤ c ∧ c ≤ '9' then c.toNat - '0'.toNat
  else if 'a' ≤ c ∧ c ≤ 'f' then c.toNat - 'a'.toNat + 10
  else 0

def hexBytes : List Char → List Nat
  | a :: b :: r => (hexVal a * 16 + hexVal b) :: hexBytes r
  | _ => []

def applyWrite (b : ByteArray) (w : String) : ByteArray :=
  match w.splitOn ":" with
  | [addr, hex] =>
    let a := addr.toNat?.getD 0
    ((hexBytes hex.toList).foldl (fun (acc : ByteArray × Nat) x => (acc.1.set! acc.2 (UInt8.ofNat x), acc.2 + 1)) (b, a)).1
  | _ => b

def trapHost : Host := fun _ _ _ => .trap

/-- host whose imports do nothing and return zeros -/
def zeroHost (m : Module) : Host := fun f _ st =>
  match m.funcType f with
  | some ft => .ok (ft.results.map ValType.zero) st
  | none => .invalid

def runFuel : Nat := 1000000000

/-- one test vector `name|args|writes` → result line -/
def runVector (host : Host) (m : Module) (st0 : Store) (line : String) : String :=
  match line.splitOn "|" with
  | [name, args, writes] =>
    let nm := name.toUTF8.toList.map (·.toNat)
    match m.exports.find? (fun e => e.kind = 0 ∧ e.name = nm) with
    | none => "noexport"
    | some e =>
      let argv := (args.splitOn " ").filter (· ≠ "") |>.filterMap parseValue
      let bytes := ((writes.splitOn " ").filter (· ≠ "")).foldl applyWrite st0.mem.bytes
      let st : Store := ⟨⟨bytes, st0.mem.maxPages⟩, st0.globals⟩
      match invoke host runFuel m e.idx argv st with
      | .ok vs st' => "ok " ++ " ".intercalate (vs.map Value.show) ++ s!"|{fnv32 st'.mem.bytes}:{st'.mem.bytes.size}"
      | .trap => "trap"
      | .oof => "oof"
      | .invalid => "invalid"
      | .unsupported => "unsupported"
  | _ => "badline"

end Wasm2Lean
