/-
  Wasm2Lean.Run — instantiation and a batch runner, used to test the reference
  semantics against a production engine (differential testing).
  Not part of any proof.
-/
import Wasm2Lean.Semantics
import Wasm2Lean.Direct
import Wasm2Lean.Decode
import Wasm2Lean.Const
namespace Wasm2Lean

def constExpr (globals : List Value) : Instrs → Value
  | .cons (.i32Const v) .nil => .i32 v
  | .cons (.i64Const v) .nil => .i64 v
  | .cons (.f32Const v) .nil => .f32 v
  | .cons (.f64Const v) .nil => .f64 v
  | .cons (.other 0xFD 12 bs) .nil => .v128 (BitVec.ofNat 128 (VOp.leBytes bs))
  | .cons (.other 0xD0 _ [t]) .nil => bif t == 0x6F then .externref none else .funcref none
  | .cons (.other 0xD2 _ [f]) .nil => .funcref (some (0, f))
  | .cons (.globalGet i) .nil => globals.getD i (.i32 0#32)
  | e => (constVal 0 globals e).getD (.i32 0#32)      -- extended constant expressions; the default is never used in a valid module

def Module.memLimits (m : Module) : Limits :=
  match m.imports.filterMap (fun i => match i.desc with | .mem l => some l | _ => none) ++ m.mems with
  | l :: _ => l
  | [] => ⟨0, some 0⟩

def Module.initStore {σ : Type} (m : Module) (hs : σ) : Store σ :=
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
  ⟨⟨bytes, lim.max.getD 65536⟩, globals, ⟨hs, []⟩⟩

def fnv32 (b : ByteArray) : UInt32 :=
  b.foldl (fun h x => (h ^^^ x.toUInt32) * 16777619) 2166136261

def Value.show : Value → String
  | .i32 v => s!"i32:{v.toNat}"
  | .i64 v => s!"i64:{v.toNat}"
  | .f32 v => s!"f32:{v.toNat}"
  | .f64 v => s!"f64:{v.toNat}"
  | .v128 v => s!"v128:{v.toNat}"
  | .funcref none => "funcref:null"
  | .funcref (some (i, f)) => s!"funcref:{i}.{f}"
  | .externref none => "externref:null"
  | .externref (some (i, n)) => s!"externref:{i}.{n}"

def parseValue (s : String) : Option Value :=
  match s.splitOn ":" with
  | ["i32", n] => n.toNat?.map fun x => .i32 (BitVec.ofNat 32 x)
  | ["i64", n] => n.toNat?.map fun x => .i64 (BitVec.ofNat 64 x)
  | ["f32", n] => n.toNat?.map fun x => .f32 (BitVec.ofNat 32 x)
  | ["f64", n] => n.toNat?.map fun x => .f64 (BitVec.ofNat 64 x)
  | ["v128", n] => n.toNat?.map fun x => .v128 (BitVec.ofNat 128 x)
  | ["funcref", "null"] => some (.funcref none)
  | ["externref", "null"] => some (.externref none)
  | ["externref", n] => match n.splitOn "." with
    | [a, b] => match a.toNat?, b.toNat? with
      | some a, some b => some (.externref (some (a, b)))
      | _, _ => none
    | _ => none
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

/-! ### NaN oracles for execution

A proof holds for every oracle; an execution needs one.  `nanX86` reproduces what V8
computes on x86-64 with SSE: a NaN operand is propagated (the first one when both are
NaN), an invalid operation gives the default NaN, whose sign bit is set, and `min`/`max`
with a NaN operand give the default NaN whatever the payloads.  `nanArm` is the AArch64
behaviour with default-NaN mode off: propagation, and a default NaN with a clear sign
bit.  `nanCanon` always answers 0. -/

def nanBits (signDefault : Bool) : NanChoice := fun tag a b =>
  let op := tag % 0x10000      -- a lane of a vector instruction behaves like the scalar one (`V128.laneNan`)
  let f32op := (0x8B ≤ op ∧ op ≤ 0x98) ∨ op = 0xBB
  let minmax := op = 0x96 ∨ op = 0x97 ∨ op = 0xA4 ∨ op = 0xA5
  if minmax ∧ signDefault then
    (if f32op then 0x80000000#64 else 0x8000000000000000#64)
  else if op = 0xB6 then
    -- demote: f64 operand, f32 result; the payload keeps its high bits
    (((a >>> 63) <<< 31) ||| ((a &&& 0x000FFFFFFFFFFFFF#64) >>> 29))
  else if op = 0xBB then
    -- promote: f32 operand, f64 result
    (((a >>> 31) <<< 63) ||| ((a &&& 0x7FFFFF#64) <<< 29))
  else if f32op then
    if Fp.binary32.isNaN a.toNat then a
    else if Fp.binary32.isNaN b.toNat then b
    else if signDefault then 0x80000000#64 else 0#64
  else
    if Fp.binary64.isNaN a.toNat then a
    else if Fp.binary64.isNaN b.toNat then b
    else if signDefault then 0x8000000000000000#64 else 0#64

def nanX86 : NanChoice := nanBits true
def nanArm : NanChoice := nanBits false
def nanCanon : NanChoice := fun _ _ _ => 0#64

def nanByName : String → Option NanChoice
  | "x86" => some nanX86
  | "arm" => some nanArm
  | "canonical" => some nanCanon
  | _ => none

def trapHost (nan : NanChoice := nanX86) : Host Unit := { call := fun _ _ mem globals hs => .trap mem globals hs, nan := nan }

/-- host whose imports do nothing and return zeros -/
def zeroHost (m : Module) (nan : NanChoice := nanX86) : Host Unit :=
  { nan := nan
    call := fun f _ mem globals hs =>
      match m.funcType f with
      | some ft => .ok (ft.results.map ValType.zero) mem globals hs
      | none => .invalid }

def runFuel : Nat := 1000000000

/-- Run an export: the direct-style interpreter, which is the reference semantics by
    `invoke_eq` and writes the memory in place, or with `cps` the reference definition
    `invoke` itself as the compiler translates it. -/
def runInvoke {σ : Type} (cps : Bool) (host : Host σ) (m : Module) (f : Nat) (args : List Value)
    (st : Store σ) : FRes σ :=
  if cps then invoke host runFuel m f args st else invokeD host runFuel m f args st

/-- one test vector `name|args|writes` → result line -/
def runVector {σ : Type} (host : Host σ) (m : Module) (st0 : Store σ) (line : String)
    (cps : Bool := false) : String :=
  match line.splitOn "|" with
  | [name, args, writes] =>
    let nm := name.toUTF8.toList.map (·.toNat)
    match m.exports.find? (fun e => e.kind = 0 ∧ e.name = nm) with
    | none => "noexport"
    | some e =>
      let argv := (args.splitOn " ").filter (· ≠ "") |>.filterMap parseValue
      let bytes := ((writes.splitOn " ").filter (· ≠ "")).foldl applyWrite st0.mem.bytes
      let st : Store σ := ⟨⟨bytes, st0.mem.maxPages⟩, st0.globals, st0.world⟩
      match runInvoke cps host m e.idx argv st with
      | .ok vs st' => "ok " ++ " ".intercalate (vs.map Value.show) ++ s!"|{fnv32 st'.mem.bytes}:{st'.mem.bytes.size}"
      | .trap _ => "trap"
      | .exit c _ => s!"exit {c.toNat}"
      | .oof => "oof"
      | .invalid => "invalid"
      | .unsupported => "unsupported"
  | _ => "badline"

end Wasm2Lean
