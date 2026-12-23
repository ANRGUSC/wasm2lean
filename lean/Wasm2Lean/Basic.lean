/-
  Wasm2Lean.Basic — abstract syntax of the WebAssembly core modules that the
  lifter works on.  Integer core (i32/i64), memory, control flow, calls,
  globals, tables for call_indirect.  Float instructions are kept by opcode
  (`Instr.fnum`), float values are carried as raw bits.  Vector instructions are kept as
  `Instr.other 0xFD` (see `Wasm2Lean.Simd`), vectors are `BitVec 128`.
-/
namespace Wasm2Lean

/-! ### `sealv`

`sealv a` is equal to `a` (`sealv_eq`), but the kernel cannot unfold it: it is a
projection of an `opaque` constant.  Every primitive of the semantics that
*inspects* a symbolic value (zero tests, bounds checks, table lookups) is
sealed, so that definitional unfolding of the interpreter on symbolic states
gets stuck in O(1) instead of evaluating bit-vector arithmetic in unary. -/

universe u
opaque Seal.spec {α : Type u} (a : α) : { b : α // b = a } := ⟨a, rfl⟩
def sealv {α : Type u} (a : α) : α := (Seal.spec a).val
theorem sealv_eq {α : Type u} (a : α) : sealv a = a := (Seal.spec a).property

/-- `unpackBytes n x tail`: the `n` low bytes of `x`, least significant first, followed
    by `tail`.  Byte strings
    are written as one numeric literal per chunk; the kernel unpacks them with
    its built-in big-number arithmetic. -/
def unpackBytes : Nat → Nat → List Nat → List Nat
  | 0, _, tail => tail
  | n+1, x, tail => x % 256 :: unpackBytes n (x / 256) tail

inductive ValType
  | i32 | i64 | f32 | f64 | v128 | funcref | externref
  deriving DecidableEq, Repr, Inhabited

/-- A reference: `none` is null.  A function is named by its instance and its index in the
    function index space of that instance (instance 0 for a module on its own); an external
    reference is any pair, chosen by the embedder.  Programs cannot look inside. -/
abbrev Ref := Option (Nat × Nat)

/-- Runtime values. Floats are raw IEEE bit patterns. -/
inductive Value
  | i32 (v : BitVec 32)
  | i64 (v : BitVec 64)
  | f32 (v : BitVec 32)
  | f64 (v : BitVec 64)
  | v128 (v : BitVec 128)
  | funcref (r : Ref)
  | externref (r : Ref)
  deriving DecidableEq, Repr, Inhabited

structure FuncType where
  params : List ValType
  results : List ValType
  deriving DecidableEq, Repr, Inhabited

inductive BlockType
  | empty
  | val (t : ValType)
  | idx (i : Nat)
  deriving DecidableEq, Repr, Inhabited

inductive Width | w32 | w64
  deriving DecidableEq, Repr, Inhabited

inductive IUnOp | clz | ctz | popcnt | ext8s | ext16s | ext32s
  deriving DecidableEq, Repr, Inhabited

inductive IBinOp
  | add | sub | mul | divS | divU | remS | remU
  | and | or | xor | shl | shrS | shrU | rotl | rotr
  deriving DecidableEq, Repr, Inhabited

inductive IRelOp | eq | ne | ltS | ltU | gtS | gtU | leS | leU | geS | geU
  deriving DecidableEq, Repr, Inhabited

inductive CvtOp
  | wrapI64 | extendI32S | extendI32U
  | i32ReinterpretF32 | i64ReinterpretF64 | f32ReinterpretI32 | f64ReinterpretI64
  deriving DecidableEq, Repr, Inhabited

inductive LoadOp
  | i32 | i64 | f32 | f64
  | i32_8s | i32_8u | i32_16s | i32_16u
  | i64_8s | i64_8u | i64_16s | i64_16u | i64_32s | i64_32u
  deriving DecidableEq, Repr, Inhabited

inductive StoreOp
  | i32 | i64 | f32 | f64
  | i32_8 | i32_16 | i64_8 | i64_16 | i64_32
  deriving DecidableEq, Repr, Inhabited

mutual
  inductive Instr
    | unreachable
    | nop
    | block (bt : BlockType) (body : Instrs)
    | loop (bt : BlockType) (body : Instrs)
    | ite (bt : BlockType) (thn els : Instrs)
    | br (l : Nat)
    | brIf (l : Nat)
    | brTable (ls : List Nat) (dflt : Nat)
    | ret
    | call (f : Nat)
    | callIndirect (ty : Nat) (table : Nat)
    | drop
    /-- the type written on a `select t`; validation needs it, execution does not -/
    | select (ty : Option ValType := none)
    | localGet (i : Nat)
    | localSet (i : Nat)
    | localTee (i : Nat)
    | globalGet (i : Nat)
    | globalSet (i : Nat)
    | load (op : LoadOp) (align offset : Nat)
    | store (op : StoreOp) (align offset : Nat)
    | memorySize
    | memoryGrow
    | memoryCopy
    | memoryFill
    | i32Const (v : BitVec 32)
    | i64Const (v : BitVec 64)
    | f32Const (v : BitVec 32)
    | f64Const (v : BitVec 64)
    | iunop (w : Width) (op : IUnOp)
    | ibinop (w : Width) (op : IBinOp)
    | ieqz (w : Width)
    | irelop (w : Width) (op : IRelOp)
    | cvt (op : CvtOp)
    /-- float numeric instruction without immediates (`FOp.ofOpcode`) -/
    | fnum (opcode : Nat)
    /-- any other decoded instruction: opcode, sub-opcode, immediates.  The saturating
        truncations (`FOp.ofOther`), the vector instructions (`VOp.ofOther`) and the
        instructions on references, tables and segments (`TOp.ofOther`) have a semantics,
        the rest has none. -/
    | other (opcode sub : Nat) (imms : List Nat)
    deriving DecidableEq
  inductive Instrs
    | nil
    | cons (i : Instr) (is : Instrs)
    deriving DecidableEq
end

instance : Inhabited Instrs := ⟨.nil⟩
instance : Inhabited Instr := ⟨.nop⟩

infixr:67 " ;; " => Instrs.cons

def Instrs.ofList : List Instr → Instrs
  | [] => .nil
  | i :: is => .cons i (Instrs.ofList is)

def Instrs.length : Instrs → Nat
  | .nil => 0
  | .cons _ is => is.length + 1

/-- Instructions on references, tables and segments.  The indices are those of the module. -/
inductive TOp
  | refNull (ext : Bool)
  | refIsNull
  | refFunc (f : Nat)
  | tableGet (t : Nat)
  | tableSet (t : Nat)
  | tableSize (t : Nat)
  | tableGrow (t : Nat)
  | tableFill (t : Nat)
  | tableCopy (dst src : Nat)
  | tableInit (e t : Nat)
  | elemDrop (e : Nat)
  | memoryInit (d : Nat)
  | dataDrop (d : Nat)
  deriving DecidableEq, Repr

/-- the instruction only makes or tests a reference -/
def TOp.pure : TOp → Bool
  | .refNull _ | .refIsNull | .refFunc _ => true
  | _ => false

def TOp.ofOther : Nat → Nat → List Nat → Option TOp
  | 0xD0, _, [t] => some (.refNull (t == 0x6F))
  | 0xD1, _, [] => some .refIsNull
  | 0xD2, _, [f] => some (.refFunc f)
  | 0x25, _, [t] => some (.tableGet t)
  | 0x26, _, [t] => some (.tableSet t)
  | 0xFC, 8, [d] => some (.memoryInit d)
  | 0xFC, 9, [d] => some (.dataDrop d)
  | 0xFC, 12, [e, t] => some (.tableInit e t)
  | 0xFC, 13, [e] => some (.elemDrop e)
  | 0xFC, 14, [a, b] => some (.tableCopy a b)
  | 0xFC, 15, [t] => some (.tableGrow t)
  | 0xFC, 16, [t] => some (.tableSize t)
  | 0xFC, 17, [t] => some (.tableFill t)
  | _, _, _ => none

structure Limits where
  min : Nat
  max : Option Nat
  deriving DecidableEq, Repr, Inhabited

inductive ImportDesc
  | func (ty : Nat)
  | table (ref : ValType) (lim : Limits)
  | mem (lim : Limits)
  | global (t : ValType) (mutable : Bool)
  deriving DecidableEq, Repr, Inhabited

/-- Names are kept as raw UTF-8 bytes so that the decoder is kernel-reducible. -/
structure Import where
  module : List Nat
  name : List Nat
  desc : ImportDesc
  deriving DecidableEq, Repr, Inhabited

structure Func where
  type : Nat
  locals : List ValType
  body : Instrs
  deriving DecidableEq, Inhabited

structure Global where
  type : ValType
  mutable : Bool
  init : Instrs
  deriving DecidableEq, Inhabited

structure Export where
  name : List Nat
  kind : Nat    -- 0 func, 1 table, 2 mem, 3 global
  idx : Nat
  deriving DecidableEq, Repr, Inhabited

inductive SegMode
  | active (idx : Nat) (offset : Instrs)
  | passive
  | declarative
  deriving DecidableEq, Inhabited

structure Elem where
  mode : SegMode
  funcs : List (Option Nat)
  /-- the type of the elements; validation needs it, execution does not -/
  ty : ValType
  deriving DecidableEq, Inhabited

structure Data where
  mode : SegMode
  bytes : List Nat
  deriving DecidableEq, Inhabited

structure Table where
  ref : ValType
  lim : Limits
  deriving DecidableEq, Repr, Inhabited

structure Module where
  types : List FuncType
  imports : List Import
  funcs : List Func
  tables : List Table
  mems : List Limits
  globals : List Global
  exports : List Export
  start : Option Nat
  elems : List Elem
  datas : List Data
  dataCount : Option Nat
  deriving DecidableEq, Inhabited

namespace Module

def importedFuncTypes (m : Module) : List Nat :=
  m.imports.filterMap fun i => match i.desc with | .func t => some t | _ => none

def importedGlobalTypes (m : Module) : List ValType :=
  m.imports.filterMap fun i => match i.desc with | .global t _ => some t | _ => none

def nImportedFuncs (m : Module) : Nat := m.importedFuncTypes.length

/-- Value types of the whole global index space (imports first). -/
def globalTypes (m : Module) : List ValType :=
  m.importedGlobalTypes ++ m.globals.map (·.type)

/-- Type of function `f` in the function index space (imports first). -/
def funcType (m : Module) (f : Nat) : Option FuncType :=
  match m.importedFuncTypes[f]? with
  | some t => m.types[t]?
  | none =>
    match m.funcs[f - m.nImportedFuncs]? with
    | some fn => m.types[fn.type]?
    | none => none

/-- Element type of table `t` in the table index space (imports first). -/
def tableType (m : Module) (t : Nat) : Option ValType :=
  (m.imports.filterMap (fun i => match i.desc with | .table r _ => some r | _ => none) ++ m.tables.map (·.ref))[t]?

def blockParams (m : Module) : BlockType → Nat
  | .empty => 0
  | .val _ => 0
  | .idx i => match m.types[i]? with | some ft => ft.params.length | none => 0

def blockResults (m : Module) : BlockType → Nat
  | .empty => 0
  | .val _ => 1
  | .idx i => match m.types[i]? with | some ft => ft.results.length | none => 0

end Module

end Wasm2Lean
