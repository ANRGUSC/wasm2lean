/-
  Wasm2Lean.Validate — the validation rules of WebAssembly, as a decision procedure on the
  decoded module (the algorithm of the appendix of the specification, recursive on the
  structured syntax instead of on a stack of control frames).

  `validate m = .ok ()` says that `m` is a valid module; `.error (.invalid why)` that it is
  not; `.error (.unknown why)` that the module uses something these rules do not cover (GC
  types, exceptions, several memories, …) or that the syntax tree does not keep enough of the
  binary to decide.  The semantics does not depend on this file: the interpreter
  tests operand types as it runs and answers `invalid` for code that is ill typed.
-/
import Wasm2Lean.Basic
import Wasm2Lean.Float
import Wasm2Lean.Simd
namespace Wasm2Lean
namespace Validate

inductive Err
  | invalid (why : String)
  | unknown (why : String)
  deriving Repr, DecidableEq

abbrev V := Except Err
def bad {α : Type} (why : String) : V α := .error (.invalid why)
def unk {α : Type} (why : String) : V α := .error (.unknown why)
def need (b : Bool) (why : String) : V Unit := if b then .ok () else bad why

/-- `f` accepts every element -/
def each {α : Type} (f : α → V Unit) : List α → V Unit
  | [] => .ok ()
  | x :: r => do f x; each f r

def isRef : ValType → Bool
  | .funcref | .externref => true
  | _ => false

/-- an operand type; `none` is the bottom type of unreachable code -/
abbrev Opd := Option ValType

/-- the operand stack of the innermost block (head = top); below the bottom of unreachable
    code there is an operand of every type -/
structure St where
  stack : List Opd
  unreachable : Bool

def push (ts : List ValType) (s : St) : St := { s with stack := ts.reverse.map some ++ s.stack }

def popAny (s : St) : V (Opd × St) :=
  match s.stack with
  | t :: r => .ok (t, { s with stack := r })
  | [] => if s.unreachable then .ok (none, s) else bad "type mismatch: operand stack is empty"

def pop (t : ValType) (s : St) : V St := do
  let (t', s') ← popAny s
  match t' with
  | none => .ok s'
  | some u => if u = t then .ok s' else bad s!"type mismatch: expected {repr t}, found {repr u}"

/-- pops the operands `ts`, last one first -/
def popAll : List ValType → St → V St
  | [], s => .ok s
  | t :: ts, s => do pop t (← popAll' ts s)
where popAll' : List ValType → St → V St
  | [], s => .ok s
  | t :: ts, s => do pop t (← popAll' ts s)

/-- `ts → rs` on the stack -/
def sig (ts rs : List ValType) (s : St) : V St := do return push rs (← popAll ts s)

/-- everything after an unconditional transfer is unreachable -/
def stop (_ : St) : St := ⟨[], true⟩

/-- what the rules know about the module -/
structure Ctx where
  types : List FuncType
  /-- types of the function index space; `none` for a bad type index (reported elsewhere) -/
  funcs : Array (Option FuncType)
  tables : List ValType
  mems : Nat
  globals : Array (ValType × Bool)
  /-- element types of the element segments -/
  elems : List ValType
  dataCount : Option Nat
  /-- functions that `ref.func` may name -/
  refs : List Nat
  locals : Array ValType := #[]
  results : List ValType := []

def Ctx.block (c : Ctx) : BlockType → V (List ValType × List ValType)
  | .empty => .ok ([], [])
  | .val t => .ok ([], [t])
  | .idx i => match c.types[i]? with | some ft => .ok (ft.params, ft.results) | none => bad s!"unknown type {i}"

def Ctx.mem (c : Ctx) (align bytes : Nat) : V Unit := do
  need (0 < c.mems) "unknown memory 0"
  need (2 ^ align ≤ bytes) "alignment must not be larger than natural"

def label (ls : List (List ValType)) (l : Nat) : V (List ValType) :=
  match ls[l]? with | some t => .ok t | none => bad s!"unknown label {l}"

def width : Width → ValType | .w32 => .i32 | .w64 => .i64
def fwidth : Width → ValType | .w32 => .f32 | .w64 => .f64

def loadTy : LoadOp → ValType × Nat
  | .i32 => (.i32, 4) | .i64 => (.i64, 8) | .f32 => (.f32, 4) | .f64 => (.f64, 8)
  | .i32_8s | .i32_8u => (.i32, 1) | .i32_16s | .i32_16u => (.i32, 2)
  | .i64_8s | .i64_8u => (.i64, 1) | .i64_16s | .i64_16u => (.i64, 2) | .i64_32s | .i64_32u => (.i64, 4)
def storeTy : StoreOp → ValType × Nat
  | .i32 => (.i32, 4) | .i64 => (.i64, 8) | .f32 => (.f32, 4) | .f64 => (.f64, 8)
  | .i32_8 => (.i32, 1) | .i32_16 => (.i32, 2) | .i64_8 => (.i64, 1) | .i64_16 => (.i64, 2) | .i64_32 => (.i64, 4)
def cvtTy : CvtOp → ValType × ValType
  | .wrapI64 => (.i64, .i32) | .extendI32S | .extendI32U => (.i32, .i64)
  | .i32ReinterpretF32 => (.f32, .i32) | .i64ReinterpretF64 => (.f64, .i64)
  | .f32ReinterpretI32 => (.i32, .f32) | .f64ReinterpretI64 => (.i64, .f64)
def fopTy : FOp → List ValType × ValType
  | .rel w _ => ([fwidth w, fwidth w], .i32)
  | .un w _ => ([fwidth w], fwidth w)
  | .bin w _ => ([fwidth w, fwidth w], fwidth w)
  | .trunc d s _ | .truncSat d s _ => ([fwidth s], width d)
  | .convert d s _ => ([width s], fwidth d)
  | .demote => ([.f64], .f32)
  | .promote => ([.f32], .f64)
def laneTy : VLane → ValType
  | .i8x16 | .i16x8 | .i32x4 => .i32 | .i64x2 => .i64 | .f32x4 => .f32 | .f64x2 => .f64
/-- operands, results and (for memory instructions) the bytes accessed -/
def vopTy : VOp → List ValType × List ValType × Option Nat
  | .const _ => ([], [.v128], none)
  | .splat l => ([laneTy l], [.v128], none)
  | .extract l _ _ => ([.v128], [laneTy l], none)
  | .replace l _ => ([.v128, laneTy l], [.v128], none)
  | .un _ => ([.v128], [.v128], none)
  | .bin _ => ([.v128, .v128], [.v128], none)
  | .bitselect => ([.v128, .v128, .v128], [.v128], none)
  | .shift _ => ([.v128, .i32], [.v128], none)
  | .test _ => ([.v128], [.i32], none)
  | .load .full _ => ([.i32], [.v128], some 16)
  | .load (.extend _ _) _ => ([.i32], [.v128], some 8)
  | .load (.splat s) _ => ([.i32], [.v128], some (s.bits / 8))
  | .load (.zero w) _ => ([.i32], [.v128], some (match w with | .w32 => 4 | .w64 => 8))
  | .loadLane s _ _ => ([.i32, .v128], [.v128], some (s.bits / 8))
  | .store _ => ([.i32, .v128], [], some 16)
  | .storeLane s _ _ => ([.i32, .v128], [], some (s.bits / 8))

def refType : Nat → V ValType
  | 0x70 => .ok .funcref
  | 0x6F => .ok .externref
  | _ => unk "reference type"

def Ctx.elem (c : Ctx) (i : Nat) : V ValType :=
  match c.elems[i]? with | some t => .ok t | none => bad s!"unknown elem segment {i}"

def Ctx.table (c : Ctx) (i : Nat) : V ValType :=
  match c.tables[i]? with | some t => .ok t | none => bad s!"unknown table {i}"

def tail (c : Ctx) (ft : FuncType) (s : St) : V St := do
  need (ft.results = c.results) "type mismatch: tail call to a function with other results"
  let _ ← popAll ft.params s
  return stop s

/-- the instructions the AST keeps as `other` -/
def other (c : Ctx) (opc sub : Nat) (imms : List Nat) (s : St) : V St :=
  match FOp.ofOther opc sub imms with
  | some o => sig (fopTy o).1 [(fopTy o).2] s
  | none =>
  match VOp.ofOther opc sub imms with
  | some o => do
    let (ps, rs, b) := vopTy o
    match b with
    | some n => c.mem (imms.headD 0) n
    | none => pure ()
    sig ps rs s
  | none =>
  match opc, sub, imms with
  | 0xFD, sub, _ => if sub < 256 then bad "invalid lane index" else unk "relaxed SIMD"
  | 0x25, _, [t] => do sig [.i32] [← c.table t] s
  | 0x26, _, [t] => do sig [.i32, ← c.table t] [] s
  | 0xFC, 8, [d] => do
    need (0 < c.mems) "unknown memory 0"
    match c.dataCount with
    | some n => need (d < n) s!"unknown data segment {d}"
    | none => bad "data count section required"
    sig [.i32, .i32, .i32] [] s
  | 0xFC, 9, [d] => do
    match c.dataCount with
    | some n => need (d < n) s!"unknown data segment {d}"
    | none => bad "data count section required"
    return s
  | 0xFC, 12, [e, t] => do
    need ((← c.table t) = (← c.elem e)) "type mismatch: table.init from a segment of another type"
    sig [.i32, .i32, .i32] [] s
  | 0xFC, 13, [e] => do let _ ← c.elem e; return s
  | 0xFC, 14, [a, b] => do
    need ((← c.table a) = (← c.table b)) "type mismatch: tables of different types"
    sig [.i32, .i32, .i32] [] s
  | 0xFC, 15, [t] => do sig [← c.table t, .i32] [.i32] s
  | 0xFC, 16, [t] => do let _ ← c.table t; sig [] [.i32] s
  | 0xFC, 17, [t] => do sig [.i32, ← c.table t, .i32] [] s
  | 0xD0, _, [t] => do return push [← refType t] s
  | 0xD1, _, [] => do
    let (t, s') ← popAny s
    match t with
    | some u => need (isRef u) "type mismatch: ref.is_null on a number"
    | none => pure ()
    return push [.i32] s'
  | 0xD2, _, [f] => do
    need (f < c.funcs.size) s!"unknown function {f}"
    need (c.refs.contains f) "undeclared function reference"
    return push [.funcref] s
  -- tail calls: no semantics here, but the rule is the one of `call` followed by `return`
  | 0x12, _, [f] => do
    match c.funcs[f]? with
    | some (some ft) => tail c ft s
    | some none => bad "unknown type"
    | none => bad s!"unknown function {f}"
  | 0x13, _, [ty, tb] => do
    need ((← c.table tb) = .funcref) "type mismatch: call_indirect through a table of external references"
    match c.types[ty]? with
    | some ft => tail c ft (← pop .i32 s)
    | none => bad s!"unknown type {ty}"
  | _, _, _ => unk s!"instruction {opc}/{sub}"

/-- `select` without annotation: two operands of the same type, not references -/
def select (s : St) : V St := do
  let s ← pop .i32 s
  let (a, s) ← popAny s
  let (b, s) ← popAny s
  match a, b with
  | some x, some y =>
    if x ≠ y then bad "type mismatch: operands of select"
    else if isRef x then bad "type mismatch: select without type on references" else return { s with stack := some x :: s.stack }
  | some x, none | none, some x =>
    if isRef x then bad "type mismatch: select without type on references" else return { s with stack := some x :: s.stack }
  | none, none => return { s with stack := none :: s.stack }

/-- `br_table`: every target takes the operands on the stack, and as many as the default -/
def brTable (ls : List (List ValType)) (targets : List Nat) (d : Nat) (s : St) : V St := do
  let s ← pop .i32 s
  let td ← label ls d
  each (fun l => do
    let t ← label ls l
    need (t.length = td.length) "type mismatch: targets of br_table with different arities"
    let _ ← popAll t s) targets
  let _ ← popAll td s
  return stop s

mutual
  def instrs (c : Ctx) (ls : List (List ValType)) : Instrs → St → V St
    | .nil, s => .ok s
    | .cons i is, s => do instrs c ls is (← instr c ls i s)

  def instr (c : Ctx) (ls : List (List ValType)) : Instr → St → V St
    | .unreachable, s => .ok (stop s)
    | .nop, s => .ok s
    | .block bt body, s => do
      let (ps, rs) ← c.block bt
      let s ← popAll ps s
      let e ← popAll rs (← instrs c (rs :: ls) body (push ps ⟨[], false⟩))
      need e.stack.isEmpty "type mismatch: operands left at the end of a block"
      return push rs s
    | .loop bt body, s => do
      let (ps, rs) ← c.block bt
      let s ← popAll ps s
      let e ← popAll rs (← instrs c (ps :: ls) body (push ps ⟨[], false⟩))
      need e.stack.isEmpty "type mismatch: operands left at the end of a loop"
      return push rs s
    | .ite bt thn els, s => do
      let (ps, rs) ← c.block bt
      let s ← popAll ps (← pop .i32 s)
      let e ← popAll rs (← instrs c (rs :: ls) thn (push ps ⟨[], false⟩))
      need e.stack.isEmpty "type mismatch: operands left at the end of a branch"
      let e ← popAll rs (← instrs c (rs :: ls) els (push ps ⟨[], false⟩))
      need e.stack.isEmpty "type mismatch: operands left at the end of a branch"
      return push rs s
    | .br l, s => do let _ ← popAll (← label ls l) s; return stop s
    | .brIf l, s => do
      let t ← label ls l
      sig t t (← pop .i32 s)
    | .brTable ts d, s => brTable ls ts d s
    | .ret, s => do let _ ← popAll c.results s; return stop s
    | .call f, s =>
      match c.funcs[f]? with
      | some (some ft) => sig ft.params ft.results s
      | some none => bad "unknown type"
      | none => bad s!"unknown function {f}"
    | .callIndirect ty tb, s => do
      need ((← c.table tb) = .funcref) "type mismatch: call_indirect through a table of external references"
      match c.types[ty]? with
      | some ft => sig ft.params ft.results (← pop .i32 s)
      | none => bad s!"unknown type {ty}"
    | .drop, s => do return (← popAny s).2
    | .select none, s => select s
    | .select (some t), s => sig [t, t, .i32] [t] s
    | .localGet i, s => match c.locals[i]? with | some t => .ok (push [t] s) | none => bad s!"unknown local {i}"
    | .localSet i, s => match c.locals[i]? with | some t => pop t s | none => bad s!"unknown local {i}"
    | .localTee i, s => match c.locals[i]? with | some t => sig [t] [t] s | none => bad s!"unknown local {i}"
    | .globalGet i, s => match c.globals[i]? with | some (t, _) => .ok (push [t] s) | none => bad s!"unknown global {i}"
    | .globalSet i, s =>
      match c.globals[i]? with
      | some (t, mu) => do need mu "immutable global"; pop t s
      | none => bad s!"unknown global {i}"
    | .load op al _, s => do c.mem al (loadTy op).2; sig [.i32] [(loadTy op).1] s
    | .store op al _, s => do c.mem al (storeTy op).2; sig [.i32, (storeTy op).1] [] s
    | .memorySize, s => do c.mem 0 1; return push [.i32] s
    | .memoryGrow, s => do c.mem 0 1; sig [.i32] [.i32] s
    | .memoryCopy, s | .memoryFill, s => do c.mem 0 1; sig [.i32, .i32, .i32] [] s
    | .i32Const _, s => .ok (push [.i32] s)
    | .i64Const _, s => .ok (push [.i64] s)
    | .f32Const _, s => .ok (push [.f32] s)
    | .f64Const _, s => .ok (push [.f64] s)
    | .iunop w _, s => sig [width w] [width w] s
    | .ibinop w _, s => sig [width w, width w] [width w] s
    | .ieqz w, s => sig [width w] [.i32] s
    | .irelop w _, s => sig [width w, width w] [.i32] s
    | .cvt op, s => sig [(cvtTy op).1] [(cvtTy op).2] s
    | .fnum op, s =>
      match FOp.ofOpcode op with
      | some o => sig (fopTy o).1 [(fopTy o).2] s
      | none => unk s!"instruction {op}"
    | .other opc sub imms, s => other c opc sub imms s
end

/-- a constant expression of type `t`; `global.get` may name an immutable global before this one -/
def constExpr (c : Ctx) (t : ValType) (is : Instrs) : V Unit := do
  ok is
  let s ← pop t (← instrs c [] is ⟨[], false⟩)
  need s.stack.isEmpty "type mismatch: constant expression leaves more than one value"
where ok : Instrs → V Unit
  | .nil => .ok ()
  | .cons i r => do
    match i with
    | .i32Const _ | .i64Const _ | .f32Const _ | .f64Const _ => pure ()
    | .ibinop _ .add | .ibinop _ .sub | .ibinop _ .mul => pure ()
    | .globalGet g =>
      match c.globals[g]? with
      | some (_, mu) => need (!mu) "constant expression required: mutable global"
      | none => bad s!"unknown global {g}"
    | .other 0xFD 12 _ | .other 0xD0 _ _ | .other 0xD2 _ _ => pure ()
    | .other opc sub _ => if opc = 0xFB then unk "constant expression with GC instructions" else bad s!"constant expression required ({opc}/{sub})"
    | _ => bad "constant expression required"
    ok r

def limits (l : Limits) (top : Nat) (what : String) : V Unit := do
  need (l.min ≤ top) s!"{what} size must be at most {top}"
  match l.max with
  | some m => do
    need (m ≤ top) s!"{what} size must be at most {top}"
    need (l.min ≤ m) "size minimum must not be greater than maximum"
  | none => pure ()

def nodup : List (List Nat) → List (List Nat) → Bool
  | [], _ => true
  | x :: xs, seen => !seen.contains x && nodup xs (x :: seen)

/-- functions named by `ref.func` outside function bodies, by element segments and by exports -/
def declared (m : Module) : List Nat :=
  let ofExpr : Instrs → List Nat := fun
    | .cons (.other 0xD2 _ [f]) .nil => [f]
    | _ => []
  m.elems.flatMap (fun e => e.funcs.filterMap id) ++ m.globals.flatMap (fun g => ofExpr g.init) ++
    m.exports.filterMap (fun e => if e.kind = 0 then some e.idx else none)

def importedTables (m : Module) : List Table :=
  m.imports.filterMap fun i => match i.desc with | .table r l => some (Table.mk r l) | _ => none

def allMems (m : Module) : List Limits :=
  (m.imports.filterMap fun i => match i.desc with | .mem l => some l | _ => none) ++ m.mems

def importedGlobals (m : Module) : List (ValType × Bool) :=
  m.imports.filterMap fun i => match i.desc with | .global t mu => some (t, mu) | _ => none

/-- the context of the module, before its own globals -/
def baseCtx (m : Module) : Ctx :=
  let types := m.types.toArray
  { types := m.types
    funcs := (m.importedFuncTypes.map (types[·]?) ++ m.funcs.map (types[·.type]?)).toArray
    tables := (importedTables m ++ m.tables).map (·.ref)
    mems := (allMems m).length
    globals := (importedGlobals m).toArray
    elems := m.elems.map (·.ty)
    dataCount := m.dataCount
    refs := declared m }

/-- the context in which the functions of the module are checked -/
def ctx (m : Module) : Ctx :=
  { baseCtx m with globals := (importedGlobals m ++ m.globals.map fun g => (g.type, g.mutable)).toArray }

/-- the initial values of globals; each sees the globals before it -/
def globals (c : Ctx) : List Global → V Unit
  | [] => .ok ()
  | g :: gs => do
    constExpr c g.type g.init
    globals { c with globals := c.globals.push (g.type, g.mutable) } gs

def elem (c : Ctx) (e : Elem) : V Unit := do
  match e.mode with
  | .active t off => do
    need ((← c.table t) = e.ty) "type mismatch: element segment of another type than its table"
    constExpr c .i32 off
  | _ => pure ()
  each (fun f => match f with
    | some f => do
      need (f < c.funcs.size) s!"unknown function {f}"
      need (e.ty = .funcref) "type mismatch: function in a segment of external references"
    | none => pure ()) e.funcs

def data (c : Ctx) (d : Data) : V Unit :=
  match d.mode with
  | .active i off => do
    need (i < c.mems) s!"unknown memory {i}"
    constExpr c .i32 off
  | _ => pure ()

/-- the context of a function body -/
def Ctx.body (c : Ctx) (ft : FuncType) (locals : List ValType) : Ctx :=
  { c with locals := (ft.params ++ locals).toArray, results := ft.results }

def func (c : Ctx) (f : Func) : V Unit :=
  match c.types[f.type]? with
  | none => bad s!"unknown type {f.type}"
  | some ft => do
    let e ← popAll ft.results (← instrs (c.body ft f.locals) [ft.results] f.body ⟨[], false⟩)
    need e.stack.isEmpty "type mismatch: operands left at the end of a function"

def start (c : Ctx) : Option Nat → V Unit
  | some f =>
    match c.funcs[f]? with
    | some (some ft) => need (ft.params.isEmpty && ft.results.isEmpty) "start function has parameters or results"
    | _ => bad s!"unknown function {f}"
  | none => .ok ()

def «export» (c : Ctx) (e : Export) : V Unit := do
  let n := match e.kind with | 0 => c.funcs.size | 1 => c.tables.length | 2 => c.mems | _ => c.globals.size
  if 3 < e.kind then unk "export kind"
  need (e.idx < n) s!"unknown export index {e.idx}"

end Validate

open Validate in
/-- the validation of a module -/
def validate (m : Module) : Except Validate.Err Unit := do
  each (fun t => need (t < m.types.length) s!"unknown type {t}") m.importedFuncTypes
  each (fun f => need (f.type < m.types.length) s!"unknown type {f.type}") m.funcs
  each (fun t => do need (isRef t.ref) "table of numbers"; limits t.lim 4294967295 "table") (importedTables m ++ m.tables)
  each (fun l => limits l 65536 "memory") (allMems m)
  if 1 < (allMems m).length then unk "several memories"
  globals (baseCtx m) m.globals
  let c := ctx m
  each (elem c) m.elems
  each (data c) m.datas
  each (func c) m.funcs
  start c m.start
  each («export» c) m.exports
  need (nodup (m.exports.map (·.name)) []) "duplicate export name"
  match m.dataCount with
  | some n => need (n = m.datas.length) "data count and data section have inconsistent lengths"
  | none => pure ()

/-- the verdict of the validator on a decoded module -/
def validity (m : Module) : String :=
  match validate m with
  | .ok () => "valid"
  | .error (.invalid why) => "invalid " ++ why
  | .error (.unknown why) => "unknown " ++ why

end Wasm2Lean
