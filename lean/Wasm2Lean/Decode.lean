/-
  Wasm2Lean.Decode — WebAssembly binary format decoder.

  Written so that the Lean kernel can evaluate it: bytes are `List Nat`, every
  recursion is structural (on fuel or on a count), no strings.  The certificate
  `decode bytes = some module` is then checked by `kernel_rfl`.
-/
import Wasm2Lean.Basic
namespace Wasm2Lean
namespace Decode

abbrev P (α : Type) := Option (α × List Nat)

/-- unsigned LEB128, at most `fuel` bytes -/
def uLEB : Nat → List Nat → P Nat
  | 0, _ => none
  | _, [] => none
  | f+1, b :: bs =>
    if b < 128 then some (b, bs)
    else match uLEB f bs with
      | some (v, r) => some ((b - 128) + 128 * v, r)
      | none => none

/-- signed LEB128, at most `fuel` bytes -/
def sLEB : Nat → List Nat → P Int
  | 0, _ => none
  | _, [] => none
  | f+1, b :: bs =>
    if b < 64 then some (Int.ofNat b, bs)
    else if b < 128 then some (Int.ofNat b - 128, bs)
    else match sLEB f bs with
      | some (v, r) => some (Int.ofNat (b - 128) + 128 * v, r)
      | none => none

def u32 (bs : List Nat) : P Nat := uLEB 5 bs

def byte : List Nat → P Nat
  | [] => none
  | b :: bs => some (b, bs)

/-- `n` items parsed by `p` -/
def vecN {α : Type} (p : List Nat → P α) : Nat → List Nat → P (List α)
  | 0, bs => some ([], bs)
  | n+1, bs =>
    match p bs with
    | some (a, r) =>
      (match vecN p n r with
       | some (as, r') => some (a :: as, r')
       | none => none)
    | none => none

def vec {α : Type} (p : List Nat → P α) (bs : List Nat) : P (List α) :=
  match u32 bs with
  | some (n, r) => vecN p n r
  | none => none

def takeN : Nat → List Nat → P (List Nat)
  | 0, bs => some ([], bs)
  | _+1, [] => none
  | n+1, b :: bs =>
    match takeN n bs with
    | some (as, r) => some (b :: as, r)
    | none => none

def dropN : Nat → List Nat → Option (List Nat)
  | 0, bs => some bs
  | _+1, [] => none
  | n+1, _ :: bs => dropN n bs

def bytesVec (bs : List Nat) : P (List Nat) :=
  match u32 bs with
  | some (n, r) => takeN n r
  | none => none

def valTypeOf (b : Nat) : Option ValType :=
  if b = 0x7F then some .i32 else if b = 0x7E then some .i64
  else if b = 0x7D then some .f32 else if b = 0x7C then some .f64
  else if b = 0x7B then some .v128 else if b = 0x70 then some .funcref
  else if b = 0x6F then some .externref else none

def valType : List Nat → P ValType
  | [] => none
  | b :: bs => match valTypeOf b with | some t => some (t, bs) | none => none

def blockType : List Nat → P BlockType
  | [] => none
  | b :: bs =>
    if b = 0x40 then some (.empty, bs)
    else match valTypeOf b with
      | some t => some (.val t, bs)
      | none =>
        match sLEB 5 (b :: bs) with
        | some (v, r) => if 0 ≤ v then some (.idx v.toNat, r) else none
        | none => none

/-- little-endian fixed-width integer of `n` bytes -/
def leN : Nat → List Nat → P Nat
  | 0, bs => some (0, bs)
  | _+1, [] => none
  | n+1, b :: bs =>
    match leN n bs with
    | some (v, r) => some (b + 256 * v, r)
    | none => none

def relOps : List IRelOp := [.eq, .ne, .ltS, .ltU, .gtS, .gtU, .leS, .leU, .geS, .geU]
def binOps : List IBinOp :=
  [.add, .sub, .mul, .divS, .divU, .remS, .remU, .and, .or, .xor, .shl, .shrS, .shrU, .rotl, .rotr]
def unOps : List IUnOp := [.clz, .ctz, .popcnt]
def loadOps : List LoadOp :=
  [.i32, .i64, .f32, .f64, .i32_8s, .i32_8u, .i32_16s, .i32_16u,
   .i64_8s, .i64_8u, .i64_16s, .i64_16u, .i64_32s, .i64_32u]
def storeOps : List StoreOp := [.i32, .i64, .f32, .f64, .i32_8, .i32_16, .i64_8, .i64_16, .i64_32]
def cvtOps : List CvtOp := [.i32ReinterpretF32, .i64ReinterpretF64, .f32ReinterpretI32, .f64ReinterpretI64]

def idx1 (mk : Nat → Instr) (bs : List Nat) : P Instr :=
  match u32 bs with | some (x, r) => some (mk x, r) | none => none

def memarg (mk : Nat → Nat → Instr) (bs : List Nat) : P Instr :=
  match u32 bs with
  | some (a, r) => (match u32 r with | some (o, r') => some (mk a o, r') | none => none)
  | none => none

def lookup {α : Type} (l : List α) (i : Nat) (mk : α → Instr) (bs : List Nat) : P Instr :=
  match l[i]? with | some x => some (mk x, bs) | none => none

/-- 0xFC-prefixed instructions -/
def decFC (bs : List Nat) : P Instr :=
  match u32 bs with
  | none => none
  | some (sub, r) =>
    if sub < 8 then some (.other 0xFC sub [], r)
    else if sub = 8 then
      (match u32 r with
       | some (d, 0 :: r') => some (.other 0xFC 8 [d], r')
       | _ => none)
    else if sub = 9 then idx1 (fun d => .other 0xFC 9 [d]) r
    else if sub = 10 then (match r with | 0 :: 0 :: r' => some (.memoryCopy, r') | _ => none)
    else if sub = 11 then (match r with | 0 :: r' => some (.memoryFill, r') | _ => none)
    else if sub = 12 ∨ sub = 14 then
      (match u32 r with
       | some (a, r1) => (match u32 r1 with
          | some (b, r2) => some (.other 0xFC sub [a, b], r2) | none => none)
       | none => none)
    else if sub = 13 ∨ sub = 15 ∨ sub = 16 ∨ sub = 17 then idx1 (fun a => .other 0xFC sub [a]) r
    else none

/-- every instruction except the structured ones (block/loop/if/else/end) -/
def decPlain (op : Nat) (bs : List Nat) : P Instr :=
  if op < 0x20 then
    if op = 0x00 then some (.unreachable, bs)
    else if op = 0x01 then some (.nop, bs)
    else if op = 0x0C then idx1 .br bs
    else if op = 0x0D then idx1 .brIf bs
    else if op = 0x0E then
      (match vec u32 bs with
       | some (ls, r) => (match u32 r with | some (d, r') => some (.brTable ls d, r') | none => none)
       | none => none)
    else if op = 0x0F then some (.ret, bs)
    else if op = 0x10 then idx1 .call bs
    else if op = 0x11 then
      (match u32 bs with
       | some (t, r) => (match u32 r with | some (tb, r') => some (.callIndirect t tb, r') | none => none)
       | none => none)
    else if op = 0x1A then some (.drop, bs)
    else if op = 0x1B then some (.select, bs)
    else if op = 0x1C then
      (match vec valType bs with | some (_, r) => some (.select, r) | none => none)
    else none
  else if op < 0x28 then
    if op = 0x20 then idx1 .localGet bs
    else if op = 0x21 then idx1 .localSet bs
    else if op = 0x22 then idx1 .localTee bs
    else if op = 0x23 then idx1 .globalGet bs
    else if op = 0x24 then idx1 .globalSet bs
    else if op = 0x25 ∨ op = 0x26 then idx1 (fun t => .other op 0 [t]) bs
    else none
  else if op < 0x36 then
    (match loadOps[op - 0x28]? with | some l => memarg (.load l) bs | none => none)
  else if op < 0x3F then
    (match storeOps[op - 0x36]? with | some s => memarg (.store s) bs | none => none)
  else if op < 0x45 then
    if op = 0x3F then (match bs with | 0 :: r => some (.memorySize, r) | _ => none)
    else if op = 0x40 then (match bs with | 0 :: r => some (.memoryGrow, r) | _ => none)
    else if op = 0x41 then
      (match sLEB 5 bs with | some (v, r) => some (.i32Const (BitVec.ofInt 32 v), r) | none => none)
    else if op = 0x42 then
      (match sLEB 10 bs with | some (v, r) => some (.i64Const (BitVec.ofInt 64 v), r) | none => none)
    else if op = 0x43 then
      (match leN 4 bs with | some (v, r) => some (.f32Const (BitVec.ofNat 32 v), r) | none => none)
    else
      (match leN 8 bs with | some (v, r) => some (.f64Const (BitVec.ofNat 64 v), r) | none => none)
  else if op = 0x45 then some (.ieqz .w32, bs)
  else if op < 0x50 then lookup relOps (op - 0x46) (.irelop .w32) bs
  else if op = 0x50 then some (.ieqz .w64, bs)
  else if op < 0x5B then lookup relOps (op - 0x51) (.irelop .w64) bs
  else if op < 0x67 then some (.fnum op, bs)
  else if op < 0x6A then lookup unOps (op - 0x67) (.iunop .w32) bs
  else if op < 0x79 then lookup binOps (op - 0x6A) (.ibinop .w32) bs
  else if op < 0x7C then lookup unOps (op - 0x79) (.iunop .w64) bs
  else if op < 0x8B then lookup binOps (op - 0x7C) (.ibinop .w64) bs
  else if op < 0xA7 then some (.fnum op, bs)
  else if op = 0xA7 then some (.cvt .wrapI64, bs)
  else if op < 0xAC then some (.fnum op, bs)
  else if op = 0xAC then some (.cvt .extendI32S, bs)
  else if op = 0xAD then some (.cvt .extendI32U, bs)
  else if op < 0xBC then some (.fnum op, bs)
  else if op < 0xC0 then lookup cvtOps (op - 0xBC) .cvt bs
  else if op = 0xC0 then some (.iunop .w32 .ext8s, bs)
  else if op = 0xC1 then some (.iunop .w32 .ext16s, bs)
  else if op = 0xC2 then some (.iunop .w64 .ext8s, bs)
  else if op = 0xC3 then some (.iunop .w64 .ext16s, bs)
  else if op = 0xC4 then some (.iunop .w64 .ext32s, bs)
  else if op = 0xD0 then (match bs with | t :: r => some (.other 0xD0 0 [t], r) | [] => none)
  else if op = 0xD1 then some (.other 0xD1 0 [], bs)
  else if op = 0xD2 then idx1 (fun x => .other 0xD2 0 [x]) bs
  else if op = 0xFC then decFC bs
  else none

/-- Instruction sequence up to and including its terminator (`end` 0x0B or
    `else` 0x05); returns the sequence, the terminator and the remaining bytes. -/
def instrs : Nat → List Nat → Option (Instrs × Nat × List Nat)
  | 0, _ => none
  | _, [] => none
  | f+1, op :: bs =>
    if op = 0x0B then some (.nil, 0x0B, bs)
    else if op = 0x05 then some (.nil, 0x05, bs)
    else if op = 0x02 ∨ op = 0x03 then
      match blockType bs with
      | none => none
      | some (bt, r) =>
        match instrs f r with
        | some (body, t, r2) =>
          if t = 0x0B then
            match instrs f r2 with
            | some (rest, t', r3) =>
              some (.cons (if op = 0x02 then .block bt body else .loop bt body) rest, t', r3)
            | none => none
          else none
        | none => none
    else if op = 0x04 then
      match blockType bs with
      | none => none
      | some (bt, r) =>
        match instrs f r with
        | some (thn, t, r2) =>
          if t = 0x05 then
            match instrs f r2 with
            | some (els, t2, r3) =>
              if t2 = 0x0B then
                match instrs f r3 with
                | some (rest, t', r4) => some (.cons (.ite bt thn els) rest, t', r4)
                | none => none
              else none
            | none => none
          else
            match instrs f r2 with
            | some (rest, t', r3) => some (.cons (.ite bt thn .nil) rest, t', r3)
            | none => none
        | none => none
    else
      match decPlain op bs with
      | some (i, r) =>
        (match instrs f r with
         | some (rest, t, r2) => some (.cons i rest, t, r2)
         | none => none)
      | none => none

/-- an expression: instructions terminated by `end` -/
def expr (bs : List Nat) : P Instrs :=
  match instrs (bs.length + 1) bs with
  | some (is, t, r) => if t = 0x0B then some (is, r) else none
  | none => none

def limits : List Nat → P Limits
  | 0 :: bs => (match u32 bs with | some (n, r) => some (⟨n, none⟩, r) | none => none)
  | 1 :: bs =>
    (match u32 bs with
     | some (n, r) => (match u32 r with | some (m, r') => some (⟨n, some m⟩, r') | none => none)
     | none => none)
  | _ => none

def funcType : List Nat → P FuncType
  | 0x60 :: bs =>
    (match vec valType bs with
     | some (ps, r) => (match vec valType r with | some (rs, r') => some (⟨ps, rs⟩, r') | none => none)
     | none => none)
  | _ => none

def importDesc : List Nat → P ImportDesc
  | 0 :: bs => (match u32 bs with | some (t, r) => some (.func t, r) | none => none)
  | 1 :: bs =>
    (match valType bs with
     | some (rt, r) => (match limits r with | some (l, r') => some (.table rt l, r') | none => none)
     | none => none)
  | 2 :: bs => (match limits bs with | some (l, r) => some (.mem l, r) | none => none)
  | 3 :: bs =>
    (match valType bs with
     | some (t, m :: r) => some (.global t (m = 1), r)
     | _ => none)
  | _ => none

def «import» (bs : List Nat) : P Import :=
  match bytesVec bs with
  | some (mn, r) =>
    (match bytesVec r with
     | some (nm, r1) => (match importDesc r1 with | some (d, r2) => some (⟨mn, nm, d⟩, r2) | none => none)
     | none => none)
  | none => none

def table (bs : List Nat) : P Table :=
  match valType bs with
  | some (rt, r) => (match limits r with | some (l, r') => some (⟨rt, l⟩, r') | none => none)
  | none => none

def global (bs : List Nat) : P Global :=
  match valType bs with
  | some (t, m :: r) => (match expr r with | some (e, r') => some (⟨t, m = 1, e⟩, r') | none => none)
  | _ => none

def «export» (bs : List Nat) : P Export :=
  match bytesVec bs with
  | some (nm, k :: r) => (match u32 r with | some (i, r') => some (⟨nm, k, i⟩, r') | none => none)
  | _ => none

def funcIdxOpt (bs : List Nat) : P (Option Nat) :=
  match u32 bs with | some (x, r) => some (some x, r) | none => none

/-- element given as a constant expression: `ref.func x` or `ref.null t` -/
def elemExpr (bs : List Nat) : P (Option Nat) :=
  match expr bs with
  | some (.cons (.other 0xD2 0 [x]) .nil, r) => some (some x, r)
  | some (.cons (.other 0xD0 0 [_]) .nil, r) => some (none, r)
  | _ => none

def elem (bs : List Nat) : P Elem :=
  match u32 bs with
  | none => none
  | some (flag, r) =>
    if flag = 0 then
      (match expr r with
       | some (off, r1) => (match vec funcIdxOpt r1 with
          | some (fs, r2) => some (⟨.active 0 off, fs⟩, r2) | none => none)
       | none => none)
    else if flag = 1 ∨ flag = 3 then
      (match r with
       | _ :: r1 => (match vec funcIdxOpt r1 with
          | some (fs, r2) => some (⟨if flag = 1 then .passive else .declarative, fs⟩, r2) | none => none)
       | [] => none)
    else if flag = 2 then
      (match u32 r with
       | some (t, r0) => (match expr r0 with
          | some (off, _ :: r1) => (match vec funcIdxOpt r1 with
              | some (fs, r2) => some (⟨.active t off, fs⟩, r2) | none => none)
          | _ => none)
       | none => none)
    else if flag = 4 then
      (match expr r with
       | some (off, r1) => (match vec elemExpr r1 with
          | some (fs, r2) => some (⟨.active 0 off, fs⟩, r2) | none => none)
       | none => none)
    else if flag = 5 ∨ flag = 7 then
      (match r with
       | _ :: r1 => (match vec elemExpr r1 with
          | some (fs, r2) => some (⟨if flag = 5 then .passive else .declarative, fs⟩, r2) | none => none)
       | [] => none)
    else if flag = 6 then
      (match u32 r with
       | some (t, r0) => (match expr r0 with
          | some (off, _ :: r1) => (match vec elemExpr r1 with
              | some (fs, r2) => some (⟨.active t off, fs⟩, r2) | none => none)
          | _ => none)
       | none => none)
    else none

def data (bs : List Nat) : P Data :=
  match u32 bs with
  | none => none
  | some (flag, r) =>
    if flag = 0 then
      (match expr r with
       | some (off, r1) => (match bytesVec r1 with
          | some (b, r2) => some (⟨.active 0 off, b⟩, r2) | none => none)
       | none => none)
    else if flag = 1 then
      (match bytesVec r with | some (b, r2) => some (⟨.passive, b⟩, r2) | none => none)
    else if flag = 2 then
      (match u32 r with
       | some (mi, r0) => (match expr r0 with
          | some (off, r1) => (match bytesVec r1 with
              | some (b, r2) => some (⟨.active mi off, b⟩, r2) | none => none)
          | none => none)
       | none => none)
    else none

def localDecl (bs : List Nat) : P (List ValType) :=
  match u32 bs with
  | some (n, r) => (match valType r with | some (t, r') => some (List.replicate n t, r') | none => none)
  | none => none

/-- one code-section entry: (locals, body) -/
def code (bs : List Nat) : P (List ValType × Instrs) :=
  match u32 bs with
  | none => none
  | some (size, r) =>
    match takeN size r with
    | none => none
    | some (body, rest) =>
      match vec localDecl body with
      | none => none
      | some (ls, r1) =>
        match expr r1 with
        | some (is, []) => some ((ls.flatten, is), rest)
        | _ => none

structure Raw where
  types : List FuncType := []
  imports : List Import := []
  funcTys : List Nat := []
  tables : List Table := []
  mems : List Limits := []
  globals : List Global := []
  exports : List Export := []
  start : Option Nat := none
  elems : List Elem := []
  datas : List Data := []
  dataCount : Option Nat := none
  codes : List (List ValType × Instrs) := []

/-- a section body parsed by `p` must be consumed entirely -/
def whole {α : Type} (p : List Nat → P α) (body : List Nat) : Option α :=
  match p body with
  | some (a, []) => some a
  | _ => none

def sectionBody (id : Nat) (body : List Nat) (raw : Raw) : Option Raw :=
  if id = 0 then some raw
  else if id = 1 then (whole (vec funcType) body).map fun x => { raw with types := x }
  else if id = 2 then (whole (vec «import») body).map fun x => { raw with imports := x }
  else if id = 3 then (whole (vec u32) body).map fun x => { raw with funcTys := x }
  else if id = 4 then (whole (vec table) body).map fun x => { raw with tables := x }
  else if id = 5 then (whole (vec limits) body).map fun x => { raw with mems := x }
  else if id = 6 then (whole (vec global) body).map fun x => { raw with globals := x }
  else if id = 7 then (whole (vec «export») body).map fun x => { raw with exports := x }
  else if id = 8 then (whole u32 body).map fun x => { raw with start := some x }
  else if id = 9 then (whole (vec elem) body).map fun x => { raw with elems := x }
  else if id = 10 then (whole (vec code) body).map fun x => { raw with codes := x }
  else if id = 11 then (whole (vec data) body).map fun x => { raw with datas := x }
  else if id = 12 then (whole u32 body).map fun x => { raw with dataCount := some x }
  else none

def sections : Nat → List Nat → Raw → Option Raw
  | 0, _, _ => none
  | _, [], raw => some raw
  | f+1, id :: bs, raw =>
    match u32 bs with
    | none => none
    | some (size, r) =>
      if id = 0 then
        -- custom section: skipped without being materialised
        match dropN size r with
        | some rest => sections f rest raw
        | none => none
      else
      match takeN size r with
      | none => none
      | some (body, rest) =>
        match sectionBody id body raw with
        | some raw' => sections f rest raw'
        | none => none

def zipFuncs : List Nat → List (List ValType × Instrs) → Option (List Func)
  | [], [] => some []
  | t :: ts, (ls, b) :: cs =>
    (match zipFuncs ts cs with | some fs => some (⟨t, ls, b⟩ :: fs) | none => none)
  | _, _ => none

end Decode

/-- Decode a WebAssembly binary module. -/
def decode (bs : List Nat) : Option Module :=
  match bs with
  | 0x00 :: 0x61 :: 0x73 :: 0x6D :: 0x01 :: 0x00 :: 0x00 :: 0x00 :: rest =>
    match Decode.sections 1000000 rest {} with
    | none => none
    | some raw =>
      match Decode.zipFuncs raw.funcTys raw.codes with
      | none => none
      | some fs =>
        some { types := raw.types, imports := raw.imports, funcs := fs, tables := raw.tables,
               mems := raw.mems, globals := raw.globals, exports := raw.exports,
               start := raw.start, elems := raw.elems, datas := raw.datas,
               dataCount := raw.dataCount }
  | _ => none

end Wasm2Lean
