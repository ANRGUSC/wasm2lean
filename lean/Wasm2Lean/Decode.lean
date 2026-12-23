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

/-- `u32`: at most 5 bytes, and the value must fit 32 bits (the unused bits of the last
    byte are zero) -/
def u32 (bs : List Nat) : P Nat :=
  match uLEB 5 bs with
  | some (v, r) => if v < 4294967296 then some (v, r) else none
  | none => none

/-- `s32`: at most 5 bytes, value in `[-2^31, 2^31)` (the unused bits repeat the sign) -/
def s32 (bs : List Nat) : P Int :=
  match sLEB 5 bs with
  | some (v, r) => if -2147483648 ≤ v ∧ v < 2147483648 then some (v, r) else none
  | none => none

/-- `s33` (block types): at most 5 bytes, value in `[-2^32, 2^32)` -/
def s33 (bs : List Nat) : P Int :=
  match sLEB 5 bs with
  | some (v, r) => if -4294967296 ≤ v ∧ v < 4294967296 then some (v, r) else none
  | none => none

/-- `s64`: at most 10 bytes, value in `[-2^63, 2^63)` -/
def s64 (bs : List Nat) : P Int :=
  match sLEB 10 bs with
  | some (v, r) => if -9223372036854775808 ≤ v ∧ v < 9223372036854775808 then some (v, r) else none
  | none => none

/-- number of bytes of the LEB128 number at the head of the list (at most 5 are looked at) -/
def lebSize : Nat → List Nat → Nat
  | 0, _ => 0
  | _, [] => 0
  | f+1, b :: bs => if b < 128 then 1 else lebSize f bs + 1

/-- UTF-8 validation (names must be well-formed UTF-8).  `need` continuation bytes are
    outstanding; the next one must lie in `[lo, hi]`. -/
def utf8Go : Nat → Nat → Nat → List Nat → Bool
  | 0, _, _, [] => true
  | _+1, _, _, [] => false
  | 0, _, _, b :: bs =>
    if b < 0x80 then utf8Go 0 0x80 0xBF bs
    else if b < 0xC2 then false
    else if b < 0xE0 then utf8Go 1 0x80 0xBF bs
    else if b = 0xE0 then utf8Go 2 0xA0 0xBF bs
    else if b = 0xED then utf8Go 2 0x80 0x9F bs
    else if b < 0xF0 then utf8Go 2 0x80 0xBF bs
    else if b = 0xF0 then utf8Go 3 0x90 0xBF bs
    else if b < 0xF4 then utf8Go 3 0x80 0xBF bs
    else if b = 0xF4 then utf8Go 3 0x80 0x8F bs
    else false
  | n+1, lo, hi, b :: bs => if lo ≤ b ∧ b ≤ hi then utf8Go n 0x80 0xBF bs else false

def utf8Valid (bs : List Nat) : Bool := utf8Go 0 0x80 0xBF bs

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

/-- a name: a byte vector that is well-formed UTF-8 -/
def name (bs : List Nat) : P (List Nat) :=
  match bytesVec bs with
  | some (nm, r) => if utf8Valid nm then some (nm, r) else none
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
        match s33 (b :: bs) with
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

/-- memory argument.  Flags of 64 and above either carry a memory index (multi-memory,
    not supported) or are malformed: both are rejected. -/
def memarg (mk : Nat → Nat → Instr) (bs : List Nat) : P Instr :=
  match u32 bs with
  | some (a, r) =>
    if a < 64 then (match u32 r with | some (o, r') => some (mk a o, r') | none => none) else none
  | none => none

def lookup {α : Type} (l : List α) (i : Nat) (mk : α → Instr) (bs : List Nat) : P Instr :=
  match l[i]? with | some x => some (mk x, bs) | none => none

/-! Instruction decoding is split into small functions on purpose: the kernel
    instantiates a whole function body at every call, so small bodies keep the
    decode certificate cheap. -/

/-- 0xFC-prefixed instructions.  `dc`: the module has a data count section, which
    `memory.init` and `data.drop` require. -/
def decFC (dc : Bool) (bs : List Nat) : P Instr :=
  match u32 bs with
  | none => none
  | some (sub, r) =>
    if sub < 8 then some (.other 0xFC sub [], r)
    else if sub = 8 then
      (match u32 r with
       | some (d, 0 :: r') => if dc then some (.other 0xFC 8 [d], r') else none
       | _ => none)
    else if sub = 9 then (if dc then idx1 (fun d => .other 0xFC 9 [d]) r else none)
    else if sub = 10 then (match r with | 0 :: 0 :: r' => some (.memoryCopy, r') | _ => none)
    else if sub = 11 then (match r with | 0 :: r' => some (.memoryFill, r') | _ => none)
    else if sub = 12 ∨ sub = 14 then
      (match u32 r with
       | some (a, r1) => (match u32 r1 with
          | some (b, r2) => some (.other 0xFC sub [a, b], r2) | none => none)
       | none => none)
    else if sub = 13 ∨ sub = 15 ∨ sub = 16 ∨ sub = 17 then idx1 (fun a => .other 0xFC sub [a]) r
    else none

/-- memarg immediates kept as raw numbers (instructions without semantics) -/
def rawMemarg (op sub : Nat) (bs : List Nat) : P Instr :=
  match u32 bs with
  | some (a, r) =>
    if a < 64 then (match u32 r with | some (o, r') => some (.other op sub [a, o], r') | none => none)
    else none
  | none => none

/-- 0xFD-prefixed (SIMD) instructions: decoded, no semantics -/
def decFD (bs : List Nat) : P Instr :=
  match u32 bs with
  | none => none
  | some (sub, r) =>
    if sub < 12 ∨ sub = 92 ∨ sub = 93 then rawMemarg 0xFD sub r
    else if sub = 12 ∨ sub = 13 then
      (match takeN 16 r with | some (b, r') => some (.other 0xFD sub b, r') | none => none)
    else if 21 ≤ sub ∧ sub ≤ 34 then
      (match r with | l :: r' => some (.other 0xFD sub [l], r') | [] => none)
    else if 84 ≤ sub ∧ sub ≤ 91 then
      (match u32 r with
       | some (a, r1) =>
         if a < 64 then (match u32 r1 with
          | some (o, l :: r2) => some (.other 0xFD sub [a, o, l], r2) | _ => none)
         else none
       | none => none)
    else some (.other 0xFD sub [], r)

/-- 0xFE-prefixed (threads) instructions: decoded, no semantics -/
def decFE (bs : List Nat) : P Instr :=
  match u32 bs with
  | none => none
  | some (sub, r) =>
    if sub = 3 then (match r with | z :: r' => some (.other 0xFE 3 [z], r') | [] => none)
    else rawMemarg 0xFE sub r

/-- opcodes below 0x20: control and parametric -/
def decCtl (op : Nat) (bs : List Nat) : P Instr :=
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
  else if op = 0x12 then idx1 (fun f => .other 0x12 0 [f]) bs
  else if op = 0x13 then
    (match u32 bs with
     | some (t, r) => (match u32 r with | some (tb, r') => some (.other 0x13 0 [t, tb], r') | none => none)
     | none => none)
  else if op = 0x1A then some (.drop, bs)
  else if op = 0x1B then some (.select, bs)
  else if op = 0x1C then
    (match vec valType bs with | some ([t], r) => some (.select (some t), r) | _ => none)
  else none

/-- 0x20 .. 0x27: variables and table access -/
def decVar (op : Nat) (bs : List Nat) : P Instr :=
  if op = 0x20 then idx1 .localGet bs
  else if op = 0x21 then idx1 .localSet bs
  else if op = 0x22 then idx1 .localTee bs
  else if op = 0x23 then idx1 .globalGet bs
  else if op = 0x24 then idx1 .globalSet bs
  else if op = 0x25 ∨ op = 0x26 then idx1 (fun t => .other op 0 [t]) bs
  else none

/-- 0x28 .. 0x44: memory and constants -/
def decMem (op : Nat) (bs : List Nat) : P Instr :=
  if op < 0x36 then
    (match loadOps[op - 0x28]? with | some l => memarg (.load l) bs | none => none)
  else if op < 0x3F then
    (match storeOps[op - 0x36]? with | some s => memarg (.store s) bs | none => none)
  else if op = 0x3F then (match bs with | 0 :: r => some (.memorySize, r) | _ => none)
  else if op = 0x40 then (match bs with | 0 :: r => some (.memoryGrow, r) | _ => none)
  else if op = 0x41 then
    (match s32 bs with | some (v, r) => some (.i32Const (BitVec.ofInt 32 v), r) | none => none)
  else if op = 0x42 then
    (match s64 bs with | some (v, r) => some (.i64Const (BitVec.ofInt 64 v), r) | none => none)
  else if op = 0x43 then
    (match leN 4 bs with | some (v, r) => some (.f32Const (BitVec.ofNat 32 v), r) | none => none)
  else
    (match leN 8 bs with | some (v, r) => some (.f64Const (BitVec.ofNat 64 v), r) | none => none)

/-- 0x45 .. 0x8A: comparisons and integer arithmetic -/
def decNumA (op : Nat) (bs : List Nat) : P Instr :=
  if op = 0x45 then some (.ieqz .w32, bs)
  else if op < 0x50 then lookup relOps (op - 0x46) (.irelop .w32) bs
  else if op = 0x50 then some (.ieqz .w64, bs)
  else if op < 0x5B then lookup relOps (op - 0x51) (.irelop .w64) bs
  else if op < 0x67 then some (.fnum op, bs)
  else if op < 0x6A then lookup unOps (op - 0x67) (.iunop .w32) bs
  else if op < 0x79 then lookup binOps (op - 0x6A) (.ibinop .w32) bs
  else if op < 0x7C then lookup unOps (op - 0x79) (.iunop .w64) bs
  else lookup binOps (op - 0x7C) (.ibinop .w64) bs

/-- 0x8B .. 0xC4: float arithmetic, conversions, sign extension -/
def decNumB (op : Nat) (bs : List Nat) : P Instr :=
  if op < 0xA7 then some (.fnum op, bs)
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
  else some (.iunop .w64 .ext32s, bs)

/-- 0xC5 and above: references and prefixed instructions -/
def decHigh (dc : Bool) (op : Nat) (bs : List Nat) : P Instr :=
  if op = 0xD0 then (match bs with | t :: r => some (.other 0xD0 0 [t], r) | [] => none)
  else if op = 0xD1 then some (.other 0xD1 0 [], bs)
  else if op = 0xD2 then idx1 (fun x => .other 0xD2 0 [x]) bs
  else if op = 0xFC then decFC dc bs
  else if op = 0xFD then decFD bs
  else if op = 0xFE then decFE bs
  else none

/-- every instruction except the structured ones (block/loop/if/else/end) -/
def decPlain (dc : Bool) (op : Nat) (bs : List Nat) : P Instr :=
  if op < 0x45 then
    if op < 0x20 then decCtl op bs
    else if op < 0x28 then decVar op bs
    else decMem op bs
  else if op < 0x8B then decNumA op bs
  else if op < 0xC5 then decNumB op bs
  else decHigh dc op bs

abbrev IRes := Option (Instrs × Nat × List Nat)

def stepBlock (rec : List Nat → IRes) (op : Nat) (bs : List Nat) : IRes :=
  match blockType bs with
  | none => none
  | some (bt, r) =>
    match rec r with
    | some (body, t, r2) =>
      if t = 0x0B then
        match rec r2 with
        | some (rest, t', r3) =>
          some (.cons (if op = 0x02 then .block bt body else .loop bt body) rest, t', r3)
        | none => none
      else none
    | none => none

def stepIf (rec : List Nat → IRes) (bs : List Nat) : IRes :=
  match blockType bs with
  | none => none
  | some (bt, r) =>
    match rec r with
    | some (thn, t, r2) =>
      if t = 0x05 then
        match rec r2 with
        | some (els, t2, r3) =>
          if t2 = 0x0B then
            match rec r3 with
            | some (rest, t', r4) => some (.cons (.ite bt thn els) rest, t', r4)
            | none => none
          else none
        | none => none
      else
        match rec r2 with
        | some (rest, t', r3) => some (.cons (.ite bt thn .nil) rest, t', r3)
        | none => none
    | none => none

def stepPlain (dc : Bool) (rec : List Nat → IRes) (op : Nat) (bs : List Nat) : IRes :=
  match decPlain dc op bs with
  | some (i, r) =>
    (match rec r with
     | some (rest, t, r2) => some (.cons i rest, t, r2)
     | none => none)
  | none => none

/-- Instruction sequence up to and including its terminator (`end` 0x0B or
    `else` 0x05); returns the sequence, the terminator and the remaining bytes. -/
def instrs (dc : Bool) : Nat → List Nat → IRes
  | 0, _ => none
  | _, [] => none
  | f+1, op :: bs =>
    if op = 0x0B then some (.nil, 0x0B, bs)
    else if op = 0x05 then some (.nil, 0x05, bs)
    else if op = 0x02 ∨ op = 0x03 then stepBlock (instrs dc f) op bs
    else if op = 0x04 then stepIf (instrs dc f) bs
    else stepPlain dc (instrs dc f) op bs

/-- an expression: instructions terminated by `end` -/
def expr (dc : Bool) (bs : List Nat) : P Instrs :=
  match instrs dc (bs.length + 1) bs with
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
     | some (t, m :: r) => if m < 2 then some (.global t (m = 1), r) else none
     | _ => none)
  | _ => none

def «import» (bs : List Nat) : P Import :=
  match name bs with
  | some (mn, r) =>
    (match name r with
     | some (nm, r1) => (match importDesc r1 with | some (d, r2) => some (⟨mn, nm, d⟩, r2) | none => none)
     | none => none)
  | none => none

def table (bs : List Nat) : P Table :=
  match valType bs with
  | some (rt, r) => (match limits r with | some (l, r') => some (⟨rt, l⟩, r') | none => none)
  | none => none

def global (bs : List Nat) : P Global :=
  match valType bs with
  | some (t, m :: r) =>
    if m < 2 then (match expr true r with | some (e, r') => some (⟨t, m = 1, e⟩, r') | none => none)
    else none
  | _ => none

def «export» (bs : List Nat) : P Export :=
  match name bs with
  | some (nm, k :: r) => (match u32 r with | some (i, r') => some (⟨nm, k, i⟩, r') | none => none)
  | _ => none

def funcIdxOpt (bs : List Nat) : P (Option Nat) :=
  match u32 bs with | some (x, r) => some (some x, r) | none => none

/-- element of a segment of type `rt`, given as a constant expression: `ref.func x` or
    `ref.null t`.  A null of another type than the segment's (an invalid module) has no
    representation in `Elem` and is refused here -/
def elemExpr (rt : Nat) (bs : List Nat) : P (Option Nat) :=
  match expr true bs with
  | some (.cons (.other 0xD2 0 [x]) .nil, r) => some (some x, r)
  | some (.cons (.other 0xD0 0 [t]) .nil, r) => if t = rt then some (none, r) else none
  | _ => none

/-- the element type written as `0x70` or `0x6F` -/
def elemTy (rt : Nat) : ValType := if rt = 0x6F then .externref else .funcref

def elem (bs : List Nat) : P Elem :=
  match u32 bs with
  | none => none
  | some (flag, r) =>
    if flag = 0 then
      (match expr true r with
       | some (off, r1) => (match vec funcIdxOpt r1 with
          | some (fs, r2) => some (⟨.active 0 off, fs, .funcref⟩, r2) | none => none)
       | none => none)
    else if flag = 1 ∨ flag = 3 then
      (match r with
       | 0 :: r1 => (match vec funcIdxOpt r1 with
          | some (fs, r2) => some (⟨if flag = 1 then .passive else .declarative, fs, .funcref⟩, r2) | none => none)
       | _ => none)
    else if flag = 2 then
      (match u32 r with
       | some (t, r0) => (match expr true r0 with
          | some (off, 0 :: r1) => (match vec funcIdxOpt r1 with
              | some (fs, r2) => some (⟨.active t off, fs, .funcref⟩, r2) | none => none)
          | _ => none)
       | none => none)
    else if flag = 4 then
      (match expr true r with
       | some (off, r1) => (match vec (elemExpr 0x70) r1 with
          | some (fs, r2) => some (⟨.active 0 off, fs, .funcref⟩, r2) | none => none)
       | none => none)
    else if flag = 5 ∨ flag = 7 then
      (match r with
       | rt :: r1 =>
         if rt = 0x70 ∨ rt = 0x6F then
           (match vec (elemExpr rt) r1 with
            | some (fs, r2) => some (⟨if flag = 5 then .passive else .declarative, fs, elemTy rt⟩, r2) | none => none)
         else none
       | [] => none)
    else if flag = 6 then
      (match u32 r with
       | some (t, r0) => (match expr true r0 with
          | some (off, rt :: r1) =>
            if rt = 0x70 ∨ rt = 0x6F then
              (match vec (elemExpr rt) r1 with
               | some (fs, r2) => some (⟨.active t off, fs, elemTy rt⟩, r2) | none => none)
            else none
          | _ => none)
       | none => none)
    else none

def data (bs : List Nat) : P Data :=
  match u32 bs with
  | none => none
  | some (flag, r) =>
    if flag = 0 then
      (match expr true r with
       | some (off, r1) => (match bytesVec r1 with
          | some (b, r2) => some (⟨.active 0 off, b⟩, r2) | none => none)
       | none => none)
    else if flag = 1 then
      (match bytesVec r with | some (b, r2) => some (⟨.passive, b⟩, r2) | none => none)
    else if flag = 2 then
      (match u32 r with
       | some (mi, r0) => (match expr true r0 with
          | some (off, r1) => (match bytesVec r1 with
              | some (b, r2) => some (⟨.active mi off, b⟩, r2) | none => none)
          | none => none)
       | none => none)
    else none

def localDecl (bs : List Nat) : P (Nat × ValType) :=
  match u32 bs with
  | some (n, r) => (match valType r with | some (t, r') => some ((n, t), r') | none => none)
  | none => none

/-- Implementation limit on the number of locals of one function.  The binary format
    allows up to 2^32 - 1; like production engines (the JavaScript embedding fixes
    50,000) this decoder refuses more, so that it never materialises a huge list. -/
def maxLocals : Nat := 50000

def localCount : List (Nat × ValType) → Nat
  | [] => 0
  | (n, _) :: ds => n + localCount ds

def expandLocals : List (Nat × ValType) → List ValType
  | [] => []
  | (n, t) :: ds => List.replicate n t ++ expandLocals ds

/-- one code-section entry: (locals, body) -/
def code (dc : Bool) (bs : List Nat) : P (List ValType × Instrs) :=
  match u32 bs with
  | none => none
  | some (size, r) =>
    match takeN size r with
    | none => none
    | some (body, rest) =>
      match vec localDecl body with
      | none => none
      | some (ls, r1) =>
        if localCount ls ≤ maxLocals then
          match expr dc r1 with
          | some (is, []) => some ((expandLocals ls, is), rest)
          | _ => none
        else none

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
  else if id = 10 then
    (whole (vec (code raw.dataCount.isSome)) body).map fun x => { raw with codes := x }
  else if id = 11 then (whole (vec data) body).map fun x => { raw with datas := x }
  else if id = 12 then (whole u32 body).map fun x => { raw with dataCount := some x }
  else none

/-- Position of a non-custom section in the required order (the data count section,
    id 12, sits between the element and the code section). -/
def sectionRank (id : Nat) : Nat :=
  if id < 10 then id else if id = 12 then 10 else if id = 10 then 11 else 12

/-- A custom section: a name (well-formed UTF-8, inside the section) followed by
    arbitrary bytes, which are skipped without being materialised. -/
def customSection (size : Nat) (r : List Nat) : Option (List Nat) :=
  match name r with
  | none => none
  | some (nm, r1) =>
    let used := lebSize 5 r + nm.length
    if used ≤ size then dropN (size - used) r1 else none

/-- The sections of a module.  `prev` is the rank of the last non-custom section:
    sections appear at most once and in order. -/
def sections : Nat → Nat → List Nat → Raw → Option Raw
  | 0, _, _, _ => none
  | _, _, [], raw => some raw
  | f+1, prev, id :: bs, raw =>
    match u32 bs with
    | none => none
    | some (size, r) =>
      if id = 0 then
        match customSection size r with
        | some rest => sections f prev rest raw
        | none => none
      else if prev < sectionRank id then
        match takeN size r with
        | none => none
        | some (body, rest) =>
          match sectionBody id body raw with
          | some raw' => sections f (sectionRank id) rest raw'
          | none => none
      else none

def zipFuncs : List Nat → List (List ValType × Instrs) → Option (List Func)
  | [], [] => some []
  | t :: ts, (ls, b) :: cs =>
    (match zipFuncs ts cs with | some fs => some (⟨t, ls, b⟩ :: fs) | none => none)
  | _, _ => none

/-- the data count section, when present, states the number of data segments -/
def dataCountOk : Option Nat → Nat → Bool
  | none, _ => true
  | some n, k => n == k

end Decode

/-- Decode a WebAssembly binary module. -/
def decode (bs : List Nat) : Option Module :=
  match bs with
  | 0x00 :: 0x61 :: 0x73 :: 0x6D :: 0x01 :: 0x00 :: 0x00 :: 0x00 :: rest =>
    match Decode.sections 1000000 0 rest {} with
    | none => none
    | some raw =>
      match Decode.zipFuncs raw.funcTys raw.codes with
      | none => none
      | some fs =>
        if Decode.dataCountOk raw.dataCount raw.datas.length then
        some { types := raw.types, imports := raw.imports, funcs := fs, tables := raw.tables,
               mems := raw.mems, globals := raw.globals, exports := raw.exports,
               start := raw.start, elems := raw.elems, datas := raw.datas,
               dataCount := raw.dataCount }
        else none
  | _ => none

end Wasm2Lean
