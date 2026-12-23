/-
  Wasm2Lean.Semantics — the reference semantics the lifter is certified against.

  A fuelled definitional interpreter in continuation-passing style, structurally
  recursive on the syntax (`execK code env config k`).  Because it is CPS, running it on concrete code with a
  symbolic machine state unfolds *definitionally* into a tail-form functional
  program; every lifted equation is therefore closed by kernel `rfl`.

  Fuel: `invoke (fuel+1)` runs a body in which every loop may iterate at most
  `fuel` times and every nested call gets `fuel`.

  Primitives that inspect symbolic values (`I32.isZero`, `Mem.load32`, ...) are
  `sealv`ed: propositionally equal to their definitions, opaque to the kernel.

  Dynamic checks that are no-ops on validated modules: operand type tests, and a
  re-typing of results and globals when a call returns (`callRetK`).
-/
import Wasm2Lean.Basic
import Wasm2Lean.Numeric
import Wasm2Lean.Float
import Wasm2Lean.Simd
import Wasm2Lean.Memory
namespace Wasm2Lean

/-- Whom a call that leaves the instance goes to: imported function `f`, or (in a linked
    program whose tables are managed by the embedder) element `i` of table `tb`, or the
    table and segment instruction `o`, which the embedder carries out. -/
inductive Callee
  | imp (f : Nat)
  | tbl (tb : Nat) (i : BitVec 32)
  | op (o : TOp)
  deriving DecidableEq

/-- One call that left the instance, as the semantics records it: the callee, the
    arguments, the size of the memory at the call, and the results (`none` when the
    call did not return). -/
structure Event where
  callee : Callee
  args : List Value
  pages : Nat
  ret : Option (List Value)

/-- What is outside the instance: the state of the host (any type `σ`) and the trace of
    calls made to it, newest first.  The trace is written by the semantics only; the
    host never sees it. -/
structure World (σ : Type) where
  hs : σ
  trace : List Event

structure Store (σ : Type) where
  mem : Mem
  globals : List Value
  world : World σ

structure Config (σ : Type) where
  stack : List Value      -- head = top of the operand stack of the current block
  locals : List Value
  store : Store σ

/-- Outcome of an instruction sequence.

    A trap and an exit (`proc_exit`) carry the **whole store** at the point where
    execution stopped: the memory, the globals and the world.  Nothing a program wrote
    before it trapped is lost, also when the write was made by a callee: an embedder that
    invokes the same instance again sees it (WebAssembly does not roll a trap back). -/
inductive Res (σ : Type)
  | ok (c : Config σ)
  | br (l : Nat) (c : Config σ)
  | ret (c : Config σ)
  | trap (st : Store σ)
  | exit (code : BitVec 32) (st : Store σ)
  | oof | invalid | unsupported

/-- Outcome of a function invocation.  `trap st` and `exit code st`: the store when the
    invocation stopped. -/
inductive FRes (σ : Type)
  | ok (vals : List Value) (st : Store σ)
  | trap (st : Store σ)
  | exit (code : BitVec 32) (st : Store σ)
  | oof | invalid | unsupported

/-- Outcome of a call of an imported function, as the host gives it.

    A host call that traps or exits still returns the memory and the globals of the
    caller: the host may have written them before it stopped (in a linked program the
    "host" of an instance is the rest of the program, and a callee that traps after a
    store into a shared memory has changed the caller's memory). -/
inductive HRes (σ : Type)
  | ok (vals : List Value) (mem : Mem) (globals : List Value) (hs : σ)
  | trap (mem : Mem) (globals : List Value) (hs : σ)
  | exit (code : BitVec 32) (mem : Mem) (globals : List Value) (hs : σ)
  | oof | invalid | unsupported

/-- Host model.  `call f args mem globals hs` is imported function `f` applied to
    arguments, the memory and the globals of the calling instance, and the host state;
    `nan` chooses the bits of NaN results (see `Wasm2Lean.Float`).

    `indirect` says who owns the table of the instance.  `none`: the table is private,
    its contents are the element segments of the module (a module on its own).
    `some h`: the embedder manages the table, as in a linked program whose instances
    share tables; `h tb ft i args mem globals hs` performs `call_indirect`.

    `table` performs the instructions that read or write tables and segments
    (`table.get`, `memory.init`, `elem.drop`, …): `h o args mem globals hs`.  The contents of
    a table that changes are part of the host state, like everything that instances share;
    `Link.tableOp` is the implementation.  It is asked only when `indirect` is there: whoever
    manages the table does all of it, and with a private table (`indirect = none`) these
    instructions have no semantics.
    `inst` is the number of the instance, which names its functions in references. -/
structure Host (σ : Type) where
  call : Nat → List Value → Mem → List Value → σ → HRes σ
  nan : NanChoice
  indirect : Option (Nat → FuncType → BitVec 32 → List Value → Mem → List Value → σ → HRes σ) := none
  table : TOp → List Value → Mem → List Value → σ → HRes σ := fun _ _ _ _ _ => .unsupported
  inst : Nat := 0

structure Env (σ : Type) where
  module : Module
  call : Nat → List Value → Store σ → FRes σ
  host : Host σ
  fuel : Nat

/-- The host's answer to a call from store `st`, with the call appended to the trace. -/
def hostRes {σ : Type} (r : HRes σ) (who : Callee) (args : List Value) (st : Store σ) : FRes σ :=
  match r with
  | .ok vals m g hs => .ok vals ⟨m, g, ⟨hs, ⟨who, args, st.mem.pages, some vals⟩ :: st.world.trace⟩⟩
  | .trap m g hs => .trap ⟨m, g, ⟨hs, ⟨who, args, st.mem.pages, none⟩ :: st.world.trace⟩⟩
  | .exit c m g hs => .exit c ⟨m, g, ⟨hs, ⟨who, args, st.mem.pages, none⟩ :: st.world.trace⟩⟩
  | .oof => .oof
  | .invalid => .invalid
  | .unsupported => .unsupported

/-- A call of import `f`. -/
def hostCall {σ : Type} (h : Host σ) (f : Nat) (args : List Value) (st : Store σ) : FRes σ :=
  hostRes (h.call f args st.mem st.globals st.world.hs) (.imp f) args st

variable {σ : Type}

def ValType.zero : ValType → Value
  | .i32 => .i32 0#32 | .i64 => .i64 0#64 | .f32 => .f32 0#32 | .f64 => .f64 0#64
  | .v128 => .v128 0#128
  | .funcref => .funcref none
  | .externref => .externref none

/-! ### typed tuples (used to re-type call results and globals) -/

def ValType.denote : ValType → Type
  | .i32 => BitVec 32 | .i64 => BitVec 64 | .f32 => BitVec 32 | .f64 => BitVec 64
  | .v128 => BitVec 128
  | .funcref => Ref
  | .externref => Ref

def Tuple : List ValType → Type
  | [] => Unit
  | t :: ts => t.denote × Tuple ts

def encodeVal : (t : ValType) → t.denote → Value
  | .i32, v => .i32 v | .i64, v => .i64 v | .f32, v => .f32 v | .f64, v => .f64 v
  | .v128, v => .v128 v | .funcref, r => .funcref r | .externref, r => .externref r

def encodeTuple : (ts : List ValType) → Tuple ts → List Value
  | [], _ => []
  | t :: ts, p => encodeVal t p.1 :: encodeTuple ts p.2

def decodeVal : (t : ValType) → Value → Option t.denote
  | .i32, .i32 v => some v | .i64, .i64 v => some v
  | .f32, .f32 v => some v | .f64, .f64 v => some v
  | .v128, .v128 v => some v
  | .funcref, .funcref r => some r
  | .externref, .externref r => some r
  | _, _ => none

def decodeTuple : (ts : List ValType) → List Value → Option (Tuple ts)
  | [], [] => some ()
  | [], _ :: _ => none
  | _ :: _, [] => none
  | t :: ts, v :: vs =>
    match decodeVal t v, decodeTuple ts vs with
    | some a, some b => some (a, b)
    | _, _ => none

/-! ### continuation combinators -/

def optK {α β : Type} (o : Option β) (f : β → α) (d : α) : α :=
  match o with
  | some v => f v
  | none => d

/-- Continue with `cont` after a fall-through, otherwise propagate. -/
abbrev seqK {α : Type} (cont : Config σ → α) (k : Res σ → α) : Res σ → α
  | .ok c => cont c
  | r => k r

/-- Exit of a `block`/`if` with `n` results over the saved stack `below`. -/
abbrev blockK {α : Type} (n : Nat) (below : List Value) (k : Res σ → α) : Res σ → α
  | .ok c => k (.ok ⟨c.stack.take n ++ below, c.locals, c.store⟩)
  | .br 0 c => k (.ok ⟨c.stack.take n ++ below, c.locals, c.store⟩)
  | .br (l+1) c => k (.br l c)
  | r => k r

/-- Exit of one loop iteration: `br 0` re-enters via `again`. -/
abbrev loopStepK {α : Type} (again : Config σ → α) (np nr : Nat) (below : List Value)
    (k : Res σ → α) : Res σ → α
  | .ok c => k (.ok ⟨c.stack.take nr ++ below, c.locals, c.store⟩)
  | .br 0 c => again ⟨c.stack.take np, c.locals, c.store⟩
  | .br (l+1) c => k (.br l c)
  | r => k r

def loopK {α : Type} (body : Config σ → (Res σ → α) → α) (np nr : Nat) (below : List Value)
    (k : Res σ → α) : Nat → Config σ → α
  | 0, _ => k .oof
  | f+1, c => body c (loopStepK (loopK body np nr below k f) np nr below k)

def brTableK {α : Type} (i : BitVec 32) (d : Nat) (f : Nat → α) : List Nat → Nat → α
  | [], _ => f d
  | l :: ls, j => bif I32.isIdx i j then f l else brTableK i d f ls (j+1)

def selectV (c : BitVec 32) : Value → Value → Option Value
  | .i32 a, .i32 b => some (.i32 (bif I32.isZero c then b else a))
  | .i64 a, .i64 b => some (.i64 (bif I32.isZero c then b else a))
  | .f32 a, .f32 b => some (.f32 (bif I32.isZero c then b else a))
  | .f64 a, .f64 b => some (.f64 (bif I32.isZero c then b else a))
  | .v128 a, .v128 b => some (.v128 (bif I32.isZero c then b else a))
  | .funcref a, .funcref b => some (.funcref (bif I32.isZero c then b else a))
  | .externref a, .externref b => some (.externref (bif I32.isZero c then b else a))
  | _, _ => none

def loadK {α : Type} (op : LoadOp) (m : Mem) (ea : Nat) (ok : Value → α) (trap : α) : α :=
  match op with
  | .i32 => optK (m.load32 ea) (fun v => ok (.i32 v)) trap
  | .i64 => optK (m.load64 ea) (fun v => ok (.i64 v)) trap
  | .f32 => optK (m.load32 ea) (fun v => ok (.f32 v)) trap
  | .f64 => optK (m.load64 ea) (fun v => ok (.f64 v)) trap
  | .i32_8s => optK (m.load8 ea) (fun v => ok (.i32 (v.signExtend 32))) trap
  | .i32_8u => optK (m.load8 ea) (fun v => ok (.i32 (v.setWidth 32))) trap
  | .i32_16s => optK (m.load16 ea) (fun v => ok (.i32 (v.signExtend 32))) trap
  | .i32_16u => optK (m.load16 ea) (fun v => ok (.i32 (v.setWidth 32))) trap
  | .i64_8s => optK (m.load8 ea) (fun v => ok (.i64 (v.signExtend 64))) trap
  | .i64_8u => optK (m.load8 ea) (fun v => ok (.i64 (v.setWidth 64))) trap
  | .i64_16s => optK (m.load16 ea) (fun v => ok (.i64 (v.signExtend 64))) trap
  | .i64_16u => optK (m.load16 ea) (fun v => ok (.i64 (v.setWidth 64))) trap
  | .i64_32s => optK (m.load32 ea) (fun v => ok (.i64 (v.signExtend 64))) trap
  | .i64_32u => optK (m.load32 ea) (fun v => ok (.i64 (v.setWidth 64))) trap

def storeK {α : Type} (op : StoreOp) (m : Mem) (ea : Nat) (v : Value) (ok : Mem → α)
    (trap invalid : α) : α :=
  match op, v with
  | .i32, .i32 x => optK (m.store32 ea x) ok trap
  | .i64, .i64 x => optK (m.store64 ea x) ok trap
  | .f32, .f32 x => optK (m.store32 ea x) ok trap
  | .f64, .f64 x => optK (m.store64 ea x) ok trap
  | .i32_8, .i32 x => optK (m.store8 ea (x.setWidth 8)) ok trap
  | .i32_16, .i32 x => optK (m.store16 ea (x.setWidth 16)) ok trap
  | .i64_8, .i64 x => optK (m.store8 ea (x.setWidth 8)) ok trap
  | .i64_16, .i64 x => optK (m.store16 ea (x.setWidth 16)) ok trap
  | .i64_32, .i64 x => optK (m.store32 ea (x.setWidth 32)) ok trap
  | _, _ => invalid

/-- `memory.grow`: new memory and old page count, or the same memory and -1. -/
def growK {α : Type} (m : Mem) (n : BitVec 32) (k : Mem → BitVec 32 → α) : α :=
  match m.grow n.toNat with
  | some m' => k m' (BitVec.ofNat 32 m.pages)
  | none => k m 0xFFFFFFFF#32

/-- One float instruction on the operand stack (head = top), in continuation style:
    `ok` gets the new stack. -/
def fopK {α : Type} (nan : NanChoice) : FOp → List Value → (List Value → α) → α → α → α
  | .rel .w32 op => fun s ok _ invalid =>
    match s with
    | .f32 b :: .f32 a :: stk => ok (.i32 (I32.ofBool (F32.rel op a b)) :: stk)
    | _ => invalid
  | .rel .w64 op => fun s ok _ invalid =>
    match s with
    | .f64 b :: .f64 a :: stk => ok (.i32 (I32.ofBool (F64.rel op a b)) :: stk)
    | _ => invalid
  | .un .w32 op => fun s ok _ invalid =>
    match s with
    | .f32 a :: stk => ok (.f32 (F32.unop nan op a) :: stk)
    | _ => invalid
  | .un .w64 op => fun s ok _ invalid =>
    match s with
    | .f64 a :: stk => ok (.f64 (F64.unop nan op a) :: stk)
    | _ => invalid
  | .bin .w32 op => fun s ok _ invalid =>
    match s with
    | .f32 b :: .f32 a :: stk => ok (.f32 (F32.binop nan op a b) :: stk)
    | _ => invalid
  | .bin .w64 op => fun s ok _ invalid =>
    match s with
    | .f64 b :: .f64 a :: stk => ok (.f64 (F64.binop nan op a b) :: stk)
    | _ => invalid
  | .trunc .w32 .w32 sg => fun s ok trap invalid =>
    match s with
    | .f32 a :: stk => optK (F32.toI32 sg a) (fun r => ok (.i32 r :: stk)) trap
    | _ => invalid
  | .trunc .w32 .w64 sg => fun s ok trap invalid =>
    match s with
    | .f64 a :: stk => optK (F64.toI32 sg a) (fun r => ok (.i32 r :: stk)) trap
    | _ => invalid
  | .trunc .w64 .w32 sg => fun s ok trap invalid =>
    match s with
    | .f32 a :: stk => optK (F32.toI64 sg a) (fun r => ok (.i64 r :: stk)) trap
    | _ => invalid
  | .trunc .w64 .w64 sg => fun s ok trap invalid =>
    match s with
    | .f64 a :: stk => optK (F64.toI64 sg a) (fun r => ok (.i64 r :: stk)) trap
    | _ => invalid
  | .truncSat .w32 .w32 sg => fun s ok _ invalid =>
    match s with
    | .f32 a :: stk => ok (.i32 (F32.toI32Sat sg a) :: stk)
    | _ => invalid
  | .truncSat .w32 .w64 sg => fun s ok _ invalid =>
    match s with
    | .f64 a :: stk => ok (.i32 (F64.toI32Sat sg a) :: stk)
    | _ => invalid
  | .truncSat .w64 .w32 sg => fun s ok _ invalid =>
    match s with
    | .f32 a :: stk => ok (.i64 (F32.toI64Sat sg a) :: stk)
    | _ => invalid
  | .truncSat .w64 .w64 sg => fun s ok _ invalid =>
    match s with
    | .f64 a :: stk => ok (.i64 (F64.toI64Sat sg a) :: stk)
    | _ => invalid
  | .convert .w32 .w32 sg => fun s ok _ invalid =>
    match s with
    | .i32 a :: stk => ok (.f32 (F32.ofI32 sg a) :: stk)
    | _ => invalid
  | .convert .w32 .w64 sg => fun s ok _ invalid =>
    match s with
    | .i64 a :: stk => ok (.f32 (F32.ofI64 sg a) :: stk)
    | _ => invalid
  | .convert .w64 .w32 sg => fun s ok _ invalid =>
    match s with
    | .i32 a :: stk => ok (.f64 (F64.ofI32 sg a) :: stk)
    | _ => invalid
  | .convert .w64 .w64 sg => fun s ok _ invalid =>
    match s with
    | .i64 a :: stk => ok (.f64 (F64.ofI64 sg a) :: stk)
    | _ => invalid
  | .demote => fun s ok _ invalid =>
    match s with
    | .f64 a :: stk => ok (.f32 (F32.demote nan a) :: stk)
    | _ => invalid
  | .promote => fun s ok _ invalid =>
    match s with
    | .f32 a :: stk => ok (.f64 (F64.promote nan a) :: stk)
    | _ => invalid

/-- One vector instruction on the operand stack (head = top), in continuation style:
    `ok` gets the new stack, `okm` the new stack and the new memory (stores only). -/
def vopK {α : Type} (nan : NanChoice) : VOp → Mem → List Value → (List Value → α) →
    (List Value → Mem → α) → α → α → α
  | .const v => fun _ s ok _ _ _ => ok (.v128 v :: s)
  | .splat l => fun _ s ok _ _ invalid =>
    match l, s with
    | .i8x16, .i32 a :: stk => ok (.v128 (V128.splat 8 (a.setWidth 8)) :: stk)
    | .i16x8, .i32 a :: stk => ok (.v128 (V128.splat 16 (a.setWidth 16)) :: stk)
    | .i32x4, .i32 a :: stk => ok (.v128 (V128.splat 32 a) :: stk)
    | .i64x2, .i64 a :: stk => ok (.v128 (V128.splat 64 a) :: stk)
    | .f32x4, .f32 a :: stk => ok (.v128 (V128.splat 32 a) :: stk)
    | .f64x2, .f64 a :: stk => ok (.v128 (V128.splat 64 a) :: stk)
    | _, _ => invalid
  | .extract l sg i => fun _ s ok _ _ invalid =>
    match s with
    | .v128 x :: stk =>
      match l with
      | .i8x16 => ok (.i32 (bif sg then (V128.get 8 i x).signExtend 32 else (V128.get 8 i x).setWidth 32) :: stk)
      | .i16x8 => ok (.i32 (bif sg then (V128.get 16 i x).signExtend 32 else (V128.get 16 i x).setWidth 32) :: stk)
      | .i32x4 => ok (.i32 (V128.get 32 i x) :: stk)
      | .i64x2 => ok (.i64 (V128.get 64 i x) :: stk)
      | .f32x4 => ok (.f32 (V128.get 32 i x) :: stk)
      | .f64x2 => ok (.f64 (V128.get 64 i x) :: stk)
    | _ => invalid
  | .replace l i => fun _ s ok _ _ invalid =>
    match l, s with
    | .i8x16, .i32 a :: .v128 x :: stk => ok (.v128 (V128.set 8 i x (a.setWidth 8)) :: stk)
    | .i16x8, .i32 a :: .v128 x :: stk => ok (.v128 (V128.set 16 i x (a.setWidth 16)) :: stk)
    | .i32x4, .i32 a :: .v128 x :: stk => ok (.v128 (V128.set 32 i x a) :: stk)
    | .i64x2, .i64 a :: .v128 x :: stk => ok (.v128 (V128.set 64 i x a) :: stk)
    | .f32x4, .f32 a :: .v128 x :: stk => ok (.v128 (V128.set 32 i x a) :: stk)
    | .f64x2, .f64 a :: .v128 x :: stk => ok (.v128 (V128.set 64 i x a) :: stk)
    | _, _ => invalid
  | .un op => fun _ s ok _ _ invalid =>
    match s with
    | .v128 a :: stk => ok (.v128 (V128.un nan op a) :: stk)
    | _ => invalid
  | .bin op => fun _ s ok _ _ invalid =>
    match s with
    | .v128 b :: .v128 a :: stk => ok (.v128 (V128.bin nan op a b) :: stk)
    | _ => invalid
  | .bitselect => fun _ s ok _ _ invalid =>
    match s with
    | .v128 c :: .v128 b :: .v128 a :: stk => ok (.v128 (V128.bitselect a b c) :: stk)
    | _ => invalid
  | .shift op => fun _ s ok _ _ invalid =>
    match s with
    | .i32 n :: .v128 a :: stk => ok (.v128 (V128.shift op a n) :: stk)
    | _ => invalid
  | .test op => fun _ s ok _ _ invalid =>
    match s with
    | .v128 a :: stk => ok (.i32 (V128.test op a) :: stk)
    | _ => invalid
  | .load op off => fun m s ok _ trap invalid =>
    match s with
    | .i32 a :: stk =>
      match op with
      | .full => optK (m.load128 (a.toNat + off)) (fun v => ok (.v128 v :: stk)) trap
      | .extend sh sg => optK (m.load64 (a.toNat + off)) (fun v => ok (.v128 (V128.widen sh sg v) :: stk)) trap
      | .splat .i8x16 => optK (m.load8 (a.toNat + off)) (fun v => ok (.v128 (V128.splat 8 v) :: stk)) trap
      | .splat .i16x8 => optK (m.load16 (a.toNat + off)) (fun v => ok (.v128 (V128.splat 16 v) :: stk)) trap
      | .splat .i32x4 => optK (m.load32 (a.toNat + off)) (fun v => ok (.v128 (V128.splat 32 v) :: stk)) trap
      | .splat .i64x2 => optK (m.load64 (a.toNat + off)) (fun v => ok (.v128 (V128.splat 64 v) :: stk)) trap
      | .zero .w32 => optK (m.load32 (a.toNat + off)) (fun v => ok (.v128 (v.setWidth 128) :: stk)) trap
      | .zero .w64 => optK (m.load64 (a.toNat + off)) (fun v => ok (.v128 (v.setWidth 128) :: stk)) trap
    | _ => invalid
  | .loadLane sh off i => fun m s ok _ trap invalid =>
    match s with
    | .v128 x :: .i32 a :: stk =>
      match sh with
      | .i8x16 => optK (m.load8 (a.toNat + off)) (fun v => ok (.v128 (V128.set 8 i x v) :: stk)) trap
      | .i16x8 => optK (m.load16 (a.toNat + off)) (fun v => ok (.v128 (V128.set 16 i x v) :: stk)) trap
      | .i32x4 => optK (m.load32 (a.toNat + off)) (fun v => ok (.v128 (V128.set 32 i x v) :: stk)) trap
      | .i64x2 => optK (m.load64 (a.toNat + off)) (fun v => ok (.v128 (V128.set 64 i x v) :: stk)) trap
    | _ => invalid
  | .store off => fun m s _ okm trap invalid =>
    match s with
    | .v128 x :: .i32 a :: stk => optK (m.store128 (a.toNat + off) x) (fun m' => okm stk m') trap
    | _ => invalid
  | .storeLane sh off i => fun m s _ okm trap invalid =>
    match s with
    | .v128 x :: .i32 a :: stk =>
      match sh with
      | .i8x16 => optK (m.store8 (a.toNat + off) (V128.get 8 i x)) (fun m' => okm stk m') trap
      | .i16x8 => optK (m.store16 (a.toNat + off) (V128.get 16 i x)) (fun m' => okm stk m') trap
      | .i32x4 => optK (m.store32 (a.toNat + off) (V128.get 32 i x)) (fun m' => okm stk m') trap
      | .i64x2 => optK (m.store64 (a.toNat + off) (V128.get 64 i x)) (fun m' => okm stk m') trap
    | _ => invalid

/-- Return from a call: results and globals are re-typed against the declared types.
    A callee that trapped or exited hands its store on unchanged. -/
def callRetK {α : Type} (rts gts : List ValType) (r : FRes σ)
    (ok : Tuple rts → Mem → Tuple gts → World σ → α) (trap : Store σ → α)
    (exit : BitVec 32 → Store σ → α) (oof invalid unsupported : α) : α :=
  match r with
  | .ok vs st =>
    match decodeTuple rts vs, decodeTuple gts st.globals with
    | some a, some b => ok a st.mem b st.world
    | _, _ => invalid
  | .trap st => trap st
  | .exit c st => exit c st
  | .oof => oof
  | .invalid => invalid
  | .unsupported => unsupported

/-- Direct call: imports go to the host model, defined functions to `env.call`. -/
def callFn (env : Env σ) (f : Nat) (args : List Value) (st : Store σ) : FRes σ :=
  if f < env.module.nImportedFuncs then hostCall env.host f args st else env.call f args st

/-- Function-table lookup for `call_indirect`: active element segments of table 0
    with constant `i32.const` offsets; later segments win. -/
def tableLookupImpl (elems : List Elem) (i : Nat) : Option Nat :=
  elems.foldl (fun acc e =>
    match e.mode with
    | .active 0 (.cons (.i32Const off) .nil) =>
      if off.toNat ≤ i ∧ i < off.toNat + e.funcs.length then
        (match e.funcs[i - off.toNat]? with | some (some f) => some f | _ => none)
      else acc
    | _ => acc) none

def tableLookup (elems : List Elem) (i : Nat) : Option Nat := sealv (tableLookupImpl elems i)
theorem tableLookup_eq (elems : List Elem) (i : Nat) : tableLookup elems i = tableLookupImpl elems i :=
  sealv_eq _

/-- The table of the module is known statically: it is not imported and every active
    element segment targets table 0 at a constant offset. -/
def Module.staticTable (m : Module) : Bool :=
  m.imports.all (fun i => match i.desc with | .table _ _ => false | _ => true) &&
  m.elems.all (fun e =>
    match e.mode with
    | .active 0 (.cons (.i32Const _) .nil) => true
    | .active _ _ => false
    | _ => true)

/-- `call_indirect` through table `tb`.  When the embedder manages the table, it performs
    the call.  Otherwise only a statically known table 0 has a semantics; anything else
    (other tables, imported tables, element segments at non-constant offsets) is
    reported as `unsupported`, never guessed. -/
def callIndirectFn (env : Env σ) (tb : Nat) (ft : FuncType) (i : BitVec 32) (args : List Value)
    (st : Store σ) : FRes σ :=
  match env.host.indirect with
  | some h => hostRes (h tb ft i args st.mem st.globals st.world.hs) (.tbl tb i) args st
  | none =>
    if tb ≠ 0 ∨ env.module.staticTable = false then .unsupported else
    match tableLookup env.module.elems i.toNat with
    | none => .trap st
    | some f =>
      if env.module.funcType f = some ft then callFn env f args st else .trap st

/-- operands and results of the instructions on tables and segments -/
def TOp.sig (m : Module) : TOp → Option FuncType
  | .refNull _ | .refIsNull | .refFunc _ => none
  | .tableGet t => (m.tableType t).map fun r => ⟨[.i32], [r]⟩
  | .tableSet t => (m.tableType t).map fun r => ⟨[.i32, r], []⟩
  | .tableSize _ => some ⟨[], [.i32]⟩
  | .tableGrow t => (m.tableType t).map fun r => ⟨[r, .i32], [.i32]⟩
  | .tableFill t => (m.tableType t).map fun r => ⟨[.i32, r, .i32], []⟩
  | .tableCopy _ _ | .tableInit _ _ | .memoryInit _ => some ⟨[.i32, .i32, .i32], []⟩
  | .elemDrop _ | .dataDrop _ => some ⟨[], []⟩

/-- The instructions that only make or test a reference, on a stack; `other` for the rest. -/
def refK {α : Type} (inst : Nat) (o : TOp) (s : List Value) (ok : List Value → α) (invalid other : α) : α :=
  match o with
  | .refNull true => ok (.externref none :: s)
  | .refNull false => ok (.funcref none :: s)
  | .refFunc f => ok (.funcref (some (inst, f)) :: s)
  | .refIsNull =>
    match s with
    | .funcref r :: stk => ok (.i32 (I32.ofBool r.isNone) :: stk)
    | .externref r :: stk => ok (.i32 (I32.ofBool r.isNone) :: stk)
    | _ => invalid
  | _ => other

/-- An instruction on a table or a segment: whoever manages the tables carries it out. -/
def tableFn (env : Env σ) (o : TOp) (args : List Value) (st : Store σ) : FRes σ :=
  match env.host.indirect with
  | some _ => hostRes (env.host.table o args st.mem st.globals st.world.hs) (.op o) args st
  | none => .unsupported

/-- Continuations of instruction sequences. -/
abbrev Kont (σ : Type) := Res σ → FRes σ

/-- One instruction that is not a structured control instruction.

    Shape matters for the kernel: the match on the instruction comes first and
    every alternative is a closed function of `(env, c, k)`, so unfolding one step
    never copies the whole interpreter. -/
def plainStep : Instr → Env σ → Config σ → Kont σ → FRes σ
  | .unreachable => fun _ c k => k (.trap c.store)
  | .nop => fun _ c k => k (.ok c)
  | .block _ _ => fun _ _ k => k .invalid
  | .loop _ _ => fun _ _ k => k .invalid
  | .ite _ _ _ => fun _ _ k => k .invalid
  | .br l => fun _ c k => k (.br l c)
  | .brIf l => fun _ c k =>
    match c.stack with
    | .i32 v :: stk =>
      bif I32.isZero v then k (.ok ⟨stk, c.locals, c.store⟩) else k (.br l ⟨stk, c.locals, c.store⟩)
    | _ => k .invalid
  | .brTable ls d => fun _ c k =>
    match c.stack with
    | .i32 v :: stk => brTableK v d (fun l => k (.br l ⟨stk, c.locals, c.store⟩)) ls 0
    | _ => k .invalid
  | .ret => fun _ c k => k (.ret c)
  | .call f => fun env c k =>
    match env.module.funcType f with
    | some ft =>
      callRetK ft.results env.module.globalTypes
        (callFn env f ((c.stack.take ft.params.length).reverse) c.store)
        (fun rs m gs w => k (.ok ⟨(encodeTuple ft.results rs).reverse ++ c.stack.drop ft.params.length,
                                  c.locals, ⟨m, encodeTuple env.module.globalTypes gs, w⟩⟩))
        (fun st => k (.trap st)) (fun x st => k (.exit x st)) (k .oof) (k .invalid) (k .unsupported)
    | none => k .invalid
  | .callIndirect ty tb => fun env c k =>
    match env.module.types[ty]?, c.stack with
    | some ft, .i32 i :: stk =>
      callRetK ft.results env.module.globalTypes
        (callIndirectFn env tb ft i ((stk.take ft.params.length).reverse) c.store)
        (fun rs m gs w => k (.ok ⟨(encodeTuple ft.results rs).reverse ++ stk.drop ft.params.length,
                                  c.locals, ⟨m, encodeTuple env.module.globalTypes gs, w⟩⟩))
        (fun st => k (.trap st)) (fun x st => k (.exit x st)) (k .oof) (k .invalid) (k .unsupported)
    | _, _ => k .invalid
  | .drop => fun _ c k =>
    match c.stack with
    | _ :: stk => k (.ok ⟨stk, c.locals, c.store⟩)
    | [] => k .invalid
  | .select _ => fun _ c k =>
    match c.stack with
    | .i32 cnd :: v2 :: v1 :: stk =>
      (match selectV cnd v1 v2 with
       | some v => k (.ok ⟨v :: stk, c.locals, c.store⟩)
       | none => k .invalid)
    | _ => k .invalid
  | .localGet i => fun _ c k =>
    match c.locals[i]? with
    | some v => k (.ok ⟨v :: c.stack, c.locals, c.store⟩)
    | none => k .invalid
  | .localSet i => fun _ c k =>
    match c.stack with
    | v :: stk => k (.ok ⟨stk, c.locals.set i v, c.store⟩)
    | [] => k .invalid
  | .localTee i => fun _ c k =>
    match c.stack with
    | v :: stk => k (.ok ⟨v :: stk, c.locals.set i v, c.store⟩)
    | [] => k .invalid
  | .globalGet i => fun _ c k =>
    match c.store.globals[i]? with
    | some v => k (.ok ⟨v :: c.stack, c.locals, c.store⟩)
    | none => k .invalid
  | .globalSet i => fun _ c k =>
    match c.stack with
    | v :: stk => k (.ok ⟨stk, c.locals, ⟨c.store.mem, c.store.globals.set i v, c.store.world⟩⟩)
    | [] => k .invalid
  | .load op _ off => fun _ c k =>
    match c.stack with
    | .i32 a :: stk =>
      loadK op c.store.mem (a.toNat + off) (fun v => k (.ok ⟨v :: stk, c.locals, c.store⟩)) (k (.trap c.store))
    | _ => k .invalid
  | .store op _ off => fun _ c k =>
    match c.stack with
    | v :: .i32 a :: stk =>
      storeK op c.store.mem (a.toNat + off) v
        (fun m => k (.ok ⟨stk, c.locals, ⟨m, c.store.globals, c.store.world⟩⟩)) (k (.trap c.store)) (k .invalid)
    | _ => k .invalid
  | .memorySize => fun _ c k =>
    k (.ok ⟨.i32 (BitVec.ofNat 32 c.store.mem.pages) :: c.stack, c.locals, c.store⟩)
  | .memoryGrow => fun _ c k =>
    match c.stack with
    | .i32 n :: stk =>
      growK c.store.mem n (fun m r => k (.ok ⟨.i32 r :: stk, c.locals, ⟨m, c.store.globals, c.store.world⟩⟩))
    | _ => k .invalid
  | .memoryCopy => fun _ c k =>
    match c.stack with
    | .i32 n :: .i32 s :: .i32 d :: stk =>
      optK (c.store.mem.copy d.toNat s.toNat n.toNat)
        (fun m => k (.ok ⟨stk, c.locals, ⟨m, c.store.globals, c.store.world⟩⟩)) (k (.trap c.store))
    | _ => k .invalid
  | .memoryFill => fun _ c k =>
    match c.stack with
    | .i32 n :: .i32 v :: .i32 d :: stk =>
      optK (c.store.mem.fill d.toNat v n.toNat)
        (fun m => k (.ok ⟨stk, c.locals, ⟨m, c.store.globals, c.store.world⟩⟩)) (k (.trap c.store))
    | _ => k .invalid
  | .i32Const v => fun _ c k => k (.ok ⟨.i32 v :: c.stack, c.locals, c.store⟩)
  | .i64Const v => fun _ c k => k (.ok ⟨.i64 v :: c.stack, c.locals, c.store⟩)
  | .f32Const v => fun _ c k => k (.ok ⟨.f32 v :: c.stack, c.locals, c.store⟩)
  | .f64Const v => fun _ c k => k (.ok ⟨.f64 v :: c.stack, c.locals, c.store⟩)
  | .iunop .w32 op => fun _ c k =>
    match c.stack with
    | .i32 a :: stk => k (.ok ⟨.i32 (I32.unop op a) :: stk, c.locals, c.store⟩)
    | _ => k .invalid
  | .iunop .w64 op => fun _ c k =>
    match c.stack with
    | .i64 a :: stk => k (.ok ⟨.i64 (I64.unop op a) :: stk, c.locals, c.store⟩)
    | _ => k .invalid
  | .ibinop .w32 op => fun _ c k =>
    match c.stack with
    | .i32 b :: .i32 a :: stk =>
      I32.binopK op a b (fun r => k (.ok ⟨.i32 r :: stk, c.locals, c.store⟩)) (k (.trap c.store))
    | _ => k .invalid
  | .ibinop .w64 op => fun _ c k =>
    match c.stack with
    | .i64 b :: .i64 a :: stk =>
      I64.binopK op a b (fun r => k (.ok ⟨.i64 r :: stk, c.locals, c.store⟩)) (k (.trap c.store))
    | _ => k .invalid
  | .ieqz .w32 => fun _ c k =>
    match c.stack with
    | .i32 a :: stk => k (.ok ⟨.i32 (I32.ofBool (a == 0#32)) :: stk, c.locals, c.store⟩)
    | _ => k .invalid
  | .ieqz .w64 => fun _ c k =>
    match c.stack with
    | .i64 a :: stk => k (.ok ⟨.i32 (I32.ofBool (a == 0#64)) :: stk, c.locals, c.store⟩)
    | _ => k .invalid
  | .irelop .w32 op => fun _ c k =>
    match c.stack with
    | .i32 b :: .i32 a :: stk => k (.ok ⟨.i32 (I32.ofBool (I32.rel op a b)) :: stk, c.locals, c.store⟩)
    | _ => k .invalid
  | .irelop .w64 op => fun _ c k =>
    match c.stack with
    | .i64 b :: .i64 a :: stk => k (.ok ⟨.i32 (I32.ofBool (I64.rel op a b)) :: stk, c.locals, c.store⟩)
    | _ => k .invalid
  | .cvt .wrapI64 => fun _ c k =>
    match c.stack with
    | .i64 a :: stk => k (.ok ⟨.i32 (a.setWidth 32) :: stk, c.locals, c.store⟩)
    | _ => k .invalid
  | .cvt .extendI32S => fun _ c k =>
    match c.stack with
    | .i32 a :: stk => k (.ok ⟨.i64 (a.signExtend 64) :: stk, c.locals, c.store⟩)
    | _ => k .invalid
  | .cvt .extendI32U => fun _ c k =>
    match c.stack with
    | .i32 a :: stk => k (.ok ⟨.i64 (a.setWidth 64) :: stk, c.locals, c.store⟩)
    | _ => k .invalid
  | .cvt .i32ReinterpretF32 => fun _ c k =>
    match c.stack with
    | .f32 a :: stk => k (.ok ⟨.i32 a :: stk, c.locals, c.store⟩)
    | _ => k .invalid
  | .cvt .i64ReinterpretF64 => fun _ c k =>
    match c.stack with
    | .f64 a :: stk => k (.ok ⟨.i64 a :: stk, c.locals, c.store⟩)
    | _ => k .invalid
  | .cvt .f32ReinterpretI32 => fun _ c k =>
    match c.stack with
    | .i32 a :: stk => k (.ok ⟨.f32 a :: stk, c.locals, c.store⟩)
    | _ => k .invalid
  | .cvt .f64ReinterpretI64 => fun _ c k =>
    match c.stack with
    | .i64 a :: stk => k (.ok ⟨.f64 a :: stk, c.locals, c.store⟩)
    | _ => k .invalid
  | .fnum op => fun env c k =>
    match FOp.ofOpcode op with
    | some o =>
      fopK env.host.nan o c.stack (fun stk => k (.ok ⟨stk, c.locals, c.store⟩)) (k (.trap c.store)) (k .invalid)
    | none => k .unsupported
  | .other opc sub imms => fun env c k =>
    match FOp.ofOther opc sub imms with
    | some o =>
      fopK env.host.nan o c.stack (fun stk => k (.ok ⟨stk, c.locals, c.store⟩)) (k (.trap c.store)) (k .invalid)
    | none =>
      match VOp.ofOther opc sub imms with
      | some o =>
        vopK env.host.nan o c.store.mem c.stack (fun stk => k (.ok ⟨stk, c.locals, c.store⟩))
          (fun stk m => k (.ok ⟨stk, c.locals, ⟨m, c.store.globals, c.store.world⟩⟩)) (k (.trap c.store)) (k .invalid)
      | none =>
        match TOp.ofOther opc sub imms with
        | some o =>
          refK env.host.inst o c.stack (fun stk => k (.ok ⟨stk, c.locals, c.store⟩)) (k .invalid)
            (match o.sig env.module with
             | some ft =>
               callRetK ft.results env.module.globalTypes (tableFn env o ((c.stack.take ft.params.length).reverse) c.store)
                 (fun rs m gs w => k (.ok ⟨(encodeTuple ft.results rs).reverse ++ c.stack.drop ft.params.length,
                                           c.locals, ⟨m, encodeTuple env.module.globalTypes gs, w⟩⟩))
                 (fun st => k (.trap st)) (fun x st => k (.exit x st)) (k .oof) (k .invalid) (k .unsupported)
             | none => k .invalid)
        | none => k .unsupported

mutual
  /-- Run an instruction sequence.  The code is the first argument (the function is
      structurally recursive on it) and the answer type is fixed, so that the
      compiled definition is a closed term. -/
  def execK : Instrs → Env σ → Config σ → Kont σ → FRes σ
    | .nil => fun _ c k => k (.ok c)
    | .cons i is => fun env c k => execInstrK i env c (seqK (fun c' => execK is env c' k) k)

  def execInstrK : Instr → Env σ → Config σ → Kont σ → FRes σ
    | .block bt body => fun env c k =>
      execK body env ⟨c.stack.take (env.module.blockParams bt), c.locals, c.store⟩
        (blockK (env.module.blockResults bt) (c.stack.drop (env.module.blockParams bt)) k)
    | .loop bt body => fun env c k =>
      loopK (fun c' k' => execK body env c' k')
        (env.module.blockParams bt) (env.module.blockResults bt)
        (c.stack.drop (env.module.blockParams bt)) k env.fuel
        ⟨c.stack.take (env.module.blockParams bt), c.locals, c.store⟩
    | .ite bt thn els => fun env c k =>
      match c.stack with
      | .i32 v :: stk =>
        bif I32.isZero v then
          execK els env ⟨stk.take (env.module.blockParams bt), c.locals, c.store⟩
            (blockK (env.module.blockResults bt) (stk.drop (env.module.blockParams bt)) k)
        else
          execK thn env ⟨stk.take (env.module.blockParams bt), c.locals, c.store⟩
            (blockK (env.module.blockResults bt) (stk.drop (env.module.blockParams bt)) k)
      | _ => k .invalid
    | i => plainStep i
end

/-- Function exit: the top `n` operands are the results. -/
def finishK (n : Nat) : Res σ → FRes σ
  | .ok c => .ok ((c.stack.take n).reverse) c.store
  | .ret c => .ok ((c.stack.take n).reverse) c.store
  | .br 0 c => .ok ((c.stack.take n).reverse) c.store
  | .br (_+1) _ => .invalid
  | .trap st => .trap st
  | .exit x st => .exit x st
  | .oof => .oof
  | .invalid => .invalid
  | .unsupported => .unsupported

def Module.nResults (m : Module) (ty : Nat) : Nat :=
  match m.types[ty]? with | some ft => ft.results.length | none => 0

/-- Invoke function `f` (function index space) on `args`. -/
def invoke (host : Host σ) : Nat → Module → Nat → List Value → Store σ → FRes σ
  | 0, _, _, _, _ => .oof
  | fuel+1, m, f, args, st =>
    if f < m.nImportedFuncs then hostCall host f args st
    else
      match m.funcs[f - m.nImportedFuncs]? with
      | some fn =>
        execK fn.body ⟨m, invoke host fuel m, host, fuel⟩
          ⟨[], args ++ fn.locals.map ValType.zero, st⟩ (finishK (m.nResults fn.type))
      | none => .invalid

/-- The environment a body of `m` runs in when its caller has `fuel+1`. -/
def mkEnv (m : Module) (host : Host σ) (fuel : Nat) : Env σ := ⟨m, invoke host fuel m, host, fuel⟩

end Wasm2Lean
