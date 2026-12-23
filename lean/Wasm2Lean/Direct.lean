/-
  Wasm2Lean.Direct — a direct-style interpreter and the proof that the
  continuation-passing reference semantics (`Wasm2Lean.Semantics`) computes exactly
  the same thing:

      execK is env c k = k (exec is env c)          (`execK_eq`)
      invoke host fuel m f args st = invokeD host fuel m f args st   (`invoke_eq`)

  The direct-style interpreter is what the test runners execute (its loops are
  tail-recursive, its native stack depth is the Wasm call depth).  Because of the
  theorem, every test it passes is evidence about the CPS semantics that the lifted
  equations are stated against.  Nothing here is trusted.
-/
import Wasm2Lean.Semantics
namespace Wasm2Lean

variable {σ : Type}

/-! ### direct-style counterparts of the continuation combinators -/

/-- Exit of a `block`/`if` (direct style). -/
def blockR (n : Nat) (below : List Value) : Res σ → Res σ
  | .ok c => .ok ⟨c.stack.take n ++ below, c.locals, c.store⟩
  | .br 0 c => .ok ⟨c.stack.take n ++ below, c.locals, c.store⟩
  | .br (l+1) c => .br l c
  | r => r

/-- A loop: iterate `body` while it ends in `br 0` (direct style, tail-recursive). -/
def loopD (body : Config σ → Res σ) (np nr : Nat) (below : List Value) : Nat → Config σ → Res σ
  | 0, _ => .oof
  | f+1, c =>
    match body c with
    | .ok c' => .ok ⟨c'.stack.take nr ++ below, c'.locals, c'.store⟩
    | .br 0 c' => loopD body np nr below f ⟨c'.stack.take np, c'.locals, c'.store⟩
    | .br (l+1) c' => .br l c'
    | r => r

/-! ### writes and calls that leave the store with one owner

  Compiled Lean updates a byte array in place when nothing else refers to it, and copies it
  otherwise.  Since traps carry the store, `storeK op c.store.mem ea v ok (.trap c.store) …`
  builds the trap result, which refers to the memory, before the write: every store then
  copies the whole memory (1.4 ms per store on a memory of 257 pages).  The functions below
  are the same functions (`storeD_eq`, `fillD_eq`, `copyD_eq`, `callD_eq`, `hostCallD_eq`),
  written so that compiled code takes the configuration apart first and tests the bounds
  before it writes.  The CPS semantics is untouched; `plainStep_eq` and `invoke_eq` below
  are proved against it as before. -/

/-! `memory.grow` without the detour of the reference definition.  `Mem.growImpl` appends
    `ByteArray.mk (Array.replicate (n * pageSize) 0)`: as compiled code that is an array of
    boxed bytes, eight times the memory it describes, before it becomes a byte array.  A
    program that asks for two gigabytes (Rust's `Vec::with_capacity` does, when told to)
    exhausts the machine.  Here the zeros are appended a page at a time, bytes to bytes. -/

/-- one page of zeros -/
def zeroPage : ByteArray := ByteArray.mk (Array.replicate Mem.pageSize 0)

/-- `b` followed by `n` pages of zeros -/
def appendPages (b : ByteArray) : Nat → ByteArray
  | 0 => b
  | n+1 => appendPages (b ++ zeroPage) n

theorem appendPages_eq (b : ByteArray) (n : Nat) :
    appendPages b n = b ++ ByteArray.mk (Array.replicate (n * Mem.pageSize) 0) := by
  induction n generalizing b with
  | zero => apply ByteArray.ext; simp [appendPages]
  | succ n ih =>
    rw [appendPages, ih, ByteArray.append_assoc]
    congr 1
    apply ByteArray.ext
    simp only [zeroPage, ByteArray.data_append, Array.replicate_append_replicate]
    congr 1
    rw [Nat.succ_mul, Nat.add_comm]

def growD (m : Mem) (n : Nat) : Option Mem :=
  if m.pages + n ≤ m.maxPages then some ⟨appendPages m.bytes n, m.maxPages⟩ else none

theorem growD_eq (m : Mem) (n : Nat) : growD m n = m.grow n := by
  simp only [growD, Mem.grow_eq, Mem.growImpl, appendPages_eq]

/-- `growK` on `growD` -/
def growKD {α : Type} (m : Mem) (n : BitVec 32) (k : Mem → BitVec 32 → α) : α :=
  match growD m n.toNat with
  | some m' => k m' (BitVec.ofNat 32 m.pages)
  | none => k m 0xFFFFFFFF#32

theorem growKD_eq {α : Type} (m : Mem) (n : BitVec 32) (k : Mem → BitVec 32 → α) :
    growKD m n k = growK m n k := by
  simp only [growKD, growK, growD_eq]
  cases m.grow n.toNat <;> rfl

/-- Write the `n` low bytes of `v` at `ea`: bounds first, then the write. -/
def writeD (n ea v : Nat) (stk locals : List Value) : Store σ → Res σ
  | ⟨⟨bytes, maxPages⟩, globals, world⟩ =>
    if ea + n ≤ bytes.size then
      .ok ⟨stk, locals, ⟨⟨Mem.writeLE bytes ea n v, maxPages⟩, globals, world⟩⟩
    else .trap ⟨⟨bytes, maxPages⟩, globals, world⟩

/-- A store instruction (the direct-style `storeK`, see `storeD_eq`). -/
def storeD (op : StoreOp) (ea : Nat) (v : Value) (stk locals : List Value) (st : Store σ) : Res σ :=
  match op, v with
  | .i32, .i32 x => writeD 4 ea x.toNat stk locals st
  | .i64, .i64 x => writeD 8 ea x.toNat stk locals st
  | .f32, .f32 x => writeD 4 ea x.toNat stk locals st
  | .f64, .f64 x => writeD 8 ea x.toNat stk locals st
  | .i32_8, .i32 x => writeD 1 ea (x.setWidth 8).toNat stk locals st
  | .i32_16, .i32 x => writeD 2 ea (x.setWidth 16).toNat stk locals st
  | .i64_8, .i64 x => writeD 1 ea (x.setWidth 8).toNat stk locals st
  | .i64_16, .i64 x => writeD 2 ea (x.setWidth 16).toNat stk locals st
  | .i64_32, .i64 x => writeD 4 ea (x.setWidth 32).toNat stk locals st
  | _, _ => .invalid

/-- A vector instruction: the stores take the store apart first (`vopD_eq`). -/
def vopD (nan : NanChoice) (o : VOp) (stack locals : List Value) (st : Store σ) : Res σ :=
  match o, stack with
  | .store off, .v128 x :: .i32 a :: stk => writeD 16 (a.toNat + off) x.toNat stk locals st
  | .storeLane .i8x16 off i, .v128 x :: .i32 a :: stk =>
    writeD 1 (a.toNat + off) (V128.get 8 i x).toNat stk locals st
  | .storeLane .i16x8 off i, .v128 x :: .i32 a :: stk =>
    writeD 2 (a.toNat + off) (V128.get 16 i x).toNat stk locals st
  | .storeLane .i32x4 off i, .v128 x :: .i32 a :: stk =>
    writeD 4 (a.toNat + off) (V128.get 32 i x).toNat stk locals st
  | .storeLane .i64x2 off i, .v128 x :: .i32 a :: stk =>
    writeD 8 (a.toNat + off) (V128.get 64 i x).toNat stk locals st
  | o, stack => vopK nan o st.mem stack (fun stk => .ok ⟨stk, locals, st⟩)
      (fun stk m => .ok ⟨stk, locals, ⟨m, st.globals, st.world⟩⟩) (.trap st) .invalid

/-- `memory.fill`: bounds first. -/
def fillD (d : Nat) (v : BitVec 32) (n : Nat) (stk locals : List Value) : Store σ → Res σ
  | ⟨⟨bytes, maxPages⟩, globals, world⟩ =>
    if d + n ≤ bytes.size then
      .ok ⟨stk, locals, ⟨⟨Mem.fillBytes bytes d (UInt8.ofNat (v.toNat % 256)) n, maxPages⟩, globals, world⟩⟩
    else .trap ⟨⟨bytes, maxPages⟩, globals, world⟩

/-- `memory.copy`: bounds first. -/
def copyD (d s n : Nat) (stk locals : List Value) : Store σ → Res σ
  | ⟨⟨bytes, maxPages⟩, globals, world⟩ =>
    if s + n ≤ bytes.size ∧ d + n ≤ bytes.size then
      .ok ⟨stk, locals, ⟨⟨bytes.copySlice s bytes d n, maxPages⟩, globals, world⟩⟩
    else .trap ⟨⟨bytes, maxPages⟩, globals, world⟩

/-- A call of import `f`: the store is taken apart before the host runs. -/
def hostCallD (h : Host σ) (f : Nat) (args : List Value) : Store σ → FRes σ
  | ⟨mem, globals, ⟨hs, trace⟩⟩ =>
    let pages := mem.pages
    match h.call f args mem globals hs with
    | .ok vals m g hs' => .ok vals ⟨m, g, ⟨hs', ⟨.imp f, args, pages, some vals⟩ :: trace⟩⟩
    | .trap m g hs' => .trap ⟨m, g, ⟨hs', ⟨.imp f, args, pages, none⟩ :: trace⟩⟩
    | .exit c m g hs' => .exit c ⟨m, g, ⟨hs', ⟨.imp f, args, pages, none⟩ :: trace⟩⟩
    | .oof => .oof
    | .invalid => .invalid
    | .unsupported => .unsupported

/-- `callFn` with `hostCallD`. -/
def callFnD (env : Env σ) (f : Nat) (args : List Value) (st : Store σ) : FRes σ :=
  if f < env.module.nImportedFuncs then hostCallD env.host f args st else env.call f args st

/-- The return of a call: what is left of the caller's stack and its locals are read before
    the callee runs, so that the callee holds the only reference to the store. -/
def callD (env : Env σ) (ft : FuncType) (run : List Value → Store σ → FRes σ)
    (stack locals : List Value) (st : Store σ) : Res σ :=
  let below := stack.drop ft.params.length
  let args := (stack.take ft.params.length).reverse
  callRetK ft.results env.module.globalTypes (run args st)
    (fun rs m gs w => Res.ok ⟨(encodeTuple ft.results rs).reverse ++ below,
                              locals, ⟨m, encodeTuple env.module.globalTypes gs, w⟩⟩)
    (fun st => Res.trap st) (fun x st => Res.exit x st) .oof .invalid .unsupported

theorem writeD_eq8 (ea : Nat) (x : BitVec 8) (stk locals : List Value) (st : Store σ) :
    writeD 1 ea x.toNat stk locals st =
      optK (st.mem.store8 ea x) (fun m => Res.ok ⟨stk, locals, ⟨m, st.globals, st.world⟩⟩) (.trap st) := by
  obtain ⟨⟨bytes, maxPages⟩, globals, world⟩ := st
  by_cases h : ea + 1 ≤ bytes.size <;>
    simp only [writeD, Mem.store8_eq, Mem.store8Impl, Mem.size, h, ↓reduceIte, optK]

theorem writeD_eq16 (ea : Nat) (x : BitVec 16) (stk locals : List Value) (st : Store σ) :
    writeD 2 ea x.toNat stk locals st =
      optK (st.mem.store16 ea x) (fun m => Res.ok ⟨stk, locals, ⟨m, st.globals, st.world⟩⟩) (.trap st) := by
  obtain ⟨⟨bytes, maxPages⟩, globals, world⟩ := st
  by_cases h : ea + 2 ≤ bytes.size <;>
    simp only [writeD, Mem.store16_eq, Mem.store16Impl, Mem.size, h, ↓reduceIte, optK]

theorem writeD_eq32 (ea : Nat) (x : BitVec 32) (stk locals : List Value) (st : Store σ) :
    writeD 4 ea x.toNat stk locals st =
      optK (st.mem.store32 ea x) (fun m => Res.ok ⟨stk, locals, ⟨m, st.globals, st.world⟩⟩) (.trap st) := by
  obtain ⟨⟨bytes, maxPages⟩, globals, world⟩ := st
  by_cases h : ea + 4 ≤ bytes.size <;>
    simp only [writeD, Mem.store32_eq, Mem.store32Impl, Mem.size, h, ↓reduceIte, optK]

theorem writeD_eq64 (ea : Nat) (x : BitVec 64) (stk locals : List Value) (st : Store σ) :
    writeD 8 ea x.toNat stk locals st =
      optK (st.mem.store64 ea x) (fun m => Res.ok ⟨stk, locals, ⟨m, st.globals, st.world⟩⟩) (.trap st) := by
  obtain ⟨⟨bytes, maxPages⟩, globals, world⟩ := st
  by_cases h : ea + 8 ≤ bytes.size <;>
    simp only [writeD, Mem.store64_eq, Mem.store64Impl, Mem.size, h, ↓reduceIte, optK]

theorem writeD_eq128 (ea : Nat) (x : BitVec 128) (stk locals : List Value) (st : Store σ) :
    writeD 16 ea x.toNat stk locals st =
      optK (st.mem.store128 ea x) (fun m => Res.ok ⟨stk, locals, ⟨m, st.globals, st.world⟩⟩) (.trap st) := by
  obtain ⟨⟨bytes, maxPages⟩, globals, world⟩ := st
  by_cases h : ea + 16 ≤ bytes.size <;>
    simp only [writeD, Mem.store128_eq, Mem.store128Impl, Mem.size, h, ↓reduceIte, optK]

/-- `storeD` is `storeK` on direct-style results. -/
theorem storeD_eq (op : StoreOp) (ea : Nat) (v : Value) (stk locals : List Value) (st : Store σ) :
    storeD op ea v stk locals st =
      storeK op st.mem ea v (fun m => Res.ok ⟨stk, locals, ⟨m, st.globals, st.world⟩⟩) (.trap st) .invalid := by
  cases op <;> cases v <;>
    simp only [storeD, storeK, writeD_eq8, writeD_eq16, writeD_eq32, writeD_eq64]

/-- `vopD` is `vopK` on direct-style results. -/
theorem vopD_eq (nan : NanChoice) (o : VOp) (stack locals : List Value) (st : Store σ) :
    vopD nan o stack locals st =
      vopK nan o st.mem stack (fun stk => Res.ok ⟨stk, locals, st⟩)
        (fun stk m => Res.ok ⟨stk, locals, ⟨m, st.globals, st.world⟩⟩) (.trap st) .invalid := by
  unfold vopD
  split <;> simp only [vopK, writeD_eq8, writeD_eq16, writeD_eq32, writeD_eq64, writeD_eq128]

theorem fillD_eq (d : Nat) (v : BitVec 32) (n : Nat) (stk locals : List Value) (st : Store σ) :
    fillD d v n stk locals st =
      optK (st.mem.fill d v n) (fun m => Res.ok ⟨stk, locals, ⟨m, st.globals, st.world⟩⟩) (.trap st) := by
  obtain ⟨⟨bytes, maxPages⟩, globals, world⟩ := st
  by_cases h : d + n ≤ bytes.size <;>
    simp only [fillD, Mem.fill_eq, Mem.fillImpl, Mem.size, h, ↓reduceIte, optK]

theorem copyD_eq (d s n : Nat) (stk locals : List Value) (st : Store σ) :
    copyD d s n stk locals st =
      optK (st.mem.copy d s n) (fun m => Res.ok ⟨stk, locals, ⟨m, st.globals, st.world⟩⟩) (.trap st) := by
  obtain ⟨⟨bytes, maxPages⟩, globals, world⟩ := st
  by_cases h : s + n ≤ bytes.size ∧ d + n ≤ bytes.size <;>
    simp [copyD, Mem.copy_eq, Mem.copyImpl, Mem.size, h, optK]

theorem hostCallD_eq (h : Host σ) (f : Nat) (args : List Value) (st : Store σ) :
    hostCallD h f args st = hostCall h f args st := by
  obtain ⟨mem, globals, ⟨hs, trace⟩⟩ := st
  simp only [hostCallD, hostCall, hostRes]
  cases h.call f args mem globals hs <;> rfl

theorem callFnD_eq (env : Env σ) (f : Nat) (args : List Value) (st : Store σ) :
    callFnD env f args st = callFn env f args st := by
  simp only [callFnD, callFn, hostCallD_eq]

theorem callD_eq (env : Env σ) (ft : FuncType) (run : List Value → Store σ → FRes σ)
    (stack locals : List Value) (st : Store σ) :
    callD env ft run stack locals st =
      callRetK ft.results env.module.globalTypes (run ((stack.take ft.params.length).reverse) st)
        (fun rs m gs w => Res.ok ⟨(encodeTuple ft.results rs).reverse ++ stack.drop ft.params.length,
                                  locals, ⟨m, encodeTuple env.module.globalTypes gs, w⟩⟩)
        (fun st => Res.trap st) (fun x st => Res.exit x st) .oof .invalid .unsupported := rfl

/-- One instruction that is not a structured control instruction (direct style).
    Mirrors `plainStep` case by case. -/
def step : Instr → Env σ → Config σ → Res σ
  | .unreachable => fun _ c => (.trap c.store)
  | .nop => fun _ c => .ok c
  | .block _ _ => fun _ _ => .invalid
  | .loop _ _ => fun _ _ => .invalid
  | .ite _ _ _ => fun _ _ => .invalid
  | .br l => fun _ c => .br l c
  | .brIf l => fun _ c =>
    match c.stack with
    | .i32 v :: stk =>
      bif I32.isZero v then .ok ⟨stk, c.locals, c.store⟩ else .br l ⟨stk, c.locals, c.store⟩
    | _ => .invalid
  | .brTable ls d => fun _ c =>
    match c.stack with
    | .i32 v :: stk => brTableK v d (fun l => Res.br l ⟨stk, c.locals, c.store⟩) ls 0
    | _ => .invalid
  | .ret => fun _ c => .ret c
  | .call f => fun env c =>
    match env.module.funcType f with
    | some ft =>
      callD env ft (callFnD env f) c.stack c.locals c.store
    | none => .invalid
  | .callIndirect ty tb => fun env c =>
    match env.module.types[ty]?, c.stack with
    | some ft, .i32 i :: stk =>
      callD env ft (callIndirectFn env tb ft i) stk c.locals c.store
    | _, _ => .invalid
  | .drop => fun _ c =>
    match c.stack with
    | _ :: stk => .ok ⟨stk, c.locals, c.store⟩
    | [] => .invalid
  | .select _ => fun _ c =>
    match c.stack with
    | .i32 cnd :: v2 :: v1 :: stk =>
      (match selectV cnd v1 v2 with
       | some v => .ok ⟨v :: stk, c.locals, c.store⟩
       | none => .invalid)
    | _ => .invalid
  | .localGet i => fun _ c =>
    match c.locals[i]? with
    | some v => .ok ⟨v :: c.stack, c.locals, c.store⟩
    | none => .invalid
  | .localSet i => fun _ c =>
    match c.stack with
    | v :: stk => .ok ⟨stk, c.locals.set i v, c.store⟩
    | [] => .invalid
  | .localTee i => fun _ c =>
    match c.stack with
    | v :: stk => .ok ⟨v :: stk, c.locals.set i v, c.store⟩
    | [] => .invalid
  | .globalGet i => fun _ c =>
    match c.store.globals[i]? with
    | some v => .ok ⟨v :: c.stack, c.locals, c.store⟩
    | none => .invalid
  | .globalSet i => fun _ c =>
    match c.stack with
    | v :: stk => .ok ⟨stk, c.locals, ⟨c.store.mem, c.store.globals.set i v, c.store.world⟩⟩
    | [] => .invalid
  | .load op _ off => fun _ c =>
    match c.stack with
    | .i32 a :: stk =>
      loadK op c.store.mem (a.toNat + off) (fun v => Res.ok ⟨v :: stk, c.locals, c.store⟩) ((.trap c.store))
    | _ => .invalid
  | .store op _ off => fun _ c =>
    match c.stack with
    | v :: .i32 a :: stk => storeD op (a.toNat + off) v stk c.locals c.store
    | _ => .invalid
  | .memorySize => fun _ c =>
    .ok ⟨.i32 (BitVec.ofNat 32 c.store.mem.pages) :: c.stack, c.locals, c.store⟩
  | .memoryGrow => fun _ c =>
    match c.stack with
    | .i32 n :: stk =>
      growKD c.store.mem n (fun m r => Res.ok ⟨.i32 r :: stk, c.locals, ⟨m, c.store.globals, c.store.world⟩⟩)
    | _ => .invalid
  | .memoryCopy => fun _ c =>
    match c.stack with
    | .i32 n :: .i32 s :: .i32 d :: stk => copyD d.toNat s.toNat n.toNat stk c.locals c.store
    | _ => .invalid
  | .memoryFill => fun _ c =>
    match c.stack with
    | .i32 n :: .i32 v :: .i32 d :: stk => fillD d.toNat v n.toNat stk c.locals c.store
    | _ => .invalid
  | .i32Const v => fun _ c => .ok ⟨.i32 v :: c.stack, c.locals, c.store⟩
  | .i64Const v => fun _ c => .ok ⟨.i64 v :: c.stack, c.locals, c.store⟩
  | .f32Const v => fun _ c => .ok ⟨.f32 v :: c.stack, c.locals, c.store⟩
  | .f64Const v => fun _ c => .ok ⟨.f64 v :: c.stack, c.locals, c.store⟩
  | .iunop .w32 op => fun _ c =>
    match c.stack with
    | .i32 a :: stk => .ok ⟨.i32 (I32.unop op a) :: stk, c.locals, c.store⟩
    | _ => .invalid
  | .iunop .w64 op => fun _ c =>
    match c.stack with
    | .i64 a :: stk => .ok ⟨.i64 (I64.unop op a) :: stk, c.locals, c.store⟩
    | _ => .invalid
  | .ibinop .w32 op => fun _ c =>
    match c.stack with
    | .i32 b :: .i32 a :: stk =>
      I32.binopK op a b (fun r => Res.ok ⟨.i32 r :: stk, c.locals, c.store⟩) ((.trap c.store))
    | _ => .invalid
  | .ibinop .w64 op => fun _ c =>
    match c.stack with
    | .i64 b :: .i64 a :: stk =>
      I64.binopK op a b (fun r => Res.ok ⟨.i64 r :: stk, c.locals, c.store⟩) ((.trap c.store))
    | _ => .invalid
  | .ieqz .w32 => fun _ c =>
    match c.stack with
    | .i32 a :: stk => .ok ⟨.i32 (I32.ofBool (a == 0#32)) :: stk, c.locals, c.store⟩
    | _ => .invalid
  | .ieqz .w64 => fun _ c =>
    match c.stack with
    | .i64 a :: stk => .ok ⟨.i32 (I32.ofBool (a == 0#64)) :: stk, c.locals, c.store⟩
    | _ => .invalid
  | .irelop .w32 op => fun _ c =>
    match c.stack with
    | .i32 b :: .i32 a :: stk => .ok ⟨.i32 (I32.ofBool (I32.rel op a b)) :: stk, c.locals, c.store⟩
    | _ => .invalid
  | .irelop .w64 op => fun _ c =>
    match c.stack with
    | .i64 b :: .i64 a :: stk => .ok ⟨.i32 (I32.ofBool (I64.rel op a b)) :: stk, c.locals, c.store⟩
    | _ => .invalid
  | .cvt .wrapI64 => fun _ c =>
    match c.stack with
    | .i64 a :: stk => .ok ⟨.i32 (a.setWidth 32) :: stk, c.locals, c.store⟩
    | _ => .invalid
  | .cvt .extendI32S => fun _ c =>
    match c.stack with
    | .i32 a :: stk => .ok ⟨.i64 (a.signExtend 64) :: stk, c.locals, c.store⟩
    | _ => .invalid
  | .cvt .extendI32U => fun _ c =>
    match c.stack with
    | .i32 a :: stk => .ok ⟨.i64 (a.setWidth 64) :: stk, c.locals, c.store⟩
    | _ => .invalid
  | .cvt .i32ReinterpretF32 => fun _ c =>
    match c.stack with
    | .f32 a :: stk => .ok ⟨.i32 a :: stk, c.locals, c.store⟩
    | _ => .invalid
  | .cvt .i64ReinterpretF64 => fun _ c =>
    match c.stack with
    | .f64 a :: stk => .ok ⟨.i64 a :: stk, c.locals, c.store⟩
    | _ => .invalid
  | .cvt .f32ReinterpretI32 => fun _ c =>
    match c.stack with
    | .i32 a :: stk => .ok ⟨.f32 a :: stk, c.locals, c.store⟩
    | _ => .invalid
  | .cvt .f64ReinterpretI64 => fun _ c =>
    match c.stack with
    | .i64 a :: stk => .ok ⟨.f64 a :: stk, c.locals, c.store⟩
    | _ => .invalid
  | .fnum op => fun env c =>
    match FOp.ofOpcode op with
    | some o => fopK env.host.nan o c.stack (fun stk => Res.ok ⟨stk, c.locals, c.store⟩) ((.trap c.store)) .invalid
    | none => .unsupported
  | .other opc sub imms => fun env c =>
    match FOp.ofOther opc sub imms with
    | some o => fopK env.host.nan o c.stack (fun stk => Res.ok ⟨stk, c.locals, c.store⟩) ((.trap c.store)) .invalid
    | none =>
      match VOp.ofOther opc sub imms with
      | some o => vopD env.host.nan o c.stack c.locals c.store
      | none =>
        match TOp.ofOther opc sub imms with
        | some o =>
          refK env.host.inst o c.stack (fun stk => Res.ok ⟨stk, c.locals, c.store⟩) .invalid
            (match o.sig env.module with
             | some ft => callD env ft (tableFn env o) c.stack c.locals c.store
             | none => .invalid)
        | none => .unsupported

mutual
  /-- Run an instruction sequence (direct style). -/
  def exec : Instrs → Env σ → Config σ → Res σ
    | .nil => fun _ c => .ok c
    | .cons i is => fun env c =>
      match execInstr i env c with
      | .ok c' => exec is env c'
      | r => r

  def execInstr : Instr → Env σ → Config σ → Res σ
    | .block bt body => fun env c =>
      blockR (env.module.blockResults bt) (c.stack.drop (env.module.blockParams bt))
        (exec body env ⟨c.stack.take (env.module.blockParams bt), c.locals, c.store⟩)
    | .loop bt body => fun env c =>
      loopD (fun c' => exec body env c')
        (env.module.blockParams bt) (env.module.blockResults bt)
        (c.stack.drop (env.module.blockParams bt)) env.fuel
        ⟨c.stack.take (env.module.blockParams bt), c.locals, c.store⟩
    | .ite bt thn els => fun env c =>
      match c.stack with
      | .i32 v :: stk =>
        bif I32.isZero v then
          blockR (env.module.blockResults bt) (stk.drop (env.module.blockParams bt))
            (exec els env ⟨stk.take (env.module.blockParams bt), c.locals, c.store⟩)
        else
          blockR (env.module.blockResults bt) (stk.drop (env.module.blockParams bt))
            (exec thn env ⟨stk.take (env.module.blockParams bt), c.locals, c.store⟩)
      | _ => .invalid
    | i => step i
end

/-- Invoke function `f` (direct style). -/
def invokeD (host : Host σ) : Nat → Module → Nat → List Value → Store σ → FRes σ
  | 0, _, _, _, _ => .oof
  | fuel+1, m, f, args, st =>
    if f < m.nImportedFuncs then hostCallD host f args st
    else
      match m.funcs[f - m.nImportedFuncs]? with
      | some fn =>
        finishK (m.nResults fn.type)
          (exec fn.body ⟨m, invokeD host fuel m, host, fuel⟩
            ⟨[], args ++ fn.locals.map ValType.zero, st⟩)
      | none => .invalid

/-! ### the continuation combinators commute with an outer continuation -/

theorem optK_comm {α β γ : Type} (k : α → γ) (o : Option β) (f : β → α) (d : α) :
    optK o (fun v => k (f v)) (k d) = k (optK o f d) := by
  cases o <;> rfl

theorem fopK_comm {α γ : Type} (k : α → γ) (nan : NanChoice) (o : FOp) (s : List Value)
    (ok : List Value → α) (trap invalid : α) :
    fopK nan o s (fun stk => k (ok stk)) (k trap) (k invalid) = k (fopK nan o s ok trap invalid) := by
  cases o with
  | rel w op => cases w <;> simp only [fopK] <;> split <;> rfl
  | un w op => cases w <;> simp only [fopK] <;> split <;> rfl
  | bin w op => cases w <;> simp only [fopK] <;> split <;> rfl
  | trunc d s' sg =>
    cases d <;> cases s' <;> simp only [fopK] <;> split <;> first | rfl | exact optK_comm k _ _ _
  | truncSat d s' sg => cases d <;> cases s' <;> simp only [fopK] <;> split <;> rfl
  | convert d s' sg => cases d <;> cases s' <;> simp only [fopK] <;> split <;> rfl
  | demote => simp only [fopK]; split <;> rfl
  | promote => simp only [fopK]; split <;> rfl

theorem refK_comm {α β : Type} (k : α → β) (inst : Nat) (o : TOp) (s : List Value) (ok : List Value → α) (invalid other : α) :
    refK inst o s (fun stk => k (ok stk)) (k invalid) (k other) = k (refK inst o s ok invalid other) := by
  unfold refK
  split <;> first | rfl | (split <;> rfl)

theorem vopK_comm {α γ : Type} (k : α → γ) (nan : NanChoice) (o : VOp) (m : Mem) (s : List Value)
    (ok : List Value → α) (okm : List Value → Mem → α) (trap invalid : α) :
    vopK nan o m s (fun stk => k (ok stk)) (fun stk m' => k (okm stk m')) (k trap) (k invalid) =
      k (vopK nan o m s ok okm trap invalid) := by
  cases o with
  | const v => rfl
  | splat l => simp only [vopK]; split <;> rfl
  | extract l sg i => simp only [vopK]; split <;> first | rfl | (cases l <;> rfl)
  | replace l i => simp only [vopK]; split <;> rfl
  | un op => simp only [vopK]; split <;> rfl
  | bin op => simp only [vopK]; split <;> rfl
  | bitselect => simp only [vopK]; split <;> rfl
  | shift op => simp only [vopK]; split <;> rfl
  | test op => simp only [vopK]; split <;> rfl
  | load op off =>
    simp only [vopK]
    split
    · rcases op with _ | _ | sh | w
      · exact optK_comm k _ _ _
      · exact optK_comm k _ _ _
      · cases sh <;> exact optK_comm k _ _ _
      · cases w <;> exact optK_comm k _ _ _
    · rfl
  | loadLane sh off i =>
    simp only [vopK]; split <;> first | rfl | (cases sh <;> exact optK_comm k _ _ _)
  | store off => simp only [vopK]; split <;> first | rfl | exact optK_comm k _ _ _
  | storeLane sh off i =>
    simp only [vopK]; split <;> first | rfl | (cases sh <;> exact optK_comm k _ _ _)

theorem brTableK_comm {α γ : Type} (k : α → γ) (i : BitVec 32) (d : Nat) (f : Nat → α) :
    ∀ (ls : List Nat) (j : Nat),
      brTableK i d (fun l => k (f l)) ls j = k (brTableK i d f ls j)
  | [], _ => rfl
  | l :: ls, j => by
    simp only [brTableK]
    cases I32.isIdx i j
    · exact brTableK_comm k i d f ls (j+1)
    · rfl

theorem loadK_comm {α γ : Type} (k : α → γ) (op : LoadOp) (m : Mem) (ea : Nat)
    (ok : Value → α) (trap : α) :
    loadK op m ea (fun v => k (ok v)) (k trap) = k (loadK op m ea ok trap) := by
  cases op <;> simp only [loadK] <;> exact optK_comm k _ _ _

theorem storeK_comm {α γ : Type} (k : α → γ) (op : StoreOp) (m : Mem) (ea : Nat) (v : Value)
    (ok : Mem → α) (trap invalid : α) :
    storeK op m ea v (fun m => k (ok m)) (k trap) (k invalid) =
      k (storeK op m ea v ok trap invalid) := by
  cases op <;> cases v <;> simp only [storeK] <;> first | rfl | exact optK_comm k _ _ _

theorem growK_comm {α γ : Type} (k : α → γ) (m : Mem) (n : BitVec 32) (f : Mem → BitVec 32 → α) :
    growK m n (fun m r => k (f m r)) = k (growK m n f) := by
  unfold growK; cases m.grow n.toNat <;> rfl

theorem callRetK_comm {α γ : Type} (k : α → γ) (rts gts : List ValType) (r : FRes σ)
    (ok : Tuple rts → Mem → Tuple gts → World σ → α) (trap : Store σ → α)
    (exit : BitVec 32 → Store σ → α) (oof invalid unsupported : α) :
    callRetK rts gts r (fun a m b w => k (ok a m b w)) (fun st => k (trap st)) (fun x st => k (exit x st))
        (k oof) (k invalid) (k unsupported) =
      k (callRetK rts gts r ok trap exit oof invalid unsupported) := by
  cases r with
  | ok vs st =>
    simp only [callRetK]
    cases decodeTuple rts vs <;> cases decodeTuple gts st.globals <;> rfl
  | trap w => rfl
  | exit x w => rfl
  | oof => rfl
  | invalid => rfl
  | unsupported => rfl

theorem I32.binopK_comm {α γ : Type} (k : α → γ) (op : IBinOp) (a b : BitVec 32)
    (ok : BitVec 32 → α) (trap : α) :
    I32.binopK op a b (fun r => k (ok r)) (k trap) = k (I32.binopK op a b ok trap) := by
  cases op <;> simp only [I32.binopK] <;>
    first
      | rfl
      | (cases I32.isZero b <;> simp only [Bool.cond_true, Bool.cond_false] <;>
          first | rfl | (cases I32.divSOvf a b <;> rfl))

theorem I64.binopK_comm {α γ : Type} (k : α → γ) (op : IBinOp) (a b : BitVec 64)
    (ok : BitVec 64 → α) (trap : α) :
    I64.binopK op a b (fun r => k (ok r)) (k trap) = k (I64.binopK op a b ok trap) := by
  cases op <;> simp only [I64.binopK] <;>
    first
      | rfl
      | (cases I64.isZero b <;> simp only [Bool.cond_true, Bool.cond_false] <;>
          first | rfl | (cases I64.divSOvf a b <;> rfl))

/-! ### the equivalence -/

/-- case analysis on the top one, two or three operands and their types -/
macro "stk1 " s:ident : tactic =>
  `(tactic| rcases $s:ident with _ | ⟨(_ | _ | _ | _ | _), _⟩)
macro "stk2 " s:ident : tactic =>
  `(tactic| rcases $s:ident with _ | ⟨(_ | _ | _ | _ | _), _ | ⟨(_ | _ | _ | _ | _), _⟩⟩)
macro "stk3 " s:ident : tactic =>
  `(tactic| rcases $s:ident with
      _ | ⟨(_ | _ | _ | _ | _), _ | ⟨(_ | _ | _ | _ | _), _ | ⟨(_ | _ | _ | _ | _), _⟩⟩⟩)

/-- A plain instruction in CPS is the continuation applied to the direct-style step. -/
theorem plainStep_eq (i : Instr) (env : Env σ) (c : Config σ) (k : Kont σ) :
    plainStep i env c k = k (step i env c) := by
  obtain ⟨stack, locals, store⟩ := c
  cases i with
  | unreachable => rfl
  | nop => rfl
  | block _ _ => rfl
  | loop _ _ => rfl
  | ite _ _ _ => rfl
  | br _ => rfl
  | brIf l =>
    stk1 stack <;> first | rfl | (simp only [plainStep, step]; cases I32.isZero _ <;> rfl)
  | brTable ls d =>
    stk1 stack <;> first | rfl | (simp only [plainStep, step]; exact brTableK_comm k _ _ _ _ _)
  | ret => rfl
  | call f =>
    simp only [plainStep, step]
    cases env.module.funcType f with
    | none => rfl
    | some ft => simp only [callD_eq, callFnD_eq]; exact callRetK_comm k _ _ _ _ _ _ _ _ _
  | callIndirect ty tb =>
    simp only [plainStep, step]
    cases env.module.types[ty]? with
    | none => rfl
    | some ft => stk1 stack <;> first | rfl | (simp only [callD_eq]; exact callRetK_comm k _ _ _ _ _ _ _ _ _)
  | drop => stk1 stack <;> rfl
  | select =>
    stk3 stack <;> first | rfl | (simp only [plainStep, step]; cases selectV _ _ _ <;> rfl)
  | localGet i =>
    simp only [plainStep, step]
    cases locals[i]? <;> rfl
  | localSet _ => stk1 stack <;> rfl
  | localTee _ => stk1 stack <;> rfl
  | globalGet i =>
    simp only [plainStep, step]
    cases store.globals[i]? <;> rfl
  | globalSet _ => stk1 stack <;> rfl
  | load op al off =>
    stk1 stack <;> first | rfl | (simp only [plainStep, step]; exact loadK_comm k _ _ _ _ _)
  | store op al off =>
    stk2 stack <;> first | rfl | (simp only [plainStep, step, storeD_eq]; exact storeK_comm k _ _ _ _ _ _ _)
  | memorySize => rfl
  | memoryGrow =>
    stk1 stack <;> first | rfl | (simp only [plainStep, step, growKD_eq]; exact growK_comm k _ _ _)
  | memoryCopy =>
    stk3 stack <;> first | rfl | (simp only [plainStep, step, copyD_eq]; exact optK_comm k _ _ _)
  | memoryFill =>
    stk3 stack <;> first | rfl | (simp only [plainStep, step, fillD_eq]; exact optK_comm k _ _ _)
  | i32Const _ => rfl
  | i64Const _ => rfl
  | f32Const _ => rfl
  | f64Const _ => rfl
  | iunop w op => cases w <;> stk1 stack <;> rfl
  | ibinop w op =>
    cases w <;> stk2 stack <;>
      first
        | rfl
        | (simp only [plainStep, step]; exact I32.binopK_comm k _ _ _ _ _)
        | (simp only [plainStep, step]; exact I64.binopK_comm k _ _ _ _ _)
  | ieqz w => cases w <;> stk1 stack <;> rfl
  | irelop w op => cases w <;> stk2 stack <;> rfl
  | cvt op => cases op <;> stk1 stack <;> rfl
  | fnum op =>
    simp only [plainStep, step]
    cases FOp.ofOpcode op with
    | none => rfl
    | some o => exact fopK_comm k _ _ _ _ _ _
  | other opc sub imms =>
    simp only [plainStep, step]
    cases FOp.ofOther opc sub imms with
    | none =>
      simp only []
      cases VOp.ofOther opc sub imms with
      | none =>
        simp only []
        cases TOp.ofOther opc sub imms with
        | none => rfl
        | some o =>
          simp only []
          cases hs : o.sig env.module with
          | none => exact refK_comm k _ _ _ _ _ _
          | some ft =>
            simp only [callD_eq]
            rw [← refK_comm k]
            congr 1
            exact callRetK_comm k _ _ _ _ _ _ _ _ _
      | some o => simp only [vopD_eq]; exact vopK_comm k _ _ _ _ _ _ _ _
    | some o => exact fopK_comm k _ _ _ _ _ _

theorem blockK_eq (n : Nat) (below : List Value) (k : Kont σ) (r : Res σ) :
    blockK n below k r = k (blockR n below r) := by
  cases r with
  | br l c => cases l <;> rfl
  | _ => rfl

theorem seqK_eq (cont : Config σ → FRes σ) (k : Kont σ) (r : Res σ) :
    seqK cont k r = (match r with | .ok c => cont c | r => k r) := by
  cases r <;> rfl

/-- A loop in CPS, given that its body is already known to factor through `body`. -/
theorem loopK_eq (bodyK : Config σ → Kont σ → FRes σ) (body : Config σ → Res σ)
    (h : ∀ c k, bodyK c k = k (body c)) (np nr : Nat) (below : List Value) (k : Kont σ) :
    ∀ (f : Nat) (c : Config σ), loopK bodyK np nr below k f c = k (loopD body np nr below f c)
  | 0, _ => rfl
  | f+1, c => by
    simp only [loopK, loopD, h]
    cases hb : body c with
    | ok c' => rfl
    | br l c' =>
      cases l with
      | zero => simp only [loopStepK]; exact loopK_eq bodyK body h np nr below k f _
      | succ l => rfl
    | ret c' => rfl
    | trap w => rfl
    | exit x w => rfl
    | oof => rfl
    | invalid => rfl
    | unsupported => rfl

mutual
  /-- **The continuation-passing interpreter equals the direct-style one.** -/
  theorem execK_eq : ∀ (is : Instrs) (env : Env σ) (c : Config σ) (k : Kont σ),
      execK is env c k = k (exec is env c)
    | .nil, _, _, _ => rfl
    | .cons i is, env, c, k => by
      simp only [execK, exec]
      rw [execInstrK_eq i env c]
      cases execInstr i env c with
      | ok c' => simp only [seqK]; exact execK_eq is env c' k
      | _ => rfl

  theorem execInstrK_eq : ∀ (i : Instr) (env : Env σ) (c : Config σ) (k : Kont σ),
      execInstrK i env c k = k (execInstr i env c)
    | .block bt body, env, c, k => by
      simp only [execInstrK, execInstr]
      rw [execK_eq body env]
      exact blockK_eq _ _ k _
    | .loop bt body, env, c, k => by
      simp only [execInstrK, execInstr]
      exact loopK_eq _ _ (fun c k => execK_eq body env c k) _ _ _ k _ _
    | .ite bt thn els, env, c, k => by
      simp only [execInstrK, execInstr]
      obtain ⟨stack, locals, store⟩ := c
      stk1 stack <;> first
        | rfl
        | (simp only []
           cases I32.isZero _
           · simp only [Bool.cond_false]; rw [execK_eq thn env]; exact blockK_eq _ _ k _
           · simp only [Bool.cond_true]; rw [execK_eq els env]; exact blockK_eq _ _ k _)
    | .unreachable, env, c, k => plainStep_eq _ env c k
    | .nop, env, c, k => plainStep_eq _ env c k
    | .br _, env, c, k => plainStep_eq _ env c k
    | .brIf _, env, c, k => plainStep_eq _ env c k
    | .brTable _ _, env, c, k => plainStep_eq _ env c k
    | .ret, env, c, k => plainStep_eq _ env c k
    | .call _, env, c, k => plainStep_eq _ env c k
    | .callIndirect _ _, env, c, k => plainStep_eq _ env c k
    | .drop, env, c, k => plainStep_eq _ env c k
    | .select _, env, c, k => plainStep_eq _ env c k
    | .localGet _, env, c, k => plainStep_eq _ env c k
    | .localSet _, env, c, k => plainStep_eq _ env c k
    | .localTee _, env, c, k => plainStep_eq _ env c k
    | .globalGet _, env, c, k => plainStep_eq _ env c k
    | .globalSet _, env, c, k => plainStep_eq _ env c k
    | .load _ _ _, env, c, k => plainStep_eq _ env c k
    | .store _ _ _, env, c, k => plainStep_eq _ env c k
    | .memorySize, env, c, k => plainStep_eq _ env c k
    | .memoryGrow, env, c, k => plainStep_eq _ env c k
    | .memoryCopy, env, c, k => plainStep_eq _ env c k
    | .memoryFill, env, c, k => plainStep_eq _ env c k
    | .i32Const _, env, c, k => plainStep_eq _ env c k
    | .i64Const _, env, c, k => plainStep_eq _ env c k
    | .f32Const _, env, c, k => plainStep_eq _ env c k
    | .f64Const _, env, c, k => plainStep_eq _ env c k
    | .iunop _ _, env, c, k => plainStep_eq _ env c k
    | .ibinop _ _, env, c, k => plainStep_eq _ env c k
    | .ieqz _, env, c, k => plainStep_eq _ env c k
    | .irelop _ _, env, c, k => plainStep_eq _ env c k
    | .cvt _, env, c, k => plainStep_eq _ env c k
    | .fnum _, env, c, k => plainStep_eq _ env c k
    | .other _ _ _, env, c, k => plainStep_eq _ env c k
end

/-- **Invocation in the CPS semantics equals direct-style invocation.** -/
theorem invoke_eq (host : Host σ) : ∀ (fuel : Nat) (m : Module) (f : Nat) (args : List Value)
    (st : Store σ), invoke host fuel m f args st = invokeD host fuel m f args st
  | 0, _, _, _, _ => rfl
  | fuel+1, m, f, args, st => by
    have ih : invoke host fuel m = invokeD host fuel m := by
      funext f args st; exact invoke_eq host fuel m f args st
    simp only [invoke, invokeD, hostCallD_eq]
    split
    · rfl
    · cases m.funcs[f - m.nImportedFuncs]? with
      | none => rfl
      | some fn => simp only []; rw [execK_eq, ih]

end Wasm2Lean
