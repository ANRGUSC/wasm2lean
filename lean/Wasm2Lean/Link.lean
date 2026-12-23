/-
  Wasm2Lean.Link — programs of several modules.

  A program is a list of modules, each registered under a name and instantiated in
  order.  An import of a module is bound to an export of an *earlier* instance with
  that module name (a function, the memory, a table or a global), or, when no
  instance has the name, to the outside (the embedder: `ext`).

  Nothing is added to the semantics of a single module.  While instance `i` runs,
  everything that is not instance `i` is its *host*:

      Link.host insts ext fuel i : Host (PState σ)

  The host state is the state of the whole program (`PState`): every memory, every
  global and every table, each at an address, plus the state of the outside and the
  trace of calls to the outside.  A call of an import bound to function `g` of
  instance `j`

    1. writes the memory and the globals of the caller back into the program state
       (`commit`),
    2. takes out what instance `j` sees (`checkout`) and runs `invoke` on its module,
       with `Link.host insts ext (fuel - 1) j` as *its* host,
    3. writes the callee back and hands the caller its memory and globals again —
       which the callee, or anything it called, may have changed: instances can share
       a memory, a global or a table, and a callee can call back into the caller.

  Step 3 is the same whether the callee returned, trapped or exited (`back`): **a trap
  rolls nothing back.**  The store the callee had when it stopped is written to the
  program state; the caller gets its own memory and globals back *from the program
  state* — never from a copy made before the call, which could be older than what the
  callee wrote into a shared memory or global — and stops with that store in turn.  So
  the state a trapped call leaves (`PRes.trap`) holds the latest writes of every
  instance that was running, at every level of the call chain, and the next call into
  the program starts from it.  The same holds for an exit and for a start function
  that traps: what it wrote into a memory or a global it imports stays with the owner.

  `call_indirect` through a table that more than one instance can reach is step 2 on
  the entry of the table (`Host.indirect`); an instance whose table 0 is its own and
  out of reach of the others keeps the static table of the single-module semantics.

  Because each instance sees the others only through `Host`, every theorem a module
  was lifted with (they are stated for every host) holds in every program the module
  is linked into: a module is lifted once.

  `link` is the static part (who is bound to whom, which addresses; it fails when an
  import does not match the export it names), `instantiate` the dynamic one (global
  initialisers, element and data segments in order, start functions, instance by
  instance).

  The instructions that read or write tables and segments (`table.get`, `table.grow`,
  `table.init`, `memory.init`, `elem.drop`, …) act on the program state too: `tableOp`,
  behind `Host.table`.  An active or declarative segment counts as dropped from the start.
  An instance whose code has none of these instructions, and whose table 0 is out of
  reach of the others, keeps the static table.

  `table.grow` is allowed to fail for want of room; here it fails beyond 10,000,000
  entries and otherwise only when the maximum of the table is exceeded.

  Limits of this model, each reported and never guessed: an import whose module name is no instance's is bound to the outside (a function to
  `ext`, a memory, table or global to a fresh, zeroed one); the limits an import is
  matched against are the declared ones (`link` is static).

  This file is trusted for theorems about linked programs, and for nothing else.
-/
import Wasm2Lean.Semantics
set_option linter.unusedVariables false
namespace Wasm2Lean
namespace Link

variable {σ : Type}

/-! ### the static part: instances and addresses -/

/-- what a function import is bound to -/
inductive Target
  /-- function `idx` (function index space) of instance `j` -/
  | inst (j : Nat) (idx : Nat)
  /-- the outside -/
  | ext
  deriving DecidableEq, Repr

/-- An instance after linking: its module and the addresses of what it sees. -/
structure Inst where
  mod : Module
  /-- the function imports, in order -/
  funcs : List Target
  /-- the address of its memory, if it has one -/
  mem : Option Nat
  /-- the addresses of its globals: the whole global index space, imports first -/
  globals : List Nat
  /-- the addresses of its tables: the whole table index space -/
  tables : List Nat
  /-- table 0 is defined by the module, written only by its own element segments at
      constant offsets, no other instance can reach it, and the code of the module has no
      instruction on tables or segments -/
  privTable : Bool
  deriving DecidableEq

/-- A program: (name, module) in the order of instantiation. -/
structure Program where
  mods : List (List Nat × Module)

/-- What `link` allocates. -/
structure Layout where
  insts : List Inst
  /-- per memory address: its limits -/
  mems : List Limits
  /-- per global address: its type -/
  globals : List ValType
  /-- per table address: its limits -/
  tables : List Limits

inductive LinkError
  /-- instance `inst`, import number `imp` (position in the import section): the
      instance it names has no such export, or one of another kind or type -/
  | mismatch (inst imp : Nat)
  /-- a module that the model cannot place: more than one memory -/
  | shape (inst : Nat)
  deriving DecidableEq, Repr

def findExport (m : Module) (kind : Nat) (name : List Nat) : Option Nat :=
  (m.exports.find? fun e => e.kind = kind ∧ e.name = name).map (·.idx)

/-- the latest instance registered under `name` -/
def findInst (done : List (List Nat × Inst)) (name : List Nat) : Option (Nat × Inst) :=
  (done.zipIdx.reverse.find? fun p => p.1.1 = name).map fun p => (p.2, p.1.2)

def limitsOK (have_ want : Limits) : Bool :=
  decide (want.min ≤ have_.min) &&
  match want.max with
  | none => true
  | some wm => match have_.max with
    | some hm => decide (hm ≤ wm)
    | none => false

/-- limits of the memory of `m` (imported or defined), if it has one -/
def memLimits (m : Module) : Option Limits :=
  (m.imports.filterMap (fun i => match i.desc with | .mem l => some l | _ => none) ++ m.mems)[0]?

/-- (type, mutable) of global `g` of `m` -/
def globalDecl (m : Module) (g : Nat) : Option (ValType × Bool) :=
  (m.imports.filterMap (fun i => match i.desc with | .global t mu => some (t, mu) | _ => none) ++
    m.globals.map (fun g => (g.type, g.mutable)))[g]?

/-- (element type, limits) of table `t` of `m` -/
def tableDecl (m : Module) (t : Nat) : Option (ValType × Limits) :=
  (m.imports.filterMap (fun i => match i.desc with | .table r l => some (r, l) | _ => none) ++
    m.tables.map (fun t => (t.ref, t.lim)))[t]?

/-- the state of `link` while the imports of one instance are bound -/
structure Acc where
  funcs : List Target := []
  mem : Option Nat := none
  globals : List Nat := []
  tables : List Nat := []
  lmems : List Limits
  lglobals : List ValType
  ltables : List Limits

/-- bind import number `k` of instance `i` -/
def bindImport (done : List (List Nat × Inst)) (i k : Nat) (m : Module) (imp : Import) (a : Acc) :
    Except LinkError Acc :=
  match findInst done imp.module with
  | some (j, jt) =>
    match imp.desc with
    | .func ty =>
      match findExport jt.mod 0 imp.name with
      | some g =>
        if m.types[ty]?.isSome ∧ m.types[ty]? = jt.mod.funcType g then .ok { a with funcs := a.funcs ++ [.inst j g] }
        else .error (.mismatch i k)
      | none => .error (.mismatch i k)
    | .mem lim =>
      match findExport jt.mod 2 imp.name, jt.mem with
      | some 0, some addr =>
        if limitsOK (a.lmems.getD addr ⟨0, some 0⟩) lim then .ok { a with mem := some addr } else .error (.mismatch i k)
      | _, _ => .error (.mismatch i k)
    | .global t mu =>
      match findExport jt.mod 3 imp.name with
      | some g =>
        match globalDecl jt.mod g, jt.globals[g]? with
        | some d, some addr => if d = (t, mu) then .ok { a with globals := a.globals ++ [addr] } else .error (.mismatch i k)
        | _, _ => .error (.mismatch i k)
      | none => .error (.mismatch i k)
    | .table r lim =>
      match findExport jt.mod 1 imp.name with
      | some t =>
        match tableDecl jt.mod t, jt.tables[t]? with
        | some (r', _), some addr =>
          if r' = r ∧ limitsOK (a.ltables.getD addr ⟨0, some 0⟩) lim = true then .ok { a with tables := a.tables ++ [addr] }
          else .error (.mismatch i k)
        | _, _ => .error (.mismatch i k)
      | none => .error (.mismatch i k)
  | none =>
    -- the outside: a function goes to `ext`, anything else is fresh
    match imp.desc with
    | .func _ => .ok { a with funcs := a.funcs ++ [.ext] }
    | .mem lim => .ok { a with mem := some a.lmems.length, lmems := a.lmems ++ [lim] }
    | .global t _ => .ok { a with globals := a.globals ++ [a.lglobals.length], lglobals := a.lglobals ++ [t] }
    | .table _ lim => .ok { a with tables := a.tables ++ [a.ltables.length], ltables := a.ltables ++ [lim] }

def bindImports (done : List (List Nat × Inst)) (i : Nat) (m : Module) : Nat → List Import → Acc → Except LinkError Acc
  | _, [], a => .ok a
  | k, imp :: r, a =>
    match bindImport done i k m imp a with
    | .ok a' => bindImports done i m (k + 1) r a'
    | .error e => .error e

/-! Two indices of the global index space of an instance can name one global (a global
    imported twice, for instance directly and through a re-export).  The semantics of one
    module keeps a value per index, so such an instance runs its module with every
    `global.get` and `global.set` redirected to the first index of that global.  The module is
    changed only when this occurs for a mutable global. -/

/-- the first index of the global index space with the address of index `g` -/
def canonGlobal (globals : List Nat) (g : Nat) : Nat :=
  match globals[g]? with
  | some a => globals.idxOf a
  | none => g

mutual
  def mapGlobalsI (f : Nat → Nat) : Instr → Instr
    | .block bt b => .block bt (mapGlobalsIs f b)
    | .loop bt b => .loop bt (mapGlobalsIs f b)
    | .ite bt t e => .ite bt (mapGlobalsIs f t) (mapGlobalsIs f e)
    | .globalGet i => .globalGet (f i)
    | .globalSet i => .globalSet (f i)
    | i => i
  def mapGlobalsIs (f : Nat → Nat) : Instrs → Instrs
    | .nil => .nil
    | .cons i is => .cons (mapGlobalsI f i) (mapGlobalsIs f is)
end

/-- two indices of the global index space name one mutable global -/
def aliased (m : Module) (globals : List Nat) : Bool :=
  (List.range globals.length).any fun g =>
    canonGlobal globals g != g && (match globalDecl m g with | some (_, mu) => mu | none => false)

/-- the module an instance runs (the module itself unless `aliased`) -/
def mergeGlobals (m : Module) (globals : List Nat) : Module :=
  if aliased m globals then
    { m with funcs := m.funcs.map fun f => { f with body := mapGlobalsIs (canonGlobal globals) f.body } }
  else m

/-- the module has a table import -/
def importsTable (m : Module) : Bool := m.imports.any fun i => match i.desc with | .table _ _ => true | _ => false

mutual
  /-- the code has an instruction that only the owner of the tables can carry out -/
  def usesTables : Instrs → Bool
    | .nil => false
    | .cons i is => usesTablesI i || usesTables is
  def usesTablesI : Instr → Bool
    | .block _ b => usesTables b
    | .loop _ b => usesTables b
    | .ite _ t e => usesTables t || usesTables e
    | .other opc sub imms => match TOp.ofOther opc sub imms with | some o => !o.pure | none => false
    | _ => false
end

/-- place instance `i`: bind its imports, then allocate what it defines -/
def place (done : List (List Nat × Inst)) (i : Nat) (m : Module) (lm : List Limits) (lg : List ValType) (lt : List Limits) :
    Except LinkError (Inst × List Limits × List ValType × List Limits) :=
  match bindImports done i m 0 m.imports ⟨[], none, [], [], lm, lg, lt⟩ with
  | .error e => .error e
  | .ok a =>
    if m.mems.length + (if a.mem.isSome then 1 else 0) > 1 then .error (.shape i) else
    let (mem, lm') := match a.mem, m.mems with
      | some x, _ => (some x, a.lmems)
      | none, l :: _ => (some a.lmems.length, a.lmems ++ [l])
      | none, [] => (none, a.lmems)
    let globals := a.globals ++ (List.range m.globals.length).map (a.lglobals.length + ·)
    let tables := a.tables ++ (List.range m.tables.length).map (a.ltables.length + ·)
    .ok (⟨mergeGlobals m globals, a.funcs, mem, globals, tables, !importsTable m && m.staticTable && !m.funcs.any fun f => usesTables f.body⟩,
         lm', a.lglobals ++ m.globals.map (·.type), a.ltables ++ m.tables.map (·.lim))

def placeAll : List (List Nat × Module) → List (List Nat × Inst) → List Limits → List ValType → List Limits →
    Except LinkError Layout
  | [], done, lm, lg, lt => .ok ⟨done.map (·.2), lm, lg, lt⟩
  | (name, m) :: r, done, lm, lg, lt =>
    match place done done.length m lm lg lt with
    | .ok (it, lm', lg', lt') => placeAll r (done ++ [(name, it)]) lm' lg' lt'
    | .error e => .error e

/-- an instance keeps the static table of its module only when no other instance sees its table 0 -/
def markShared (insts : List Inst) : List Inst :=
  insts.zipIdx.map fun (it, i) =>
    { it with privTable := it.privTable &&
        !(insts.zipIdx.any fun (jt, j) => j != i && (match it.tables[0]? with | some a => jt.tables.contains a | none => false)) }

/-- **Linking**: bind every import and give every memory, global and table an address. -/
def link (p : Program) : Except LinkError Layout :=
  match placeAll p.mods [] [] [] [] with
  | .ok l => .ok { l with insts := markShared l.insts }
  | .error e => .error e

/-! ### the state of a program -/

/-- a call to the outside: who called which of its imports, with what, and the results
    (`none`: the call trapped or exited) -/
structure XEvent where
  inst : Nat
  func : Nat
  args : List Value
  ret : Option (List Value)

structure PState (σ : Type) where
  mems : List Mem
  globals : List Value
  /-- per table address: the entries, each a function of an instance -/
  tables : List (List (Option (Nat × Nat)))
  /-- the state of the outside -/
  hs : σ
  /-- the calls to the outside, newest first -/
  trace : List XEvent
  /-- per table address: the largest size it may grow to -/
  tmax : List Nat := []
  /-- segments dropped at run time: instance, `true` for an element segment, index -/
  dropped : List (Nat × Bool × Nat) := []

def emptyMem : Mem := ⟨ByteArray.empty, 0⟩

/-- What instance `it` sees: its memory and its globals.  The memory is taken out of the
    program state for the time the instance runs. -/
def checkout (it : Inst) (ps : PState σ) : Mem × List Value × PState σ :=
  let gs := it.globals.map fun a => ps.globals.getD a (.i32 0#32)
  match it.mem with
  | some a => (ps.mems.getD a emptyMem, gs, { ps with mems := ps.mems.set a emptyMem })
  | none => (emptyMem, gs, ps)

/-- write values back by address; where two indices have one address, the first index
    is the one the instance uses (`mergeGlobals`) and its value is the one kept -/
def setGlobals : List Nat → List Value → List Value → List Value
  | a :: as, v :: vs, g => (setGlobals as vs g).set a v
  | _, _, g => g

/-- write the memory and the globals of instance `it` back -/
def commit (it : Inst) (mem : Mem) (globals : List Value) (ps : PState σ) : PState σ :=
  { ps with mems := match it.mem with | some a => ps.mems.set a mem | none => ps.mems
            globals := setGlobals it.globals globals ps.globals }

/-- the callee `it` has stopped with store `st`: write it back, and take out again what
    `caller` sees — its memory and globals as they are *now* in the program state -/
def resume (it caller : Inst) (st : Store (PState σ)) : Mem × List Value × PState σ :=
  checkout caller (commit it st.mem st.globals st.world.hs)

/-- The callee `it` has finished: write it back and resume `caller`.  The three ways of
    finishing differ in nothing but the outcome: a callee that trapped or exited is
    written back exactly like one that returned, and the caller stops with the memory
    and the globals it sees after that. -/
def back (it caller : Inst) (r : FRes (PState σ)) : HRes (PState σ) :=
  match r with
  | .ok vals st =>
    match resume it caller st with
    | (mem, gs, ps) => .ok vals mem gs ps
  | .trap st =>
    match resume it caller st with
    | (mem, gs, ps) => .trap mem gs ps
  | .exit c st =>
    match resume it caller st with
    | (mem, gs, ps) => .exit c mem gs ps
  | .oof => .oof
  | .invalid => .invalid
  | .unsupported => .unsupported

/-- instance `it` (running, with `mem` and `globals`) enters function `g` of `jt`:
    the store the callee starts in -/
def enter (it jt : Inst) (mem : Mem) (globals : List Value) (ps : PState σ) : Store (PState σ) :=
  match checkout jt (commit it mem globals ps) with
  | (m, gs, ps') => ⟨m, gs, ⟨ps', []⟩⟩

/-! ### instructions on tables and segments -/

/-- the largest table this model grows to, when the table declares no smaller maximum -/
def tableCap : Nat := 10000000

/-- a reference as a value of the element type of table `t` of `it` -/
def refVal (it : Inst) (t : Nat) (r : Ref) : Value :=
  match tableDecl it.mod t with
  | some (.externref, _) => .externref r
  | _ => .funcref r

def valRef : Value → Option Ref
  | .funcref r | .externref r => some r
  | _ => none

/-- what is left of element segment `e` of instance `i`: only a passive one, until it is dropped -/
def liveElems (it : Inst) (i : Nat) (ps : PState σ) (e : Nat) : Option (List Ref) :=
  match it.mod.elems[e]? with
  | none => none
  | some s =>
    if s.mode = .passive ∧ (i, true, e) ∉ ps.dropped then some (s.funcs.map fun f => f.map fun x => (i, x))
    else some []

/-- what is left of data segment `d` of instance `i` -/
def liveData (it : Inst) (i : Nat) (ps : PState σ) (d : Nat) : Option (List Nat) :=
  match it.mod.datas[d]? with
  | none => none
  | some s => if s.mode = .passive ∧ (i, false, d) ∉ ps.dropped then some s.bytes else some []

/-- `xs` over the entries of `t` from `o` on -/
def overwrite (t : List Ref) (o : Nat) (xs : List Ref) : List Ref := t.take o ++ xs ++ t.drop (o + xs.length)

/-- `b` with the bytes `xs` from `o` on -/
def writeData (b : ByteArray) (o : Nat) : List Nat → ByteArray
  | [] => b
  | x :: r => writeData (b.set! o (UInt8.ofNat x)) (o + 1) r

/-- Carry out `o` for instance `it`, number `i`, with operands `args` (first operand first).
    The bounds of an operation on a range are checked before anything is written. -/
def tableOp (it : Inst) (i : Nat) (o : TOp) (args : List Value) (mem : Mem) (globals : List Value) (ps : PState σ) :
    HRes (PState σ) :=
  let table (t : Nat) (f : Nat → List Ref → HRes (PState σ)) : HRes (PState σ) :=
    match it.tables[t]? with
    | some a => f a (ps.tables.getD a [])
    | none => .invalid
  let put (a : Nat) (t : List Ref) : PState σ := { ps with tables := ps.tables.set a t }
  match o, args with
  | .tableGet t, [.i32 x] => table t fun _ es =>
    match es[x.toNat]? with
    | some r => .ok [refVal it t r] mem globals ps
    | none => .trap mem globals ps
  | .tableSet t, [.i32 x, v] => table t fun a es =>
    match valRef v with
    | none => .invalid
    | some r => if x.toNat < es.length then .ok [] mem globals (put a (es.set x.toNat r)) else .trap mem globals ps
  | .tableSize t, [] => table t fun _ es => .ok [.i32 (BitVec.ofNat 32 es.length)] mem globals ps
  | .tableGrow t, [v, .i32 n] => table t fun a es =>
    match valRef v with
    | none => .invalid
    | some r =>
      if es.length + n.toNat ≤ min tableCap (ps.tmax.getD a tableCap) then
        .ok [.i32 (BitVec.ofNat 32 es.length)] mem globals (put a (es ++ List.replicate n.toNat r))
      else .ok [.i32 (-1#32)] mem globals ps
  | .tableFill t, [.i32 d, v, .i32 n] => table t fun a es =>
    match valRef v with
    | none => .invalid
    | some r =>
      if d.toNat + n.toNat ≤ es.length then .ok [] mem globals (put a (overwrite es d.toNat (List.replicate n.toNat r)))
      else .trap mem globals ps
  | .tableCopy t u, [.i32 d, .i32 s, .i32 n] => table t fun a es => table u fun _ us =>
    if s.toNat + n.toNat ≤ us.length ∧ d.toNat + n.toNat ≤ es.length then
      .ok [] mem globals (put a (overwrite es d.toNat ((us.drop s.toNat).take n.toNat)))
    else .trap mem globals ps
  | .tableInit e t, [.i32 d, .i32 s, .i32 n] => table t fun a es =>
    match liveElems it i ps e with
    | none => .invalid
    | some xs =>
      if s.toNat + n.toNat ≤ xs.length ∧ d.toNat + n.toNat ≤ es.length then
        .ok [] mem globals (put a (overwrite es d.toNat ((xs.drop s.toNat).take n.toNat)))
      else .trap mem globals ps
  | .elemDrop e, [] => .ok [] mem globals { ps with dropped := (i, true, e) :: ps.dropped }
  | .memoryInit d, [.i32 a, .i32 s, .i32 n] =>
    match liveData it i ps d with
    | none => .invalid
    | some xs =>
      if s.toNat + n.toNat ≤ xs.length ∧ a.toNat + n.toNat ≤ mem.size then
        .ok [] ⟨writeData mem.bytes a.toNat ((xs.drop s.toNat).take n.toNat), mem.maxPages⟩ globals ps
      else .trap mem globals ps
  | .dataDrop d, [] => .ok [] mem globals { ps with dropped := (i, false, d) :: ps.dropped }
  | _, _ => .invalid

/-- A call to the outside, recorded in the trace of the program.  The outside answers
    with the memory and the globals of the caller also when it traps or exits
    (`HRes.trap`, `HRes.exit`); they are passed on as they are. -/
def outside (i f : Nat) (args : List Value) (ps : PState σ) (r : HRes σ) : HRes (PState σ) :=
  match r with
  | .ok vals mem globals hs => .ok vals mem globals { ps with hs := hs, trace := ⟨i, f, args, some vals⟩ :: ps.trace }
  | .trap mem globals hs => .trap mem globals { ps with hs := hs, trace := ⟨i, f, args, none⟩ :: ps.trace }
  | .exit c mem globals hs => .exit c mem globals { ps with hs := hs, trace := ⟨i, f, args, none⟩ :: ps.trace }
  | .oof => .oof
  | .invalid => .invalid
  | .unsupported => .unsupported

/-- the semantics of one module, as a parameter: `invoke`, or anything proved equal to it
    (the runners execute the direct-style interpreter) -/
abbrev Runner (σ : Type) := Host (PState σ) → Nat → Module → Nat → List Value → Store (PState σ) → FRes (PState σ)

/-- The host of instance `i`, over a semantics `run` of one module. -/
def hostWith (run : Runner σ) (insts : List Inst) (ext : Nat → Host σ) : Nat → Nat → Host (PState σ)
  | 0, i =>
    { call := fun _ _ _ _ _ => .oof
      nan := (ext i).nan
      inst := i
      table := match insts[i]? with
        | some it => tableOp it i
        | none => fun _ _ _ _ _ => .invalid
      indirect := match insts[i]? with
        | some it => if it.privTable then none else some (fun _ _ _ _ _ _ _ => .oof)
        | none => none }
  | n + 1, i =>
    match insts[i]? with
    | none => { call := fun _ _ _ _ _ => .invalid, nan := (ext i).nan, indirect := none }
    | some it =>
      { nan := (ext i).nan
        inst := i
        table := tableOp it i
        call := fun f args mem globals ps =>
          match it.funcs[f]? with
          | some (.inst j g) =>
            match insts[j]? with
            | some jt => back jt it (run (hostWith run insts ext n j) n jt.mod g args (enter it jt mem globals ps))
            | none => .invalid
          | some .ext => outside i f args ps ((ext i).call f args mem globals ps.hs)
          | none => .invalid
        indirect := if it.privTable then none else some (fun tb ft x args mem globals ps =>
          match it.tables[tb]? with
          | none => .invalid
          | some ta =>
            match (ps.tables.getD ta [])[x.toNat]? with
            | some (some (j, g)) =>
              match insts[j]? with
              | some jt =>
                if jt.mod.funcType g = some ft then
                  back jt it (run (hostWith run insts ext n j) n jt.mod g args (enter it jt mem globals ps))
                else .trap mem globals ps      -- wrong type: the caller stops as it is
              | none => .invalid
            | _ => .trap mem globals ps) }      -- no entry

/-- **The host of instance `i`: the rest of the program and the outside.**  `fuel` bounds
    the depth of calls between instances (each instance has its own fuel for its calls
    and loops, as in the semantics of one module). -/
def host (insts : List Inst) (ext : Nat → Host σ) : Nat → Nat → Host (PState σ) := hostWith invoke insts ext

/-- The outcome of a call into a program, or of its instantiation.  `trap` and `exit`
    carry the whole program state at that moment, every instance written back: nothing a
    trapped call wrote is lost, and the next call starts from this state. -/
inductive PRes (σ : Type)
  | ok (vals : List Value) (ps : PState σ)
  | trap (ps : PState σ)
  | exit (code : BitVec 32) (ps : PState σ)
  | oof | invalid | unsupported

/-- the instance `it` that was entered from outside has stopped with store `st` -/
def leave (it : Inst) (st : Store (PState σ)) : PState σ := commit it st.mem st.globals st.world.hs

def callWith (run : Runner σ) (insts : List Inst) (ext : Nat → Host σ) (fuel i f : Nat) (args : List Value) (ps : PState σ) : PRes σ :=
  match insts[i]? with
  | none => .invalid
  | some it =>
    match checkout it ps with
    | (m, gs, ps') =>
      match run (hostWith run insts ext fuel i) fuel it.mod f args ⟨m, gs, ⟨ps', []⟩⟩ with
      | .ok vals st => .ok vals (leave it st)
      | .trap st => .trap (leave it st)
      | .exit c st => .exit c (leave it st)
      | .oof => .oof
      | .invalid => .invalid
      | .unsupported => .unsupported

/-- **Call function `f` of instance `i` from outside the program.** -/
def call (insts : List Inst) (ext : Nat → Host σ) (fuel i f : Nat) (args : List Value) (ps : PState σ) : PRes σ :=
  callWith invoke insts ext fuel i f args ps

/-! ### instantiation -/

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

/-- the globals instance `it` sees -/
def view (it : Inst) (ps : PState σ) : List Value := it.globals.map fun a => ps.globals.getD a (.i32 0#32)

/-- the state before any instance is initialised: memories of their minimal size, zeroed;
    globals zero; tables of their minimal size, empty -/
def PState.init (l : Layout) (hs : σ) : PState σ :=
  { mems := l.mems.map fun lim => ⟨ByteArray.mk (Array.replicate (lim.min * Mem.pageSize) 0), lim.max.getD 65536⟩
    globals := l.globals.map ValType.zero
    tables := l.tables.map fun lim => List.replicate lim.min none
    hs := hs
    trace := []
    tmax := l.tables.map fun lim => lim.max.getD tableCap }

/-- evaluate the initialisers of the globals instance `it` defines, in order -/
def initGlobals (it : Inst) (i : Nat) : Nat → List Global → PState σ → Option (PState σ)
  | _, [], ps => some ps
  | k, g :: r, ps =>
    match constVal i (view it ps) g.init, it.globals[k]? with
    | some v, some a => initGlobals it i (k + 1) r { ps with globals := ps.globals.set a v }
    | _, _ => none

def writeEntries (t : List (Option (Nat × Nat))) (o : Nat) (i : Nat) : List (Option Nat) → List (Option (Nat × Nat))
  | [] => t
  | f :: r => writeEntries (t.set o (f.map fun x => (i, x))) (o + 1) i r

inductive Seg (σ : Type)
  | ok (ps : PState σ)
  /-- a segment does not fit: instantiation traps -/
  | trap (ps : PState σ)
  | unsupported

/-- apply the active element segments of instance `i`, in order -/
def initElems (it : Inst) (i : Nat) : List Elem → PState σ → Seg σ
  | [], ps => .ok ps
  | e :: r, ps =>
    match e.mode with
    | .active tb off =>
      match constVal i (view it ps) off, it.tables[tb]? with
      | some (.i32 o), some ta =>
        let t := ps.tables.getD ta []
        if o.toNat + e.funcs.length ≤ t.length then
          initElems it i r { ps with tables := ps.tables.set ta (writeEntries t o.toNat i e.funcs) }
        else .trap ps
      | _, _ => .unsupported
    | _ => initElems it i r ps

/-- apply the active data segments of the instance, in order -/
def initDatas (it : Inst) (i : Nat) : List Data → PState σ → Seg σ
  | [], ps => .ok ps
  | d :: r, ps =>
    match d.mode with
    | .active _ off =>
      match constVal i (view it ps) off, it.mem with
      | some (.i32 o), some a =>
        let m := ps.mems.getD a emptyMem
        if o.toNat + d.bytes.length ≤ m.size then
          initDatas it i r { ps with mems := ps.mems.set a ⟨writeData m.bytes o.toNat d.bytes, m.maxPages⟩ }
        else .trap ps
      | _, _ => .unsupported
    | _ => initDatas it i r ps

/-- initialise instance `i`: globals, element segments, data segments, start function -/
def initInstWith (run : Runner σ) (insts : List Inst) (ext : Nat → Host σ) (fuel i : Nat) (ps : PState σ) : PRes σ :=
  match insts[i]? with
  | none => .invalid
  | some it =>
    match initGlobals it i (it.globals.length - it.mod.globals.length) it.mod.globals ps with
    | none => .unsupported
    | some ps1 =>
      match initElems it i it.mod.elems ps1 with
      | .trap ps2 => .trap ps2
      | .unsupported => .unsupported
      | .ok ps2 =>
        match initDatas it i it.mod.datas ps2 with
        | .trap ps3 => .trap ps3
        | .unsupported => .unsupported
        | .ok ps3 =>
          match it.mod.start with
          | none => .ok [] ps3
          | some f => callWith run insts ext fuel i f [] ps3

/-- initialise instances `i`, `i + 1`, …, `i + n - 1` -/
def initFromWith (run : Runner σ) (insts : List Inst) (ext : Nat → Host σ) (fuel : Nat) : Nat → Nat → PState σ → PRes σ
  | 0, _, ps => .ok [] ps
  | n + 1, i, ps =>
    match initInstWith run insts ext fuel i ps with
    | .ok _ ps' => initFromWith run insts ext fuel n (i + 1) ps'
    | r => r

def instantiateWith (run : Runner σ) (l : Layout) (ext : Nat → Host σ) (fuel : Nat) (hs : σ) : PRes σ :=
  initFromWith run l.insts ext fuel l.insts.length 0 (PState.init l hs)

/-- **Instantiate the program**: every instance in order. -/
def instantiate (l : Layout) (ext : Nat → Host σ) (fuel : Nat) (hs : σ) : PRes σ :=
  instantiateWith invoke l ext fuel hs

/-! ### what a call between instances is

  The equations a proof about a linked program rewrites with: a call of an import
  bound to another instance is `invoke` on the other module. -/

theorem host_call_inst (insts : List Inst) (ext : Nat → Host σ) (n i f j g : Nat) (it jt : Inst)
    (hi : insts[i]? = some it) (hf : it.funcs[f]? = some (.inst j g)) (hj : insts[j]? = some jt)
    (args : List Value) (mem : Mem) (globals : List Value) (ps : PState σ) :
    (host insts ext (n + 1) i).call f args mem globals ps =
      back jt it (invoke (host insts ext n j) n jt.mod g args (enter it jt mem globals ps)) := by
  simp only [host, hostWith, hi, hf, hj]

theorem host_call_ext (insts : List Inst) (ext : Nat → Host σ) (n i f : Nat) (it : Inst)
    (hi : insts[i]? = some it) (hf : it.funcs[f]? = some .ext)
    (args : List Value) (mem : Mem) (globals : List Value) (ps : PState σ) :
    (host insts ext (n + 1) i).call f args mem globals ps =
      outside i f args ps ((ext i).call f args mem globals ps.hs) := by
  simp only [host, hostWith, hi, hf]

/-- a call into the program from outside is `invoke` on the module of the instance, with
    the rest of the program as its host -/
theorem call_inst (insts : List Inst) (ext : Nat → Host σ) (fuel i f : Nat) (args : List Value) (ps : PState σ)
    (it : Inst) (hi : insts[i]? = some it) :
    call insts ext fuel i f args ps =
      match invoke (host insts ext fuel i) fuel it.mod f args
          ⟨(checkout it ps).1, (checkout it ps).2.1, ⟨(checkout it ps).2.2, []⟩⟩ with
      | .ok vals st => .ok vals (leave it st)
      | .trap st => .trap (leave it st)
      | .exit c st => .exit c (leave it st)
      | .oof => .oof
      | .invalid => .invalid
      | .unsupported => .unsupported := by
  simp only [call, callWith, hi, host]

/-- an instance with a private table has no `indirect` hook: its frame contracts
    (which ask for `host.indirect = none`) hold inside the program -/
theorem host_indirect_priv (insts : List Inst) (ext : Nat → Host σ) (n i : Nat) (it : Inst)
    (hi : insts[i]? = some it) (hp : it.privTable = true) : (host insts ext n i).indirect = none := by
  cases n with
  | zero => simp only [host, hostWith, hi, hp, ite_true]
  | succ n => simp only [host, hostWith, hi, hp, ite_true]

end Link
end Wasm2Lean
