/-
  Wasm2Lean.Contract.Check — the judge behind `lean/CheckContract.lean`.
-/
import Lean.Replay
import Lean.Data.Json
import Lean.Util.Path
import Wasm2Lean.Contract.Claim
import Wasm2Lean.Slice
/-!
Judges the compiled theorem of `wasm2lean prove contract`, in a process of its own:

`lean --run CheckContract.lean SYSROOT_LIB PROJECT_LIB OUT MODULE.wasm contract.json [refuted]`

A contract is a Lean file, and a Lean file can change what later text means.  So nothing that the
contract file defines for the parser or the elaborator is loaded here: the modules `CC2Lean`,
`Contract` and `Proof` are read as plain constants, and no initialiser, notation, macro or option of
theirs takes part.  Then

1. only this library's modules, Lean's own ones and those three may be loaded,
2. Lean's kernel checks every constant of the three again, on top of the library alone,
3. the bytes in the theorem are compared with the file, which is decoded here once more: the index of
   the exported function, `__heap_base` and the start values come from that, and the parameters from
   `contract.json`,
4. the type of `<id>.fulfilled` must be, as an expression, `Fulfilled` of exactly these,
5. the axioms are collected here, and only the three standard ones pass,
6. what the theorem assumes about start values decides the label: `unconditional`, `start-data` for exactly one premise that is the same for
   every function (the data segments hold the bytes of the file, see `outside`), or `conditional`, with the reasons why it is not `start-data`.

With `refuted` as last argument the theorem is `<id>.refuted` and step 4 compares its type with `Refuted` of exactly these
(`refutedE`): the same bytes, export and contract, and the negation of `Holds` for every assumption.  Steps 1, 2, 3 and 5 are the same,
and the answer is `{"label": "refuted"}`.  A refutation has no premises that could weaken it.  `Refuted` alone is also true when an admitted
call traps or does not return, so a second theorem is asked for, `<id>.breaks`, compared in the same way with `Breaks` (`breaksE`): an
admitted call on a new instance returns, and `post` is false.

Adapted from `CheckMain.lean` of ANRGUSC/cortexm2lean.  Prints one line of JSON.  Exit code 1 and
`{"refused": reason}` otherwise.
-/
open Lean Wasm2Lean
namespace Wasm2Lean.Contract.Check

def standard : List Name := [`propext, `Classical.choice, `Quot.sound]

/-- every axiom that `c` depends on -/
partial def axiomsOf (env : Kernel.Environment) (c : Name) : IO (List Name) := do
  let mut seen : NameHashSet := {}
  let mut todo := #[c]
  let mut out := []
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | throw <| .userError s!"unknown constant {n}"
    if ci matches .axiomInfo _ then out := n :: out
    for m in ci.getUsedConstantsAsSet do
      unless seen.contains m do todo := todo.push m
    if let .inductInfo i := ci then todo := todo ++ i.ctors
  return out

/-- Lean's kernel checks the definitions and theorems `new` on top of `env`.  They are added in an order in which each uses only earlier
    ones; the check of a theorem runs beside the others, against what was added before it. -/
partial def checkAll (env : Kernel.Environment) (new : Std.HashMap Name ConstantInfo) : IO Kernel.Environment := do
  let (_, env, tasks, _) ← new.fold (init := pure ((), env, #[], ({} : NameHashSet))) fun st n _ => do let s ← st; go n s
  for (n, t) in tasks do
    if let some e := t.get then throw <| .userError s!"while checking '{n}': {e}"
  return env
where
  go (n : Name) (s : Unit × Kernel.Environment × Array (Name × Task (Option String)) × NameHashSet) :
      IO (Unit × Kernel.Environment × Array (Name × Task (Option String)) × NameHashSet) := do
    let some ci := new[n]? | return s
    if s.2.2.2.contains n || ci.isUnsafe || ci.isPartial then return s
    let mut (_, env, tasks, seen) := s
    seen := seen.insert n
    for m in ci.getUsedConstantsAsSet do
      (_, env, tasks, seen) ← go m ((), env, tasks, seen)
    let msg (e : Kernel.Exception) : String := match e with
      | .unknownConstant _ c => s!"unknown constant {c}"
      | .declTypeMismatch .. | .appTypeMismatch .. | .thmTypeIsNotProp .. => "wrong type"
      | .deterministicTimeout | .excessiveMemory | .deepRecursion | .interrupted => "limit"
      | _ => "refused by the kernel"
    let add (env : Kernel.Environment) (d : Declaration) : IO Kernel.Environment :=
      match env.addDeclCore 0 0 d none with | .ok e => pure e | .error e => throw <| .userError s!"while checking '{n}': {msg e}"
    match ci with
    | .thmInfo i =>
      let before := env
      tasks := tasks.push (n, Task.spawn fun _ => match before.addDeclCore 0 0 (.thmDecl i) none with | .ok _ => none | .error e => some (msg e))
      match env.addDeclWithoutChecking (.thmDecl i) with
      | .ok e => env := e
      | .error e => throw <| .userError s!"while adding '{n}': {msg e}"
    | .defnInfo i => env ← add env (.defnDecl i)
    | .opaqueInfo i => env ← add env (.opaqueDecl i)
    | .axiomInfo i => env ← add env (.axiomDecl i)
    | _ => throw <| .userError s!"'{n}' has no place in a proof file"
    return ((), env, tasks, seen)

/-! ### reading literals -/

def natE? : Expr → Option Nat
  | .lit (.natVal n) => some n
  | e => match e.getAppFnArgs with
    | (``OfNat.ofNat, #[_, .lit (.natVal n), _]) => some n
    | _ => none
partial def listE? {α : Type} (p : Expr → Option α) (e : Expr) : Option (List α) :=
  match e.getAppFnArgs with
  | (``List.nil, #[_]) => some []
  | (``List.cons, #[_, a, r]) => return (← p a) :: (← listE? p r)
  | _ => none
def pairE? (e : Expr) : Option (Nat × Nat) :=
  match e.getAppFnArgs with | (``Prod.mk, #[_, _, a, b]) => return (← natE? a, ← natE? b) | _ => none
def assumeE? (e : Expr) : Option Assume :=
  match e.getAppFnArgs with
  | (``Assume.mk, #[g, d]) => do
    let g ← listE? natE? g
    if d.isConstOf ``Bool.true then some ⟨g, true⟩ else if d.isConstOf ``Bool.false then some ⟨g, false⟩ else none
  | _ => none

/-- the value of `M.bytes`, read from its definition -/
partial def blobOf (env : Kernel.Environment) (e : Expr) : Option Decode.Blob :=
  match e.getAppFnArgs with
  | (``Decode.Blob.leaf, #[x]) => return .leaf (← natE? x)
  | (``Decode.Blob.node, #[l, r]) => return .node (← blobOf env l) (← blobOf env r)
  | (n, #[]) => match env.find? n with | some (.defnInfo d) => blobOf env d.value | _ => none
  | _ => none
def bytesOf (env : Kernel.Environment) (M : Name) : Option (List Nat) := do
  let .defnInfo b ← env.find? (M ++ `bytes) | none
  guard (b.value == mkApp (mkConst ``Decode.File.bytes) (mkConst (M ++ `file)))
  let .defnInfo f ← env.find? (M ++ `file) | none
  match f.value.getAppFnArgs with
  | (``Decode.File.mk, #[t, d, n]) => return Decode.File.bytes ⟨← blobOf env t, ← natE? d, ← natE? n⟩
  | _ => none

/-! ### can a start value change between calls? -/

mutual
partial def anyI (p : Instr → Bool) (i : Instr) : Bool := p i || match i with
  | .block _ b | .loop _ b => anyIs p b
  | .ite _ a b => anyIs p a || anyIs p b
  | _ => false
partial def anyIs (p : Instr → Bool) : Instrs → Bool
  | .nil => false
  | .cons i r => anyI p i || anyIs p r
end
def anyM (m : Module) (p : Instr → Bool) : Bool := m.funcs.any fun f => anyIs p f.body

/-- a value: the start value of the global plus a constant, a constant, or anything -/
inductive AV
  | sp (d : BitVec 32) | k (n : BitVec 32) | any
  deriving BEq, Inhabited
def AV.join (a b : AV) : AV := if a == b then a else .any
/-- the operand stack (what is not listed is unknown), the locals, and the value of the global -/
structure AS where
  stk : List AV
  loc : List AV
  cur : AV
def AS.join (a b : AS) : AS := ⟨[], List.zipWith AV.join a.loc b.loc, a.cur.join b.cur⟩
def joinO : Option AS → Option AS → Option AS
  | some a, some b => some (a.join b)
  | a, none => a
  | none, b => b

/-- Follows all paths of a function; `none` in the state: not reached.  The second result has the states
    of the branches, by depth. -/
partial def runAI (m : Module) (g : Nat) : Instrs → Option AS → Except String (Option AS × List (Option AS))
  | .nil, s => return (s, [])
  | _, none => return (none, [])
  | .cons i r, some s => do
    let (s1, b1) ← one i s
    let (s2, b2) ← runAI m g r s1
    return (s2, merge b1 b2)
where
  merge : List (Option AS) → List (Option AS) → List (Option AS)
    | a :: r, b :: q => joinO a b :: merge r q
    | [], q => q
    | r, [] => r
  jump (l : Nat) (s : AS) : List (Option AS) := List.replicate l none ++ [some s]
  pop (n : Nat) (s : AS) : AS := { s with stk := s.stk.drop n }
  push (v : AV) (s : AS) : AS := { s with stk := v :: s.stk }
  eff (n : Nat) (s : AS) : Option AS × List (Option AS) := (some (push .any (pop n s)), [])
  top (s : AS) : AV := s.stk.headD .any
  after (bt : BlockType) (s : AS) (o : Option AS) : Option AS :=
    o.map fun o => { o with stk := List.replicate (m.blockResults bt) .any ++ s.stk.drop (m.blockParams bt) }
  one (i : Instr) (s : AS) : Except String (Option AS × List (Option AS)) := do
    match i with
    | .unreachable => return (none, [])
    | .nop => return (some s, [])
    | .block bt b =>
      let (e, br) ← runAI m g b (some s)
      return (after bt s (joinO e (br.headD none)), br.drop 1)
    | .loop bt b =>
      -- what the body assigns is unknown at its start; the global has to come back to the same value
      let set (j : Nat) := anyIs (fun i => i == .localSet j || i == .localTee j) b
      let s0 : AS := ⟨[], s.loc.zipIdx.map fun (v, j) => if set j then .any else v, s.cur⟩
      let (e, br) ← runAI m g b (some s0)
      if let some (some t) := br.head? then
        unless t.cur == s.cur && s.cur != .any do throw "a loop changes it"
      return (after bt s e, br.drop 1)
    | .ite bt a b =>
      let s := pop 1 s
      let (e1, b1) ← runAI m g a (some s)
      let (e2, b2) ← runAI m g b (some s)
      let br := merge b1 b2
      return (after bt s (joinO (joinO e1 e2) (br.headD none)), br.drop 1)
    | .br l => return (none, jump l s)
    | .brIf l => let s := pop 1 s; return (some s, jump l s)
    | .brTable ls d => return (none, (d :: ls).foldl (fun a l => merge a (jump l s)) [])
    | .ret => unless s.cur == .sp 0 do throw "a return without its start value"
              return (none, [])
    | .call f => match m.funcType f with
      | some t => return (some { s with stk := List.replicate t.results.length .any ++ s.stk.drop t.params.length }, [])
      | none => throw "call"
    | .callIndirect t _ => match m.types[t]? with
      | some t => return (some { s with stk := List.replicate t.results.length .any ++ s.stk.drop (t.params.length + 1) }, [])
      | none => throw "call"
    | .drop => return (some (pop 1 s), [])
    | .select _ => return eff 3 s
    | .localGet j => return (some (push (s.loc.getD j .any) s), [])
    | .localSet j => return (some { pop 1 s with loc := s.loc.set j (top s) }, [])
    | .localTee j => return (some { s with stk := top s :: s.stk.drop 1, loc := s.loc.set j (top s) }, [])
    | .globalGet j => return (some (push (if j == g then s.cur else .any) s), [])
    | .globalSet j => return (some (if j == g then { pop 1 s with cur := top s } else pop 1 s), [])
    | .load .. | .iunop .. | .ieqz _ | .cvt _ | .memoryGrow => return eff 1 s
    | .store .. => return (some (pop 2 s), [])
    | .memorySize => return eff 0 s
    | .memoryCopy | .memoryFill => return (some (pop 3 s), [])
    | .i32Const n => return (some (push (.k n) s), [])
    | .i64Const _ | .f32Const _ | .f64Const _ => return eff 0 s
    | .ibinop w op =>
      let v : AV := match w, op, s.stk with
        | .w32, .add, .k a :: .sp d :: _ => .sp (d + a)
        | .w32, .add, .sp d :: .k a :: _ => .sp (d + a)
        | .w32, .sub, .k a :: .sp d :: _ => .sp (d - a)
        | _, _, _ => .any
      return (some (push v (pop 2 s)), [])
    | .irelop .. => return eff 2 s
    | .other 0x12 .. | .other 0x13 .. => throw "a tail call leaves the function"
    | .fnum _ | .other .. => return (some { s with stk := [] }, [])

/-- Every function of the module puts global `g` back to its start value before it returns, as compilers
    do with the stack pointer, and nothing outside the module can write it.  An imported function can call
    back while the pointer is lower, which this walk does not follow, so a module that imports a function
    does not get the exemption. -/
def restores (m : Module) (g : Nat) : Bool :=
  !(m.exports.any fun e => e.kind == 3 && e.idx == g) && m.importedGlobalTypes.isEmpty &&
  m.importedFuncTypes.isEmpty &&
  m.funcs.all fun f =>
    let n := match m.types[f.type]? with | some t => t.params.length | none => 0
    !(anyIs (fun i => match i with | .globalSet j => j == g | _ => false) f.body) ||
    match runAI m g f.body (some ⟨[], List.replicate (n + f.locals.length) .any, .sp 0⟩) with
    | .ok (e, br) => ([e] ++ br).all fun s => match s with | some s => s.cur == .sp 0 | none => true
    | .error _ => false

def startOf (m : Module) (g : Nat) : String :=
  match m.globals[g]? with
  | some ⟨_, _, .cons (.i32Const x) .nil⟩ => toString x.toNat
  | some ⟨_, _, .cons (.i64Const x) .nil⟩ => toString x.toNat
  | _ => "?"

/-- does the host have the table (1) or the memory (2) in its hands? -/
def shared (m : Module) (k : Nat) : Bool := m.exports.any (·.kind == k) || m.imports.any fun i => match k, i.desc with
  | 1, .table .. | 2, .mem _ => true | _, _ => false
/-- the module calls through its function table, and the module or the host can change that table -/
def tableOpen (m : Module) : Bool :=
  anyM m (fun i => i matches .callIndirect ..) && (shared m 1 || anyM m fun i => i matches .other ..)

/-- the premises about state that the theorem has, and whether something can break them -/
def premises (m : Module) (A : Assume) : List (String × Bool) :=
  let writes := anyM m fun i => match i with | .store .. | .memoryCopy | .memoryFill | .other .. => true | _ => false
  A.glo.eraseDups.map (fun g =>
    if restores m g then (s!"global {g} (the stack pointer) has its start value {startOf m g}; every function of the module puts it back before it returns, but a call that traps may not", false)
    else (s!"global {g} has its start value {startOf m g}, which an earlier call or the host can change", true)) ++
  (if A.dat then
    if writes || shared m 2 then [("the data segments are in memory as in the file, which an earlier call or the host can change", true)]
    else [("the data segments are in memory as in the file; nothing can write to them", false)] else []) ++
  (if tableOpen m then [("the function table is as in the file, which the module or the host can change", true)] else [])

/-- What keeps a theorem that assumes the data segments out of the class `start-data`; empty if nothing does.

    The class has one premise, the same for every function and computed from the module alone: every active data segment holds the bytes
    of the file.  A stack pointer is not part of it but a condition on every entry, as in an `unconditional` theorem (`restores`).
    Nothing else may be assumed: no other global, and no table that can change.  `Ready.data` says nothing about a segment whose offset
    is not a constant, so a module with such a segment has no theorem in the class.  Nor does the premise say anything about memory
    that starts at zero: no segment names it. -/
def outside (m : Module) (A : Assume) : List String :=
  (A.glo.eraseDups.filter (!restores m ·)).map (s!"global {·} is not part of the fixed premise") ++
  (if tableOpen m then ["the function table is not part of the fixed premise"] else []) ++
  (if m.datas.all fun d => match d.mode with | .active _ (.cons (.i32Const _) .nil) | .passive => true | _ => false then []
    else ["the offset of a data segment is not a constant"])

/-! ### the judgement -/

def width? : String → Option (Nat × Bool)
  | "u8" => some (8, false) | "u16" => some (16, false) | "u32" => some (32, false) | "u64" => some (64, false)
  | "i8" => some (8, true) | "i16" => some (16, true) | "i32" => some (32, true) | "i64" => some (64, true)
  | _ => none

def judge (args : List String) : IO Json := do
  let (sys, lib, out, wasm, cj, neg) ← match args with
    | [sys, lib, out, wasm, cj] => pure (sys, lib, out, wasm, cj, false)
    | [sys, lib, out, wasm, cj, "refuted"] => pure (sys, lib, out, wasm, cj, true)
    | _ => throw <| .userError "usage: see CheckContract.lean"
  let js ← IO.ofExcept (Json.parse (← IO.FS.readFile cj))
  let id ← IO.ofExcept (js.getObjValAs? String "id")
  let ps ← IO.ofExcept (js.getObjValAs? (Array Json) "params")
  let pk ← ps.toList.mapM fun p => do
    let k ← IO.ofExcept (p.getObjValAs? String "kind")
    if k == "region" then pure PK.reg else match width? k with
      | some (w, s) => pure (PK.sc w s)
      | none => throw <| .userError s!"unknown kind {k}"
  let rs ← IO.ofExcept (js.getObjValAs? String "returns")
  let ret ← if rs == "void" then pure none else match width? rs with
    | some (w, _) => pure (some w)
    | none => throw <| .userError s!"unknown kind {rs}"
  -- the file
  let bytes := (← IO.FS.readBinFile wasm).toList.map (·.toNat)
  let some m := decode bytes | throw <| .userError "the file does not decode"
  unless m.start.isNone do throw <| .userError "the module has a start function"
  unless m.importedGlobalTypes.isEmpty do throw <| .userError "the module imports a global"
  let name := ("cc2lean_" ++ id).toUTF8.toList.map (·.toNat)
  let some e := m.exports.find? fun e => e.kind == 0 && e.name == name | throw <| .userError "the function is not exported"
  let hbName := "__heap_base".toUTF8.toList.map (·.toNat)
  let some hg := (m.exports.find? fun e => e.kind == 3 && e.name == hbName).bind (m.globals[·.idx]?) | throw <| .userError "__heap_base is not exported"
  if hg.mutable then throw <| .userError "__heap_base is not constant"
  let hb := heapBase m
  -- the proof
  let M := .str .anonymous ("M_" ++ id)
  let C := .str .anonymous id
  let t := C ++ (if neg then `refuted else `fulfilled)
  searchPathRef.set [sys, lib, out]
  let imp (n : Name) : Lean.Import := { module := n }
  let base ← importModules #[imp `Wasm2Lean, imp `Wasm2Lean.Contract.Auto, imp `Wasm2Lean.Contract.Refute] {}
  let own := [`CC2Lean, `Contract, `Proof]
  let known : NameHashSet := (base.header.moduleNames.foldl (·.insert ·) {} : NameHashSet)
  let mut new : Std.HashMap Name ConstantInfo := {}
  let mut from_ : NameMap Name := {}
  for mn in own do
    let (d, _) ← readModuleData (← findOLean mn)
    for i in d.imports do
      unless known.contains i.module || own.contains i.module do throw <| .userError s!"module {i.module} does not belong here"
    for c in d.constants do
      if new.contains c.name || (base.find? c.name).isSome then throw <| .userError s!"{c.name} is defined twice"
      new := new.insert c.name c
      from_ := from_.insert c.name mn
  -- the two files that define the contract may hold new types, the proof only definitions and theorems
  let inProof (n : Name) := from_.find? n == some `Proof
  let env ← base.toKernelEnv.replay (new.filter fun n _ => !inProof n)
  let env ← checkAll env (new.filter fun n _ => inProof n)
  for (c, mn) in [(M ++ `bytes, `Proof), (M ++ `module, `Proof), (t, `Proof), (C ++ `contract, `Contract), (`CC2Lean.Contract.pre, `CC2Lean),
      (`CC2Lean.Contract.post, `CC2Lean), (`CC2Lean.In.mk, `CC2Lean), (`CC2Lean.Out.mk, `CC2Lean)] do
    unless from_.find? c == some mn do throw <| .userError s!"{c} is not from {mn}"
  unless bytesOf env M == some bytes do throw <| .userError "the theorem is about other bytes than the file has"
  let some (.thmInfo ti) := env.find? t | throw <| .userError s!"{t} is no theorem"
  if neg then
    -- a refutation: `Refuted` of exactly this file, this export and this contract, with nothing left to choose
    unless ti.levelParams.isEmpty && ti.type == refutedE M C name e.idx hb pk ret do throw <| .userError s!"{t} claims something else"
    -- and why: `Breaks`, an admitted call that returns with `post` false.  `Refuted` alone is also true of a call that traps or does not return
    let w := C ++ `breaks
    unless from_.find? w == some `Proof do throw <| .userError s!"{w} is not from Proof: no theorem says that an admitted call returns with the postcondition false"
    let some (.thmInfo wi) := env.find? w | throw <| .userError s!"{w} is no theorem"
    unless wi.levelParams.isEmpty && wi.type == breaksE M C name e.idx hb pk ret do throw <| .userError s!"{w} claims something else"
    let ax := ((← axiomsOf env t) ++ (← axiomsOf env w)).eraseDups
    if let some a := ax.find? (!standard.contains ·) then throw <| .userError s!"{t} uses the axiom {a}"
    return Json.mkObj [("label", "refuted"), ("axioms", toJson ((ax.map toString).mergeSort))]
  unless ti.levelParams.isEmpty && ti.type.isAppOfArity ``Fulfilled 11 do throw <| .userError s!"{t} claims something else"
  let a := ti.type.getAppArgs
  let some A := assumeE? a[5]! | throw <| .userError "the assumptions are not literals"
  let some own := listE? pairE? a[6]! | throw <| .userError "the written ranges are not literals"
  unless ti.type == fulfilledE M C name e.idx hb A own pk ret do throw <| .userError s!"{t} claims something else"
  let ax ← axiomsOf env t
  if let some a := ax.find? (!standard.contains ·) then throw <| .userError s!"{t} uses the axiom {a}"
  let ps := premises m A
  let why := outside m A
  let label := if !ps.any (·.2) then "unconditional" else if A.dat && why.isEmpty then "start-data" else "conditional"
  return Json.mkObj <| [("label", toJson label), ("premises", toJson (ps.map (·.1))), ("written", toJson (own.map fun (a, b) => [a, b])),
    ("axioms", toJson ((ax.map toString).mergeSort))] ++ (if label == "conditional" then [("not_start_data", toJson why)] else [])

def main (args : List String) : IO UInt32 := do
  try IO.println (← judge args).compress; return 0
  catch e => IO.println (Json.mkObj [("refused", toString e)]).compress; return 1
end Wasm2Lean.Contract.Check
