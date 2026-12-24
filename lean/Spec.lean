/-
  w2lspec — script runner used by the conformance harness (`bench/spec.py`) to run the
  official WebAssembly core test suite against the reference semantics.

  It executes the *direct-style* interpreter (`Wasm2Lean.Direct`), which is proved equal
  to the continuation-passing semantics (`invoke_eq`); `--cps` runs the latter instead.

  Input: a line-based script (one command per line, tokens separated by one space):

      module <slot> <path.wasm>          instantiate into slot
      register <hex-name> <slot>         make the instance importable under this name
      invoke <slot> <hex-field> <val>*   call an exported function
      get <slot> <hex-field>             read an exported global
      decode <path.wasm>                 only decode
      fuel <n>                           fuel for the following invocations
      host zero|trap                     what an imported function does in the following
                                         invocations: return zeros (default), or trap

  Output: one line per command.  The harness compares them with the expectations of the
  `.wast` file; this program does not know what is expected.

  `--link` runs the same scripts on the linking semantics (`Wasm2Lean.Link`): every
  module of the script becomes an instance of one growing program, an import is bound
  to an export of the instance registered under its module name (`Link.link`), and
  every invocation is `Link.callWith`.  Nothing is emulated: `spectest` is a module
  the harness instantiates and registers first.
-/
import Wasm2Lean.Validate
import Wasm2Lean.Run
import Wasm2Lean.Direct
import Wasm2Lean.LinkRun
import Wasm2Lean.SoundnessLink
open Wasm2Lean

namespace SpecRun

structure Inst where
  m : Module
  st : Store Unit

inductive InstRes
  | ok (i : Inst)
  /-- the module needs something this runner cannot provide yet -/
  | nolink (why : String)
  /-- link error in the sense of the specification -/
  | unlinkable (why : String)
  /-- instantiation trapped (segment out of bounds, start function) -/
  | trap (why : String)
  | other (why : String)

def utf8 (s : String) : List Nat := s.toUTF8.toList.map (·.toNat)

def nameStr (bs : List Nat) : String :=
  String.fromUTF8! (ByteArray.mk (bs.map UInt8.ofNat).toArray)

/-- the `spectest` host module of the test suite: globals -/
def spectestGlobal (nm : List Nat) : Option Value :=
  if nm = utf8 "global_i32" then some (.i32 666#32)
  else if nm = utf8 "global_i64" then some (.i64 666#64)
  else if nm = utf8 "global_f32" then some (.f32 0x4426a666#32)
  else if nm = utf8 "global_f64" then some (.f64 0x4084d4cccccccccd#64)
  else none

/-- the `spectest` host module: functions (all return nothing) -/
def spectestFunc (nm : List Nat) : Option FuncType :=
  if nm = utf8 "print" then some ⟨[], []⟩
  else if nm = utf8 "print_i32" then some ⟨[.i32], []⟩
  else if nm = utf8 "print_i64" then some ⟨[.i64], []⟩
  else if nm = utf8 "print_f32" then some ⟨[.f32], []⟩
  else if nm = utf8 "print_f64" then some ⟨[.f64], []⟩
  else if nm = utf8 "print_i32_f32" then some ⟨[.i32, .f32], []⟩
  else if nm = utf8 "print_f64_f64" then some ⟨[.f64, .f64], []⟩
  else none

def limitsMatch (actual imp : Limits) : Bool :=
  decide (imp.min ≤ actual.min) &&
  (match imp.max with
   | none => true
   | some im => match actual.max with | some am => decide (am ≤ im) | none => false)

/-- value of a constant expression; `none` when it is not one this runner evaluates -/
def constExpr? (globals : List Value) (e : Instrs) : Option Value := constVal 0 globals e

def writeBytes (b : ByteArray) (o : Nat) (xs : List Nat) : ByteArray :=
  (xs.foldl (fun (acc : ByteArray × Nat) x => (acc.1.set! acc.2 (UInt8.ofNat x), acc.2 + 1)) (b, o)).1

def spectestHost (m : Module) : Host Unit := zeroHost m

def instantiate (useCps : Bool) (fuel : Nat) (registry : List (List Nat × Nat)) (m : Module) :
    InstRes := Id.run do
  -- imports
  let mut impGlobals : List Value := []
  let mut memLim : Option Limits := none
  for imp in m.imports do
    let isSpectest := imp.module = utf8 "spectest"
    if !isSpectest then
      if (registry.find? (fun r => r.1 = imp.module)).isSome then
        return .nolink s!"import from registered module {nameStr imp.module} (linking)"
      else
        return .unlinkable s!"unknown import module {nameStr imp.module}"
    match imp.desc with
    | .func t =>
      match spectestFunc imp.name, m.types[t]? with
      | some ft, some ft' => if ft ≠ ft' then return .unlinkable "incompatible import type (func)"
      | none, _ => return .unlinkable "unknown import (func)"
      | _, none => return .other "bad type index"
    | .global t mu =>
      match spectestGlobal imp.name with
      | some v =>
        if mu then return .unlinkable "incompatible import type (global mutability)"
        let vt : ValType := match v with | .i32 _ => .i32 | .i64 _ => .i64 | .f32 _ => .f32 | .f64 _ => .f64 | .v128 _ => .v128 | .funcref _ => .funcref | .externref _ => .externref
        if vt ≠ t then return .unlinkable "incompatible import type (global)"
        impGlobals := impGlobals ++ [v]
      | none => return .unlinkable "unknown import (global)"
    | .mem lim =>
      if imp.name ≠ utf8 "memory" then return .unlinkable "unknown import (memory)"
      if !limitsMatch ⟨1, some 2⟩ lim then return .unlinkable "incompatible import type (memory)"
      memLim := some ⟨1, some 2⟩
    | .table rt lim =>
      if imp.name ≠ utf8 "table" then return .unlinkable "unknown import (table)"
      if rt ≠ .funcref || !limitsMatch ⟨10, some 20⟩ lim then
        return .unlinkable "incompatible import type (table)"
      return .nolink "imported table (tables are not part of the store yet)"
  -- globals
  let mut globals := impGlobals
  for g in m.globals do
    match constExpr? globals g.init with
    | some v => globals := globals ++ [v]
    | none => return .nolink "global initialiser is not a plain constant"
  -- tables: only a statically known table 0 has a semantics
  if !m.staticTable then return .nolink "element segment outside the static table model"
  let tableSize := match m.tables with | t :: _ => t.lim.min | [] => 0
  for e in m.elems do
    match e.mode with
    | .active _ (.cons (.i32Const off) .nil) =>
      if off.toNat + e.funcs.length > tableSize then return .trap "out of bounds table access (element segment)"
    | _ => pure ()
  -- memory
  let lim : Limits := match memLim with
    | some l => l
    | none => match m.mems with | l :: _ => l | [] => ⟨0, some 0⟩
  let mut bytes := ByteArray.mk (Array.replicate (lim.min * Mem.pageSize) 0)
  for d in m.datas do
    match d.mode with
    | .active _ off =>
      match constExpr? globals off with
      | some (.i32 o) =>
        if o.toNat + d.bytes.length > bytes.size then return .trap "out of bounds memory access (data segment)"
        bytes := writeBytes bytes o.toNat d.bytes
      | _ => return .nolink "data offset is not a plain i32 constant"
    | _ => pure ()
  let st : Store Unit := ⟨⟨bytes, lim.max.getD 65536⟩, globals, ⟨(), []⟩⟩
  -- start function
  match m.start with
  | none => return .ok ⟨m, st⟩
  | some f =>
    let r := if useCps then invoke (spectestHost m) fuel m f [] st
             else invokeD (spectestHost m) fuel m f [] st
    match r with
    | .ok _ st' => return .ok ⟨m, st'⟩
    | .trap _ => return .trap "start function trapped"
    | .exit _ _ => return .trap "start function exited"
    | .oof => return .other "start function: out of fuel"
    | .invalid => return .other "start function: invalid"
    | .unsupported => return .nolink "start function: instruction without semantics"

def parseVal (s : String) : Option Value := parseValue s

def findExport (m : Module) (kind : Nat) (nm : List Nat) : Option Nat :=
  (m.exports.find? (fun e => e.kind = kind ∧ e.name = nm)).map (·.idx)

structure State where
  insts : Array (Option Inst) := #[]
  registry : List (List Nat × Nat) := []
  fuel : Nat := 100000000
  cps : Bool := false
  /-- imported functions trap (for the regression on stores after a trap) -/
  trapImports : Bool := false

def setSlot {α : Type} (a : Array (Option α)) (i : Nat) (v : Option α) : Array (Option α) :=
  let a := if a.size ≤ i then a ++ Array.replicate (i + 1 - a.size) none else a
  a.set! i v

def readModule (path : String) : IO (Option Module) := do
  let data ← IO.FS.readBinFile path
  return decode (data.toList.map (·.toNat))

def runLine (s : State) (line : String) : IO (State × String) := do
  match line.splitOn " " with
  | ["fuel", n] => return ({ s with fuel := n.toNat?.getD s.fuel }, "ok")
  | ["host", kind] => return ({ s with trapImports := kind == "trap" }, "ok")
  | ["decode", path] =>
    match ← readModule path with
    | some _ => return (s, "decoded")
    | none => return (s, "decode-failed")
  | ["validate", path] =>
    match ← readModule path with
    | none => return (s, "decode-failed")
    | some m => return (s, validity m)
  | ["module", slot, path] =>
    let i := slot.toNat?.getD 0
    match ← readModule path with
    | none => return ({ s with insts := setSlot s.insts i none }, "decode-failed")
    | some m =>
      match instantiate s.cps s.fuel s.registry m with
      | .ok inst => return ({ s with insts := setSlot s.insts i (some inst) }, "instantiated")
      | .nolink why => return ({ s with insts := setSlot s.insts i none }, "nolink " ++ why)
      | .unlinkable why => return ({ s with insts := setSlot s.insts i none }, "unlinkable " ++ why)
      | .trap why => return ({ s with insts := setSlot s.insts i none }, "insttrap " ++ why)
      | .other why => return ({ s with insts := setSlot s.insts i none }, "error " ++ why)
  | ["registerskip", nm] =>
    -- the name exists in the script, but its module was not instantiated here
    return ({ s with registry := (hexBytes nm.toList, 1000000000) :: s.registry }, "ok")
  | ["register", nm, slot] =>
    let i := slot.toNat?.getD 0
    return ({ s with registry := (hexBytes nm.toList, i) :: s.registry }, "registered")
  | "invoke" :: slot :: field :: args =>
    let i := slot.toNat?.getD 0
    match s.insts[i]? with
    | some (some inst) =>
      match findExport inst.m 0 (hexBytes field.toList) with
      | none => return (s, "noexport")
      | some f =>
        let argv := args.filter (· ≠ "") |>.map parseVal
        if argv.any (·.isNone) then return (s, "badarg") else
        let argv := argv.filterMap id
        let h := if s.trapImports then trapHost else spectestHost inst.m
        let r := if s.cps then invoke h s.fuel inst.m f argv inst.st
                 else invokeD h s.fuel inst.m f argv inst.st
        match r with
        | .ok vs st' =>
          return ({ s with insts := s.insts.set! i (some ⟨inst.m, st'⟩) },
                  "ok " ++ " ".intercalate (vs.map Value.show))
        -- a trap rolls nothing back: the instance continues in the store of the trap
        | .trap st' => return ({ s with insts := s.insts.set! i (some ⟨inst.m, st'⟩) }, "trap")
        | .exit _ st' => return ({ s with insts := s.insts.set! i (some ⟨inst.m, st'⟩) }, "exit")
        | .oof => return (s, "oof")
        | .invalid => return (s, "invalid")
        | .unsupported => return (s, "unsupported")
    | _ => return (s, "noinstance")
  | ["get", slot, field] =>
    let i := slot.toNat?.getD 0
    match s.insts[i]? with
    | some (some inst) =>
      match findExport inst.m 3 (hexBytes field.toList) with
      | none => return (s, "noexport")
      | some g =>
        match inst.st.globals[g]? with
        | some v => return (s, "ok " ++ v.show)
        | none => return (s, "noexport")
    | _ => return (s, "noinstance")
  | _ => return (s, "badline")

end SpecRun


/-! ### the same scripts on the linking semantics -/
namespace SpecLink
open SpecRun (utf8 nameStr parseVal readModule setSlot)

structure State where
  /-- the program so far: every module that was linked, under a name of its own -/
  mods : List (List Nat × Module) := []
  layout : Link.Layout := ⟨[], [], [], []⟩
  ps : Link.PState Unit := { mems := [], globals := [], tables := [], hs := (), trace := [] }
  /-- slot of the script → instance of the program -/
  slots : Array (Option Nat) := #[]
  /-- registered name → instance (`none`: the module behind the name was not run), latest first -/
  registry : List (List Nat × Option Nat) := []
  fuel : Nat := 100000000
  cps : Bool := false

/-- the name instance `k` has in the program -/
def instName (k : Nat) : List Nat := utf8 s!"#{k}"

/-- nothing is outside the program in a script; only the NaN choice is read -/
def ext : Nat → Host Unit := fun _ => zeroHost default

def runner (cps : Bool) : Link.Runner Unit := if cps then invoke else invokeD

def currentTables (tables : List (List Ref)) (it : Link.Inst) (m : Module) : Module :=
  let own : List Nat := it.tables.drop (it.tables.length - m.tables.length)
  { m with tables := List.zipWith (fun (t : Table) (a : Nat) => ⟨t.ref, ⟨(tables.getD a []).length, t.lim.max⟩⟩) m.tables own }

/-- A script instantiates a module while the program runs, and an import is matched against
    the memory as it is at that moment.  `Link.link` is static and reads declarations, so
    the runner declares the memory and the tables of a running instance with their current
    sizes. -/
def withCurrentSizes (s : State) : List (List Nat × Module) :=
  s.mods.zipIdx.map fun ((name, m), j) =>
    let m := match s.layout.insts[j]? with | some it => currentTables s.ps.tables it m | none => m
    match s.layout.insts[j]?, m.mems with
    | some it, lim :: rest =>
      match it.mem with
      | some a => (name, { m with mems := { lim with min := (s.ps.mems.getD a Link.emptyMem).pages } :: rest })
      | none => (name, m)
    | _, _ => (name, m)

/-- link one more module into the program and initialise its instance -/
def addModule (s : State) (m : Module) : State × Option Nat × String :=
  -- the registry of the script decides which instance a module name means
  let unknown := m.imports.find? fun imp => (s.registry.find? (·.1 = imp.module)).isNone
  let skipped := m.imports.find? fun imp =>
    match s.registry.find? (·.1 = imp.module) with | some (_, none) => true | _ => false
  match unknown, skipped with
  | some imp, _ => (s, none, s!"unlinkable unknown import module {nameStr imp.module}")
  | none, some imp => (s, none, s!"nolink import from {nameStr imp.module}, which was not run")
  | none, none =>
    let n := s.mods.length
    let m' := { m with imports := m.imports.map fun imp =>
      match s.registry.find? (·.1 = imp.module) with
      | some (_, some k) => { imp with module := instName k }
      | _ => imp }
    let mods' := withCurrentSizes s ++ [(instName n, m')]
    match Link.link ⟨mods'⟩ with
    | .error (.mismatch _ k) => (s, none, s!"unlinkable import {k}: no matching export")
    | .error (.shape _) => (s, none, "nolink more than one memory")
    | .ok layout =>
      -- the side condition of the soundness theorems, on every program the suite links
      if !Link.typed layout then (s, none, "error: the layout does not fit the types of the modules") else
      let init := Link.PState.init layout ()
      let ps0 : Link.PState Unit := { s.ps with
        mems := s.ps.mems ++ init.mems.drop s.ps.mems.length
        globals := s.ps.globals ++ init.globals.drop s.ps.globals.length
        tables := s.ps.tables ++ init.tables.drop s.ps.tables.length
        tmax := s.ps.tmax ++ init.tmax.drop s.ps.tmax.length }
      match Link.initInstWith (runner s.cps) layout.insts ext s.fuel n ps0 with
      | .ok _ ps' => ({ s with mods := mods', layout := layout, ps := ps' }, some n, "instantiated")
      | .trap ps' =>
        -- The instance stays in the program (a shared table may hold its functions), and so
        -- does everything its instantiation did before it trapped: the segments that were
        -- applied, and what its start function wrote, also into the memories and globals
        -- it imports.  The script has no slot for it.
        ({ s with mods := mods', layout := layout, ps := ps' }, none, "insttrap")
      | .exit _ _ => (s, none, "error exit")
      | .oof => (s, none, "error out of fuel")
      | .invalid => (s, none, "error invalid")
      | .unsupported => (s, none, "nolink instantiation needs something without semantics")

def runLine (s : State) (line : String) : IO (State × String) := do
  match line.splitOn " " with
  | ["fuel", n] => return ({ s with fuel := n.toNat?.getD s.fuel }, "ok")
  | ["decode", path] =>
    match ← readModule path with
    | some _ => return (s, "decoded")
    | none => return (s, "decode-failed")
  | ["validate", path] =>
    match ← readModule path with
    | none => return (s, "decode-failed")
    | some m => return (s, validity m)
  | ["module", slot, path] =>
    let i := slot.toNat?.getD 0
    match ← readModule path with
    | none => return ({ s with slots := setSlot s.slots i none }, "decode-failed")
    | some m =>
      let (s', k, r) := addModule s m
      return ({ s' with slots := setSlot s'.slots i k }, r)
  | ["registerskip", nm] =>
    return ({ s with registry := (hexBytes nm.toList, none) :: s.registry }, "ok")
  | ["register", nm, slot] =>
    let i := slot.toNat?.getD 0
    match s.slots[i]? with
    | some (some k) => return ({ s with registry := (hexBytes nm.toList, some k) :: s.registry }, "registered")
    | _ => return ({ s with registry := (hexBytes nm.toList, none) :: s.registry }, "noinstance")
  | "invoke" :: slot :: field :: args =>
    let i := slot.toNat?.getD 0
    match s.slots[i]? with
    | some (some k) =>
      match s.layout.insts[k]? with
      | none => return (s, "noinstance")
      | some it =>
        match Link.findExport it.mod 0 (hexBytes field.toList) with
        | none => return (s, "noexport")
        | some f =>
          let argv := args.filter (· ≠ "") |>.map parseVal
          if argv.any (·.isNone) then return (s, "badarg") else
          let argv := argv.filterMap id
          match Link.callWith (runner s.cps) s.layout.insts ext s.fuel k f argv s.ps with
          | .ok vs ps' => return ({ s with ps := ps' }, "ok " ++ " ".intercalate (vs.map Value.show))
          -- a trap rolls nothing back: the program goes on from the state it left
          | .trap ps' => return ({ s with ps := ps' }, "trap")
          | .exit _ ps' => return ({ s with ps := ps' }, "exit")
          | .oof => return (s, "oof")
          | .invalid => return (s, "invalid")
          | .unsupported => return (s, "unsupported")
    | _ => return (s, "noinstance")
  | ["get", slot, field] =>
    let i := slot.toNat?.getD 0
    match s.slots[i]? with
    | some (some k) =>
      match s.layout.insts[k]? with
      | none => return (s, "noinstance")
      | some it =>
        match Link.findExport it.mod 3 (hexBytes field.toList) with
        | none => return (s, "noexport")
        | some g =>
          match it.globals[g]? with
          | some a =>
            match s.ps.globals[a]? with
            | some v => return (s, "ok " ++ v.show)
            | none => return (s, "noexport")
          | none => return (s, "noexport")
    | _ => return (s, "noinstance")
  | _ => return (s, "badline")

end SpecLink

def main (args : List String) : IO UInt32 := do
  let link := args.contains "--link"
  let cps := args.contains "--cps"
  match args.filter (fun a => a != "--link" && a != "--cps") with
  | [script] =>
    let lines := (← IO.FS.readFile script).splitOn "\n" |>.filter (· ≠ "")
    let out ← IO.getStdout
    if link then
      let mut s : SpecLink.State := { cps := cps }
      for l in lines do
        let (s', r) ← SpecLink.runLine s l
        s := s'
        out.putStrLn r
        out.flush
    else
      let mut s : SpecRun.State := { cps := cps }
      for l in lines do
        let (s', r) ← SpecRun.runLine s l
        s := s'
        out.putStrLn r
        out.flush
    return 0
  | _ => IO.eprintln "usage: w2lspec [--cps] [--link] script.txt"; return 1
