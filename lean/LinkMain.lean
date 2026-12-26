/-
  w2llink — run a program of several modules on the linking semantics (Wasm2Lean.Link)

      w2llink [options] NAME=FILE.wasm ... --invoke EXPORT [ARG ...]
      w2llink [options] NAME=FILE.wasm ... --wasi [-- ARG ...]

  The modules are instantiated in the order given, each registered under NAME; an
  import of a later module is bound to an export of an earlier one with that module
  name, or to the outside.  The outside is the WASI model (`wasi_snapshot_preview1`;
  any other function import has no semantics).

  `--invoke`: call an exported function of the last module; arguments and results are
  written `i32:N`, `i64:N`, `f32:BITS`, `f64:BITS`.  Prints `ok v ...`, `trap`,
  `exit N`, `link error ...` or `instantiate: ...`.
  `--wasi`: call `_start` of the last module; standard output, standard error and the
  exit status are the program's (134 for a trap).

      --fuel N        bound on calls, loop iterations and calls between instances (default 10^11)
      --nan x86|arm|canonical
      --base          the WASI model of 34 functions (`Wasi.host`) instead of the one with all 46
      --strict        the WASI model traps on a pointer out of bounds (as wasmtime does)
      --cps           run the continuation-passing semantics itself (slow, deep native stack)
      --stdin FILE --env K=V --dir DIR --out-dir DIR --argv0 NAME     as for w2lwasi
      --show-link     print what every import is bound to
      --then NAME:EXPORT   (repeatable, before --invoke / --wasi) afterwards — whether the call
                      returned, trapped or exited, and also when the instantiation trapped — call
                      this exported function of the instance registered as NAME, without arguments,
                      on the program state that was left.  A trap rolls nothing back in any
                      instance, and this is how one looks.  The outcomes are the list "then" of
                      the report and are printed as `then NAME:EXPORT: ok v ...` on standard error.
      --report FILE   write {"status": "ok" | "exit" | "trap" | "error", "code": N, "outside_calls": N,
                      "then": [...]} to FILE
-/
import Wasm2Lean.Run
import Wasm2Lean.WasiSnapshot
import Wasm2Lean.LinkRun
open Wasm2Lean

structure LOpts where
  mods : List (String × String) := []
  invoke : Option (String × List String) := none
  wasi : Bool := false
  args : List String := []
  stdin : Option String := none
  env : List String := []
  dir : Option String := none
  outDir : Option String := none
  argv0 : String := "prog"
  fuel : Nat := 100000000000
  cps : Bool := false
  strict : Bool := false
  base : Bool := false
  showLink : Bool := false
  report : Option String := none
  thens : List String := []
  nan : NanChoice := nanX86

partial def parseL (o : LOpts) : List String → Except String LOpts
  | [] => .ok o
  | "--stdin" :: f :: r => parseL { o with stdin := some f } r
  | "--env" :: kv :: r => parseL { o with env := o.env ++ [kv] } r
  | "--dir" :: d :: r => parseL { o with dir := some d } r
  | "--out-dir" :: d :: r => parseL { o with outDir := some d } r
  | "--argv0" :: a :: r => parseL { o with argv0 := a } r
  | "--report" :: f :: r => parseL { o with report := some f } r
  | "--then" :: e :: r => parseL { o with thens := o.thens ++ [e] } r
  | "--cps" :: r => parseL { o with cps := true } r
  | "--base" :: r => parseL { o with base := true } r
  | "--strict" :: r => parseL { o with strict := true } r
  | "--show-link" :: r => parseL { o with showLink := true } r
  | "--fuel" :: n :: r =>
    match n.toNat? with
    | some k => parseL { o with fuel := k } r
    | none => .error "--fuel: not a number"
  | "--nan" :: n :: r =>
    match nanByName n with
    | some c => parseL { o with nan := c } r
    | none => .error "--nan: x86, arm or canonical"
  | "--invoke" :: e :: r => .ok { o with invoke := some (e, r) }
  | "--wasi" :: "--" :: r => .ok { o with wasi := true, args := r }
  | "--wasi" :: r => parseL { o with wasi := true } r
  | a :: r =>
    match a.splitOn "=" with
    | [n, f] => parseL { o with mods := o.mods ++ [(n, f)] } r
    | _ => .error s!"unexpected argument {a}"

def bytesOfS (s : String) : List UInt8 := s.toUTF8.toList
def natsOf (s : String) : List Nat := s.toUTF8.toList.map (·.toNat)
def strOfN (l : List Nat) : String := String.fromUTF8! (ByteArray.mk (l.map UInt8.ofNat).toArray)

def showTarget (names : List String) : Link.Target → String
  | .inst j g => s!"{names.getD j "?"}.func[{g}]"
  | .ext => "outside"

def jsonStrL (s : String) : String :=
  "\"" ++ String.join (s.toList.map fun c =>
    if c = '"' then "\\\"" else if c = '\\' then "\\\\" else if c.toNat < 32 then "?" else c.toString) ++ "\""

/-- the readers of `--then`, each on the state the previous outcome left -/
def runThens {σ : Type} (o : LOpts) (names : List String) (run : Link.Runner σ) (insts : List Link.Inst)
    (ext : Nat → Host σ) (ps : Link.PState σ) : Link.PState σ × List String := Id.run do
  let mut ps := ps
  let mut out : List String := []
  for t in o.thens do
    match t.splitOn ":" with
    | [n, e] =>
      -- the latest instance registered under the name, as `Link.findInst` chooses
      match (names.zipIdx.reverse.find? fun p => p.1 = n).map (·.2) with
      | none => out := out ++ ["no such instance"]
      | some j =>
        match insts[j]? with
        | none => out := out ++ ["no such instance"]
        | some it =>
          match Link.findExport it.mod 0 (natsOf e) with
          | none => out := out ++ ["no such export"]
          | some f =>
            match Link.callWith run insts ext o.fuel j f [] ps with
            | .ok vals ps' => out := out ++ ["ok" ++ String.join (vals.map fun v => " " ++ v.show)]; ps := ps'
            | .trap ps' => out := out ++ ["trap"]; ps := ps'
            | .exit c ps' => out := out ++ [s!"exit {c.toNat}"]; ps := ps'
            | .oof => out := out ++ ["out of fuel"]
            | .invalid => out := out ++ ["invalid"]
            | .unsupported => out := out ++ ["unsupported"]
    | _ => out := out ++ ["--then wants NAME:EXPORT"]
  return (ps, out)

def report (o : LOpts) (status : String) (code : Nat) (calls : Nat) (thens : List String := []) : IO Unit := do
  for (t, r) in o.thens.zip thens do
    IO.eprintln s!"then {t}: {r}"
  if let some f := o.report then
    IO.FS.writeFile f (s!"\{\"status\": \"{status}\", \"code\": {code}, \"outside_calls\": {calls}, \"then\": [" ++
      ", ".intercalate (thens.map jsonStrL) ++ "]}\n")

/-- Instantiate the program with `ext` as its outside, from the state `hs0`, and run it.
    `full` shows the state of the outside as one of the larger WASI model. -/
def execute {σ : Type} (o : LOpts) (names : List String) (layout : Link.Layout) (host : Module → Host σ) (hs0 : σ)
    (full : σ → WasiFull.State) : IO UInt32 := do
  let ext : Nat → Host σ := fun i =>
    match layout.insts[i]? with
    | some it => host it.mod
    | none => host default
  let run : Link.Runner σ := if o.cps then invoke else invokeD
  let last := layout.insts.length - 1
  match Link.instantiateWith run layout ext o.fuel hs0 with
  | .trap ps =>
    -- the instances stay, with everything the instantiation did before it trapped
    let (ps, thens) := runThens o names run layout.insts ext ps
    Wasi.emit o.outDir (full ps.hs)
    report o "trap" 134 ps.trace.length thens
    if o.wasi then IO.eprintln "w2llink: wasm trap" else IO.println "instantiate: trap"
    return 134
  | .exit c ps =>
    let (ps, thens) := runThens o names run layout.insts ext ps
    Wasi.emit o.outDir (full ps.hs)
    report o "exit" c.toNat ps.trace.length thens
    if !o.wasi then IO.println s!"instantiate: exit {c.toNat}"
    return c.toNat.toUInt32
  | .oof => IO.println "instantiate: out of fuel"; return 2
  | .invalid => IO.println "instantiate: invalid"; return 2
  | .unsupported => IO.println "instantiate: unsupported"; return 2
  | .ok _ ps =>
    let (ename, eargs) := match o.invoke with
      | some (e, a) => (e, a.filterMap parseValue)
      | none => ("_start", [])
    match layout.insts[last]? with
    | none => IO.println "no module"; return 2
    | some it =>
      match Link.findExport it.mod 0 (natsOf ename) with
      | none => IO.println s!"no exported function {ename}"; return 2
      | some f =>
        match Link.callWith run layout.insts ext o.fuel last f eargs ps with
        | .ok vals ps' =>
          let (ps', thens) := runThens o names run layout.insts ext ps'
          Wasi.emit o.outDir (full ps'.hs)
          report o (if o.wasi then "exit" else "ok") 0 ps'.trace.length thens
          if !o.wasi then IO.println ("ok " ++ " ".intercalate (vals.map Value.show))
          return 0
        | .trap ps' =>
          let (ps', thens) := runThens o names run layout.insts ext ps'
          Wasi.emit o.outDir (full ps'.hs)
          report o "trap" 134 ps'.trace.length thens
          if o.wasi then IO.eprintln "w2llink: wasm trap" else IO.println "trap"
          return 134
        | .exit c ps' =>
          let (ps', thens) := runThens o names run layout.insts ext ps'
          Wasi.emit o.outDir (full ps'.hs)
          report o "exit" c.toNat ps'.trace.length thens
          if !o.wasi then IO.println s!"exit {c.toNat}"
          return c.toNat.toUInt32
        | .oof => IO.println "out of fuel"; return 2
        | .invalid => IO.println "invalid"; return 2
        | .unsupported => IO.println "unsupported"; return 2

def main (argv : List String) : IO UInt32 := do
  match parseL {} argv with
  | .error e => IO.eprintln e; return 2
  | .ok o =>
  if o.mods.isEmpty then
    IO.eprintln "usage: w2llink [options] NAME=FILE.wasm ... (--invoke EXPORT [ARG ...] | --wasi [-- ARG ...])"
    return 2
  let mut mods : List (List Nat × Module) := []
  for (n, f) in o.mods do
    let data ← IO.FS.readBinFile f
    match decode (data.toList.map (·.toNat)) with
    | none => IO.eprintln s!"w2llink: decode failed: {f}"; return 2
    | some m => mods := mods ++ [(natsOf n, m)]
  let names := o.mods.map (·.1)
  match Link.link ⟨mods⟩ with
  | .error (.mismatch i k) =>
    IO.println s!"link error: module {names.getD i "?"}, import {k}: no matching export"
    return 3
  | .error (.shape i) =>
    IO.println s!"link error: module {names.getD i "?"}: more than one memory"
    return 3
  | .ok layout =>
  if o.showLink then
    for (it, i) in layout.insts.zipIdx do
      IO.eprintln s!"{names.getD i "?"}: memory {it.mem}, globals {it.globals}, tables {it.tables}, own static table: {it.privTable}"
      let fimps := Wasi.funcImports it.mod
      for (t, f) in it.funcs.zipIdx do
        let nm := match fimps[f]? with | some im => strOfN im.module ++ "." ++ strOfN im.name | none => "?"
        IO.eprintln s!"  import {f} {nm} -> {showTarget names t}"
  let stdin ← match o.stdin with
    | some f => do pure (← IO.FS.readBinFile f).toList
    | none => pure []
  let snap ← match o.dir with
    | some d => Wasi.loadSnapshot d
    | none => pure ({} : Wasi.Snapshot)
  let hs0 := Wasi.State.init ((o.argv0 :: o.args).map bytesOfS) (o.env.map bytesOfS) stdin snap.files snap.dirs
    (directorySizes := snap.directorySizes)
  if o.base then execute o names layout (fun m => Wasi.host m o.nan o.strict) hs0 WasiFull.State.init
  else execute o names layout (fun m => WasiFull.host m o.nan o.strict) (WasiFull.State.init hs0) id
