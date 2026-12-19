/-
  w2lwasi — run a WASI preview 1 program on the reference semantics and the WASI model.

    w2lwasi [options] prog.wasm [args...]

      --stdin FILE      standard input of the program (default: empty)
      --env K=V         an environment variable (repeatable)
      --dir DIR         the files of DIR become the preopened directory
      --preopen NAME    name of the preopened directory (default "/")
      --out-dir DIR     write the files of the final state here
      --argv0 NAME      argv[0] (default: the name of the wasm file)
      --report FILE     write a JSON report: outcome, host calls per import, faults
      --then EXPORT     (repeatable) after `_start` has returned, trapped or exited, call this
                        exported function without arguments on the store that was left behind;
                        the outcomes are the list "then" of the report (`ok v ...`, `trap`, ...).
                        A trap does not roll anything back, and this is how one looks.
      --fuel N          bound on calls and loop iterations (default 10^11)
      --strict          a call with a pointer out of bounds, or a value outside an enumeration,
                        traps (as wasmtime does) instead of returning an error number (as Node does)
      --cps             run the continuation-passing semantics itself instead of the direct-style
                        interpreter that is proved equal to it (`invoke_eq`); slow, deep native stack
      --nan x86|arm|canonical

  Standard output and standard error of the program go to those of this process.  The
  exit status is that of the program; 134 for a trap, 2 for anything the semantics or
  the model has no answer for.

  Not part of any proof: this is the compiled reference interpreter, used for
  differential testing against production runtimes.
-/
import Wasm2Lean.Run
import Wasm2Lean.Wasi
import Wasm2Lean.Direct
open Wasm2Lean

structure Opts where
  stdin : Option String := none
  env : List String := []
  dir : Option String := none
  preopen : String := "/"
  outDir : Option String := none
  argv0 : Option String := none
  report : Option String := none
  thens : List String := []
  fuel : Nat := 100000000000
  cps : Bool := false
  strict : Bool := false
  nan : NanChoice := nanX86
  rest : List String := []

partial def parseOpts (o : Opts) : List String → Except String Opts
  | "--stdin" :: f :: r => parseOpts { o with stdin := some f } r
  | "--env" :: kv :: r => parseOpts { o with env := o.env ++ [kv] } r
  | "--dir" :: d :: r => parseOpts { o with dir := some d } r
  | "--preopen" :: d :: r => parseOpts { o with preopen := d } r
  | "--out-dir" :: d :: r => parseOpts { o with outDir := some d } r
  | "--argv0" :: a :: r => parseOpts { o with argv0 := some a } r
  | "--report" :: f :: r => parseOpts { o with report := some f } r
  | "--then" :: e :: r => parseOpts { o with thens := o.thens ++ [e] } r
  | "--cps" :: r => parseOpts { o with cps := true } r
  | "--strict" :: r => parseOpts { o with strict := true } r
  | "--fuel" :: n :: r =>
    match n.toNat? with
    | some k => parseOpts { o with fuel := k } r
    | none => .error "--fuel: not a number"
  | "--nan" :: n :: r =>
    match nanByName n with
    | some c => parseOpts { o with nan := c } r
    | none => .error "--nan: x86, arm or canonical"
  | "--" :: r => .ok { o with rest := r }
  | r => .ok { o with rest := r }

def bytesOf (s : String) : List UInt8 := s.toUTF8.toList

def strOf (l : List Nat) : String := String.fromUTF8! (ByteArray.mk (l.map UInt8.ofNat).toArray)

def jsonStr (s : String) : String :=
  "\"" ++ String.join (s.toList.map fun c =>
    if c = '"' then "\\\"" else if c = '\\' then "\\\\" else if c.toNat < 32 then "?" else c.toString) ++ "\""

/-- the import a function index stands for, as text -/
def importName (m : Module) (f : Nat) : String :=
  match (Wasi.funcImports m)[f]? with
  | some i => strOf i.module ++ "." ++ strOf i.name
  | none => s!"import {f}"

def countCalls (m : Module) (trace : List Event) : List (String × Nat) :=
  let n := m.nImportedFuncs
  let counts : Array Nat := trace.foldl (fun (acc : Array Nat) ev =>
    match ev.callee with
    | .imp f => if f < acc.size then acc.modify f (· + 1) else acc
    | .tbl _ _ => acc) (Array.replicate n 0)
  (List.range n).filterMap fun f =>
    let c : Nat := counts.getD f 0
    if c > 0 then some (importName m f, c) else none

/-- the files and directories below `d`, as the model names them -/
partial def loadTree (d : System.FilePath) (pre : Wasi.Path) : IO (List Wasi.File × List Wasi.Path) := do
  let ents ← System.FilePath.readDir d
  let ents := ents.qsort (fun a b => a.fileName < b.fileName)
  let mut fs : List Wasi.File := []
  let mut ds : List Wasi.Path := []
  for e in ents do
    let p := pre ++ [bytesOf e.fileName]
    if (← e.path.isDir) then
      let (f2, d2) ← loadTree e.path p
      ds := ds ++ [p] ++ d2
      fs := fs ++ f2
    else
      fs := fs ++ [⟨p, (← IO.FS.readBinFile e.path).toList, true⟩]
  pure (fs, ds)

def pathStr (root : System.FilePath) (p : Wasi.Path) : System.FilePath :=
  p.foldl (fun acc c => acc / String.fromUTF8! (ByteArray.mk c.toArray)) root

def main (argv : List String) : IO UInt32 := do
  match parseOpts {} argv with
  | .error e => IO.eprintln e; return 2
  | .ok o =>
  match o.rest with
  | [] => IO.eprintln "usage: w2lwasi [options] prog.wasm [args...]"; return 2
  | wasm :: args =>
    let data ← IO.FS.readBinFile wasm
    match decode (data.toList.map (·.toNat)) with
    | none => IO.eprintln "w2lwasi: decode failed"; return 2
    | some m =>
      let stdin ← match o.stdin with
        | some f => do pure (← IO.FS.readBinFile f).toList
        | none => pure []
      let (files, dirs) ← match o.dir with
        | some d => loadTree d []
        | none => pure ([], [])
      let argv0 := o.argv0.getD ((System.FilePath.mk wasm).fileName.getD wasm)
      let hs := Wasi.State.init ((argv0 :: args).map bytesOf) (o.env.map bytesOf) stdin files dirs (bytesOf o.preopen)
      let host := Wasi.host m o.nan o.strict
      let st0 : Store Wasi.State := m.initStore hs
      let unknown := (List.range m.nImportedFuncs).filter (fun f => (Wasi.fnOf m f).isNone) |>.map (importName m)
      -- the start function, then `_start`
      let run : Nat → List Value → Store Wasi.State → FRes Wasi.State := fun f as st =>
        if o.cps then invoke host o.fuel m f as st else invokeD host o.fuel m f as st
      let r0 : FRes Wasi.State := match m.start with
        | none => .ok [] st0
        | some f => run f [] st0
      let r : FRes Wasi.State := match r0 with
        | .ok _ st =>
          match m.exports.find? (fun e => e.kind = 0 ∧ e.name = Wasi.strBytes "_start") with
          | some e => run e.idx [] st
          | none => .invalid
        | r => r
      let (status, code, left) : String × UInt32 × Option (Store Wasi.State) := match r with
        | .ok _ st => ("exit", 0, some st)
        | .exit c st => ("exit", c.toNat.toUInt32, some st)
        | .trap st => ("trap", 134, some st)
        | .oof => ("out of fuel", 2, none)
        | .invalid => ("invalid", 2, none)
        | .unsupported => ("unsupported", 2, none)
      -- the readers: each runs on the store the previous outcome left
      let mut left := left
      let mut thens : List String := []
      for e in o.thens do
        match left, m.exports.find? (fun x => x.kind = 0 ∧ x.name = Wasi.strBytes e) with
        | some st, some x =>
          match run x.idx [] st with
          | .ok vs st' => thens := thens ++ ["ok" ++ String.join (vs.map fun v => " " ++ v.show)]; left := some st'
          | .trap st' => thens := thens ++ ["trap"]; left := some st'
          | .exit c st' => thens := thens ++ [s!"exit {c.toNat}"]; left := some st'
          | .oof => thens := thens ++ ["out of fuel"]; left := none
          | .invalid => thens := thens ++ ["invalid"]; left := none
          | .unsupported => thens := thens ++ ["unsupported"]; left := none
        | none, _ => thens := thens ++ ["no store"]
        | _, none => thens := thens ++ ["no such export"]
      let world : Option (World Wasi.State) := left.map (·.world)
      match world with
      | some w =>
        let out ← IO.getStdout
        out.write (ByteArray.mk w.hs.stdout.toArray)
        out.flush
        let err ← IO.getStderr
        err.write (ByteArray.mk w.hs.stderr.toArray)
        err.flush
        if let some d := o.outDir then
          IO.FS.createDirAll d
          for p in w.hs.dirs do
            IO.FS.createDirAll (pathStr d p)
          for f in w.hs.files do
            if f.live then
              IO.FS.writeBinFile (pathStr d f.path) (ByteArray.mk f.data.toArray)
      | none => pure ()
      if status == "trap" then IO.eprintln "w2lwasi: wasm trap"
      if status != "exit" && status != "trap" then
        IO.eprintln s!"w2lwasi: {status}"
        unless unknown.isEmpty do IO.eprintln s!"w2lwasi: imports without a model: {unknown}"
      if let some rf := o.report then
        let calls := match world with | some w => countCalls m w.trace | none => []
        let nf := match world with | some w => w.hs.faults | none => 0
        let ncalls := match world with | some w => w.trace.length | none => 0
        let js := "{" ++ ", ".intercalate
          [s!"\"status\": {jsonStr status}", s!"\"code\": {code}", s!"\"host_calls\": {ncalls}",
           s!"\"faults\": {nf}",
           "\"calls\": {" ++ ", ".intercalate (calls.map fun (n, c) => s!"{jsonStr n}: {c}") ++ "}",
           "\"then\": [" ++ ", ".intercalate (thens.map jsonStr) ++ "]",
           "\"imports_without_model\": [" ++ ", ".intercalate (unknown.map jsonStr) ++ "]"] ++ "}\n"
        IO.FS.writeFile rf js
      return code
