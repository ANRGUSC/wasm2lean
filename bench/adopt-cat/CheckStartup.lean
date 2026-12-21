/- Runtime differential check only. Each helper starts from an observed
   V8 memory, with the arguments, globals and WASI world required by the
   command proof. Full commands start from a freshly initialized guest. -/
import CatCommand

open Wasm2Lean

deriving instance BEq for Wasm2Lean.Event, Wasm2Lean.Wasi.State

private def words (ns : List Nat) : List Value :=
  ns.map (fun n => .i32 (BitVec.ofNat 32 n))

private def event (id : Nat) (args : List Nat) (pages : Nat) : Event :=
  ⟨.imp id, words args, pages, some (words [0])⟩

private def argvTrace :=
  [event 1 [1624672,1624688] 25, event 0 [1048364,1048352] 25]
private def locTrace := event 4 [1047404,1047400] 25 :: argvTrace
private def outTrace := event 6 [1,980936] 26 :: locTrace

structure Probe where
  offset : String
  target : Nat
  args : List Nat
  before : List Event
  after : List Event

private def probes : List Probe := [
  ⟨"1463a", 43, [1048192,1049237,1048048], argvTrace, argvTrace⟩,
  ⟨"1478a", 147, [1047928,1613996,4], argvTrace, locTrace⟩,
  ⟨"149f4", 455, [1048192,1624928,5], locTrace, locTrace⟩,
  ⟨"14b45", 455, [1048192,1112780,5], locTrace, locTrace⟩,
  ⟨"14bc1", 660, [1048192,1047928,1624688,3], locTrace, locTrace⟩,
  ⟨"954", 18, [982688], locTrace, outTrace⟩,
  ⟨"140e", 26, [982432,982688,982496,1], outTrace, outTrace⟩,
  ⟨"1473", 28, [982688], outTrace, outTrace⟩]

private def check (m : Module) (dir : System.FilePath) (p : Probe) (fuel : Nat) : IO Unit := do
  let tag := s!"f{p.target} at 0x{p.offset}"
  let input ← IO.FS.readBinFile (dir / (p.offset ++ ".before"))
  let expected ← IO.FS.readBinFile (dir / (p.offset ++ ".after"))
  let applet := [18,26,28].contains p.target
  let globals := words [if applet then 982368 else 1047792, 0]
  let initial := Wasi.State.init [[99,97,116]] [] [] [] [] [47]
  let mem : Mem := ⟨input, m.memLimits.max.getD 65536⟩
  unless input.size == (if applet then 26 else 25) * Mem.pageSize do
    throw <| IO.userError s!"{tag} input size"
  let st : Store Wasi.State := ⟨mem, globals, ⟨initial, p.before⟩⟩
  let run := fun n => invokeD (Wasi.host m nanX86 true) n m p.target (words p.args) st
  let mut lo := 0
  let mut hi := fuel + 11
  -- Fuel.invoke_stable makes the predicate "not out of fuel" monotone.
  for _ in [:hi.log2+1] do
    if hi == lo + 1 then break
    let n := (lo+hi)/2
    match run n with
    | .oof => lo := n
    | _ => hi := n
  unless hi == lo + 1 do throw <| IO.userError s!"{tag} invalid interval"
  let .oof := run lo | throw <| IO.userError s!"{tag} lower control did not exhaust fuel"
  let result := run hi
  match result with
  | .ok [] out =>
    unless out.globals == globals && out.world.trace == p.after && out.world.hs == initial do
      throw <| IO.userError s!"{tag} globals, trace or WASI state mismatch"
    unless out.mem.maxPages == mem.maxPages && out.mem.bytes == expected do
      throw <| IO.userError s!"{tag} return memory mismatch"
    IO.println s!"{tag} invoke fuel {hi}, matched {input.size} -> {expected.size} bytes"
  | .oof => throw <| IO.userError s!"{tag} out of fuel"
  | _ => throw <| IO.userError s!"{tag} unexpected result"

/-- Use the byte-certified decoded module instead of parsing a megabyte
    of data sections on the Lean interpreter stack for each test. -/
private def entry (budget : Nat) (stdin : List UInt8) : FRes Wasi.State :=
  invokeD (Wasi.host Coreutils.module nanX86 true) budget Coreutils.module 16 []
    ⟨(Coreutils.module.initStore (Wasi.catInitial stdin)).mem, words [1048576,0],
      ⟨Wasi.catInitial stdin, []⟩⟩

example (budget : Nat) (stdin : List UInt8) :
    CatExport.command Coreutils.bytes true nanX86 budget stdin = some (entry budget stdin) := by
  rw [CatExport.command_eq, Coreutils.f16, invoke_eq]
  rfl

/-- Neither snapshot is used to initialize the guest. Compare all fields
    of the conclusion of conditional_command and V8's final memory. -/
private def commandCase (dir : System.FilePath) (m : Mem)
    (dispatch : Mem) (size fuel : Nat) : IO Unit := do
  let stdin := (List.range size).map UInt8.ofNat
  let initial := Wasi.catInitial stdin
  let result := entry (fuel+16) stdin
  let .ok [] out := result | throw <| IO.userError s!"_start failed on {size} bytes"
  let predicted := CatDefaultReturn.finished (CatHeap.released m initial)
  let expected ← IO.FS.readBinFile (dir / s!"{size}.final")
  unless out.mem.bytes == expected && out.mem.bytes == predicted.bytes &&
      out.mem.maxPages == predicted.maxPages do
    throw <| IO.userError s!"_start memory mismatch on {size} bytes"
  let events := CatStdinDrain.drainTrace m.pages (CatStdinDrain.chunks initial)
    (CatAppletInit.trace dispatch m (CatCommand.prior stdin))
  unless out.world.trace == events && out.globals == words [1048576,0] &&
      out.world.hs == { initial with stdin := [], stdout := stdin } do
    throw <| IO.userError s!"_start state mismatch on {size} bytes"
  IO.println s!"_start matched {size} input bytes, {out.mem.size} final bytes, {events.length} events"
  (← IO.getStdout).flush

def main (args : List String) : IO Unit := do
  let [path, dir] := args | throw <| IO.userError "expected WASM FRAMES"
  let raw ← IO.FS.readBinFile path
  let bytes := raw.toList.map (·.toNat)
  unless bytes == Coreutils.bytes do throw <| IO.userError "different guest"
  let m := Coreutils.module
  let fuel := 81
  for probe in probes do check m dir probe fuel
  (← IO.getStdout).flush
  let locale ← IO.FS.readBinFile (System.FilePath.mk dir / "locale")
  let dispatch := CatCommand.dispatch ⟨locale, m.memLimits.max.getD 65536⟩
  let applet ← IO.FS.readBinFile (System.FilePath.mk dir / "applet")
  unless dispatch.bytes == applet do throw <| IO.userError "dispatch mismatch"
  let .oof := entry (fuel+15) []
    | throw <| IO.userError "expected _start exhaustion with one less unit"
  IO.println s!"_start exhausted fuel {fuel+15} on empty input. Testing fuel {fuel+16}."
  (← IO.getStdout).flush
  let preheader ← IO.FS.readBinFile (System.FilePath.mk dir / "preheader")
  let mem : Mem := ⟨preheader, m.memLimits.max.getD 65536⟩
  for size in [0,1,65535,65536,65537,131072] do
    commandCase dir mem dispatch size fuel
