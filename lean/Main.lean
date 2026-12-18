import Wasm2Lean.Run
open Wasm2Lean

def main (args : List String) : IO UInt32 := do
  let (args, cps) := match args with
    | "--cps" :: rest => (rest, true)
    | _ => (args, false)
  let (args, zero) := match args with
    | "--zero-host" :: rest => (rest, true)
    | _ => (args, false)
  let (args, nan) := match args with
    | "--nan" :: name :: rest => (rest, (nanByName name).getD nanX86)
    | _ => (args, nanX86)
  match args with
  | [wasm, vectors] =>
    let data ← IO.FS.readBinFile wasm
    match decode (data.toList.map (·.toNat)) with
    | none => IO.eprintln "decode failed"; return 2
    | some m =>
      let host : Host Unit := if zero then zeroHost m nan else trapHost nan
      let st0 := m.initStore ()
      let st0 ← match m.start with
        | none => pure st0
        | some f =>
          match runInvoke cps host m f [] st0 with
          | .ok _ st => pure st
          | .trap _ => IO.eprintln "start function failed: trap"; return 3
          | .unsupported => IO.eprintln "start function failed: unsupported instruction"; return 4
          | _ => IO.eprintln "start function failed"; return 5
      let lines := (← IO.FS.readFile vectors).splitOn "\n" |>.filter (· ≠ "")
      for l in lines do
        IO.println (runVector host m st0 l cps)
      return 0
  | _ => IO.eprintln "usage: w2lrun [--cps] [--zero-host] [--nan x86|arm|canonical] module.wasm vectors.txt"; return 1
