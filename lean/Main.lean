import Wasm2Lean.Run
open Wasm2Lean

def main (args : List String) : IO UInt32 := do
  match args with
  | [wasm, vectors] =>
    let data ← IO.FS.readBinFile wasm
    match decode (data.toList.map (·.toNat)) with
    | none => IO.eprintln "decode failed"; return 2
    | some m =>
      let st0 := m.initStore
      let st0 ← match m.start with
        | none => pure st0
        | some f =>
          match invoke trapHost runFuel m f [] st0 with
          | .ok _ st => pure st
          | _ => IO.eprintln "start function failed"; return 3
      let lines := (← IO.FS.readFile vectors).splitOn "\n" |>.filter (· ≠ "")
      for l in lines do
        IO.println (runVector m st0 l)
      return 0
  | _ => IO.eprintln "usage: w2lrun module.wasm vectors.txt"; return 1
