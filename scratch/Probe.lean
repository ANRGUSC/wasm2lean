import Wasm2Lean.Contract.Auto
open Wasm2Lean Wasm2Lean.Contract
/-- nodes of a term as a tree, up to a limit -/
partial def tsz (cap : Nat) (t : T) (n : Nat) : Nat :=
  if n ≥ cap then n else
  match t with
  | .c _ | .v _ _ => n + 1
  | .o32 _ a b | .o64 _ a b | .r32 _ a b | .r64 _ a b | .cat a b => tsz cap b (tsz cap a (n+1))
  | .u32 _ a | .u64 _ a | .sx _ _ a | .by8 _ a | .tr a | .rd a _ => tsz cap a (n+1)
  | .ite q a b => tsz cap b (tsz cap a (tsz cap q (n+1)))
partial def trz (cap : Nat) : Tree Out → Nat
  | .br t l r => max (tsz cap t 0) (max (trz cap l) (trz cap r))
  | .bad _ t => tsz cap t 0
  | _ => 0
unsafe def main (args : List String) : IO Unit := do
  let (file :: f :: hb :: lens) := args | return
  let some m := decode ((← IO.FS.readBinFile file).toList.map (·.toNat)) | throw (.userError "decode")
  let L : Lay := ⟨hb.toNat!, lens.map (·.toNat!), romOf m, [], [0], false, false⟩
  let t1 ← IO.monoMsNow
  for n in List.range 40 do
    if (← IO.monoMsNow) - t1 > 20000 then break
    let t0 ← IO.monoMsNow
    let t := runC ⟨m, L, false, feas { rng := [], maxBr := n }⟩ (lens.map fun _ => .reg) 700 f.toNat! (.auto 0 [])
    let l := t.leaves
    let ms := (← IO.monoMsNow) - t0
    IO.println s!"rounds {n} leaves {l} size {trz 100000000 t} seconds {ms}"
    (← IO.getStdout).flush
