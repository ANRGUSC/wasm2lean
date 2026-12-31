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
  let [file, f, hb] := args | return
  let some m := decode ((← IO.FS.readBinFile file).toList.map (·.toNat)) | throw (.userError "decode")
  let L : Lay := ⟨hb.toNat!, [24, 1], romOf m, [], [0], false, false⟩
  for n in [0, 1, 2, 3, 4, 5, 6] do
    let t0 ← IO.monoMsNow
    let t := runC ⟨m, L, false, feas { rng := [], maxBr := n }⟩ [.reg, .reg] 700 f.toNat! (.auto 0 [])
    let s := trz 3000000 t
    let l := t.leaves
    IO.println s!"rounds {n} leaves {l} size {s} seconds {((← IO.monoMsNow) - t0)}"
    (← IO.getStdout).flush
