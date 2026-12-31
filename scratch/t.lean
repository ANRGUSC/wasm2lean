import Wasm2Lean.Contract.Search
open Wasm2Lean.Contract
def old : Nat → List Nat → Nat
  | 0, bs => bs.foldr (fun b r => b + 256 * r) 0
  | k+1, bs => old k (bs.take (2 ^ (k + 6))) + 256 ^ (bs.take (2 ^ (k + 6))).length * old k (bs.drop (2 ^ (k + 6)))
@[noinline] def direct (bs : List Nat) : Nat := bs.foldr (fun b r => b + 256 * r) 0
/-- one split into halves, each half directly -/
@[noinline] def once (bs : List Nat) : Nat := let h := bs.length / 2
  direct (bs.take h) + 256 ^ (bs.take h).length * direct (bs.drop h)
def ns (n : Nat) (f : List Nat → Nat) (bs : List Nat) : IO Nat := do
  let r ← IO.mkRef 0
  let t ← IO.monoNanosNow
  for i in [0:n] do r.modify (· + f (i % 256 :: bs) % 7)
  let e ← IO.monoNanosNow
  if (← r.get) == 1 then IO.println ""
  return (e - t) / n
unsafe def main : IO Unit := do
  for l in [4, 16, 32, 64, 65, 128, 256, 512, 1024, 2048, 4096, 16384] do
    let bs := (List.range (l - 1)).map fun i => (i * 37 + 11) % 256
    let n := 400000 / l + 3
    IO.println s!"{l} bytes: direct {← ns n direct bs} ns, one split {← ns n once bs} ns, new {← ns n bigLEfast bs} ns, old {← ns 3 (old 16) bs} ns"
