# Prove a contract about a Wasm function

`wasm2lean prove contract` takes a compiled module and a contract that you wrote, and tries to prove
that the function keeps it. You write no proof. If the proof succeeds, Lean's kernel has checked it.

```sh
python3 -m wasm2lean prove contract bench/contracts/example/clamp.wasm bench/contracts/example
```

The first call builds the prover, which takes a few minutes. The example then takes about five seconds
and ends with `"label": "unconditional"`.

## What you write
A folder with two files, and a third if you like.

- `contract.json` names the function and its parameters:
  `{"id": "Clamp", "params": [{"name": "top", "kind": "u8"}, {"name": "b", "kind": "region"}], "returns": "u32"}`.
  A kind is `u8` to `u64`, `i8` to `i64`, or `region` for the address of some bytes. `returns` is one of the
  number kinds or `void`. The module must export the function as `cc2lean_<id>`, and the constant `__heap_base`
  (`wasm-ld --export=__heap_base`), above which your regions lie.
- `Contract.lean` holds `pre` (which inputs you intend), `post` (what must hold afterwards) and `witness` (one input that
  meets `pre`). Both are Boolean functions on lists of bytes and 64-bit numbers.
  [The example](../bench/contracts/example/Contract.lean) is 20 lines long. The few words it uses (`le`, `bytes`, `slice`,
  `splice`) are defined in [`CC2Lean.lean`](../bench/contracts/example/CC2Lean.lean).
- `samples.py` may give intended inputs. If the proof fails, the command changes them in search of an input that breaks the contract.

`pre` must fix the length of every region, as a number or in terms of the scalars.

## What a proof says
The theorem is `<id>.fulfilled` in the `Proof.lean` that the command writes. It says all of this:

1. The bytes of your file decode to the module in the theorem, and the export has the function index in it.
2. The premises can be met: there is an instance ready for the call, with your `witness` in its memory.
3. For **every** input that meets `pre`, every host, and every place of the regions above `__heap_base` without overlap:
   the call returns without a trap, the result and the regions afterwards satisfy `post`, and nothing else changes. That
   covers globals, the size of the memory, and all bytes outside the regions. The only exception is a list of ranges below
   `__heap_base`, the module's own stack and static variables. The theorem names them.

The proof uses Lean's kernel and the axioms `propext`, `Classical.choice` and `Quot.sound`. No compiled code has to be trusted.

### What it assumes
- The instance is as instantiation leaves it: globals at their initial values, data segments in memory, no other call before.
  All other memory may hold anything, including the stack and variables that start at zero.
- The caller passes regions that lie inside the memory, above `__heap_base`, and do not overlap.
- The model of Wasm in this repository describes your engine. `bench/contracts/agree.py` compares it with Node on samples; that is a test.
- Your contract says what you mean. The proof says nothing about what `pre` leaves out.

## What the labels mean
| Label | Meaning |
|---|---|
| `unconditional` | Proved, as described above |
| `contradicted` | An input meets `pre` and breaks `post`. Node and the Lean model both show it. The input is in the report |
| `inconclusive` | Neither a proof nor a counterexample within the limits. This says nothing about the function |
| `unsupported` | The module can't be imported, or the function is not exported |

The exit status is 0 only for `unconditional`.

## What it can and can't do
It runs the function on unknown inputs and splits them into cases until no loop count and no address is unknown. That works
for functions whose lengths have a small bound (at most 256 bytes in what is proved so far, mostly under 100), and for arithmetic with shifts, masks, carries,
products by constants and divisions, including a division by an unknown.

It usually fails on these:
- two or more lengths that vary independently, where the number of cases is the product
- one length with many values, when every case is slow
- lists, trees and other linked data
- tables read at a place that depends on the input
- loops with nonlinear arithmetic in every round
- floating-point arithmetic, imported functions and `memory.grow`

On the 50 development functions of the shared cohort, the results and the causes of failure are in
[`bench/contracts/PLAN.md`](../bench/contracts/PLAN.md) and `bench/contracts/wasm-dev.json`.

## Options
`--timeout SECONDS` (default 300), `--no-search` (no counterexamples), `-d DIR` (where the Lean files go), `--report FILE`,
`--kit FILE` (another `CC2Lean.lean`), `-v` (the prover's log). The proof uses up to two cores and 6 GB of memory.
