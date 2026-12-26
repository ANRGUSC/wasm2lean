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
The theorem is `<id>.fulfilled` in the `Proof.lean` that the command writes. Its statement is `Fulfilled` in
`lean/Wasm2Lean/Contract/Witness.lean`, and says all of this:

1. The bytes of your file decode to the module in the theorem, the module has no start function, and the export has the function index in it.
2. The premises can be met: there is an instance ready for the call, with your `witness` in its memory.
3. For **every** input that meets `pre`, every place of the regions above `__heap_base` without overlap, and every host that
   leaves the module's function table as it is (`host.indirect = none`): the call returns without a trap, the result and the
   regions afterwards satisfy `post`, and nothing else changes. That covers globals, the size of the memory, and all bytes
   outside the regions. The only exception is a list of ranges below `__heap_base`, the module's own stack and static
   variables. The theorem names them, and the report lists them under `written`.

The proof uses Lean's kernel and the axioms `propext`, `Classical.choice` and `Quot.sound`. No compiled code has to be trusted for it.

### Start values: is it about every call or only the first?
A static variable, a table or a global has a start value in the file, but an earlier call or the host can change it. The prover
first tries to prove the contract for **any** contents of the data segments and any values of the mutable globals. When
the run depends on one of them, the theorem gets it as a premise. The report lists these under `premises`:

- **The data segments hold the bytes of the file.** This makes the label `conditional`, even when they hold only constant tables:
  Wasm has no read-only memory, and a host can write to an exported memory. The one exception is a module that has no
  instruction to write memory and doesn't share its memory with the host.
- **A global holds its start value.** This makes the label `conditional` too, except for a stack pointer.
- **The stack pointer holds its start value.** The label can stay `unconditional`, and the premise is in the report. A global counts as a stack
  pointer only if nothing outside the module can write it and every function of the module that sets it puts it back on every path on which it
  returns. A call that ended in a trap may have left it lower. Then use a new instance.

### What else it assumes
- The caller passes regions that lie inside the memory, above `__heap_base`, and do not overlap.
- Memory that starts at zero may hold anything, so the theorem says nothing about functions that rely on zeros there.
- The model of Wasm in this repository describes your engine. `bench/contracts/agree.py` compares it with Node on samples; that is a test.
- Your contract says what you mean. The proof says nothing about what `pre` leaves out.

### Who decides the label
`Contract.lean` is a Lean file, and such a file can change the meaning of what comes after it. So the label doesn't come from the
file with the proof. A second process (`lean/CheckContract.lean`) reads the compiled theorem without loading the contract's syntax, and has the
kernel check it again. It decodes your `.wasm` itself, reads `contract.json`, and compares the theorem's exact type with what these say.
It also collects the axioms. If anything differs, there is no proof. Lean runs the contract file as a program, so use only contract files that you would run.

## What the labels mean
| Label | Meaning |
|---|---|
| `unconditional` | Proved for every call, as described above. `premises` is empty or names the stack pointer |
| `conditional` | Proved, but only while the start values under `premises` are in place, so surely for the first call of a new instance |
| `contradicted` | An input meets `pre` and breaks `post` in a new instance. Node and the Lean model both show it. The input is in the report |
| `inconclusive` | Neither a proof nor a counterexample within the limits. This says nothing about the function |
| `unsupported` | The module can't be imported, has a start function, or doesn't export `cc2lean_<id>` or the constant `__heap_base` |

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
