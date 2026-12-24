# Campaign 7: a valid module never goes wrong

The interpreter tests operand types as it runs and answers `invalid` for ill-typed code.
The validator decides the typing rules on the module. Until now nothing connected the two:
a certificate could say that a module is valid, but not what that means when it runs.

Now it does. In all three settings below, a valid module never reaches the outcome
`invalid`. When a call returns, its results have the declared types, and the globals still have
theirs, so the statement applies again to the next call. The axioms are `propext`,
`Classical.choice` and `Quot.sound`. No theorem uses `native_decide`.

| Theorem | About | Left as a hypothesis |
|---|---|---|
| `validate_sound` | one module on any host | the host answers with values of the declared types (`Sound.HostTyped`) |
| `validate_sound_fresh` | a module that imports no function, from its initial store | none |
| `Link.instantiate_sound`, `Link.call_sound` | a linked program: instantiation, then every call | `Link.typed layout` and validity of each module, both evaluated by the kernel; typed answers from the outside, if the program has one |
| `Wasi.wasi_sound` | a program on the WASI model, for every system state | `Wasi.typed m`: the module imports the functions with the types of the standard, evaluated by the kernel |

The other outcomes remain possible: a trap, an exit, running out of fuel, and `unsupported` for
an instruction or import without a semantics.

## Use

- `wasm2lean check --valid program.wasm` now also proves `NAME.sound`, in the strongest form that
  fits: no hypothesis on the host for a module without function imports, the WASI model for a
  module that imports only from it, `HostTyped` otherwise.
- `wasm2lean link --valid A=a.wasm B=b.wasm` proves `NAME.sound` and `NAME.call_sound`.

## The proof

A value has exactly one type, so "the stack is well typed" is an equation: at every point that
execution reaches, the state of the validator is the image of the operand stack
(`Sound.ofStack`). The proof is an induction over the structured code, with one case for each
instruction, inside an induction over fuel for loops and calls. It is stated for the direct
interpreter and carried to the reference semantics by `invoke_eq`.

For linked programs the host is the rest of the program, and `Link.host_typed` proves
the host hypothesis. For WASI, `Wasi.call_covered` proves that every function of the model
writes only inside the ranges its contract declares. The model answers `invalid` to a write
outside them; that branch was described as never observed, and is now proved unreachable.

| File | Lines | Content |
|---|---|---|
| `lean/Wasm2Lean/Soundness.lean` | 1,241 | typing, every instruction, modules, start-up |
| `lean/Wasm2Lean/SoundnessLink.lean` | 457 | linked programs |
| `lean/Wasm2Lean/SoundnessWasi.lean` | 199 | the WASI model |

## What the proof found

- **A bug in start-up.** The runner of a single module (also `wasi-run`) evaluated an extended constant
  expression such as `(i64.add (i64.const 40) (i64.const 2))` to an `i32` 0, for globals and for the
  offsets of data segments. The theorem about the initial store could not be proved. There is now one
  evaluator for constant expressions (`Const.lean`), shared with the linking semantics, and a
  regression test. The official suite had not caught it, because its runner has its own start-up.
- **A missing rule.** The validator did not compare the data count section with the number of data
  segments. The proof needs it for `memory.init`.
- **A wrong label.** In a linked program, a table entry that names no instance can only be a
  reference made up by the embedder. `call_indirect` answered `invalid` to it, which blames the
  module. It now answers `unsupported`.

## Checks

| Check | Result |
|---|---|
| Side conditions on the corpora | 1,463 of 1,463 built modules valid; the 84 that import WASI functions all have the types of the standard |
| `Link.typed` on every program the official suite links | always true; the suite runner now fails otherwise |
| Official suite | 54,198 pass, 0 fail; linking 59,668 pass, 0 fail (unchanged) |
| Validator against `wasm-tools` after the new rule | 20,000 mutants, 0 disagreements |
| Random table programs against V8 and wasmtime | 32,000 steps, 0 disagreements |
| Negative controls | all as expected |
| Held-out sets, rerun | original 228 / 228, floats 266 / 266, SIMD 97 / 97; on the builds available here: several modules 45 / 45, WASI 42 / 42 |
| Several modules, dev | 182 / 185 on the builds available here; the three misses are `global_chain`, on record since campaign 2 |
| The hypothesis is needed | `lean/Showcase/IllTyped.lean`: an ill-typed module does reach `invalid`, and from that and the theorem follows that it does not validate |

Not rerun: the original, floats and SIMD dev sets, and the Rust, large, fuzz, property and WASI dev tracks.
The semantics of a single module did not change.

## Limits

- `invalid` is excluded, `unsupported` is not. A valid module that uses an instruction without a
  semantics (a tail call, for instance) still answers `unsupported` when it reaches it.
- Nothing is said about the meaning of references: a function reference made up by the host is
  well typed.
- That `link` always computes a layout with `Link.typed` is checked for each program, not proved.
- The single-module start-up does not trap when an active data segment does not fit. The linking
  semantics does.
- The host hypothesis has to be proved by whoever brings a host other than these.
