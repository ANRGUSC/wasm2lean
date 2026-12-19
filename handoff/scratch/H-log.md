## Workstream H: what was done

### Two tracks, written and frozen before any of their programs was lifted

- **`rust`** (`bench/tracks/rust`, `wasm32-unknown-unknown`): 36 programs, 245 exported
  functions with test specifications. 20 are `no_std` (arithmetic, bit tricks, slices,
  sorting, enums and traits, fixed point, floats, recursion, checksums, state machines,
  `assert!`); 16 use `std` and therefore the allocator, `String`, `Vec`, `Box`, `Rc`,
  `dyn`, `HashMap`/`BTreeMap`, formatting, parsing, iterators, error types and the panic
  machinery. Five builds each: `rustc` at `-O0` with debug assertions and overflow
  checks, `-O1`, `-O3`, `-Os` with LTO, and `wasm-opt -O3` of the `-O0` build.
  180 modules, 1,225 items; 29 programs dev, 7 held-out by the salted hash.
- **`rustwasi`** (`bench/tracks/rustwasi`, `wasm32-wasip1`): 20 command-line programs
  with 171 cases (arguments, environment, standard input, files): allocator stress,
  every kind of panic and a panic hook, drop order, `Rc` graphs, a big-integer
  calculator, an interpreter, sorting, text tables, word counts, exit codes. Three builds
  each. 60 modules, 513 items; 16 programs dev, 4 held-out. Node and wasmtime agreed on
  every case before the freeze.
- **Out of distribution**: 11 binaries compiled from Rust by other people and published
  in npm packages, chosen before any was lifted by a written rule applied to a list of
  package names fixed in advance (built by rustc, valid without SIMD, threads and
  reference types, at most 512 KB) and pinned by hash in `bench/tracks/rust/ood.json`.

### What had to change

Nothing in the lifter or the semantics was changed for Rust: every instruction rustc
emits at these settings was already covered. Two things in the tooling did:

- **`memory.grow` in the compiled interpreter.** `too_large` in `s_alloc` asks the
  allocator for 2 GB, V8 grants it, and the runner was killed for lack of memory:
  `Mem.grow` appends `ByteArray.mk (Array.replicate n 0)`, and compiled Lean builds the
  boxed array first, eight times the size of the pages. `Direct.lean` now appends zero
  pages one at a time (`growD`, with `growD_eq`: it is `Mem.grow`); the trusted definition
  is unchanged. Growing by 256 MB went from 2,319 MB and 1.6 s to 655 MB and 0.5 s.
  `bench/inplace.py` has the case.
- **A run limit as an option** (`bench/wasi.py --run-timeout`). One item of the dev split
  of `rustwasi` (`w_alloc_stress`, the unoptimised build, 3,000 rounds) needs about 190 s
  on the model and the track allows 120 s. It agrees with both runtimes when given the
  time (`c2-H-rustwasi-dev-01-slow`). The number within the limit is the one reported.
  The cause is the interpreter's speed on unoptimised Rust (the optimised build of the
  same program takes 8 s, wasmtime 0.2 s), not a wrong value.

Decision recorded: the held-out split of `rustwasi` was touched with dev at 407 of 408
within the limit, because the one missing item is a time limit and not a disagreement.

### Allocator and panic paths

They are in both tracks and pass: `s_alloc` (allocation, reallocation, a request the
allocator must refuse), `s_panic` and `w_panic_kinds` (index and slice out of range, division
by zero, overflow with checks on, failed `unwrap` and `expect`, a `RefCell` borrowed twice,
explicit `panic!`, `assert!`, `unreachable!`, `todo!`),
`w_panic_hook`, `w_drop_order`. A panic on these targets ends in `unreachable`; the model
traps where V8, Node and wasmtime trap, with the same output before it. Frame contracts
hold for every function of both tracks (for the WASI track: for every host that
satisfies the interface contract).

### Not done in H

- The allocation-failure handler path (`handle_alloc_error` with a custom handler) and
  unwinding (`panic=unwind` does not exist on these targets) are not covered.
- Rust's allocator on `wasm32-unknown-unknown` may hand out the area at `__heap_base`
  where the test harness writes its input buffers. The behaviour is deterministic and the
  same in V8 and the model, so the comparison is sound; the programs' own heap use is
  simply exercised with those bytes present.
- No Rust program is proved correct against a specification here; the push-button
  properties of workstream E on the Rust tracks are reported in `bench/RESULTS.md`
  if they were run, and listed under "Not done" otherwise.
- Component-model Rust (`wasm32-wasip2`) is outside the semantics.
