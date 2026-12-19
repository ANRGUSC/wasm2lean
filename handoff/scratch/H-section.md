### H. Rust: `wasm32-unknown-unknown` and `wasm32-wasip1`, allocator and panic paths

Two tracks written and frozen before any program was lifted (80/20 by salted hash), and one
out-of-distribution set fixed by a written rule before any binary was lifted. `rustc` 1.97.
Every run is logged with its commit in `bench/results/HELDOUT_TOUCHES.log`.

**`rust` track** (`bench/tracks/rust`): 36 programs (20 `no_std`, 16 with `std`: allocator,
`String`, `Vec`, `Box`, `Rc`, `dyn`, maps, formatting, panics), five builds each, compared with
V8 on generated vectors.

| split | run | modules | items | lifted | kernel-certified | agree with V8 | all three |
|---|---|---|---|---|---|---|---|
| dev | `c2-H-rust-dev` | 145 | 995 | 995 | 995 | 995 | **995 (100%)** |
| held-out, first touch | `c2-H-rust-heldout` | 35 | 230 | 230 | 230 | 230 | **230 (100%)** |

Dev: 1,166,578 instructions lifted, 95,234 equations checked, 15,920 vectors (728 traps),
frame contracts for 10,841 of 10,841 functions. Held-out: 230,273 instructions, 19,207
equations, 3,680 vectors (57 traps), frame contracts for 2,179 of 2,179 functions.

**Out of distribution, first touch** (`c2-H-rust-ood`): 11 binaries compiled from Rust by
other people and published in npm packages (`bench/tracks/rust/ood.json`, pinned by hash).
There is no reference behaviour for them, so the measure is lifting and certification.

| modules | functions | lifted and certified | instructions | frame contract other than "anything" |
|---|---|---|---|---|
| 11 | 3,205 | **3,205 (100%)** | 507,568 | 2,645 (82.5%) |

The frame contracts that are missing are functions that reach an import about which
nothing is assumed, or an indirect call into such a function.

**`rustwasi` track** (`bench/tracks/rustwasi`): 20 command-line programs, three builds each,
171 cases (arguments, environment, standard input, files), compared with Node and wasmtime on
exit code or trap, standard output, standard error and the files written.

| split | run | modules | items | lifted | kernel-certified | agree with both runtimes | all three |
|---|---|---|---|---|---|---|---|
| dev | `c2-H-rustwasi-dev-01` | 48 | 408 | 408 | 408 | 407 | **407 (99.75%)** |
| held-out, first touch | `c2-H-rustwasi-heldout` | 12 | 105 | 105 | 105 | 105 | **105 (100%)** |

Dev: 15,983 functions, 1,552,616 instructions, 138,641 equations; frame contracts for every
host that satisfies the WASI interface contract: 15,983 of 15,983 (with nothing assumed
about the imports: 4,600). Held-out: 3,922 functions, 339,778 instructions, 31,650 equations;
frame contracts 3,922 of 3,922 (1,124 with nothing assumed).

The one dev item that is missing is `w_alloc_stress`, unoptimised build, case `long`: the
model needs about 190 s and the track allows 120 s per run. With 900 s
(`c2-H-rustwasi-dev-01-slow`, a later and separate run) all five cases of that module agree
with both runtimes. The number within the limit is the one reported. The held-out split was
touched with dev at 407 of 408 for that reason: the missing item is a time limit, not a
disagreement.

Allocator and panic paths are in both tracks and pass: allocation, reallocation and a
request the allocator must refuse; index and slice out of range, division by zero, overflow
with checks on, failed `unwrap` and `expect`, a `RefCell` borrowed twice, `panic!`,
`assert!`, `unreachable!`, `todo!`, a panic hook, drop order. A panic on these targets ends
in `unreachable`; the model traps where the reference runtimes trap, with the same output
before it.

#### Push-button properties on the Rust track

@@H_PROPS@@

#### Regression of workstream H (`c2-H2`, commit `26d9c49`: H with E merged in)

| step | result | wall s | CPU s | largest process MB |
|---|---|---:|---:|---:|
| `controls` | all negative controls rejected, all stress cases accepted | 399 | 412 | 1933 |
| `inplace` | as expected, including growth by 4,096 pages (the `growD` change) | 4 | 4 | 655 |
| `trap-store` | 27 cases, 163 steps: six runners agree | 9 | 8 | 44 |
| `spec` | 27,177 pass, 0 fail, 38,352 skipped | 19 | 27 | 502 |
| `spec-cps` | 27,177 pass, 0 fail, 38,352 skipped (CPS) | 20 | 28 | 512 |
| `dev` | 1,133 / 1,133 items | 630 | 889 | 2051 |
| `heldout` | 228 / 228 items | 152 | 211 | 1887 |

7 steps, none failed. The trusted definitions are unchanged in H; `Direct.lean` (the
compiled interpreter, proved equal to the reference definition) grows memory one page at a
time. The track numbers above were measured before E was merged in; H changes nothing the
lifter or the certificates use.
