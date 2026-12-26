# Verifying the default uutils cat command

**Result.** `CatCanonicalCat.io` ([statement](../bench/adopt-cat/final-cat.lean.in))
is proved without open premises about the guest. For the binary with SHA-256
`316191156f08cebc9c0f3e1046a5e1163a316a17fc9810c0db82f19ee7f95fa0`, started at
its exported `_start` with `argv = ["cat"]`, an empty environment and any finite
stdin, the command returns normally, stdin is consumed and stdout is exactly
stdin. This holds for every fuel budget of at least
`max 97 (⌈length / 65536⌉ + 6)`, both settings of the model's `strict` flag and
every choice of NaN bits.

**What it assumes.** WebAssembly means this project's Lean definitions of decoding
and execution, applied to the file's bytes. The host is the deterministic WASI preview 1 model in
[Wasi.lean](../lean/Wasm2Lean/Wasi.lean) with standard descriptors: writes and
reads succeed as modeled, and nothing else writes to the guest's memory. That a real
runtime or operating system behaves like this model is tested, not proved.
Options, file arguments, a nonempty environment, I/O errors, and any other build
of `cat` are outside the statement. It says nothing about running time.
Three points of the model are easy to miss:

- *The directory.* Descriptor 3 is a preopened directory `/` with no files or
  subdirectories in it ([`catInitial`](../lean/Showcase/WasiCatArguments.lean)).
- *Memory.* The guest starts with 25 pages of 64 KiB. Setting up its locale takes it to 26
  ([the proof](../bench/adopt-cat/CatLocaleExecutionBridge.lean) fixes both sizes, and all six
  runs compared with V8 ended with 26). The model grants every growth within the page limit,
  here 65,536 pages. A real runtime may refuse it, and the theorem does not cover that run.
- *Data segments.* The model's initialisation (`initStore` in [Run.lean](../lean/Wasm2Lean/Run.lean))
  does not check that they fit in memory. It would drop bytes outside, where WebAssembly refuses
  to start the module. This file is not affected: its two segments end at bytes 1,623,402 and
  1,623,668 ([CatImage.lean](../bench/adopt-cat/CatImage.lean)), and the memory has 1,638,400.

**What checked it.** The Lean 4.37.1 kernel at `b503ff8`
([run 51868850288](https://github.com/ANRGUSC/wasm2lean/actions/runs/51868850288), job `locale-kernel`; the run
is red overall because its first shard jobs failed, and that job is the evidence),
using only `propext`, `Classical.choice` and `Quot.sound`. Then the unmodified
`nanoda_bin` checked the full export, all 332,336 declarations in 787
[verified shards](#checking-the-export-in-shards)
([run 51891523726](https://github.com/ANRGUSC/wasm2lean/actions/runs/51891523726)). The
shards ran at `e9f106b`, where every file the kernel job reads is byte-identical.
[The receipt](../bench/evidence/campaign8-cat-whole-guest.json) names both
revisions. No person has yet reviewed the statement for a release
([RELEASE.md](RELEASE.md)).

The sections below keep the history of the proof. What they call open or
conditional was so at the revisions they name. Default no-options `cat` uses
Rust stdin at `f17.n175`. A separate path at `n238` reads a descriptor directly
and closes it at EOF.

The replay checks 45 selected functions. The scoped guest lift has
1,310 equations and 11,321 audited theorems. The replay also generates
equations for string search (`f86`), path iteration (`f597`), error cleanup
(`f637`) and language comparison (`f661`). The kernel checks each of those
four bodies against the same decoded module. See [the command entry](../bench/adopt-cat/CatExport.lean)
for the link from the exact bytes to a freshly initialized invocation of
exported `_start`.
The full reachable lift and the application proof have different scopes.

**Combined kernel check.** The [Campaign 4 receipt](../bench/evidence/campaign4-command.json)
records 2,160 theorems across 75 proof namespaces in addition to the
11,321 in the scoped lift. The incremental run on the proof sources
at `65b0c74` checked 68 required names, including both command theorems.
It reused the unchanged scoped lift and previously checked Lean objects.

**Independent replay of the conditional command passed.**
The [combined Nanoda receipt](../bench/evidence/campaign4-command-nanoda.json)
covers all 75 proof namespaces (2,161 theorems), the scoped lift and their
dependencies. Nanoda checked 41,558 declarations with zero typechecker
errors and one warning while printing axioms. The Lean audit restricts
axioms to `propext`, `Classical.choice` and `Quot.sound`. A fresh rebuild
of all sections against the same lift reproduced the incremental audit.
[The argument entry step](../bench/adopt-cat/CatMainFirstStep.lean)
now proves the rewrite with the recursive continuation abstracted, then
specializes it to the original guest equations. All startup and memory
premises in the command theorem remain in force.

**Earlier attempts.** Nanoda received SIGKILL during
[an earlier combined run](../bench/evidence/campaign4-default-lean.json).
A [smaller replay at `4b74fb1`](../bench/evidence/campaign4-command-scope.json)
selected the four command theorems and their dependencies. Nanoda also
received SIGKILL after about 855 seconds of checking the 138 MB export.
Neither attempt returned a verdict.

**Earlier evidence.** The [incremental Lean replay](../bench/evidence/campaign3-default-lean.json)
checked 39 proof files in one environment, with 585 theorems in 40
namespaces and 10,543 in the scoped guest lift. It used the prebuilt
`fa18c3d` library and pinned Lean 4.37.1. The [installed CLI replay](../bench/evidence/campaign3-wheel-replay.json)
separately checks the newer runtime on the eleven input sizes.
The installed wheel and the checkout at `92abe1f` regenerated all 57 Lean
files for the 29-function lift byte for byte, covering 891 equations.
The local Nanoda process received SIGKILL after the 941 MB export and
returned no verdict. A clean build with the updated library and independent
replay of the combined proof are separate gates.

## Replay the default guest

Run from the repository root on Linux with Python 3.9+, elan, Rust 1.97.0
with the `wasm32-wasip1` target, and Node 24.24.0 for the V8 diagnostic.
Use a new working directory for each run. Building the guest also needs
the packages used by its pinned Cargo lockfile.

```sh
set -eu
work="$(mktemp -d)"
git clone https://github.com/uutils/coreutils.git "$work/uutils"
git -C "$work/uutils" checkout --detach 07b76df463390fd56856725201ae52df5df0a063
W2L_LOCK_LOCALE_ORDER=1 sh bench/adopt-cat/build-normalized.sh "$work/uutils" "$work/target"
module="$work/target/wasm32-wasip1/release/coreutils.wasm"
python3 -m venv "$work/venv"
"$work/venv/bin/python" -m pip install .
"$work/venv/bin/wasm2lean" setup
python3 bench/adopt-cat/check-default.py "$module" --cli "$work/venv/bin/wasm2lean" \
  --report "$work/boundaries.json"
node bench/adopt-cat/check-default-layout.mjs "$module" --applet-calls \
  --startup-dir "$work/frames" > "$work/observations.json"
(cd lean && lake --version)
export LEAN_BIN="$(cd lean && dirname "$(elan which lean)")"
python3 bench/adopt-cat/replay.py "$module" "$work/sections" --independent -j 2
```

The build script temporarily fixes the locale generator's iteration order
and restores the source. It refuses bytes that differ from SHA-256
`316191156f08cebc9c0f3e1046a5e1163a316a17fc9810c0db82f19ee7f95fa0`.
An existing binary with that exact digest can be used directly.

| Evidence | What a passing run establishes |
|---|---|
| `boundaries.json` | Eleven strict model executions, including 8 KiB and 64 KiB boundaries, produce exactly the input, exit zero, and issue the expected host calls with no faults. |
| `observations.json` | Six V8 runs inspect the operands and returns of 16 main and locale calls and 26 applet calls. The inspector checks the literal load premises in the locale and applet proofs and all 351 words in the destructor footprint. This diagnostic depends on the exact byte offsets in the pinned guest. |
| `sections/lift.json` | One scoped certificate for the 45 selected functions, including the main, applet and cleanup code. Use [claim replay](CERTIFICATE_REPLAY.md) to bind a repeat to the same scope. |
| `sections/lean-sections.json` | The scoped Lean check completed. This receipt survives a later independent checker failure. |
| `sections/sections.json` | Lean accepts every included proof namespace under the standard axiom policy. With `--independent`, Nanoda has also checked every safe declaration in the audited namespaces and its transitive dependencies. Each namespace must match the theorem count in the Lean audit. This receipt always records `whole_guest_proved: false`. |

### Check the executable command against V8

Once `sections/lean-sections.json` exists, run the following in the same
checkout. This step also works when Nanoda fails after the Lean build.

```sh
export ELAN_TOOLCHAIN="$(cat lean/lean-toolchain)"
export LEAN_PATH="$work/sections:$PWD/lean/.lake/build/lib/lean"
lean --run bench/adopt-cat/CheckStartup.lean "$module" "$work/frames"
```

The [runtime check](../bench/adopt-cat/CheckStartup.lean) executes the
eight pending calls individually from V8 snapshots. It uses the direct
interpreter, strict WASI, the x86 NaN policy and empty stdin. It compares
the entire return memory, the globals, the import trace, the return values
and the WASI state. Each helper also runs out of fuel one unit below
its measured minimum. V8 checks that all six input lengths give the same
startup memories.

The [full command test](../bench/evidence/campaign4-command-runtime.json)
compares the supplied bytes with `Coreutils.bytes` and uses the certified
decoded module. Lean checks that the entry used by the test agrees with
`CatExport.command` at every budget and input. For each test the direct
interpreter starts from the freshly initialized guest. The test compares
the final store with the prediction in `conditional_command`, using the
observed locale and preheader memories only to compute expected results.
It also compares every final memory byte with V8. The interpreter checks
normal return, exact stdout, consumed stdin, the full trace and globals.

On this guest the command with empty stdin exhausts fuel at 96. All six examples
complete at 97, corresponding to `fuel = 81` in the theorem. The largest
startup budget is 92 units at the entry to `f660`.
These are observations for the recorded inputs. `CatCanonicalCat.io` proves
the same bound, 97, for every input up to 91 full reads.

### The conditional theorem of Campaign 4

This section and the next describe the proof as it stood before Campaign 5
[derived every remaining premise](#campaign-5-default-command-startup-proof).

[CatCommand.conditional_command](../bench/adopt-cat/CatCommand.lean)
starts from the exact decoded bytes with `argv = ["cat"]`, an empty
environment and finite stdin. The stated budget is `fuel + 16` with `7 ≤ fuel`
and `ceil(stdin.length / 65536) < fuel + 11`. EOF costs one extra read.
The result specifies the exact post-shutdown memory and globals, the
modeled host trace, and an unchanged WASI state except for consumed
stdin and stdout equal to the input. `conditional_io` applies at every
larger budget with the same premises at the original budget.

The proof derives read and write results, the parsed-argument destructor,
the command-name and buffer releases, and normal shutdown. The remaining
assumptions concern startup helper calls, loads and the memory reached
before the first read. They must be derived from the guest to establish
the release claim. Neither a V8 snapshot nor a bound for the copy loop
alone entails those assumptions.

The [vector proof](../bench/adopt-cat/CatArgvComplete.lean) starts at
`f658.n9` with the memory produced by the two initial allocations and
`args_get`. It proves the compiled length scan and three-byte copy, the
temporary releases, the allocation and population of the return vector,
the old-vector drop and the actual thunk return.
[Publication](../bench/adopt-cat/CatArgvStartup.lean) derives the
Once-cell fields and all three command-name bytes in main's memory
from the frozen initial state.

[Command lookup](../bench/adopt-cat/CatFound.lean) now has no external
premises. It composes both UTF-8 checks, [path component iteration](../bench/adopt-cat/CatPathComponent.lean)
and the allocator split. [The data-segment proof](../bench/adopt-cat/CatImage.lean)
derives the name literal and selector from the original bytes.
[Memory preservation](../bench/adopt-cat/CatReadOnly.lean) ensures those
values survive the writes during argument handling.

The [locale proof](../bench/adopt-cat/CatLocale.lean) derives all 86
stores and three memory copies along the successful path. It checks
[the search for a period in `en-US`](../bench/adopt-cat/CatLocaleSearch.lean),
the language comparison, [three allocations](../bench/adopt-cat/CatLocaleAlloc.lean),
[two buffer releases](../bench/adopt-cat/CatLocaleFree.lean) and
[cleanup of the formatted message](../bench/adopt-cat/CatLocaleDrop.lean).
It derives 43 of the 83 original caller reads. The final sentinel and
the [dispatch allocator](../bench/adopt-cat/CatDispatchAllocation.lean)
layout follow from earlier steps. The exact-fit chunk at 1658984
returns the pointer 1658992.

The [applet proof](../bench/adopt-cat/CatAppletPrefix.lean) follows 41
steps to the loop preheader at `f17.n143`. It checks the [second path
search and UTF-8 validation](../bench/adopt-cat/CatAppletName.lean),
[three allocations](../bench/adopt-cat/CatAppletAlloc.lean) and
[three frees](../bench/adopt-cat/CatAppletFree.lean). It derives the
initial stdin cache, plain output mode and empty error and allocation
fields. The [compiled flag checks](../bench/adopt-cat/CatAppletFlags.lean)
cover 13 calls to `f29` for nine distinct flag names, using 131 read
facts after parsing and a minimum fuel bound of seven.

### Obligations open at the end of Campaign 4 (now proved)

Eight call results still appear in the two startup input structures.
The same compiled language parser runs twice with different pointers.

| Caller | Calls whose effects still need proofs |
|---|---|
| [Locale setup](../bench/adopt-cat/CatLocale.lean) | Format the message (`f43`), look up the environment variable (`f147`), parse both language identifiers (`f455` twice) and build the embedded WASI language bundle (`f660`). |
| [Applet entry](../bench/adopt-cat/CatAppletPrefix.lean) | Build the cat command (`f18`), parse arguments (`f26`) and drop the parser command (`f28`). |

Those call proofs must establish the intermediate memories, bounds,
load values and host effects at the indicated fuel. Separate command
premises still require the stdout writer state, zero exit word and
the preheader heap footprint. The input-dependent budget must also
cover the EOF read.

The [heap checker](../bench/adopt-cat/CatHeapTrace.lean) validates the
reads and writes of the compiled allocator against a finite map. Running
[the generator](../bench/adopt-cat/generate-heap.py) on the exact binary
produces three Lean files. They cover the data and trace checks, all 82
calls to the compiled deallocator, and the parsed-argument destructor,
including its indirect call. The replay creates these files in a fresh
directory and records each digest. The 351 initial heap words remain a
precondition until derived from execution before the first read.

With `--applet-calls` the inspector reads the declared memory loads
from the Lean files. For each helper it starts with the memory observed
on return, applies the subsequent stores and copies to a private snapshot
and checks the expected loads. It then compares the snapshot with guest
memory at the next call. The report gives the number of load premises
checked and records 13 locale and 12 applet comparisons. For each of
the 13 flag calls it also checks the predicted full memory on return.
Sixteen additional whole-memory comparisons cover the string search,
language comparison, applet path search, UTF-8 validation, allocations
and cleanup. The 128 locale, 66 applet and 131 flag checks include
both assumed and derived reads. This diagnostic
is tied to the spelling of the current Lean definitions. It rejects
unrecognized steps or a mismatch in the number of loads.

The [recorded V8 checks](../bench/evidence/campaign4-default-layout.json) compare
every byte of guest memory after publishing the argument vector, after
copying the command name, before and after path iteration, after selecting the utility,
after reserving the dispatch vector, at dispatch,
after EOF, before the writer
release and at return. They also check the selector word and locale
sentinel. In those runs the iterator at EOF is non-null with equal current and end
pointers (`l3 = l31 = 1676248`). The exact check handles that case and
the null alternative. The observed main also frees a three-byte name at
1624672. Treating either release as a skipped call would miss the default
path. A runtime witness does not establish a premise for arbitrary input.

## Upstream source and earlier build records

[uutils coreutils 0.13.0](https://github.com/uutils/coreutils/tree/07b76df463390fd56856725201ae52df5df0a063)
is an independently maintained Rust implementation of production command-line
utilities. The upstream README at that revision documents target
`wasm32-wasip1`. Select only the `cat` feature; no cryptographic utilities
or application source patches are in this target.

## Reproducible input

Build from the pinned upstream source with its committed Cargo lockfile. Keep
the resulting binary and record the build command, toolchain and SHA-256
before verification. These are artifact identifiers, not proofs.

```sh
git clone https://github.com/uutils/coreutils.git uutils
git -C uutils checkout --detach 07b76df463390fd56856725201ae52df5df0a063
rustup toolchain install 1.97.0 --profile minimal --target wasm32-wasip1
(cd uutils && cargo +1.97.0 build --locked --release --target wasm32-wasip1 \
  --no-default-features --features cat --bin coreutils)
module="$PWD/uutils/target/wasm32-wasip1/release/coreutils.wasm"
sha256sum "$module"
expected="$(sha256sum "$module" | cut -d ' ' -f 1)"
```

For a checkout-path-independent input on the tested Linux toolchain, use `W2L_LOCK_LOCALE_ORDER=1 sh bench/adopt-cat/build-normalized.sh /absolute/path/to/uutils /absolute/path/to/target`. Two same-worker clean builds from different checkout and target directories produced byte-identical output. The normalized bytes also received their own four-function exact certificate and the same nine checked boundary statements. Their digest is distinct from both non-normalized builds recorded below; do not reuse those certificates for it. See the [normalized build evidence](../bench/evidence/campaign3-normalized-cat-shims.json).

Install the Wasm2Lean wheel in a new virtual environment and change to an empty
working directory. Install elan first so `lake` is on PATH. No application
checkout or edits are required to use a built module.

```sh
python3 -m venv clean
clean/bin/python -m pip install --no-deps /absolute/path/to/wasm2lean.whl
clean/bin/wasm2lean setup
printf 'first line\nsecond line\n' > stdin.txt
clean/bin/wasm2lean wasi-run "$module" --argv0 cat --stdin stdin.txt > stdout.txt
cmp stdin.txt stdout.txt
W2L_FN_FILE_BYTES=1400000 W2L_EQ_FILE_BYTES=850000 \
  clean/bin/wasm2lean check "$module" --expect-input-sha256 "$expected" \
  --func _start --keep-custom --ready-schedule -j 2 --timeout 2700 \
  -d cert --report check.json --profile profile.json
```

The last command requests a lifting certificate for `_start` and reachable
functions with the exact input bytes. Do not count a partial or unavailable
certificate as a verified run. That certificate, even if accepted, is also not
the semantic correctness theorem below.

## Evidence so far

A clean local wheel installation built all 90 Lean and executable setup jobs.
The compiled upstream WASI module was 1,220,658 bytes (SHA-256
`ec74b62f4761012d8d2b55393454eea8a93411553f2d95eedda3f576168dec08`
for that build). The installed CLI exited normally and exactly reproduced
empty, 13-byte multiline, and 65,792-byte binary inputs. The last example
made three modeled reads and two modeled writes. This is smoke evidence only.
The earlier clean lifting attempt reached 810 functions and generated
17,560 candidate equations but timed out at 1,800 s and left no final
audit. A fresh same-byte wheel at `7400581` completed a later
two-worker ready-scheduled run with smaller proof files:
**810/810 selected functions**, **17,560 equations**, and the exact
decoder accepted; **40,546 theorems** audited across 132 Lean files.
The Lean-check phase took 1,068.8 s wall locally and peaked at 2,221 MB
for the largest process. The runs differ in scheduling and partitioning,
so this is not a controlled speedup comparison. [Hosted intake](https://github.com/ANRGUSC/wasm2lean/actions/runs/50656601732)
passed for a distinct 1,219,255-byte digest `d68439763ab7c08cef027d2770f2fe6544974198b248803f3db6732f40702844` (810/810, 17,560 equations, 40,546 audited). Pinned Nanoda accepted all 298,866 declarations with no typechecker errors there, and separately accepted 298,881 declarations for the exact local full lift and its seven original wrapper facts. The locally changed valid module was refused with `input-mismatch`. See the recorded [local](../bench/evidence/campaign3-local-cat-accepted.json) and [hosted](../bench/evidence/campaign3-hosted-cat-accepted.json) artifacts.

`lean/Showcase/WasiStream.lean` checks reusable host-side obligations about
stdin prefix consumption, scatter order, stdout accumulation, and preservation
of the complete transcript when the guest transfers exactly the consumed
prefix. They do not establish that the compiled guest transfers that prefix
or preserves their memory side conditions.

## Verified guest boundary (scope: four functions)

The exact same compiled module's linked `__wasi_fd_read` and
`__wasi_fd_write` functions (indices 777 and 778) now have Lean
theorems in `bench/adopt-cat/CatWrappers.lean`. They forward four
operands to the intended import. A modeled normal response creates
one trace event, preserves the host response store, and returns the
low 16 bits of errno. A modeled trap appends one event while
preserving input memory, globals, and host state. A negative theorem
shows that a claim of a successful read without a new trace event
cannot hold.

The exact compiled POSIX `read` and `write` shims (767 and 768) also have kernel-checked transfer contracts: on the modeled successful path they construct the single I/O descriptor, emit the expected host call, restore the guest stack pointer, and return the transferred count. `lean/Showcase/WasiMemoryBridge.lean` additionally shows that the modeled read’s byte prefix is preserved through intervening descriptor writes when their addresses are disjoint and reaches modeled stdout. It does not prove the guest loop establishes those conditions.

Replay those exact guest boundary contracts with the packaged CLI:

```sh
WASM2LEAN_CLI=/absolute/path/to/clean/bin/wasm2lean \
  sh /absolute/path/to/wasm2lean/bench/adopt-cat/check-wrappers.sh "$module" wrapper-cert local
# For the module built with build-normalized.sh, use normalized instead of local.
```

The script refuses a binary other than the recorded SHA-256. The scope
is deliberately four functions, not the full application. It checks 16 generated equations and nine application-boundary statements. The same
theorems also check when imported against the complete `_start`
reachability certificate:

```sh
clean/bin/wasm2lean lean /absolute/path/to/wasm2lean/bench/adopt-cat/CatWrappers.lean -d cert
```

## Exact guest-loop progress: direct-descriptor branch

This section proves the exact direct-descriptor loop `f17.n238`, not the default no-options stdin loop. On the canonical normalized digest, `check-loop.sh` certifies the exact compiled guest function 17 and its four POSIX/WASI boundary functions (5/5 selected, 377 equations, 9,617 audited theorems). The checked loop equations distinguish a zero read (EOF continuation), a successful full write (returns to the read header), and a positive short write (advances the pointer, reduces remaining count, and retries). The short-write result is conditional on the actual call returning a positive short count; the standard modeled stdout always returns the entire requested count.

The stronger `CatByteProgress.positive_progress` theorem removes the assumed successful read/write results for the modeled full-write case: at the exact compiled read-loop header, with in-bounds nonaliasing descriptor/count locations and descriptors 0 and 1 mapped to stdin and stdout, any nonempty input causes a real modeled WASI read and write. The next at most 65,536 bytes are appended byte-for-byte, consumed from stdin, and the exact header is re-entered with one less loop-fuel unit. The theorem accounts for the two host events and the final memory. The existing byte binding and negative controls apply to the canonical build independently of the other exact binaries.

```sh
# The module here is the normalized build from build-normalized.sh.
WASM2LEAN_CLI=/absolute/path/to/clean/bin/wasm2lean \
  sh bench/adopt-cat/check-loop.sh "$module" loop-cert
# The repository checkout and pinned Lean are required for the host-memory lemmas.
sh bench/adopt-cat/check-byte-progress.sh loop-cert
```

The induction theorem `CatByteProgress.drains_to_exact_eof` reaches the exact compiled EOF continuation with empty stdin and stdout equal to original stdout followed by the entire original stdin. It covers arbitrary finite input from the established loop header under the same descriptor/stack bounds, provided the loop budget is strictly larger than ceil(input bytes / 65,536); the added unit accounts for EOF. Positive and zero reads are both discharged using actual modeled WASI instead of assumed return values. The exact control, single-iteration, and complete loop-induction proofs replayed independently in Nanoda. The loop-induction replay checked 216,995 declarations with no typechecker errors.

The acceptance gate still requires proving entry from actual `_start`, establishing the memory/fd invariants there, and normal completion through the EOF continuation. The next compiled operation closes the input descriptor through f770 and its libc preopen helper before returning to outer input-list control. `CatClose.eof_close_to_outer_loop` verifies that exact path when the libc preopen flag is set and fd 0 is live: memory and stdout are unchanged, fd 0 is removed, and one close event is added. `CatClose.outer_done_to_cleanup` then verifies the exact cleanup branch if there are no pending inputs or buffered output. These premises still need to be established from startup and the remaining cleanup must return normally. Replay this additional scope with `sh bench/adopt-cat/check-close.sh "$module" close-cert`. The selected-scope lift does not certify every call reachable from f17.

## Typed startup dispatch

The exact compiled startup trampoline at function 97 resolves table slot 31 to coreutils main (99), and the typed applet table resolves slot 96 to cat (17). Lean checks both table signatures and the trampoline's actual propagation of a typed main result. Other checked compositions cover the one-time restart guard, normal root return under explicit constructor/main/destructor results, locale sentinel and selector fetch, `cat` argument-frame allocation/stores and dispatch, and the prepared main return. The unchanged normalized guest also passed empty, 13-byte, and 65,792-byte no-options smoke inputs separately; these are tests, not proofs. This establishes the direct typed targets, not that no-options argv chooses slot 96 or that startup establishes all loop-header invariants. `sh bench/adopt-cat/check-entry.sh "$module" entry-cert` replays the canonical four-function intake.

## Observed default no-options route

The checked `Showcase.WasiCatArguments` model establishes descriptors 0–3, successful in-bounds argument counts (`argc = 1`, four bytes including NUL), the exact `cat\0` bytes and pointer, and empty-environment behavior for arbitrary stdin. This does not yet prove the guest startup consumes these results correctly.

A diagnostic run of the canonical bytes with `argv = ["cat"]`, empty environment and modeled standard descriptors followed `_start` → `__main_void` → trampoline → coreutils main → `f17`. Its reads call Rust's `Stdin::read` helper (47), which delegates to POSIX 767. Its writes use 768 directly, and this run never calls `fd_close`. Comparing the unique 65,536-byte f47 call with the selected lift identifies `f17.n175` as the distinct candidate for the default branch. See the [pinned observation](../bench/evidence/campaign3-canonical-default-route.json). This is a concrete trace, not a proof that every admissible no-options execution follows it. The verified `n238` copy and post-EOF close theorems are not evidence that the default guest makes a close call.

The exact `n175` branch itself is now kernel-checked for positive-return loop-back and the EOF transition to outer control without a close. Its Rust `f47` helper has an exact success theorem under a free lock and an empty cached buffer, with concrete memory, POSIX return and result-record premises. The host's stdin/out fdstat and the compiled success-record encoding are independently stated. The exact decoded root has initial globals `[1048576, 0]`, no implicit start section, and a zero restart guard because the actual active data segments end before it. The `n175` proof does not yet establish or preserve all those premises from the actual `_start` sequence. Replay its six-function exact scope with `sh bench/adopt-cat/check-stdin.sh "$module" stdin-cert`.

## Functional proof gate (met by `CatCanonicalCat.io`)

Prove byte-for-byte preservation and normal completion for default `cat`
without options or inputs other than stdin, for the specified finite streams
under the documented WASI host assumptions and a justified sufficient fuel
bound. The proof must cover actual guest loop behavior, its memory accesses,
and repeated host I/O. The exact proof statement must state its valid input
bounds, host assumptions and sufficient fuel; neither a one-input run nor a
finite set of traces counts.

Separately replay on a pinned independent checker when supported, and reject
use of the original certificate after any change to the supplied bytes or the
claim that certificate was issued to prove. Report any conditional proof,
unproven host behavior, or unsupported feature explicitly.

### Exact modeled iteration on the default Rust stdin branch

Replay `sh bench/adopt-cat/check-stdin.sh "$module" stdin-cert`, then run `sh bench/adopt-cat/check-stdin-concrete.sh stdin-cert` from the checked-out source using the pinned toolchain. The new proof runs the exact Rust helper and nested read shim at the observed fixed frame, derives successful modeled input, verifies the tag/count record and nonaliasing writes, and uses the actual compiled stdout shim to append the same bytes. The positive branch re-enters n175 with one less loop-fuel unit; EOF reaches n108 without a write. The model assumes standard descriptors and a valid unlocked, empty-cache state at the header; individual direction-specific I/O calls are derived, not assumed. The initial module has a zero lock, cache cap and cursors, but startup still must be shown to preserve these facts when it reaches n175. Neither clean-runner adoption nor default guest normal termination is established by these theorems.

### Corrected default buffer and exit path

The compiled prefix/EOF/drain certificates now admit any fixed cache capacity up to 65,536 bytes and prove it remains fixed across the loop. The diagnostic no-options run observes a capacity of 8,192 (not the initial unbootstrapped zero), with empty cache cursors. The exact n165 buffer-clear node, reachable n130 cleanup entry under the stated conditions, and the post-drop applet zero return are all checked against the exact binary. That final theorem still needs a successful concrete ArgMatches drop call f72 and a zero exit word. The observed runtime subsequently takes f127 before the empty destructors; the previously checked flag-3 shortcut is not asserted to be the default path. Neither the diagnostics nor these sectional theorems certify full guest startup and normal return yet.

### Clean hosted replay of the exact normalized input

[Run 50667042953](https://github.com/ANRGUSC/wasm2lean/actions/runs/50667042953) at `57df8a1fbaf9939992ebf6bc6220bf64acc0c7cc` rebuilt the frozen exact raw bytes with the recorded build-only locale-order lock. All 810 reachable lifting functions passed the official Lean kernel (17,560 equations, 40,546 audited theorems). Nanoda independently checked 298,866 declarations with no typechecking errors, reporting one unrelated axiom pretty-printer warning. The changed input failed the strict identity gate. The installed wheel on a clean runner also copied empty, single-chunk, and multi-chunk smoke inputs, with no modeled memory faults. These are distinct kinds of evidence; neither lifting nor smokes alone prove normal completion of the whole guest for arbitrary input.

### Campaign 5: default command startup proof

The target is the unchanged normalized guest identified above, executing its
default `_start` with a finite stdin and the canonical cat WASI model. This
is not a claim about arbitrary OS environments, file arguments, or a
different build of the guest.

The checked sections now establish the empty environment import and guest
initialization, exact runtime formatting helper (f43), both concrete
language-parser calls (f455), and all 6,866 required input bytes for the
locale-construction call (f660) from the actual startup memory. The latter
seed theorem quantifies over stdin and assumes no observed memory values.
Exact f28 cleanup has a checked execution and preservation theorem given
its seed. Parser and cleanup readback lemmas explicitly identify the
remaining memory premises, including 265 residual words not supplied by
f26's recorded writes. The exact f26 parser invocation now kernel-checks through 18 continuation
parts and 20 bounded submodules, including `run0`, `run_model` and
`run_stable`. The 42-declaration audit passed under the pinned Lean
toolchain.

`CatCampaign5.conditional_io` composes the default-path sections with the
arbitrary-input loop and shutdown result, subject to the remaining
locale-tail, applet, writer and layout premises. `CatLocaleTailCompose.derive` discharges every post-f660 caller load,
copy, and layout premise from a single explicit 301-byte seed and the
successful f660 call. The f660 entry seed itself is already derived
without observed-memory premises. The full f18 finite-memory data
certificate checks in twelve bounded parts; its actual compiled
continuation proof now also checks, including all 40 exact supplemental
function bodies, the precise stdout host event, and the fuel-stable result.
The 954-theorem execution audit uses only standard Lean axioms.
`CatCommandEntryProof.execute` derives all 2,202 command-entry bytes and
the successful exact f18 execution from the remaining f660 output projection
and preservation condition, rather than assuming an f18 call. The 149
residual locale bytes and static and residual command-entry bytes are
derived from actual pre-locale memory. A generated exact-path certificate
checks preservation of these regions across the proposed f660 execution.
The checked caller transfer covers all 1,642 modeled command-entry bytes.
All 351 heap-layout words are accounted for by checked parser/cleanup
models, initial-image words and preservation lemmas.

All 1,402 parser-input bytes and all 265 cleanup-seed residual words now
have checked derivations, and `CatCampaign5Entry.conditional_io` composes
the exact command, parser, cleanup, writer, exit status, heap layout,
arbitrary-input loop and shutdown. It has no downstream observation
premises. What it leaves to prove is the exact f660 locale call, its
final size and byte-model projection, and the preserved frame.
`CatLocaleExecutionBridge.derived` and `CatCampaign5FinalGlue.io` check
the last composition interface from that certificate.

All 144 locale continuation shards now kernel-check, including the exact
`CatLocale660ProofPart143.run0` execution result under its finite-memory
validity premise. The 75-module sparse projection also checks, with every
required byte derived from the shared proposed final snapshot. The last
data checkpoint validates that snapshot against the compiled path.

`CatLocale660DataBridge.withData` now kernel-checks the **complete** default
command composition from just the finite-memory certificate
`Checked 65536 t0 state0 (1703936, source)`. No guest call, branch,
descriptor, I/O, parser, or memory readback is supplied by an observer.
`CatCanonicalCat.io` supplies that sole certificate premise with
`CatLocale660Data.verified`. The kernel accepted it at `b503ff8` and Nanoda
then checked all of it.

The locale generator now shards large
continuations, losslessly compacts byte models, and checks large copy
source words in bounded chunks without replacing the original atomic copy.
The `locale-kernel` hosted job checks the entire proposal and final
candidate `CatCanonicalCat.io` and `io_contract` in the same kernel
environment, then exports their audited namespace and transitive
dependencies. The `locale-shards` jobs then have
Nanoda check that exact export in pieces, and the `locale-candidate` job
combines them; see [Checking the export in shards](#checking-the-export-in-shards).
Every consumer first checks the producer's manifest hash, file hashes,
revision, normalized Wasm digest, final source and kernel audit. Partial
checks and timeouts remain failures. `final-receipt.json` with
`whole_guest_proved: true` is written only after the kernel audit, every
shard and the coverage check succeeded; before that, the ordinary sectional
receipt reports false. Concrete V8 observations used to construct proposals are never
trusted proof premises.

The replay gate binds generated sources to the normalized binary and
checks their namespaces and required declarations. Its receipt continues
to report `whole_guest_proved: false`: it covers the sections, not the
composed command. Only `final-receipt.json` reports the whole guest.

### Checking the export in shards

The export of `CatCanonicalCat` and everything it depends on is one 1.6 GB
file with 331,455 declaration records, 198,330 of them theorems (at `b503ff8`).
Nanoda never finished it in one piece on a 16 GB runner. It is now checked in
shards, on six ordinary runners in under an hour (2.9 hours of Nanoda in the
accepted shards together).

**What a shard is.** [split_export.py](../bench/split_export.py) cuts the list
of declarations into consecutive ranges. A shard file holds one range and
everything the range needs. Definitions, opaque constants, inductive types and
quotients always keep their real content. A theorem outside the range is
written as an axiom with the same name, universe parameters and type: a *stub*.
The unmodified `nanoda_bin` of the pinned toolchain checks the file. It may use
only `propext`, `Classical.choice`, `Quot.sound` and the stubs of that file. Any
other axiom is an error.

**What the verifier requires.** The splitter is not trusted.
[verify_shards.py](../bench/verify_shards.py) shares no code with it. It hashes
the full content of every declaration, in the original and in the shard, with
SHA-256 over the tree of names, universe levels and expressions. Only the names of bound
variables and the kind of their brackets are left out. They have no meaning, and they depend on the rest of the file:
the exporter writes just one of two terms that differ in nothing else. A shard is
accepted only if

1. each declaration that is not a stub hashes equal to the original;
2. each stub is a theorem of the original with exactly its name, universe
   parameters and type (a definition cannot be a stub);
3. there is no other axiom, and declarations keep the original order (the
   original itself has no axiom but the three standard ones, see below);
4. in the original, every declaration refers only to earlier ones;
5. Nanoda accepts the file and reports exactly the number of declarations the
   verifier counted.

At the end the verifier reads the original again and requires that every
declaration of it, theorem or not, was really checked in some accepted shard.
The number of theorems in the namespace must equal the kernel's audit.

**Why this is enough.** Go through the original in order. Suppose everything
before declaration *d* is already known to be correct. Some accepted shard
checked the real *d*. By 2 and 4, the only stubs a declaration can refer to are earlier theorems of
the same list, with exactly the statement that was assumed. (A shard also holds the declarations that Nanoda
has built in, and the stubs they need. These can come later in the list, and *d* cannot refer to them.) They are correct
by supposition, so *d* is correct as well: a proof that is valid when a theorem is given as an axiom stays valid when the
theorem has a proof. Nothing is assumed in a circle, because the order is that of
the original file, not of the shards. If a proof needs the inside of an earlier
theorem and not only its statement, Nanoda rejects the shard. The driver then
checks that declaration once more with the real proofs in place.

**Which axioms.** Nanoda knows the three by their printed names only, so it would
also accept a false axiom that is called `propext`. The verifier therefore has the hashes of
the real ones, taken from Lean 4.37.1, and refuses an original with any other axiom.
The hash of an axiom fixes its name, universe parameters and type, but the type only
names what it is about: with another `Iff`, the same `propext` could be false. So the
list also has `Eq`, `Iff`, `Nonempty` and the four `Quot` primitives. With the three axioms
these are ten declarations that refer to nothing outside the list, so their
meaning cannot depend on anything else in the file. A test recomputes the hashes with the real
exporter and requires that it exports exactly these ten for the three axioms.

**What is trusted.** For the independent verdict: Nanoda, Lean's exporter, the
verifier (one Python file without dependencies), the few lines that start Nanoda
with the verifier's list of stubs and read its exit code and count
([nanoda_shards.py](../bench/nanoda_shards.py), [nanoda.py](../bench/nanoda.py)),
SHA-256, and that GitHub runs the jobs and moves their files as written. The
splitter is not trusted. The kernel verdict does not depend on any of this.
[The tests](../bench/test_nanoda_shards.py) try a wrong stub type, wrong universe
parameters, a definition or a new statement passed off as an axiom, a changed
value, type or reducibility hint, a missing theorem, a circular original, a false
proof, a false axiom under a standard name and ambiguous JSON records. Each must be refused for the stated reason. CI
runs them against the real Nanoda before every part.

**What had exhausted the memory.** Not the size of the export. A few theorems
did, `step890s0._proof_1` and `step1110s0._proof_1` of the locale proof among
them. They describe the same step of the guest, the choice of a new
hash table size. Simplification had used `(bif true then x else y) = x` without
leaving a trace, because it holds by computation. Nanoda looked for it by
comparing the branches of a larger conditional first. A trace of an instrumented
build shows it inside the comparison of two unequal 32-bit numbers, one of them
a shift by a count of leading zeros, when the memory ran out.
The generator now writes this rule out for these steps. The statements did not
change, and each check went from over 14 GB to a fraction of a second.

**Checking again without the kernel's three hours.** A commit that changes only the
checking scripts or a document does not change the proof. The `kernel_run` input
of [the workflow](../.github/workflows/campaign3-canonical-cat.yml) takes the
export of an earlier run and does the independent part alone:

```sh
gh api repos/ANRGUSC/wasm2lean/actions/workflows/campaign3-canonical-cat.yml/dispatches \
  -f ref=BRANCH -f 'inputs[kernel_run]=RUN_ID'
```

It refuses unless every proof input is byte-identical in the kernel's revision and
this one: `lean/`, `wasm2lean/`, `bench/adopt-cat/` (except `final_handoff.py`,
which starts the exporter and passes the export on, and changes no proof), `bench/nanoda.py` and `bench/ExportNamespaces.lean`.
[proof_inputs.py](../bench/proof_inputs.py) computes one digest of them from the git
trees of the two commits. The receipt records the digest and both revisions
(`revision` for the kernel, `checker_revision` for the shards). Without the input
the workflow does everything at one revision, which a release needs.

A shard over its limit (2.7 GB or 25 minutes, four at a time) is cut
into smaller ones, and a single declaration that still does not fit gets the
whole runner at the end. Three did, `v1254s7o1_2read0_128` and two like it in the
last part of the locale data. The same check runs on one machine with

```sh
python3 bench/nanoda_shards.py check CatCanonicalCat.export shards
python3 bench/nanoda_shards.py finish CatCanonicalCat.export CatCanonicalCat shards/shards-1.json
```
