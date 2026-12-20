# Campaign 3 third-party acceptance: uutils cat

Status: acceptance target fixed; a runtime smoke test and byte-identity report do
not close the proof gate.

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
clean/bin/wasm2lean check "$module" --expect-input-sha256 "$expected" \
  --func _start --keep-custom -d cert --report check.json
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
The clean local lifting attempt reached 810 functions and generated 17,560
candidate equations, but did not finish within its 1,800-second budget. The
result was not certified and had no final audit. The hosted two-worker job
uses a separately stated 2,700-second budget; it is a separate experiment.

`lean/Showcase/WasiStream.lean` checks reusable host-side obligations about
stdin prefix consumption, scatter order, stdout accumulation, and preservation
of the complete transcript when the guest transfers exactly the consumed
prefix. They do not establish that the compiled guest transfers that prefix
or preserves their memory side conditions.

## Functional proof gate (open)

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
