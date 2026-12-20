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
clean/bin/wasm2lean check "$module" --func _start --keep-custom -d cert --report check.json
```

The last command requests a lifting certificate for `_start` and reachable
functions with the exact input bytes. Do not count a partial or unavailable
certificate as a verified run. That certificate, even if accepted, is also not
the semantic correctness theorem below.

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
