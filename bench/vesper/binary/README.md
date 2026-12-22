# A certified guard for Vesper interval refutations

The guard is a new **191-byte Wasm module**. It imports the pinned Vesper
core's memory and unmodified `vesper:certificate/kernel@0.1.0#check`
function. The result belongs to the two modules together. The original
checker alone can return any value in the guard proof. The proof never
assumes the checker is sound.

## Input contract

Use the exact serializer in [demo.py](demo.py). The theorem concerns a
single tag-4 integer obligation with two rows, `x ≤ U` and `−x ≤ −L`,
unit weights, the fixed 32-byte key, no source axioms, and empty pins.
U and L are positive decimal integers of the same width. Their decimal
tails can differ arbitrarily. The parser-independent result concerns
the mathematical row semantics and Vesper's original verifier on the
typed request.

The host must serialize the caller's intended request and install all
three buffers in shared memory. `BoundInput` requires exact lengths, address
ranges and every loaded byte to agree. The raw export alone is unsuitable
for arbitrary JSON or a different layout. In particular, it does not check
the rest of the JSON against a schema. Changing whitespace invalidates
the theorem's input contract.

## What Lean proves

* [Interval.lean](Interval.lean) defines the canonical wire bytes and
  proves the positions of the two leading ASCII digits. Their order implies
  strict order of the integers by a bound on the entire decimal suffix.
* [Call.lean](Call.lean) links the single imported function to Wasm2Lean
  `invoke` on the core at index 1920 with shared memory and separate globals.
  [Sound.lean](Sound.lean) uses generated, kernel-checked guard equations.
  `acceptance_iff` proves the guard accepts exactly when the unmodified
  invocation returns the single i32 value 1 and the leading digit of U is
  smaller than the leading digit of L. Both loads precede transfer of the
  buffers. The theorem quantifies over the host, state and checker fuel.
* [Pinned.lean](Pinned.lean) starts at the extracted core bytes and rejects
  decode failures. [Refinement.lean](Refinement.lean) connects acceptance
  to Vesper's verifier on the typed request and proves infeasibility.
  The stronger byte-level `toBytes` theorem additionally assumes the
  manifest fits the size limit and Vesper's UTF-8 and JSON parsers return
  the intended typed request for the same bytes.
* [Exported.lean](Exported.lean) uses the independent export projection
  proof to show that the named check export is the function actually called.

The guard is conservative. For example, 100 and 101 form a contradiction,
but their first digits coincide and it rejects. The test also links a
control import that always says yes. Even that control cannot make the
guard accept a satisfiable interval under the input contract. An invalid
weight vector is outside that contract.

This safety theorem does not establish successful full core decoding or
termination, reconstruct a complete Wasmtime execution trace, verify the
Python runtime or prove refinement of the unguarded checker. The direct
core invocation bypasses component adapters.

## Reproduce from the Wasm2Lean repository root

Use the pinned Lean 4.37.1 toolchain and Python with wasmtime 51.0.0.
Prepare an empty working directory outside the repository. The source
replay rebuilds Vesper's Lean modules on the same toolchain as Wasm2Lean.

```sh
repo=$PWD
work=$(mktemp -d)
(cd lean && lake build Wasm2Lean)
(cd "$work" && python3 "$repo/bench/vesper/extract.py")
python3 bench/vesper/source/replay.py --version 4.37.1 --out "$work/source"
python3 bench/vesper/binary/replay.py "$work" "$work/source" --out "$work/proofs"
```

The final command runs eight differential tests including a case wider
than 64 bits. It checks the guard's SHA-256 and runs Wasm2Lean on its
bytes, rebuilds the core byte literal, and checks the Lean proofs.
The replay uses the local Wasm2Lean checkout and the source replay's
Lean artifacts. Use a fresh source directory for independent verification.
