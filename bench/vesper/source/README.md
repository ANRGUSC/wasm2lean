# Integer refutations in Vesper's source checker

Run from the Wasm2Lean repository root using Python 3.9+ and Lean with Lake.
The script creates a fresh project and checks the SHA-256 of every imported
Vesper source before building. It downloads only the 16 required files from
[the pinned revision](https://github.com/robot-head/vesper/tree/cad5caefe38a94a5a48a8a470770640aa81ed891/lean).
To run offline, pass `--lean-sources /path/to/vesper/lean`.

```sh
python3 bench/vesper/source/replay.py
python3 bench/vesper/source/replay.py --version 4.37.1 --out /tmp/vesper-joint
```

The default uses Vesper's Lean 4.35.0. Use the second command to import
`IntegerReceipt` alongside Wasm2Lean under Lean 4.37.1. The output directory
must be new. Add its `.lake/build/lib/lean` subdirectory to `LEAN_PATH`.

## What the kernel checks

All declarations below are in `Wasm2Lean.VesperSource`.

* `integer_of_checkBytes` covers an integer request in any accepted stream.
  Given a manifest that decodes and parses to the expected request list,
  every source axiom is pinned and no integer point satisfies that request's
  inequalities. The premise checks the rows, column count, key and claim kind.
* `single_integer_of_checkBytes` also binds the 32-byte key, payload length,
  tag byte and payload through end of file. It establishes pin alignment.
* `Fixture.verify_iff` uses the actual 67-byte tag-4 receipt and the parsed
  one-column manifest for x ≤ upper and −x ≤ −lower. For all integers upper
  and lower the verifier accepts exactly when upper < lower. The receipt
  encodes weights 1 and 1. Their sum cancels the variable. The reduction
  checks the framing, bytes of both decimal weights, empty pins and the
  arithmetic computation. The internal names used by the elaborator are
  specific to the pinned revision and resolve to Vesper's own definitions.
* `Fixture.concrete` specializes this to upper = 1 and lower = 2.
  `Fixture.checkBytes_iff` lifts the general result to wire inputs given
  their manifest size, UTF-8 decoding and parse result.

The two `#guard` commands test the full JSON fixture and a truncated receipt.
Lean's JSON parser uses partial definitions. The theorem about raw JSON takes
the parse result as an explicit premise. No theorem in this directory alone
relates a Wasm return value to the Lean function.

The replay script checks the axiom reports for eight theorems. Each must
appear once and list only `propext`, `Classical.choice` and `Quot.sound`.
Run `python3 bench/vesper/source/test_replay.py` to exercise rejected source
changes, missing and duplicated reports and unexpected axioms.
