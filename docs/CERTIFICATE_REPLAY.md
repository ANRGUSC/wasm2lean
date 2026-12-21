# Replay a specific lifting certificate

After installing the wheel and running `wasm2lean setup`, check a Wasm
module and keep the JSON report. This example uses a WASI entry point.
Use the same namespace, function options and file layout on every replay.

```sh
set -eu
wasm2lean check program.wasm -n Program --func _start --keep-custom \
  --split -d first --report first.json
```

Review the input digest, scope and audit before accepting the first result.
Save the reviewed report separately from the working directory. Use that
trusted copy for subsequent runs. Each replay regenerates the Lean source
and checks it again.

```sh
set -eu
pin=$(python3 - <<'PY'
import json
with open('first.json') as f:
    r = json.load(f)
if r['check']['certified'] is not True:
    raise SystemExit('No accepted baseline')
print(r['claim_sha256'])
PY
)
wasm2lean check program.wasm -n Program --func _start --keep-custom \
  --split -d replay --report replay.json --expect-claim-sha256 "$pin"
```

The process must succeed and `check.certified` must be true. A changed
scope (try adding `--no-callees`) or changed source gives exit status 1
and `check.status = "claim-mismatch"` if generation succeeds. Use
`--expect-input-sha256 HEX` as well to reject a raw byte change before
parsing. A malformed module, unavailable toolchain or interrupted run may
leave only a negative status. Use a fresh output directory for each check.
A usage error or unwritable path can prevent creation of a new report.

The `claim_sha256` field hashes the canonical JSON encoding of `claim`
(Python `json.dumps(claim, sort_keys=True, separators=(',', ':')).encode('utf-8')`).
It covers the following details.

- Raw and decoded byte sequences by digest, plus the custom-section policy.
- Namespace, resolved root function indices, callee policy and selected scope.
- Exact UTF-8 Lean files by name and digest, including the generated statements
  and proofs. Changes to splitting or chunk sizes can change the digest.
- Lean project sources including the toolchain pin and Lake configuration.
  Rebuild with `wasm2lean setup` after changing the project.

Worker count, scheduler, timings and directory names do not enter the digest.
`lift` can generate and compare the same identities without running Lean. Use
`check` to obtain an audited lifting certificate. Neither the digest nor a
previous report substitutes for the kernel check.

## Require a specific application theorem

For a reviewed Lean file importing the freshly checked `Program`, save the
file's SHA-256 with the reviewed baseline. Supply that value as `SOURCE_PIN` on
subsequent runs.

```sh
wasm2lean lean MyProof.lean -d replay --expect-source-sha256 "$SOURCE_PIN" \
  --require-kernel MyProof.copy_correct
```

Lean checks a snapshot of the pinned source. Repeat `--require-kernel` for
each fully qualified theorem name. A second Lean process checks the compiled
module for each declaration and collects its axioms directly. Missing names,
definitions, imported theorems and nonstandard axioms (including native
evaluation) fail the gate. No `#print axioms` directive is needed. Review
the theorem's statement and hypotheses separately. Use trusted sources and
imports. The source pin covers the individual file only. Keep additional
dependencies and the compiler fixed, and rebuild imported modules from
the reviewed sources in a clean directory.

Lifting proves the generated equations under Wasm2Lean's semantics. Any
claim about the guest's end-to-end behavior needs its own theorem.
