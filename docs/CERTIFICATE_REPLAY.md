# Replay a specific lifting certificate

You can run this page from top to bottom in an empty directory. CI does so
on every push with `python3 bench/test_docs.py docs/CERTIFICATE_REPLAY.md`.
It needs an installed `wasm2lean` ([how](../README.md#try-the-03-development-branch))
with `wasm2lean setup` done, and `clang` with `wasm-ld` for the example. For a
program of your own, leave out the first step and use its entry point.

The example is a WASI program that prints one line.

```sh
cat > program.c <<'EOF'
__attribute__((import_module("wasi_snapshot_preview1"), import_name("fd_write")))
int fd_write(int fd, const void *buffers, int count, int *written);

void _start(void) {
    struct { const char *bytes; int length; } line = {"hi\n", 3};
    int written;
    fd_write(1, &line, 1, &written);
}
EOF
clang --target=wasm32 -O2 -nostdlib -Wl,--export=_start -o program.wasm program.c
```

Check the module and keep the JSON report. Use the same namespace, function
options and file layout on every replay.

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

Write the theorem in a Lean file that imports the freshly checked `Program`.
The one below says that with no fuel the entry point does nothing but run out
of it. A theorem worth pinning says what the program does.

```sh
cat > MyProof.lean <<'EOF'
import Program
open Wasm2Lean

theorem MyProof.no_fuel {σ : Type} (host : Host σ) (mem : Mem) (w : World σ) (sp : BitVec 32) :
    Program.f1 host 0 mem w sp = .oof := Program.f1.eq_zero host mem w sp
EOF
```

After review, save the file's SHA-256 with the reviewed baseline, and supply
it on every later run.

```sh
SOURCE_PIN=$(sha256sum MyProof.lean | cut -d ' ' -f 1)
wasm2lean lean MyProof.lean -d replay --expect-source-sha256 "$SOURCE_PIN" \
  --require-kernel MyProof.no_fuel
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
