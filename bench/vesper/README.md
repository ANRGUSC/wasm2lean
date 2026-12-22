# Vesper certificate checker

[Read the six-page technical report (PDF)](Vesper-Wasm2Lean.pdf) · [Review the measured results](evidence.json)

This experiment starts from the [shipped component](https://github.com/robot-head/vesper/blob/cad5caefe38a94a5a48a8a470770640aa81ed891/tools/receipt-component/vesper-receipt-checker.wasm) at Vesper revision `cad5caefe38a94a5a48a8a470770640aa81ed891`.
Its SHA-256 is `458c515303fb1f336af7069d77ae75151ed23ee2cba19e4b0734fca61dd12f74`.

**Scope.** Wasm2Lean generates execution equations for the four core
modules. Two extra mechanisms establish integer infeasibility. A separate
191-byte Wasm guard handles a family of interval problems. An independent
receipt replay handles general integer row systems. Neither theorem assumes
the original binary is sound. Whether every acceptance by the original,
unmodified binary implies Vesper's Lean `checkBytes` returns true remains open.

## Kernel certification

All four [module jobs](https://github.com/ANRGUSC/wasm2lean/actions/runs/51026486981)
passed on Lean 4.37.1. The unstripped claim digests regenerated locally match
all four CI reports. Every generated Lean file completed successfully.
[Evidence](evidence.json) records the exact component, core, proof claim,
report, profile and artifact hashes. Times cover checking, excluding the
build and lift.

| Core | Bytes | Functions certified | Equations | Audited theorems | Wall time |
|---|---:|---:|---:|---:|---:|
| [0](https://github.com/ANRGUSC/wasm2lean/actions/runs/51026486981/job/157539322358) | 1,240,357 | 2,799 | 43,718 | 103,793 | 1,831.8 s |
| [1](https://github.com/ANRGUSC/wasm2lean/actions/runs/51026486981/job/157539323037) | 29,852 | 59 | 575 | 1,269 | 25.7 s |
| [2](https://github.com/ANRGUSC/wasm2lean/actions/runs/51026486981/job/157539322989) | 4,799 | 59 | 177 | 452 | 6.1 s |
| [3](https://github.com/ANRGUSC/wasm2lean/actions/runs/51026486981/job/157539323111) | 1,271 | 0 | 0 | 19 | 1.9 s |

The [independent integer run](https://github.com/ANRGUSC/wasm2lean/actions/runs/51030478225)
reproduced the 64 case proofs with the same generated Lean file hash. No
compiler code or kernel workflow changed between these runs.

## Results and proof boundaries

| Layer | Checked result | What remains outside the proof |
|---|---|---|
| [Core replay](https://github.com/ANRGUSC/wasm2lean/actions/runs/51026486981) | The four modules generate 44,470 equations for 2,917 defined functions, with zero skipped or partial. Each job separately checks the decode certificate and equations and audits theorem axioms. | The equations describe Wasm execution. Functional correctness needs a separate argument. |
| [Component](component/README.md) | Lean checks the section framing, selected wiring and the identity of export 1920 for any successful core 0 decode. | OS file identification, general component validation, canonical ABI execution, engine and host. |
| [Vesper source](source/README.md) | The original verifier accepts a specific 67-byte receipt for the two rows x ≤ U and −x ≤ −L exactly when U < L. | Raw byte statements require the UTF-8 decoding, JSON parse and size hypotheses. |
| [Guarded call](binary/README.md) | A successful guarded call implies the unmodified core invocation succeeded on the same six arguments, the typed source verifier accepts, and no integer satisfies the two rows. | Caller installs the canonical buffers. The guard supports equal-width positive bounds and succeeds only when the leading digits already establish strict order. |
| [General validated call](Validated.lean) | For any successful modeled call followed by successful post-validation, the parsed integer rows have no solution. The call starts from the pinned core bytes. | This path requires independent replay of the input receipt. The post-validator accepts one integer obligation without axioms or pins and supports nonnegative decimal weights with tag 4. |
| [Per-input proofs](receipts.py) | Lean checks each accepted case against a typed matrix and the exact binary receipt. | Python forms the requested matrix and canonical JSON. Execution of Wasmtime and the JSON parser are observed externally. |

The differential run uses two persistent instances, one of the component
and one of its main core. All 280 results agreed with the test oracle, including
216 rejections and 64 acceptances (62 distinct accepted input triples).
All 64 accepted cases produced kernel proofs, including a two-variable case.
One acceptance tests an explicitly allowed source axiom. Its arithmetic
infeasibility proof is independent of the pin. The stricter post-validator
rejects pinned inputs. The public proof audits allow only `propext`,
`Classical.choice` and `Quot.sound`.

## Reproduce

Use Python 3.12, elan and Linux. Run from the repository root. The
[integer workflow](../../.github/workflows/vesper-refutations.yml) performs
an independent build. The [module workflow](../../.github/workflows/vesper-kernel.yml)
runs the four expensive jobs separately. Preserve custom sections.

```sh
set -eu
python3 -m pip install wasmtime==51.0.0
repo=$PWD
work=$(mktemp -d)
(cd "$work" && python3 "$repo/bench/vesper/extract.py")
(cd lean && lake build Wasm2Lean)
export ELAN_TOOLCHAIN=leanprover/lean4:v4.37.1
python3 bench/vesper/component/differential.py "$work"
python3 bench/vesper/component/replay.py "$work"
for i in 3 2 1 0; do
  python3 -m wasm2lean check "$work/core$i.wasm" --keep-custom --split \
    --ready-schedule -j 3 -d "$work/core$i" \
    --report "$work/report$i.json" --profile "$work/profile$i.json"
done
ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0 python3 bench/vesper/source/replay.py --out "$work/src35"
python3 bench/vesper/source/replay.py --version 4.37.1 --lean-sources "$work/src35" --out "$work/src37"
python3 bench/vesper/binary/replay.py "$work" "$work/src37" --out "$work/joint"
export LEAN_PATH="$work/src37/.lake/build/lib/lean"
python3 bench/vesper/receipts.py "$work/checker.wasm" "$work/instances"
python3 bench/vesper/after.py "$work/instances/inputs.json" "$work/src37" "$work/joint"
```

## Try another integer refutation

The following system expresses x + y ≤ 1, x ≥ 1 and y ≥ 1. Adding all
three inequalities yields 0 ≤ −1. A weight vector tells the checker how
to form the combination. The runner requires acceptance from the component
and its core before it generates and checks an infeasibility proof.

```sh
echo '{"rows":[[[1,1],1],[[-1,0],-1],[[0,-1],-1]],"weights":[1,1,1]}' > "$work/query.json"
python3 bench/vesper/receipts.py "$work/checker.wasm" "$work/example" --query "$work/query.json"
```

Inspect `inputs.json`, `Instances.lean`, `audit.log`, and `success.json`.
The theorem uses [Replay.lean](Replay.lean) to decode the integer weights
and Vesper's original `checkInteger_sound` theorem to rule out every integer
point. An executable `#guard` also checks the original byte entry point.
This split matters because direct definitional reduction stalls inside the
private decimal parser. The separate source proof tackles that parser for the
fixed interval receipt using lemmas about the original definitions.

[After.lean](After.lean) executes the original Lean byte checker and the
independent post-validator over the retained inputs, including all rejection
cases. The observed totals were 64 and 63 acceptances, respectively.
The one difference is the policy on a declared and pinned axiom. This
runtime test complements the proofs. It does not use the Wasm result to
select which inputs are exercised.
