# Rust proof coverage

Use a fuel certificate when you need a bound for the Wasm interpreter. At
the certified budget and every larger budget, `invoke` cannot return `.oof`.
**Traps remain possible.** The result can also be an exit, invalid instruction,
or unsupported operation. A fuel bound alone says nothing about the value
returned, which memory changed, or the equivalence of two builds.

## Choosing the table model

By default, `wasm2lean prove terminates` first tries
[`CallDepth.Bound`](../lean/Wasm2Lean/CallDepth.lean). Its guarantee holds for
all hosts, arguments and stores. The structural check covers both arms of each
branch. It requires an acyclic direct call graph without loops or imported
callees. Two successive calls share the same predecessor budget. Other code
may still be eligible for the symbolic prover.

Use `--managed-table` **only if the embedder handles table dispatch**. This
opts into a separate structural proof. A function that reaches
`call_indirect`, including through a direct callee, gets a
`CallDepth.ManagedBound`. To apply its `sufficient` theorem, prove
`CallDepth.ManagedTable host`. The host must supply `some dispatch` and
that callback must never return `.oof` for any of its inputs. The guest
bound counts the dispatch as a host operation. It gives no budget for the
host implementation. A private table (`host.indirect = none`) does not meet
this premise. Neither do callbacks that can propagate fuel exhaustion from
another guest.

The command prints `CONDITIONAL` for these functions. In the JSON report,
look for `terminates.status = "conditional"`, `derivation = "managed-call-depth"`
and the explicit hypothesis in `hyps`. Exit code 0 means Lean accepted
the requested proof including its premises. Functions that need no dispatch
retain their ordinary `proved` verdict. The flag works only with `terminates`
and fails if any requested root lacks a structural plan. Both structural
proof modes check exact decode and the corresponding theorem against the
interpreter. Use `check` separately for lifted node equations.

## What the evidence covers

These counts use the [frozen Rust cohorts](../bench/campaign3_frozen.json).
Each row counts only kernel proofs with no extra hypotheses. The fuel row
uses the new structural receipts. The other rows come from the historical
property reports and cover different claims.

| Claim | Development | Held-out | Total |
|---|---:|---:|---:|
| No fuel exhaustion at sufficient budget | 2,779 / 3,341 | 598 / 730 | 3,377 / 4,071 functions |
| No trap | 225 / 3,341 | 108 / 730 | 333 / 4,071 functions |
| Same observation across builds | 135 / 536 | 29 / 141 | 164 / 677 pairs |
| Same whole state across builds | 135 / 536 | 35 / 141 | 170 / 677 pairs |

The pair rows cover the loop-free comparisons. The historical reports also
contain 1,773 looping pairs without a comparison attempt. The original
299 and 82 proved observational comparisons include conditional proofs and
proofs using native evaluation. A residual formula describing a possible
trap is neither a trap-freedom theorem nor a concrete counterexample.
Recompute the breakdown with
[`campaign3_rust_obligations.py`](../bench/campaign3_rust_obligations.py) and
[`campaign3_compare.py`](../bench/campaign3_compare.py).

### Direct fuel receipts

The [full hosted repeat](https://github.com/ANRGUSC/wasm2lean/actions/runs/50831351134)
at `1684768` passed all 20 shards, including `s_error`, and the collector.
Lean established fuel bounds for 2,779 of 3,341 development functions
and 598 of 730 held-out functions. The [archive comparison](../bench/evidence/campaign4-hosted-depth.json)
matches every verified identity and budget and every unresolved identity
in both splits against the earlier mixed run. These results allow traps.

The [reconciliation](../bench/evidence/campaign4-rust-depth.json) covers all
180 frozen modules. It adds 1,925 unconditional fuel bounds to the previous
1,452. The original [hosted run](https://github.com/ANRGUSC/wasm2lean/actions/runs/50759599214)
failed. Its 19 passing shards cover 3,223 of 3,856 functions. Shard 8
rejected the text `s_error` in successful Lean diagnostics. A
[separate local replay](../bench/evidence/campaign4-s-error-depth.json)
after the parser fix checked all five pinned binaries and certified 154
of the remaining 215 functions. The reconciliation records both revisions,
the local Git tree, source file hashes, GitHub archive digests and each
held-out repeat log. These are repeated measurements on the original split.

The direct checker leaves 694 functions open. Of these, 399 contain an
indirect call and 295 reach one through a direct callee. No frozen symbolic
execution limit changed. The separate managed-table plans propose 562
conditional bounds in [development](../bench/evidence/campaign4-managed-dev-plan.json)
and 132 in the [held-out repeat](../bench/evidence/campaign4-managed-heldout-plan.json).
**Plans are not kernel results.** These numbers never add to the
unconditional fuel count.

The [managed-table replay of `s_box`](../bench/evidence/campaign4-managed-s-box.json)
ran Lean on all five pinned development builds. It checked 63 direct bounds
and 26 conditional bounds among 89 functions. The direct results are
already included above. In the unoptimized build, function 89 requires a
guest budget of at least five under the dispatch premise. These checks
still permit traps.

## Two builds that both finish

[Campaign 8](../bench/CAMPAIGN8.md) compares two builds of a function and proves one of three statements.
The budgets may differ. None says whether the builds finish, so each is weaker than equality
at every common fuel value. The checker is verified in Lean and the search for certificates is not trusted.

- **S2**: if both invocations finish, their results, memory, globals and world are equal.
- **S3**: the same, but the memory is compared outside the stack frames. It assumes that only the
  instructions that the theorem lists for each build touch those frames, and, for matched calls, that the stack has room.
- **S4**: S2 or S3, unless the debug build does not return. A panic of the debug build says nothing
  about the release build, so this is not an equivalence.

| Development pairs of the frozen Rust cohort | S2 | S3 | S4 |
|---|---:|---:|---:|
| Loop-free exports | <!-- c8:dev:loop-free:rust -->220 / 536 | <!-- c8:dev:loop-free:rust:S3 -->61 / 536 | <!-- c8:dev:loop-free:rust:S4 -->60 / 536 |
| Looping exports | <!-- c8:dev:looping:rust -->89 / 1,454 | <!-- c8:dev:looping:rust:S3 -->13 / 1,454 | <!-- c8:dev:looping:rust:S4 -->44 / 1,454 |

| Old held-out split, a repeated measurement | S2 | S3 | S4 |
|---|---:|---:|---:|
| Loop-free exports | <!-- c8:heldout:loop-free:rust -->44 / 141 | <!-- c8:heldout:loop-free:rust:S3 -->19 / 141 | <!-- c8:heldout:loop-free:rust:S4 -->12 / 141 |
| Looping exports | <!-- c8:heldout:looping:rust -->27 / 319 | <!-- c8:heldout:looping:rust:S3 -->15 / 319 | <!-- c8:heldout:looping:rust:S4 -->28 / 319 |

| New held-out crates, seen for the first time | S2 | S3 | S4 |
|---|---:|---:|---:|
| Looping exports | <!-- c8:holdout8:looping:rust -->17 / 380 | <!-- c8:holdout8:looping:rust:S3 -->6 / 380 | <!-- c8:holdout8:looping:rust:S4 -->13 / 380 |

No row counts twice. Of the S2 development rows, <!-- c8:dev:loop-free:rust:no assumption -->215 / 536 loop-free and <!-- c8:dev:looping:rust:no assumption -->88 / 1,454
looping pairs need no assumption. The others assume that the memory has at least its declared size, that the globals start at
their initial values, or that the module uses its own table. The marks, set after an untrusted prototype had run on development rows but before the Lean checker existed, and which of them
were missed, are on the Campaign 8 page. The marks were set for all languages together. Most open pairs
reach the allocator or the formatting code of the standard library, or have loops that the search cannot match.

## Reproduce the checks

From the checkout, use the pinned Lean toolchain, Rust 1.97.0 and Node
22.23.5. The following commands replay the missing development shard and
exercise a managed dispatch through several direct calls.

```sh
(cd lean && lake build Wasm2Lean)
(cd tools && npm ci)
rustup toolchain install 1.97.0 --profile minimal --target wasm32-unknown-unknown
export RUSTUP_TOOLCHAIN=1.97.0
python3 bench/tracks/rust/build.py --programs s_error s_box
python3 bench/campaign3_rust_depth.py --programs s_error --report s-error.json
python3 -m wasm2lean prove terminates --managed-table 89 \
  bench/build/rust/std/s_box__rustc-O0.wasm -d managed --report managed.json
python3 bench/campaign4_managed_depth.py --programs s_box --report s-box.json
```

To audit the historical receipts while the archives are available, save the
20 original ZIPs as `<artifact_id>.zip` in one directory, rebuild `s_error`
and pass the directory to `python3 bench/campaign4_rust_accounting.py`.
That script checks recorded evidence and byte identities without rerunning
Lean. A fresh run on a new revision has a different commit field.

The [full managed-table workflow](../.github/workflows/campaign4-managed-depth.yml)
requires all 20 kernel jobs and validates the exact proposal, per-function
budgets, binary hashes, audit records and held-out repeat logs before
publishing the summary. Its two proof categories remain separate.
