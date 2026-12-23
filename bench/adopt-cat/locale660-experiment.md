# Canonical f660 locale-construction trace (experimental)

The normalized guest digest is
`316191156f08cebc9c0f3e1046a5e1163a316a17fc9810c0db82f19ee7f95fa0`.
The trace proposal covers 1,484 calls and 24,927 lifted continuation
steps, and its 6,866-byte entry footprint is recorded in locale660-seed.json.
The recorded full output memory agrees with the separately observed V8
frame. These observations are not a theorem about the guest.

`CatGrowingTrace` independently proves the soundness of the finite
memory checker, including memory.size and successful memory.grow, with
the initial memory's actual size and declared page limit as explicit
inputs. `CatLocale660Seed.models` proves the complete dynamic and static entry
footprint from the exact startup memory. The locale helper continuation
proof is still unfinished. `CatGrowingCheckpoint` permits finite
certificate segments to be joined after lossless sparse-model compaction;
its soundness and `CatSnapshotCompact.compactPrefix_get` are independently
kernel-checked.

To generate the candidate from the exact guest:
```sh
python3 bench/adopt-cat/guest_locale660_lean.py WASM NEW_OUTPUT_DIRECTORY
```
An optional `--frames` directory supplies the independent V8 comparison.
The generator splits the 49,854 path definitions into 20 bounded,
noncomputable definition shards and splits even large single-call
execution proofs by declaration dependencies. The snapshot proposals
compact after at least 128 new range writes; Lean must verify each
compaction equality.

With the exact `Coreutils` scoped lift and checked `CatGrowingTrace` /
`CatGrowingCheckpoint` / `CatCopyChunks` dependencies available in `LEAN_PATH`, run:

```sh
bench/adopt-cat/check-locale660-candidate.sh NEW_OUTPUT_DIRECTORY samples
```

The `samples` mode checks all 35 supplemental lift modules, the 20 path
shards, and selected execution and snapshot checks (not the full trace).
The full first execution shard (350 declarations, 30 completed tail
calls `run1483` through `run1454`) checked, and each of its 30 run
theorems was individually audited using only standard Lean axioms.
The generator rewrites each equation once before simplification and
explicitly checks the selected branch in the large allocator equation. The initial read `v1s0o0_2` and first literal
compaction checkpoint `v35s194` were checked without axioms. The first two 350-declaration data parts also checked. The second
initially exhausted memory on a 5,493-byte copy; after adapting
`CatCopyChunks.readJoinTo`, its source bytes are checked in chunks of
at most 128 and joined into a proof of the same atomic copy. No
complete data or execution certificate is claimed. The optional `all` mode attempts the
full experimental check and audits the final three theorem dependencies
if it finishes.

The output is an experimental set of Lean sources; **generating it does
not imply that Lean checked it**. Do not use its proposed run_model or
run_stable theorems as release evidence. The canonical replay does not
audit this unfinished generator's outputs.

### Detached final-output projection checkpoint

For the generated canonical candidate, the proposed final snapshot contains
4,191 ordered entries. The projection generator retains 224 overlapping
entries and checks the 132 command-transfer target ranges (1,715 bytes).
The 75-module sparse projection graph was checked locally using the pinned
Lean kernel with a 1,500 MB per-process limit: 131 first-stage range-filter
checks in 17 parts, 33 second-stage target checks, and the separately checked
append and agreement proofs. Its conditional theorem is
`CatLocale660SparseProjection.project`, audited with only
`propext`, `Classical.choice`, and `Quot.sound`. Its premise is an actual
memory model of the generated complete source snapshot, not merely equality
to observed bytes.

The projection generator now shares that complete ordered source
representation with the final checkpoint of the normal Data certificate.
It replaces the final giant literal by the equivalent balanced append
representation; **all existing Data checkpoint validation must still check**.
There is no assumed Python equality to a separately observed snapshot.
The candidate checker compiles the sparse graph before the Data shards,
and the final theorem explicitly type-checks `CatLocale660Data.verified`
against the complete shared output state `(1703936, source)` required by
the checked `CatLocale660DataBridge.withData`. At this checkpoint the
modified actual last Data shard and final theorem have not yet checked.
A detached trial of a separate final-output projection wrapper with the
command-transfer module exceeded the 1,500 MB kernel cap. That wrapper
is omitted from the replay because the direct Data certificate argument
already enforces the complete source-state equality; the detached sparse
projection itself checked in full. The separate `CatLocale660.run0`,
`run_model`, and `run_stable` audits remain required by the candidate
checker. None of these conditional results is a complete
canonical guest theorem or independent release receipt.
