# Initial actual allocator branch

The canonical startup's first two allocator header words are proved zero from the exact initialized module. The CRT and TLS writes preserve them, as do the actual argument capture/Once-cell writes and the argument-size service's stack writes. These preservation lemmas are explicit on guest memory and audit to the standard axioms only.

In the separately checked f813/f814 scope for the same frozen bytes, Lean accepted 2/2 functions, 9,202 audited theorems and the exact decode certificate in 622.2 seconds. The checked `CatFirstAllocation.cold_prefix` consumes the initial zero words and memory capacity to establish the actual heap setup stores and reach the real bin-initialization loop. It does not yet establish a successful allocation, prove any generic allocator invariant, or close the Rust vector returned to f100.

Run `bench/adopt-cat/check-first-allocator.sh /path/to/coreutils.wasm /path/to/replay` with the pinned Lean 4.37.1 environment.

## Completed first actual allocation

The new composed theorem checks `f813` including its original `f814`: after the actual cold-start writes, exactly eight bin-initialization iterations run, the actual top-chunk header is set, and the four-byte request returns payload address 1,624,672. The result includes the exact updated memory and unchanged host and global state. The explicit precondition is cold metadata (zero current top, init marker and three bitmap/free-cache words) with in-bounds writes and fuel at least 10. No allocator output is assumed. Lean audited all nine added statements at standard axioms only. Initial zero-word and frame lemmas support composition to canonical startup; the subsequent allocations, Rust vector construction and f17 entry still do not have a composed whole-app proof.

## Actual second allocation and canonical string

A second kernel-checked theorem starts at the first allocator's exact warm result, uses the actual compiled code and returns a different payload at 1,624,688. It does not assume a successful call and models the exact updated heap. The word-validity proof from the canonical active initializers and CRT parameterizes all allocator words within surviving bounds; it applies to all three additional bitmap/free-cache addresses.

The separately selected compiled strlen `f810` scope certified 12 equations and audited 8,953 theorems in 569.6 seconds. `CatArgvLength.length_after_canonical_argv_write` proves that the actual compiled strlen returns 3 and preserves store and world when its real buffer has the modeled `cat\0` write. Load bounds and all four actual memory reads were checked, not sampled. These pieces still do not establish whole Rust argv-vector construction or dispatch to `f17`.
