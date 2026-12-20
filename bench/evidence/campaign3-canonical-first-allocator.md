# Initial actual allocator branch

The canonical startup's first two allocator header words are proved zero from the exact initialized module. The CRT and TLS writes preserve them, as do the actual argument capture/Once-cell writes and the argument-size service's stack writes. These preservation lemmas are explicit on guest memory and audit to the standard axioms only.

In the separately checked f813/f814 scope for the same frozen bytes, Lean accepted 2/2 functions, 9,202 audited theorems and the exact decode certificate in 622.2 seconds. The checked `CatFirstAllocation.cold_prefix` consumes the initial zero words and memory capacity to establish the actual heap setup stores and reach the real bin-initialization loop. It does not yet establish a successful allocation, prove any generic allocator invariant, or close the Rust vector returned to f100.

Run `bench/adopt-cat/check-first-allocator.sh /path/to/coreutils.wasm /path/to/replay` with the pinned Lean 4.37.1 environment.
