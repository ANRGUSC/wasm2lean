# Exact compiled argument initializer, first host consumption

The canonical build with SHA-256 `316191156f08cebc9c0f3e1046a5e1163a316a17fc9810c0db82f19ee7f95fa0` was checked with pinned Lean 4.37.1. The selected actual f658 scope certified 47 equations, with 9,017 audited theorems, in 423.4 seconds. The added theorem `CatArgvFirstStep.reaches_vector_allocation` checked under the standard three axioms only.

Under the explicit initial WASI argv contract and sufficient guest stack memory, the actual call of import slot 0 writes both size words into the f658 frame. The exact branch equations then read those words, compute the four-byte pointer-vector allocation size and select the real allocation continuation. This is the first checked guest consumption of the argument service, not merely a standalone host lemma. The actual allocator outcome, copy and final Rust-vector ABI results remain open. No whole-guest or frozen-cohort credit is claimed.

Reproduce with `bench/adopt-cat/check-argv-thunk.sh /path/to/coreutils.wasm /path/to/replay` using the repository's Lean toolchain.

## Actual one-element Rust vector construction

Three additional checked exact-byte lemmas cover the real f658 continuations after successful WASI args_get. Their premises are explicit and tools do not replace the helper code: a successful f22 allocation of the vector slot, the actual f810 length and f813 string-buffer results, and in-bounds memory copies/stores. The resulting branch initializes the one-item vector builder, copies exactly three bytes, installs the String length/pointer/capacity and count 1, then takes the real exhaustion route into cleanup without requesting a reallocation. The composed file passed pinned official Lean with the standard three axioms only. The unchanged kernel report covers the same exact 47 f658 equations. The caller-to-callee composition for aligned allocation, the earlier successful args_get guest transition, and the actual f816 cleanup / ABI return remain open.
