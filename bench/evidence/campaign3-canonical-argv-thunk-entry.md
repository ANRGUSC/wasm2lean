# Exact compiled argument initializer, first host consumption

The canonical build with SHA-256 `316191156f08cebc9c0f3e1046a5e1163a316a17fc9810c0db82f19ee7f95fa0` was checked with pinned Lean 4.37.1. The selected actual f658 scope certified 47 equations, with 9,017 audited theorems, in 423.4 seconds. The added theorem `CatArgvFirstStep.reaches_vector_allocation` checked under the standard three axioms only.

Under the explicit initial WASI argv contract and sufficient guest stack memory, the actual call of import slot 0 writes both size words into the f658 frame. The exact branch equations then read those words, compute the four-byte pointer-vector allocation size and select the real allocation continuation. This is the first checked guest consumption of the argument service, not merely a standalone host lemma. The actual allocator outcome, copy and final Rust-vector ABI results remain open. No whole-guest or frozen-cohort credit is claimed.

Reproduce with `bench/adopt-cat/check-argv-thunk.sh /path/to/coreutils.wasm /path/to/replay` using the repository's Lean toolchain.
