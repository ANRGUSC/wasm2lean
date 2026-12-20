# Canonical cat proof replay receipts

Both checks bind to the frozen 1,218,610-byte module, SHA-256 `316191156f08cebc9c0f3e1046a5e1163a316a17fc9810c0db82f19ee7f95fa0`. Neither is a whole-app proof.

## Empty runtime writer

Run `bench/adopt-cat/check-runtime-empty-flush.sh /path/to/coreutils.wasm /path/to/replay` with the pinned Lean environment active. Lean accepted the byte certificate and all 16 scoped equations of the actual function 53; the scoped audit counted 8,962 theorems. The two added statements were checked by Lean and use only `propext`, `Classical.choice`, and `Quot.sound`. Given the empty buffer-length word and an in-bounds result slot, this exact compiled flush emits the success tag 255, leaves the host World unchanged, and returns normally. Establishing that the caller actually maintains the empty-buffer premise and the remaining concrete heap-release obligations is separate.

## Independent finite-copy replay

The generalized live-cache proof as of `05c48c6`, including the conditional applet epilogue, was replayed independently with Nanoda. It checked 217,170 declarations in 618.6 seconds, with no typechecker errors and one pretty-printer-only warning (`Unable to print axioms`). Official Lean's separate targeted audit establishes the standard-axioms-only claim. This receipt applies to the finite drain beginning at the stated live loop premises and not to the later preheader, default startup, or actual cleanup proof. It does not count toward the separate frozen loop/Rust benchmark denominators.
