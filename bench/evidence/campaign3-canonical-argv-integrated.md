# One exact-guest kernel environment for the initial allocations

The pinned canonical module was certified in one 13-function scope: 363
equations, 9,586 audited theorems, all standard axioms only. The independent
startup, argv and allocator components were rebuilt against that very same
`Coreutils` namespace, not merely compared across separate scoped packages.

`CatArgvColdIntegration.real_arg_allocations` derives every cold allocator
word from the exact initialized module and checked CRT, main argument and
WASI size-write memory transitions. Both real four-byte allocations execute
with fuel at least 10, respectively returning 1,624,672 and 1,624,688,
with their exact heap updates and unchanged world. It does not yet prove
the next successful args_get guest continuation, full alignment/cleanup,
return of the Rust vector, or execution of f17 from module entry.

The separately checked two-allocation package was independently accepted by
Nanoda (215,607 declarations, no typechecker errors); the one warning is an
axiom display limitation, not a verification error. Its receipt is linked
below and does not include the subsequent integrated theorem.

- [Independent two-allocation replay](campaign3-canonical-two-allocator-return-nanoda.json)
- Reproduce the integrated main proof: `bench/adopt-cat/check-cold-integration.sh /path/to/coreutils.wasm /path/to/replay`.
