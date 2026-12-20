# Canonical argv warm allocations (checked guest code)

After the first two allocations, the exact modeled args_get writes the argv
pointer and bytes entirely outside all allocator metadata read by the next
allocations. Lean composes those exact memory writes with the compiled allocator
to confirm the real twelve-byte vector-slot pointer 1,624,704. From that result
and the actual vector builder's three stack writes, Lean checks the three-byte
string-buffer allocation at 1,624,720. The resulting heap changes and unchanged
host/world are explicit. Both theorems depend only on the standard Lean axioms.

A separate exact scope with f22/821/822 verified 27 equations and audited 8,980
theorems. The added ABI proof establishes the actual selected f22 route:
requesting size 12 and alignment 4 calls f813 directly. The alternative aligned
allocator route is not used on this vector allocation and is not claimed as
part of the proof.

The earlier guest args_get continuation and later releases/ABI result are still
separate obligations. These results do not establish end-to-end cat execution.

Reproduce with `bench/adopt-cat/check-first-allocator.sh` and
`bench/adopt-cat/check-vector-allocator.sh`, each taking the canonical Wasm path
and a separate output directory.

## Exact writeback, copy and field layout

The same audited scope checks the actual args_get import writing into the two
concrete allocated pointer/payload regions. The four-byte `cat\0` data survives
the real allocation and vector-builder writes. The Wasm `memory.copy` result
contains exactly the three string bytes at the real string buffer, and preserves
every disjoint word. The exact one-item vector field updates are consistent
with length 3, pointer 1,624,720, and capacity 3; the builder count becomes 1.
The copies and field updates preserve the heap header words needed by release.
All new statements use only the three standard axioms. These are concrete
memory and execution-result obligations, not yet claim closure for the intervening
guest program counters or the later release sequence.
