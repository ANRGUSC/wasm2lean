### Not done

Everything the campaign did not achieve, by area. Each item is also in the "Not done"
part of its workstream in `CAMPAIGN_LOG.md`.

**Semantics.**
- Outside the claimed feature set, skipped with a reason in the official suite: SIMD
  (`v128`), threads and atomics, exception handling, GC, typed function references,
  memory64, multi-memory, tail calls, extended constant expressions, most of reference
  types.
- Inside core Wasm 2.0 and still without semantics: `memory.init`, `data.drop`, and the
  table instructions (`table.get`, `table.set`, `table.grow`, `table.size`, `table.fill`,
  `table.copy`, `table.init`, `elem.drop`); `externref` tables.
- No validator: the 2,265 `assert_invalid` commands of the official suite are skipped.
- Nothing is proved about NaN payloads beyond what the oracle model says (the NaN choice
  is a host parameter).
- The compiled CPS interpreter (`--cps` in the runners) copies the memory on every store;
  only the direct-style interpreter writes in place.
- The independent checker `nanoda` re-checked the tutorial and @@ND_NANODA@@; every
  other certificate of campaign 2 was checked by Lean's kernel only (`leanchecker` and
  `lean4lean` were not run).

**Host, WASI, linking.**
- 14 of the 46 functions of WASI preview 1 have no model (`fd_allocate`,
  `fd_fdstat_set_rights`, `fd_filestat_set_times`, `fd_renumber`, `path_filestat_set_times`,
  `path_link`, `path_readlink`, `path_symlink`, `poll_oneoff`, `proc_raise`, four `sock_*`);
  no symbolic links, rights or timestamps; one preopened directory.
- The official `wasi-testsuite`: 32 of 72 programs do not agree with both runtimes (20 call
  a function without a model, 12 hit a gap of the model).
- Component Model, WASI 0.2 and 0.3: not started.
- An instance that imports one global under two names runs correctly, but its lifted
  equations are not connected to the program; memories, tables and globals imported from
  outside a program are fresh and zero.

**Properties.**
- Equivalence of functions with a loop: none attempted (@@ND_LOOPP@@ dev build pairs).
  No termination bound, summary or exact trap condition for a function with a loop;
  trap-freedom only for loops that are not nested and do not touch memory.
- Recursion, calls to imports, and calls through a table that is imported, managed by the
  host, larger than 256 entries, or can reach more than 16 functions.
- Two builds that keep the same data at different addresses are compared over one memory;
  reads at a symbolic index of a data segment are not decided (16 dev pairs).
- Whole-state equivalence leaves no room for a scratch area: builds whose frame
  `wasm-opt` turned into fixed addresses are equivalent on the observations only.
- Stack-free summaries: no separation hypothesis for an address that depends on a loaded
  value (`ringbuf` on the held-out split).
- The equivalence pairs left open (listed in `CAMPAIGN_LOG.md`, "Workstream E").
@@ND_RUST@@

**Rust.**
- `handle_alloc_error` with a custom handler, unwinding, `wasm32-wasip2`.
- One `rustwasi` dev item exceeds the 120 s run limit on the model (unoptimised build); it
  agrees when given 900 s.

**Scale.**
@@ND_SCALE@@

**Use.**
- No package on PyPI and no published Lean build cache; the command line is the stable
  interface, the Python modules are not a library API. CI runs the fast subset; the
  benchmark tracks are run by hand.
