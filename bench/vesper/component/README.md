# Vesper component routing

Run from the Wasm2Lean checkout with its pinned Lean toolchain after
`(cd lean && lake build Wasm2Lean)`. The Wasmtime test uses Python
`wasmtime==51.0.0`.

```sh
work=$(mktemp -d)
repo=$PWD
(cd "$work" && python3 "$repo/bench/vesper/extract.py")
python3 bench/vesper/component/differential.py "$work"
python3 bench/vesper/component/replay.py "$work" --out "$work/route"
```

The experiment calls the intact component and core 0 through independent
Wasmtime instances. On the direct path, it copies each byte vector to core
memory using the exported allocator and passes three pointer-length pairs.
Both instances survive across all 280 inputs. The oracle checks the signed
multipliers on a family of one-variable integer contradictions. Additional
cases cover two variables, invalid framing, and axiom pins. The first and
last calls have identical inputs.

## What Lean checks

The generator checks SHA-256 for the component and all four files, walks
the component sections, and checks exact reconstruction with the four core
payloads substituted. It writes a segmented Lean byte literal. Its core
parts use the same file definitions as the split lifter with
`--keep-custom`. The replay uses a fresh directory. No generated binary or
proof object needs to be committed.

* `framing` proves that the section lengths match their complete payloads
  and that the ordered module sections yield exactly the four Core byte
  lists. The framing judgment concerns the bytes following the eight-byte
  component header.
* `route_checked` follows index declarations up to the check export. It
  identifies module 0 as core instance 2, aliases the check function at
  core index 138 in the outer component, and checks the canonical lift
  through memory 0 and realloc 57. The nested component re-exports lifted
  function 43 as `check` via instance 18.
* `check_export` follows core 0 section headers to the export vector and
  checks that the kernel function is index 1920, its allocator is 1919,
  and its memory is 0.
* `pinned_layout` collects those facts for the same component literal.
* `forced_exports` proves that **every successful full Wasm2Lean decode**
  of the main module must have `check` at position 8 of the export vector
  with function index 1920. Section order ensures that later sections cannot
  change the export vector. The proof reads the section headers up to the
  export section and parses its bytes under the same definitions as the
  full decoder. It leaves success of the full decode to the core certificate.

## Scope

Hash checks and the association between the on-disk artifact and the
generated literal are external. The static index projection assumes a
valid component and skips unrelated declarations. It checks the exact
forwarder wire format used here. It supplies no component execution
semantics, proof of the canonical ABI's memory behavior, or proof of the
checker algorithm. The runtime comparisons are tests. Full core equation
certification and proofs about integer receipt semantics are separate runs.
