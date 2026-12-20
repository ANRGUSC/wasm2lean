#!/usr/bin/env python3
"""Interleaved single-fixture measurement at the unchanged 120-second cap."""
import hashlib
import json
from pathlib import Path
import tempfile
import time

import wasi

ROOT = Path(__file__).resolve().parent


def trial(fn, module, case, indexed=False):
    start = time.monotonic()
    with tempfile.TemporaryDirectory() as d:
        options = {'indexed': indexed} if fn is wasi.run_model else {}
        result = fn(str(module), case, d, wasi.RUN_TIMEOUT, **options)
    return result, time.monotonic() - start


def main():
    m = ROOT / 'build/rustwasi/w_alloc_stress__rustc-O0.wasm'
    cases = json.loads((ROOT / 'tracks/rustwasi/cases/w_alloc_stress.json').read_text())
    case, = (c for c in cases if c['name'] == 'long')
    refs = {ref: trial(fn, m, case) for ref, fn in (('node', wasi.run_node), ('wasmtime', wasi.run_wasmtime))}
    rows = []
    for iteration, order in enumerate([(False, True), (True, False), (False, True)]):
        for indexed in order:
            r, sec = trial(wasi.run_model, m, case, indexed=indexed)
            rows.append({'repeat': iteration + 1, 'runner': 'indexed' if indexed else 'direct',
                         'seconds': round(sec, 3), 'status': r['status'], 'code': r['code'],
                         'agree': {ref: wasi.same(r, x) for ref, (x, _) in refs.items()}})
    print(json.dumps({'module': m.name, 'sha256': hashlib.sha256(m.read_bytes()).hexdigest(),
                      'case': case, 'timeout_seconds': wasi.RUN_TIMEOUT, 'trials': rows,
                      'refs_agree': wasi.same(refs['node'][0], refs['wasmtime'][0])}, indent=2))


if __name__ == '__main__':
    main()
