#!/usr/bin/env python3
"""Random valid modules from binaryen's fuzzer (`wasm-opt --translate-to-fuzz`).

  python3 bench/fuzz.py N [first_seed]     -> bench/build/fuzz/*.wasm, bench/fuzz_manifest.json

Used for hardening only (they are full of floats); not part of the 80/20 corpus.
"""
import json, os, random, subprocess, sys
ROOT = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(ROOT))
from wasm2lean import wasmparse   # noqa: E402
WOPT = os.path.join(os.path.dirname(ROOT), 'tools', 'node_modules', '.bin', 'wasm-opt')
FEATURES = ['--mvp-features', '--enable-sign-ext', '--enable-mutable-globals', '--enable-multivalue', '--enable-bulk-memory']


def main():
    n = int(sys.argv[1])
    first = int(sys.argv[2]) if len(sys.argv) > 2 else 0
    out = os.path.join(ROOT, 'build', 'fuzz')
    os.makedirs(out, exist_ok=True)
    mods = []
    for seed in range(first, first + n):
        rnd = random.Random(seed)
        raw = os.path.join(out, 'seed%04d.bin' % seed)
        open(raw, 'wb').write(bytes(rnd.randrange(256) for _ in range(rnd.randrange(300, 3000))))
        wasm = os.path.join(out, 'fuzz%04d.wasm' % seed)
        p = subprocess.run([WOPT, raw, '-ttf'] + FEATURES + ['-o', wasm], capture_output=True, text=True)
        if p.returncode != 0:
            print('gen fail', seed, p.stderr[:200])
            continue
        try:
            m = wasmparse.parse(open(wasm, 'rb').read())
        except Exception as e:      # noqa
            print('parse fail', seed, e)
            m = None
        exps = [{'name': nm.decode(), 'kinds': []} for nm, k, i in (m.exports if m else []) if k == 0]
        mods.append({'id': 'fuzz/fuzz%04d/ttf' % seed, 'family': 'fuzz', 'prog': 'fuzz%04d' % seed, 'cfg': 'ttf',
                     'wasm': os.path.relpath(wasm, ROOT), 'split': 'fuzz', 'exports': exps, 'mode': 'fuzz'})
    json.dump({'modules': mods}, open(os.path.join(ROOT, 'fuzz_manifest.json'), 'w'), indent=1)
    print('generated', len(mods))


if __name__ == '__main__':
    main()
