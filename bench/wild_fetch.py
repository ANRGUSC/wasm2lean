#!/usr/bin/env python3
"""Fetch the third-party binaries used by bench/wild.py (they are not redistributed here).

  mkdir /tmp/wild && cd /tmp/wild && npm init -y
  npm install --ignore-scripts hash-wasm xxhash-wasm source-map es-module-lexer cjs-module-lexer
  python3 -I /path/to/bench/wild_fetch.py /tmp/wild/node_modules /path/to/bench/wild

Collects every `.wasm` file and every base64-embedded module (strings starting with
"AGFzbQ", i.e. "\\0asm") from those packages.  Files are only parsed, never executed.
"""
import base64, hashlib, os, re, sys

PKGS = ['hash-wasm', 'es-module-lexer', 'cjs-module-lexer', 'xxhash-wasm', 'source-map']


def main():
    nm, out = sys.argv[1], sys.argv[2]
    os.makedirs(out, exist_ok=True)
    seen = {}

    def add(name, data):
        h = hashlib.sha256(data).hexdigest()[:12]
        if h not in seen:
            seen[h] = name
            open(os.path.join(out, name + '.wasm'), 'wb').write(data)
    for pkg in PKGS:
        for root, _, fs in os.walk(os.path.join(nm, pkg)):
            for f in sorted(fs):
                p = os.path.join(root, f)
                if f.endswith('.wasm'):
                    add(pkg.replace('-', '_') + '__' + f[:-5], open(p, 'rb').read())
                    continue
                if not f.endswith(('.js', '.json', '.mjs', '.cjs', '.ts')):
                    continue
                s = open(p, 'r', errors='ignore').read()
                for i, m in enumerate(re.finditer(r'AGFzbQ[A-Za-z0-9+/=]{40,}', s)):
                    b = m.group(0)
                    try:
                        data = base64.b64decode(b + '=' * ((4 - len(b) % 4) % 4))
                    except Exception:
                        continue
                    if data[:4] != b'\0asm':
                        continue
                    ctx = s[max(0, m.start() - 200):m.start()]
                    nmz = re.findall(r'"name"\s*:\s*"([\w-]+)"', ctx) or re.findall(r'name\s*=\s*"([\w-]+)"', ctx)
                    base = pkg.replace('-', '_') + '__' + ((nmz[-1] if nmz else os.path.splitext(f)[0])
                                                          .replace('-', '_').replace('.', '_'))
                    add(base + ('' if nmz else '_%d' % i), data)
    print(len(seen), 'modules')


if __name__ == '__main__':
    main()
