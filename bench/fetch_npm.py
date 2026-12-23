#!/usr/bin/env python3
"""Fetch pinned third-party WebAssembly binaries from the npm registry.

  python3 -I bench/fetch_npm.py LIST.json OUTDIR

LIST.json names, for every module, the package, the exact version, the path of
the binary inside the package tarball and the sha256 of the binary (`base64`: true when
the member is a JavaScript file with the module embedded as a base64 string).  The tarball
is downloaded from registry.npmjs.org, the one member is read out of it (nothing
is extracted to disk, no package script runs) and written to OUTDIR/<name>.wasm
only when its hash matches.  The binaries are not redistributed in this
repository.
"""
import base64, hashlib, io, json, os, re, sys, tarfile, urllib.request


def tarball_url(package, version):
    base = package.split('/')[-1]
    return 'https://registry.npmjs.org/%s/-/%s-%s.tgz' % (package, base, version)


def main():
    lst, out = sys.argv[1], sys.argv[2]
    os.makedirs(out, exist_ok=True)
    cache = {}
    bad = 0
    for m in json.load(open(lst))['modules']:
        dst = os.path.join(out, m['name'] + '.wasm')
        if os.path.exists(dst) and hashlib.sha256(open(dst, 'rb').read()).hexdigest() == m['sha256']:
            print('%-18s present' % m['name'])
            continue
        url = tarball_url(m['package'], m['version'])
        if url not in cache:
            req = urllib.request.Request(url, headers={'User-Agent': 'wasm2lean-bench-fetch'})
            cache[url] = urllib.request.urlopen(req, timeout=300).read()
        tf = tarfile.open(fileobj=io.BytesIO(cache[url]), mode='r:gz')
        try:
            data = tf.extractfile(m['member']).read()
        except (KeyError, AttributeError):
            print('%-18s MISSING member %s in %s' % (m['name'], m['member'], url))
            bad += 1
            continue
        if m.get('base64'):         # the module is a base64 string inside a JavaScript file
            b = re.search(rb'AGFzbQ[A-Za-z0-9+/]{40,}={0,2}', data).group(0)
            data = base64.b64decode(b + b'=' * (-len(b) % 4))
        h = hashlib.sha256(data).hexdigest()
        if h != m['sha256']:
            print('%-18s HASH MISMATCH %s (expected %s)' % (m['name'], h, m['sha256']))
            bad += 1
            continue
        with open(dst, 'wb') as f:
            f.write(data)
        print('%-18s %8d bytes  %s@%s' % (m['name'], len(data), m['package'], m['version']))
    sys.exit(1 if bad else 0)


if __name__ == '__main__':
    main()
