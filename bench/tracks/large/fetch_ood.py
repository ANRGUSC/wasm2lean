#!/usr/bin/env python3
"""Fetch the out-of-distribution set of the large-modules track.

  python3 -I bench/tracks/large/fetch_ood.py [OUTDIR] [--list LIST.json]

Defaults: LIST.json is ood.json next to this script (nine binaries published on the npm
registry, each pinned by package, exact version, path inside the tarball and sha256), OUTDIR
is bench/build/ood-large.  Each tarball is downloaded from registry.npmjs.org and the one
member is read out of it in memory: nothing else is extracted, no package script runs.
OUTDIR/<name>.wasm is written only when its sha256 matches the list; a module already present
with the right hash is skipped.  Exit status 1 if any module is missing or does not match.

The binaries are third-party and are not redistributed in this repository.  Then:

  python3 -u bench/wild.py --dir bench/build/ood-large --name RUN --prefix O_ --by-size --resume -j 1 --timeout 30000

Same behaviour as `bench/fetch_npm.py LIST OUTDIR`, with the large track's defaults, and
standalone (it needs only Python's standard library).
"""
import argparse, hashlib, io, json, os, sys, tarfile, urllib.request

HERE = os.path.dirname(os.path.abspath(__file__))
TOP = os.path.dirname(os.path.dirname(os.path.dirname(HERE)))


def tarball_url(package, version):
    return 'https://registry.npmjs.org/%s/-/%s-%s.tgz' % (package, package.split('/')[-1], version)


def main():
    ap = argparse.ArgumentParser(description='fetch the pinned out-of-distribution binaries of the large track')
    ap.add_argument('outdir', nargs='?', default=os.path.join(TOP, 'bench', 'build', 'ood-large'))
    ap.add_argument('--list', default=os.path.join(HERE, 'ood.json'))
    a = ap.parse_args()
    os.makedirs(a.outdir, exist_ok=True)
    cache, bad = {}, 0
    for m in json.load(open(a.list))['modules']:
        dst = os.path.join(a.outdir, m['name'] + '.wasm')
        if os.path.exists(dst) and hashlib.sha256(open(dst, 'rb').read()).hexdigest() == m['sha256']:
            print('%-16s present' % m['name'])
            continue
        url = tarball_url(m['package'], m['version'])
        try:
            if url not in cache:
                req = urllib.request.Request(url, headers={'User-Agent': 'wasm2lean-bench-fetch'})
                cache[url] = urllib.request.urlopen(req, timeout=300).read()
            data = tarfile.open(fileobj=io.BytesIO(cache[url]), mode='r:gz').extractfile(m['member']).read()
        except Exception as e:      # noqa: BLE001  (network error, missing member)
            print('%-16s FAILED %s: %s' % (m['name'], url, e))
            bad += 1
            continue
        h = hashlib.sha256(data).hexdigest()
        if h != m['sha256']:
            print('%-16s HASH MISMATCH %s (expected %s)' % (m['name'], h, m['sha256']))
            bad += 1
            continue
        with open(dst, 'wb') as f:
            f.write(data)
        print('%-16s %9d bytes  %s@%s (%s)' % (m['name'], len(data), m['package'], m['version'], m.get('license', '?')))
    print('%s: %s' % (a.outdir, 'all present and matching' if not bad else '%d missing or not matching' % bad))
    sys.exit(1 if bad else 0)


if __name__ == '__main__':
    main()
