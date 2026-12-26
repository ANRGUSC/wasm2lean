#!/usr/bin/env python3
"""Run the shell blocks of a document in order, as a reader would, in an empty directory.

  python3 bench/test_docs.py docs/CERTIFICATE_REPLAY.md [--in-checkout]

All ```sh blocks form one script, so a later block sees the files and variables of an earlier one.
A command `wasm2lean` that runs this checkout is put on the path.  With --in-checkout the script
starts at the root of the repository instead (for pages that say so).
"""
import argparse, os, re, stat, subprocess, sys, tempfile
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
ap.add_argument('doc')
ap.add_argument('--in-checkout', action='store_true')
a = ap.parse_args()
blocks = re.findall(r'^```sh\n(.*?)^```$', open(a.doc).read(), re.M | re.S)
if not blocks:
    sys.exit('%s has no shell block' % a.doc)
with tempfile.TemporaryDirectory() as tmp:
    cli = os.path.join(tmp, 'bin', 'wasm2lean')
    work = os.path.join(tmp, 'work')
    os.makedirs(os.path.dirname(cli)); os.makedirs(work)
    with open(cli, 'w') as f:
        f.write('#!/bin/sh\nPYTHONPATH="%s" exec "%s" -m wasm2lean "$@"\n' % (ROOT, sys.executable))
    os.chmod(cli, os.stat(cli).st_mode | stat.S_IXUSR)
    env = dict(os.environ, PATH=os.path.dirname(cli) + os.pathsep + os.environ['PATH'])
    script = 'set -eu\n' + '\n'.join(blocks)
    rc = subprocess.run(['sh', '-c', script], cwd=ROOT if a.in_checkout else work, env=env).returncode
print('%s: %d blocks, exit status %d' % (a.doc, len(blocks), rc))
sys.exit(rc != 0)
