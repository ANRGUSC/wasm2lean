"""Rebuild and exercise the distribution. Production also requires fresh canonical cat replay.

`python3 -m tools.check_release --print-pins` prints the current values of the two pins of the reviewed statement."""
import argparse
from hashlib import sha256
import json
import os
import re
import runpy
from pathlib import Path
import subprocess
import sys
import tempfile
import venv

from bench import proof_inputs
from tools.build_release import ROOT, build, git, require
from wasm2lean import __version__
from wasm2lean.runtime import _fingerprint

EXAMPLE = 'ccf59f0f7a7625ee380ed228905aadfa11072ac14cea1c53d1e7f3953d4d48c6'
CAT = '316191156f08cebc9c0f3e1046a5e1163a316a17fc9810c0db82f19ee7f95fa0'
THEOREM = 'CatCanonicalCat.io'
# Set only after a review of the exact theorem statement and its host assumptions. Reviewed by a
# separate AI agent (ANRGUSC/wasm2lean#23), not yet by a person outside the project.
REVIEWED_CAT_SOURCE = '6003c77a64ab84825e5fc579720c11e5cd774e82717e2f1ed9e95f77b6e4eae6'
# The digest above covers the statement, not the definitions it names. These files hold every
# definition of this project that `CatExport.command` unfolds to, except `Coreutils.bytes`,
# which is generated from the file with digest CAT. (Transitive closure of the constants in the
# definitions, computed in Lean, theorems left out.)
DEFINITION_FILES = (
    'bench/adopt-cat/CatExport.lean',           # command: decode, initialise, call _start
    'lean/Showcase/WasiCatArguments.lean',      # catInitial: argv, environment, directory
    'lean/Wasm2Lean/Wasi.lean', 'lean/Wasm2Lean/Run.lean', 'lean/Wasm2Lean/Semantics.lean',
    'lean/Wasm2Lean/Link.lean', 'lean/Wasm2Lean/Decode.lean', 'lean/Wasm2Lean/Basic.lean',
    'lean/Wasm2Lean/Const.lean', 'lean/Wasm2Lean/Memory.lean', 'lean/Wasm2Lean/MemLemmas.lean',
    'lean/Wasm2Lean/Numeric.lean', 'lean/Wasm2Lean/Float.lean', 'lean/Wasm2Lean/Simd.lean',
)
# Their git blobs {path: object id} at the reviewed commit. Set together with the source pin.
REVIEWED_DEFINITIONS = {
    'bench/adopt-cat/CatExport.lean': 'f6664745beacbc67c33b982ea25aef12ce3fccd9',
    'lean/Showcase/WasiCatArguments.lean': 'a73b3ee41eb0b50aeeaa7f0e05dc9f632b72e864',
    'lean/Wasm2Lean/Basic.lean': '0b725c3ff58050575dd543b307f54bafb3036a36',
    'lean/Wasm2Lean/Const.lean': 'a0b7db4b4ec7800f17adc083bf384f7a4e58afbd',
    'lean/Wasm2Lean/Decode.lean': '24c6a07d153631c3a1eaebd246f38f64f3f11ca1',
    'lean/Wasm2Lean/Float.lean': '45943dd7b88e1fdfa0f3c459b9af980cf8d65c59',
    'lean/Wasm2Lean/Link.lean': '45112dc731d886293289ddec5954a6d1acf1ab34',
    'lean/Wasm2Lean/MemLemmas.lean': '74d815d249ab9a41fa32fa72a0b8927f9031a2ca',
    'lean/Wasm2Lean/Memory.lean': '1796ee8435080aac06ec8e3156258a4f886a72f9',
    'lean/Wasm2Lean/Numeric.lean': 'e30bbe03f7f6d99e53f8ea889fd12476fcacca90',
    'lean/Wasm2Lean/Run.lean': 'f45a5cb86bb016ac8f4fa284d0256e89196de51f',
    'lean/Wasm2Lean/Semantics.lean': '5b589c38039bf6303f7cc34d06ae5a58aed22227',
    'lean/Wasm2Lean/Simd.lean': '761e7c5736617c632c8d2fc5dbe5d071a98d7e9c',
    'lean/Wasm2Lean/Wasi.lean': '21795c83fe4a2ee67d3c89ce9daebaef84ec64a9',
}


def digest(file):
    return sha256(file.read_bytes()).hexdigest()


def cat_source_digest():
    """Hash the exact rendered final theorem and independent contract assertion."""
    here = ROOT / 'bench/adopt-cat'
    replay = runpy.run_path(str(here / 'replay.py'))
    return sha256(replay['final_source']((here / 'final-cat.lean.in').read_bytes())).hexdigest()


def definition_blobs():
    """Path -> git blob of every definition file in the checked-out commit."""
    entries = git('ls-tree', '-z', '--full-tree', 'HEAD', '--', *DEFINITION_FILES).decode().split('\0')
    blobs = {path: meta.split()[2] for meta, path in (e.split('\t', 1) for e in entries if e)}
    require(set(blobs) == set(DEFINITION_FILES), 'a definition file of the statement is missing')
    return blobs


def print_pins():
    print(f'REVIEWED_CAT_SOURCE = {cat_source_digest()!r}\nREVIEWED_DEFINITIONS = {{')
    for path, blob in definition_blobs().items():
        print(f'    {path!r}: {blob!r},')
    print('}')


def prerequisites(version, wasm):
    failures = []
    if version != '0.3.0':
        failures.append(f'expected final version 0.3.0, found {version}')
    proof = ROOT / 'bench/adopt-cat/final-cat.lean.in'
    if not REVIEWED_CAT_SOURCE or not proof.is_file() or cat_source_digest() != REVIEWED_CAT_SOURCE:
        failures.append(f'no matching reviewed source for {THEOREM}')
    blobs = definition_blobs()
    if REVIEWED_DEFINITIONS != blobs:
        pins = REVIEWED_DEFINITIONS or {}
        changed = sorted(p for p in {*blobs, *pins} if blobs.get(p) != pins.get(p))
        failures.append(f'definitions behind {THEOREM} not reviewed as they are now: {", ".join(changed)}')
    if not wasm or not wasm.is_file() or digest(wasm) != CAT:
        failures.append(f'provide --cat with canonical Wasm SHA-256 {CAT}')
    return failures


def is_digest(value):
    return isinstance(value, str) and re.fullmatch(r'[0-9a-f]{64}', value) is not None


def is_count(value):
    return type(value) is int and value >= 0


def check_guest(receipt, revision, inputs):
    """`inputs`: the digest of the proof inputs of `revision`, computed here from its git tree."""
    # A replay may be finished at a later revision (docs/ADOPTION.md). A release may not:
    # kernel and independent checker both ran at the released commit.
    require(receipt.get('revision') == revision and receipt.get('checker_revision') == revision
            and is_digest(inputs) and receipt.get('proof_inputs_sha256') == inputs
            and receipt.get('raw_sha256') == CAT,
            'guest replay used a different revision or input')
    require(receipt.get('whole_guest_proved') is True
            and receipt.get('kernel_whole_guest_proved') is True
            and receipt.get('theorem') == THEOREM
            and REVIEWED_CAT_SOURCE and receipt.get('source_sha256') == REVIEWED_CAT_SOURCE,
            'missing reviewed whole-guest proof')
    sources = receipt.get('candidate_sources')
    require(isinstance(sources, dict) and sources.get('CatCanonicalCat.lean') == REVIEWED_CAT_SOURCE
            and all(isinstance(v, str) and re.fullmatch(r'[0-9a-f]{64}', v) for v in sources.values())
            and isinstance(receipt.get('lift_claim_sha256'), str)
            and re.fullmatch(r'[0-9a-f]{64}', receipt['lift_claim_sha256'])
            and isinstance(receipt.get('prefix_receipt_sha256'), str)
            and re.fullmatch(r'[0-9a-f]{64}', receipt['prefix_receipt_sha256']),
            'missing final proof and input claim digests')
    kernel = receipt.get('kernel')
    require(isinstance(kernel, dict) and type(kernel.get('theorems')) is int
            and kernel['theorems'] >= 2 and isinstance(kernel.get('axioms'), list)
            and all(isinstance(a, str) and a in ('propext', 'Classical.choice', 'Quot.sound')
                    for a in kernel['axioms']), 'missing or nonstandard Lean namespace audit')
    count = kernel['theorems']
    rows = receipt.get('nanoda')
    require(isinstance(rows, list) and len(rows) == 1 and isinstance(rows[0], dict),
            'missing independent replay')
    row = rows[0]
    require(row.get('module') == 'CatCanonicalCat' and row.get('ok') is True
            and type(row.get('rc')) is int and row['rc'] == 0
            and type(row.get('declarations')) is int and row['declarations'] >= count
            and row.get('namespace_theorems') == {'CatCanonicalCat': count},
            'incomplete independent replay')
    # The export is checked in shards (docs/ADOPTION.md). `records` counts the declarations of
    # the whole export by kind; bench/verify_shards.py refuses to count one nobody checked.
    records, shards = row.get('records'), row.get('shards')
    require(row.get('sharded') is True and is_digest(row.get('export_sha256'))
            and row['export_sha256'] == receipt.get('export_sha256')
            and is_digest(receipt.get('export_manifest_sha256'))
            and isinstance(records, dict) and all(is_count(n) for n in records.values())
            and records.get('thm', 0) >= count and sum(records.values()) <= row['declarations'],
            'independent replay does not cover the exported proof')
    require(isinstance(shards, list) and shards
            and all(isinstance(s, dict) and s.get('ok') is True and type(s.get('rc')) is int and s['rc'] == 0
                    and is_digest(s.get('shard_sha256')) and is_count(s.get('declarations'))
                    and is_count(s.get('stubs')) and s['stubs'] < s['declarations'] for s in shards)
            and sum(s['declarations'] - s['stubs'] for s in shards) >= row['declarations'],
            'a shard of the independent replay is missing or failed')
    # The shards take the records of the export in order, with no gap and no overlap.
    ranges = [s.get('range') for s in shards]
    require(all(isinstance(r, list) and len(r) == 2 and all(type(n) is int for n in r) and r[0] < r[1] for r in ranges)
            and ranges[0][0] == 0 and ranges[-1][1] == sum(records.values())
            and all(x[1] == y[0] for x, y in zip(ranges, ranges[1:])),
            'the shards of the independent replay do not cover the whole export')


def install(out, report):
    """The default wheel cache and working directory must both start empty."""
    with tempfile.TemporaryDirectory(prefix='wasm2lean-install-') as tmp:
        work = Path(tmp)
        env = {k: v for k, v in os.environ.items() if k not in
               ('PYTHONPATH', 'PYTHONHOME', 'WASM2LEAN_LEAN_DIR', 'LEAN_PATH', 'ELAN_TOOLCHAIN')}
        env.update(XDG_CACHE_HOME=str(work / 'cache'), PYTHONNOUSERSITE='1')
        venv.EnvBuilder(with_pip=True).create(work / 'env')
        python, cli = work / 'env/bin/python', work / 'env/bin/wasm2lean'
        wheel, = out.glob('*.whl')
        for name, expected in report['sha256'].items():
            require(digest(out / name) == expected, f'changed distribution file {name}')

        def run(*args):
            subprocess.run(args, cwd=work, env=env, check=True)

        run(python, '-Im', 'pip', 'install', '--no-index', '--no-deps', wheel)
        run(python, '-Im', 'pip', 'check')
        actual = subprocess.check_output([cli, '--version'], cwd=work, env=env, text=True)
        require(actual.strip() == 'wasm2lean ' + report['version'], 'wrong installed version')
        run(cli, 'setup')
        project_hash = _fingerprint(ROOT / 'lean')
        runtime = work / 'cache/wasm2lean' / project_hash
        setup = json.loads(subprocess.check_output([cli, 'setup', '--check'], cwd=work, env=env))
        require(Path(setup['project']) == runtime.resolve() and setup['toolchain'] == report['lean']
                and setup['project_sha256'] == project_hash, 'wrong Lean cache payload or toolchain')
        run(cli, 'quickstart', '-d', 'first proof')
        example = work / 'first proof'
        lift = json.loads((example / 'lift.json').read_text())
        require(digest(example / 'example.wasm') == EXAMPLE and lift['check']['certified'] is True
                and lift['check']['scope'] == 'module' and lift['input_identity']['raw_sha256'] == EXAMPLE
                and lift['claim']['project_sha256'] == project_hash, 'wrong quickstart certificate')
        source = digest(ROOT / 'docs/tutorial/Answer.lean')
        run(cli, 'lean', example / 'Answer.lean', '-d', example / 'cert',
            '--expect-source-sha256', source, '--require-kernel', 'Answer.returns42')
        return dict(theorem='Answer.returns42', source_sha256=source, input_sha256=EXAMPLE,
                    claim_sha256=lift['claim_sha256'], project_sha256=project_hash,
                    lean_version=setup['lean_version'], runners=setup['runners'])


def check(out, package_only, wasm, hosted=None):
    """`hosted`: the receipt of a replay that GitHub ran for this very commit, in place of one here."""
    if not package_only:
        failures = prerequisites(__version__, wasm)
        if failures:
            raise ValueError('\n'.join(failures))
    build(out)
    report = json.loads((out / 'build.json').read_text())
    require(report['version'] == __version__, 'checkout and wheel versions differ')
    result = dict(build=report, install=install(out, report), mode='package-only')
    if not package_only:
        if hosted is None:
            replay = ROOT / 'bench/adopt-cat/check-locale660-hosted.sh'
            subprocess.run(['sh', str(replay), str(wasm), str(out / 'cat')], cwd=ROOT, check=True)
        source = hosted or out / 'cat/candidate/final-receipt.json'
        receipt = json.loads(source.read_text())
        check_guest(receipt, report['revision'], proof_inputs.digest(report['revision']))
        result.update(mode='production-preflight', guest=receipt, guest_receipt_sha256=digest(source),
                      guest_replayed_here=hosted is None)
    require(git('rev-parse', 'HEAD').decode().strip() == report['revision']
            and not git('status', '--porcelain', '--untracked-files=no'), 'checkout changed while checking')
    (out / 'checks.json').write_text(json.dumps(result, sort_keys=True, indent=2) + '\n')
    print(f"Passed {result['mode']}. Evidence in {out / 'checks.json'}")


if __name__ == '__main__':
    if sys.argv[1:] == ['--print-pins']:
        print_pins()
        sys.exit()
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path, help='new artifact directory')
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--package-only', action='store_true', help='test packaging only, skipping production gates')
    mode.add_argument('--cat', type=Path, help='exact canonical binary to replay for production')
    parser.add_argument('--cat-receipt', type=Path, metavar='FINAL_RECEIPT',
                        help='with --cat: check this final-receipt.json of the hosted replay of the same commit '
                             'instead of repeating the replay. It is only as good as the place it comes from')
    args = parser.parse_args()
    if args.cat_receipt and not args.cat:
        parser.error('--cat-receipt needs --cat')
    try:
        check(args.output.resolve(), args.package_only, args.cat.resolve() if args.cat else None,
              args.cat_receipt.resolve() if args.cat_receipt else None)
    except (OSError, TypeError, KeyError, ValueError, subprocess.CalledProcessError) as exc:
        parser.exit(1, f'check failed: {exc}\n')
