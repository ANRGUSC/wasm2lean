"""Reproducibility checks for generated lifting claims. No report is a proof."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import tempfile

from .runtime import lean_source_id


def digest_arg(value):
    if not re.fullmatch(r'[0-9a-fA-F]{64}', value):
        raise argparse.ArgumentTypeError('expected 64 hexadecimal digits')
    return value.lower()


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def write_report(path, report):
    """Publish a complete result, including early negative verdicts."""
    if path is None:
        return
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = None
    try:
        with tempfile.NamedTemporaryFile('w', encoding='utf-8', dir=path.parent, delete=False) as stream:
            tmp = stream.name
            json.dump(report, stream, indent=1)
            stream.write('\n')
        os.replace(tmp, path)
    finally:
        if tmp:
            Path(tmp).unlink(missing_ok=True)


def overlaps(path, others):
    for other in others:
        if other is None:
            continue
        if os.path.realpath(path) == os.path.realpath(other):
            return True
        try:
            if os.path.samefile(path, other):
                return True
        except FileNotFoundError:
            pass
    return False


def start_reports(ap, a):
    """Validate output paths first, then invalidate previous positive verdicts."""
    profile = getattr(a, 'profile', None)
    if a.report and overlaps(a.report, [a.wasm]):
        ap.error('--report cannot replace the Wasm input')
    if profile and overlaps(profile, [a.wasm, a.report]):
        ap.error('--profile cannot replace the Wasm input or certificate report')
    if hasattr(a, 'out') and overlaps(a.out, [a.wasm, a.report]):
        ap.error('--out cannot replace the Wasm input or report')
    started = {'certified': False, 'status': 'started-not-certified'}
    write_report(a.report, {'check': started})
    write_report(profile, started)


def input_identity(ml):
    return {
        'raw_sha256': sha256(ml.orig),
        'certified_bytes_sha256': sha256(ml.data),
        'raw_bytes': len(ml.orig), 'certified_bytes': len(ml.data),
        'stripped_custom_sections': ml.stripped,
    }


def bind_claim(ml, a, only, files):
    """Bind the bytes, scope, Lean sources and project before any compilation.

    File names are relative to the generated project. Neither a change of output
    location nor a change of scheduler changes the claim.
    """
    if not (a.report or a.expect_claim_sha256 or getattr(a, 'profile', None)):
        return
    identity = input_identity(ml)
    claim = {
        'kind': 'wasm2lean.lift.v1',
        'input_identity': identity,
        'namespace': ml.name,
        'roots': sorted(a.roots),
        'include_callees': only is not None and not a.no_callees,
        'scope': 'module' if only is None else sorted(only),
        'project_sha256': lean_source_id(),
        'lean_files': {path: sha256(src.encode('utf-8')) for path, src in files.items()},
    }
    actual = sha256(json.dumps(claim, sort_keys=True, separators=(',', ':')).encode('utf-8'))
    ml.report.update(input_identity=identity, claim=claim, claim_sha256=actual)
    if a.expect_claim_sha256 is not None and actual != a.expect_claim_sha256:
        failed = {'certified': False, 'status': 'claim-mismatch'}
        write_report(a.report, {'check': failed, 'claim': claim, 'claim_sha256': actual,
                                'expected_claim_sha256': a.expect_claim_sha256})
        raise SystemExit('wasm2lean: lifting claim SHA-256 mismatch; no certificate was checked')


# Re-open the newly compiled object in a second Lean process. The exit status
# comes from querying declarations in Lean, independent of the first process's
# messages (including messages from #eval or #print axioms in the source).
_THEOREM_AUDIT = r"""
import Lean
import W2LUserProof
open Lean
run_cmd do
  let env ← getEnv
  let names ← IO.FS.readFile "names.txt"
  for item in names.splitOn "\n" do
    let n := item.toName
    let some (.thmInfo _) := env.checked.get.find? n | throwError "not a theorem: {n}"
    let some idx := env.getModuleIdxFor? n | throwError "missing origin: {n}"
    unless env.header.moduleNames[idx.toNat]! == `W2LUserProof do
      throwError "not declared in this file: {n}"
    let axioms ← collectAxioms n
    for ax in axioms do
      unless [`Classical.choice, `propext, `Quot.sound].contains ax do
        throwError "nonstandard axiom {ax} in {n}"
"""


def check_theorems(source, names, lean_path, timeout):
    """Compile the snapshot and query the resulting module within one budget."""
    import time
    from .check import run_lean
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        (root / 'W2LUserProof.lean').write_bytes(source)
        start = time.monotonic()
        result = run_lean(['-o', 'W2LUserProof.olean', 'W2LUserProof.lean'], tmp, lean_path, timeout)
        if result['rc'] or result['timed_out']:
            return result
        (root / 'W2LAudit.lean').write_text(_THEOREM_AUDIT, encoding='utf-8')
        (root / 'names.txt').write_text('\n'.join(names), encoding='utf-8')
        remaining = timeout - (time.monotonic() - start) if timeout else None
        if remaining is not None and remaining <= 0:
            return {**result, 'timed_out': True}
        audit = run_lean(['W2LAudit.lean'], tmp, tmp + os.pathsep + lean_path, remaining)
        if audit['rc'] or audit['timed_out']:
            audit['out'] += 'wasm2lean: required kernel-only theorem check failed\n'
        return {**audit, 'out': result['out'] + audit['out']}
