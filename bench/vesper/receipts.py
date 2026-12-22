"""Run the unchanged checker and kernel-replay each accepted integer receipt.

Run with the Vesper source project's compiled Lean library on LEAN_PATH.
The proposition is about the caller's rows, independently of JSON parsing.
"""
import argparse
import hashlib
import json
import re
from pathlib import Path
import subprocess
import sys

import wasmtime

from component.differential import cases, component_check, core_check, query, KEY
from extract import SHA256, checked, CORES

PREAMBLE = Path(__file__).with_name('Replay.lean').read_text() + """
open Vesper.CertificateTheory Vesper.Kernel Vesper.Kernel.Stream Vesper.Kernel.CLI
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000
set_option Elab.async false
namespace VesperInstances
"""

def array(data):
    return '#' + str(list(data))


def statement(i, args):
    wire, receipt, pins = args
    manifest = json.loads(wire)
    request, = manifest['obligations']
    rows = [(r['coefficients'], r['bound']) for r in request['rows']]
    ax = [bytes.fromhex(x) for x in manifest['sourceAxioms']]
    if (request['kind'] != 'integer' or request['key'] != KEY.hex()
            or pins != b''.join(ax) or any(len(a) != 32 for a in ax)
            or any(len(a) != request['columns'] for a, _ in rows)
            or any(type(x) is not int for a, b in rows for x in [*a, b])):
        raise ValueError('Unsupported input')
    # Require byte-for-byte canonical serialization of the statement.
    if wire != query(rows, [], [x.hex() for x in ax])[0]:
        raise ValueError('Unexpected serialization')
    rs = ', '.join(f'⟨{a}, {b}⟩' for a, b in rows)
    return f"""
namespace R{i}
def rows : List Row := [{rs}]
def key : ByteArray := ⟨{array(KEY)}⟩
def receipt : ByteArray := ⟨{array(receipt)}⟩
def wire : ByteArray := ⟨{array(wire)}⟩
def pins : ByteArray := ⟨{array(pins)}⟩
-- Executable cross-check of the upstream byte entry, separate from the proof.
#guard checkBytes wire receipt pins
theorem checked : replay key receipt rows = true := by decide +kernel
theorem sound : ¬ ∃ x : Point, ∀ r ∈ rows, r.Holds x := replay_sound checked
#print axioms sound
end R{i}
"""


def inputs(path):
    if path is None:
        yield from cases()
        return
    # An explicit JSON list of [coefficients, bound] rows and the supplied weights.
    spec = json.loads(path.read_text())
    rows, weights = spec['rows'], spec['weights']
    if not rows or any(type(x) is not int for a, b in rows for x in [*a, b]):
        raise ValueError('Expected integer rows')
    if any(type(x) is not int for x in weights):
        raise ValueError('Expected integer weights')
    yield path.name, None, query(rows, weights)


def audit(output, records):
    expected = {"VesperInstances.replay_sound"}
    expected.update(f"VesperInstances.R{r['case']}.sound" for r in records if r["accepted"])
    lines = re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", output, re.M)
    if len(lines) != len(expected) or {name for name, _ in lines} != expected:
        raise ValueError("Missing or duplicate theorem audit")
    for name, axioms in lines:
        if set(axioms.split(", ")) - {"propext", "Classical.choice", "Quot.sound"}:
            raise ValueError(f"Unexpected axiom for {name}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('checker', type=Path)
    parser.add_argument('output', type=Path, help='new directory')
    parser.add_argument('--query', type=Path)
    args = parser.parse_args()
    binary = checked(args.checker.read_bytes(), SHA256)
    start, length, digest = CORES[0]
    engine = wasmtime.Engine()
    outer = component_check(engine, binary)
    inner = core_check(engine, checked(binary[start:start+length], digest))
    args.output.mkdir(parents=True)
    records, proofs = [], []
    for i, (name, expected, parts) in enumerate(inputs(args.query)):
        verdict = outer(*parts)
        if inner(*parts) != int(verdict) or (expected is not None and verdict != expected):
            raise ValueError(f'Disagreement on {name}')
        if verdict:
            proofs.append(statement(i, parts))
        records.append(dict(case=i, name=name, accepted=verdict,
                            manifest=parts[0].decode(), receipt=parts[1].hex(), pins=parts[2].hex()))
    (args.output / 'inputs.json').write_text(json.dumps(records, indent=2))
    if not proofs:
        sys.exit('No accepted refutation')
    src = args.output / 'Instances.lean'
    src.write_text(PREAMBLE + ''.join(proofs) + '\nend VesperInstances\n')
    result = subprocess.run(['lean', '-s', '131072', str(src)], text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    (args.output / 'audit.log').write_text(result.stdout)
    if result.returncode:
        sys.exit(result.stdout[:1800])
    audit(result.stdout, records)
    summary = dict(component=SHA256, calls=len(records), certified_instances=len(proofs),
                   lean_sha256=hashlib.sha256(src.read_bytes()).hexdigest())
    (args.output / 'success.json').write_text(json.dumps(summary, indent=2))
    print(summary)


if __name__ == '__main__':
    main()
