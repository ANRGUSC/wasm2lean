#!/usr/bin/env python3
"""Prove complete-result preservation on closed, structurally relocated call graphs.

The Rust source report pins the raw module digests. The C source report pins
identities only, so the reconstructed Clang builds are separately registered.
This development-only experiment never selects a held-out input.
"""
import argparse
from collections import Counter
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import tempfile

from build import C_CONFIGS, exports_of
from campaign3_frozen import COUNTS, INPUTS, ROOT
from campaign3_lockstep import checked_axes
from tracks.rust import build as rust
from wasm2lean import check
from wasm2lean.lift import ModuleLifter
from wasm2lean.tables import uses_tables
from wasm2lean.wasmparse import parse

BENCH = ROOT.parent
SUPPORT = BENCH / "loop-frozen"
RUST = {"n_ascii": ("rustc-O3", "rustc-Os-lto"),
        "n_fixed": ("rustc-O1", "rustc-O3", "rustc-Os-lto"),
        "n_recur": ("rustc-O3", "rustc-Os-lto")}


def sha(data):
    return sha256(data).hexdigest()


def namespace(key):
    return "Frozen_" + "__".join(key.split("/")).replace("-", "_")


def frozen(cohort):
    if cohort not in ("rust-dev", "original-dev"):
        raise ValueError("development cohorts only")
    baseline = json.loads((BENCH / "campaign3_frozen.json").read_text())[cohort]
    data = (ROOT / INPUTS[cohort] / "results.json").read_bytes()
    if sha(data) != baseline["report_sha256"]:
        raise ValueError("historical report changed")
    report = json.loads(data)
    if cohort == "rust-dev":
        digests = {key: value for shard in report["shards"] for key, value in shard["sha256"].items()}
        keys = [f"rust/{prog}/{cfg}" for prog, configs in RUST.items() for cfg in configs]
        pins = {k: digests[k] for k in keys}
    else:
        pins = json.loads((SUPPORT / "clang-relocations.json").read_text())
    rows = [(t["a"], t["b"], p["label"], p["kind"])
            for t in report["pairs"] if t["a"] in pins and t["b"] in pins
            for p in t["pairs"] if p["kind"] == "looping"]
    if {k for row in rows for k in row[:2]} != set(pins) or len(rows) != len(set(rows)):
        raise ValueError("missing build or duplicate pair identity")
    return sha(data), pins, rows


def build(key, expected, directory, tools):
    family, prog, cfg = key.split("/")
    path = directory / f"{prog}__{cfg}.wasm"
    if family == "rust":
        src = BENCH / "tracks" / "rust" / "src" / "nostd" / (prog + ".rs")
        rc, log = rust.rustc(cfg, prog, str(src), str(path))
        if rc:
            raise RuntimeError(log)
    else:
        src = BENCH / "src" / "c" / (prog + ".c")
        command = C_CONFIGS[cfg](str(src), str(path), exports_of(src))
        command[0] = tools / "clang"
        with tempfile.TemporaryDirectory(dir=directory) as tmp:
            (Path(tmp) / "wasm-ld").symlink_to(tools / "ld.lld")
            subprocess.run(command, env=dict(os.environ, PATH=tmp + os.pathsep + os.environ["PATH"]),
                           check=True)
    data = path.read_bytes()
    if sha(data) != expected:
        raise ValueError(f"raw binary digest mismatch for {key}")
    return data


def lean(directory, name, source):
    path = directory / (name + ".lean")
    obj = path.with_suffix(".olean")
    obj.unlink(missing_ok=True)
    path.write_text(source)
    result = check.run_lean(["-o", obj.name, path.name], str(directory),
                            check.LIB + os.pathsep + str(directory), timeout=600)
    out = result["out"]
    path.with_suffix(".log").write_text(out)
    if result["rc"] or result["timed_out"] or "sorryAx" in out or not obj.is_file():
        raise RuntimeError(f"{name} failed (rc={result['rc']}, timeout={result['timed_out']}, "
                           f"peak={result['rss_mb']:.0f} MiB): {out[-1200:]}")
    return out


def decode_parts(binaries):
    # Check whole file decodes without asking for symbolic node equations.
    for key, data in sorted(binaries.items()):
        source = ModuleLifter(data, namespace(key)).lift(only=set())
        yield source.replace("import Wasm2Lean\n", "", 1)


def audit_decodes(output, binaries):
    audits = check.AUDIT_RE.findall(output)
    if len(audits) != len(binaries):
        raise RuntimeError("missing decode audit")
    for count, axes, decode in audits:
        if int(count) == 0 or any(not set(map(str.strip, names.split(","))) <= check.STD_AXIOMS
                                  for names in (axes, decode)):
            raise RuntimeError("unexpected decode axioms")
    return sum(int(count) for count, _, _ in audits)


def decode_batches(binaries):
    # Bound memory for the larger C cohort. Keep each batch independently
    # auditable so a missing decode cannot hide behind another batch's output.
    keys = sorted(binaries)
    for offset in range(0, len(keys), 5):
        batch = {k: binaries[k] for k in keys[offset:offset + 5]}
        source = "\n".join(["import Wasm2Lean", *decode_parts(batch)])
        yield f"CBatch{offset // 5}", batch, source


def structure(code, calls):
    """Collect direct edges and compare all control nesting and immediates."""
    for instr in code:
        if instr[0] in ("block", "loop", "if"):
            if instr[1][0] not in ("empty", "val"):
                raise ValueError("module-indexed block type")
            yield (*instr[:2], *(tuple(structure(child, calls)) for child in instr[2:]))
        elif instr[0] == "call":
            calls.append(instr[1])
            yield ("call",)
        elif instr[0] == "call_indirect":
            raise ValueError("indirect call")
        else:
            yield instr


def signature(module, index):
    if not 0 <= index < len(module.funcs):
        raise ValueError("out of range function")
    ty, locals_, body = module.funcs[index]
    if uses_tables(module, body):
        raise ValueError("host-managed table or segment instruction")
    calls = []
    return (module.types[ty], locals_, tuple(structure(body, calls))), calls


def propose(left, right, i, j):
    """The candidate graph is untrusted. Lean checks it on both decoded modules."""
    if left.n_imported_funcs or right.n_imported_funcs:
        raise ValueError("imported functions")
    graph, work = {}, [(i, j)]
    while work:
        x, y = work.pop()
        if x in graph:
            if graph[x] != y:
                raise ValueError("inconsistent call relocation")
            continue
        graph[x] = y
        (ls, lc), (rs, rc) = signature(left, x), signature(right, y)
        if ls != rs:
            raise ValueError("body or type mismatch")
        work.extend(zip(lc, rc, strict=True))
    return sorted(graph.items())


def exported(module, label):
    indices = [i for name, kind, i in module.exports if kind == 0 and name.decode() == label]
    if len(indices) != 1:
        raise ValueError(f"missing or ambiguous export {label}")
    return indices[0]


def proof(a, b, name, label, i, j, graph):
    symbol = list(label.encode())
    # A multi-function closure must fail when only the root mapping is kept.
    control = (f"example : Relocate.check {a}.module {b}.module [({i}, {j})] = false := krfl%"
               if len(graph) > 1 else "")
    return f"""
namespace {name}
{control}
private theorem valid : Relocate.check {a}.module {b}.module {graph} = true := krfl%
theorem shared {{σ : Type}} (host : Host σ) (fuel : Nat) (args : List Value) (st : Store σ) :
    decode {a}.bytes = some {a}.module ∧ decode {b}.bytes = some {b}.module ∧
    {a}.module.exports.filter (fun e => e.name == {symbol}) = [⟨{symbol}, 0, {i}⟩] ∧
    {b}.module.exports.filter (fun e => e.name == {symbol}) = [⟨{symbol}, 0, {j}⟩] ∧
    invoke host fuel {a}.module {i} args st = invoke host fuel {b}.module {j} args st :=
  ⟨{a}.decode_eq, {b}.decode_eq, krfl%, krfl%,
    congrFun (congrFun (Relocate.preserve _ _ _ valid host fuel {i} krfl%) args) st⟩

theorem decoded_completed {{σ : Type}} (host : Host σ) (lo hi : Nat) (args : List Value) (st : Store σ)
    (left : invoke host lo {a}.module {i} args st ≠ .oof)
    (right : invoke host hi {b}.module {j} args st ≠ .oof) :
    decode {a}.bytes = some {a}.module ∧ decode {b}.bytes = some {b}.module ∧
    invoke host lo {a}.module {i} args st = invoke host hi {b}.module {j} args st :=
  ⟨{a}.decode_eq, {b}.decode_eq, Fuel.equivalent_if_completed host host _ _
    {i} {j} args args st st (fun fuel => (shared host fuel args st).2.2.2.2) lo hi left right⟩
#print axioms shared
#print axioms decoded_completed
end {name}
"""


def evaluate(directory, cohort, binaries):
    digest, pins, rows = frozen(cohort)
    if {key: sha(data) for key, data in binaries.items()} != pins:
        raise ValueError("module digest or identity mismatch")
    modules = {k: parse(data) for k, data in binaries.items()}
    name = "RustMatches" if cohort == "rust-dev" else "ClangMatches"
    statements = ["import Relocate"]
    decode_sources = {}
    audits = 0
    if cohort == "original-dev":
        for batch_name, batch, source in decode_batches(binaries):
            output = lean(directory, batch_name, source)
            audits += audit_decodes(output, batch)
            decode_sources[batch_name] = sha(source.encode())
            statements.append("import " + batch_name)
        statements.extend(["set_option maxRecDepth 1000000", "set_option linter.all false",
                           "set_option autoImplicit false"])
    else:
        statements.extend(decode_parts(binaries))
    statements.extend(["open Wasm2Lean", "set_option maxHeartbeats 5000000", "namespace " + name])
    outcomes = []
    for index, row in enumerate(rows):
        a, b, label, _ = row
        i, j = exported(modules[a], label), exported(modules[b], label)
        result = dict(identity=row, functions=[i, j], status="open")
        outcomes.append(result)
        try:
            graph = propose(modules[a], modules[b], i, j)
        except ValueError as exc:
            result["reason"] = str(exc)
            continue
        case = f"Pair{index:03}"
        statements.append(proof(namespace(a), namespace(b), case, label, i, j, graph))
        result.update(graph=graph, namespace=f"{name}.{case}",
                      missing_helper_control="rejected" if len(graph) > 1 else "not applicable")
    statements.append("end " + name)
    source = "\n".join(statements) + "\n"
    output = lean(directory, name, source)
    if not decode_sources:
        audits = audit_decodes(output, binaries)
    for result in outcomes:
        if "namespace" not in result:
            continue
        for theorem in ("shared", "decoded_completed"):
            axes = checked_axes(output, theorem, namespace=result["namespace"])
            if axes is None:
                raise RuntimeError(f"failed theorem audit for {result['namespace']}.{theorem}")
            result[theorem] = axes
        result["status"] = "proved:kernel:shared"
    counts = Counter(row["status"] for row in outcomes)
    return dict(cohort=cohort, report_sha256=digest, raw_sha256=pins,
                historical_digests=cohort == "rust-dev", kernel_module=name,
                proof_sha256=sha(source.encode()), decode_theorems=audits,
                separate_decode_sha256=decode_sources,
                cohort_looping=COUNTS[cohort][1], slice=len(outcomes),
                counts=counts, outcomes=outcomes)


def write_report(directory, reports):
    report = dict(relation="equal complete results at every common fuel, same arguments and store",
                  independent="requires both invocations to complete without fuel exhaustion",
                  adequate_bound_proved=False, library_sha256=sha((SUPPORT / "Relocate.lean").read_bytes()),
                  results=reports)
    for result in reports:
        print(result["cohort"], result["counts"], flush=True)
        floor = 11 if result["cohort"] == "rust-dev" else 42
        if result["counts"]["proved:kernel:shared"] < floor:
            raise RuntimeError("a previously proved relocation is missing")
    (directory / "relocation.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--cohort", choices=["rust-dev", "original-dev"])
    opts = parser.parse_args()
    directory = opts.directory.resolve()
    directory.mkdir(parents=True, exist_ok=True)
    (directory / "relocation.json").unlink(missing_ok=True)
    if os.environ.get("LEAN_BIN"):
        tools = Path(os.environ["LEAN_BIN"]).resolve()
    else:
        prefix = subprocess.check_output(["lean", "--print-prefix"], cwd=BENCH.parent / "lean", text=True)
        tools = Path(prefix.strip()) / "bin"
    lean(directory, "Relocate", (SUPPORT / "Relocate.lean").read_text())
    reports = []
    for cohort in [opts.cohort] if opts.cohort else ["rust-dev", "original-dev"]:
        _, pins, _ = frozen(cohort)
        binaries = {k: build(k, pins[k], directory, tools) for k in sorted(pins)}
        report = evaluate(directory, cohort, binaries)
        compiler = "rustc" if cohort == "rust-dev" else tools / "clang"
        report["compiler"] = subprocess.check_output([compiler, "--version"], text=True).splitlines()[0]
        reports.append(report)
    write_report(directory, reports)


if __name__ == "__main__":
    main()
