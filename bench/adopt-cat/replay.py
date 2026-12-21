#!/usr/bin/env python3
"""Rebuild and audit the canonical guest sections against one exact lift.

Run from a checkout. Output directories must be new so an old object or
receipt cannot turn a failed run into an apparent pass.
"""
import argparse
from graphlib import TopologicalSorter
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT))
from wasm2lean.check import AUDIT_RE, STD_AXIOMS  # noqa: E402

DIGEST = "316191156f08cebc9c0f3e1046a5e1163a316a17fc9810c0db82f19ee7f95fa0"
SCOPE = [14, 16, 17, 18, 19, 20, 21, 22, 24, 26, 28, 29, 45, 46, 47, 53, 72, 96, 97, 99,
         100, 101, 105, 126, 127, 250, 658, 767, 768, 770, 773, 777, 778, 784, 790, 794,
         798, 799, 810, 813, 814, 816, 817, 821, 822]
# Keep these checks independent of the #print commands in the submitted sources.
REQUIRED = [
    "CatDefaultArguments.main_to_dispatch",
    "CatExport.command_eq",
    "CatDispatchAllocation.allocate",
    "CatArgvComplete.vector_tail",
    "CatArgvStartup.name_bytes",
    "CatArgvStartup.publication",
    "CatLookup.lookup",
    "CatLocale.locale",
    "CatDefaultReturn.root_after_main",
    "CatDefaultFlow.conditional_copy",
    "CatStdinDrain.outer_exhausted_to_cleanup",
    "CatStdinDrain.preheader_returns_zero_given_drop",
    "CatStdinDrain.exhausts_without_eof_budget",
    "CatArgvExactInitialCalls.thunk_reads_frozen_argv",
    "CatMainArgCopy.main_copies_argv0",
    "CatEntry.dispatch_cat",
    "CatStdinDrain.drains_from_buffer_initialization",
    "CatStdinDrain.cleanup_return_zero_given_drop",
    "CatRuntimeEmptyFlush.empty_flush",
    "CatRuntimeShutdown.shutdown_via_empty_flush_and_release",
    "CatThreadBootstrap.exact_root_conditional_default_shutdown",
]


def verify_lift(report):
    identity = report["input_identity"]
    if (report["check"]["certified"] is not True or report["check"]["scope"] != SCOPE
            or any(identity[k] != DIGEST for k in ("raw_sha256", "certified_bytes_sha256"))):
        raise ValueError("incomplete or mismatched canonical lift")


def audit(log, namespaces):
    rows = AUDIT_RE.findall(log)
    if len(rows) != len(namespaces):
        raise ValueError("missing or duplicate namespace audit")
    result = {}
    for name, (count, axioms, decode) in zip(namespaces, rows):
        used = {x.strip() for group in (axioms, decode) for x in group.split(",") if x.strip()}
        if int(count) < 1 or not used <= STD_AXIOMS:
            raise ValueError(f"empty or nonstandard proof namespace {name}: {used}")
        result[name] = dict(theorems=int(count), axioms=sorted(used))
    return result


def sources():
    graph, namespaces = {}, []
    for path in sorted(HERE.glob("Cat*.lean")):
        src = path.read_text()
        graph[path.stem] = re.findall(r"^import (Cat\w+)$", src, re.M)
        namespaces.extend(re.findall(r"^namespace (Cat\w+)$", src, re.M))
    if len(namespaces) != len(set(namespaces)) or not set(graph) <= set(namespaces):
        raise ValueError("expected a distinct audited namespace for each section")
    return list(TopologicalSorter(graph).static_order()), namespaces


def bundle_source(modules, namespaces):
    return ("".join(f"import {m}\n" for m in modules)
            + "open Lean\n"
            + "".join(f"run_cmd do\n  let some (.thmInfo _) := (← getEnv).checked.get.find? `{fact} "
                      f'| throwError "missing theorem {fact}"\n  pure ()\n' for fact in REQUIRED)
            + "".join(f"#w2l_audit {ns}\n" for ns in namespaces))


def compile_sections(out):
    modules, namespaces = sources()
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(out), str(ROOT / "lean/.lake/build/lib/lean")]),
               ELAN_TOOLCHAIN=(ROOT / "lean/lean-toolchain").read_text().strip())
    hashes = {}
    for name in modules + ["CatReplay"]:
        path = out / (name + ".lean")
        if name == "CatReplay":
            path.write_text(bundle_source(modules, namespaces))
        else:
            shutil.copyfile(HERE / path.name, path)
        hashes[path.name] = sha256(path.read_bytes()).hexdigest()
        print("Checking", name, flush=True)
        p = subprocess.run(["lean", "-j", "1", "-o", name + ".olean", path.name], cwd=out,
                           env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        (out / (name + ".log")).write_text(p.stdout)
        if p.returncode:
            print(p.stdout, file=sys.stderr)
            p.check_returncode()
    return dict(source_sha256=hashes, namespaces=audit(p.stdout, namespaces),
                checked_names=REQUIRED, whole_guest_proved=False)


def finish_replay(out, receipt, independent):
    """Keep the completed Lean audit even when the separate checker is interrupted."""
    (out / "lean-sections.json").write_text(json.dumps(receipt, indent=2) + "\n")
    if independent:
        counts = {"Coreutils": receipt["lift_audit"]["theorems"]}
        counts.update({ns: row["theorems"] for ns, row in receipt["namespaces"].items()})
        command = [sys.executable, str(ROOT / "bench/nanoda.py"), "CatReplay", "--build-dir",
                   str(out), "--threads", "1", "--name", str(out)]
        for name, count in counts.items():
            command.extend(["--namespace-count", f"{name}={count}"])
        subprocess.run(command, cwd=ROOT, check=True)
        rows = json.loads((out / "nanoda.json").read_text())
        if not (isinstance(rows, list) and len(rows) == 1 and isinstance(rows[0], dict)
                and rows[0].get("module") == "CatReplay" and rows[0].get("ok") is True
                and rows[0].get("rc") == 0 and type(rows[0].get("declarations")) is int
                and rows[0]["declarations"] >= sum(counts.values())
                and rows[0].get("namespace_theorems") == counts):
            raise ValueError("missing or failed independent CatReplay verdict")
        receipt = dict(receipt, nanoda=rows)
    (out / "sections.json").write_text(json.dumps(receipt, indent=2) + "\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("wasm", type=Path)
    parser.add_argument("out", type=Path)
    parser.add_argument("--independent", action="store_true", help="also replay all audited namespaces and dependencies with Nanoda")
    parser.add_argument("-j", type=int, default=1, choices=range(1, 17))
    args = parser.parse_args()
    wasm, out = args.wasm.resolve(), args.out.resolve()
    revision = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()
    if sha256(wasm.read_bytes()).hexdigest() != DIGEST:
        parser.error("wrong raw Wasm digest for canonical cat")
    if out.exists():
        parser.error("choose a new output directory")
    out.mkdir(parents=True)
    subprocess.run(["lake", "build", "Wasm2Lean", "Showcase.InitialDataBounds", "Showcase.WasiFrameWrites",
                    "Showcase.WasiCatArguments", "Showcase.WasiCopyStep", "Showcase.AbstractCalls"], cwd=ROOT / "lean", check=True)
    command = [sys.executable, "-m", "wasm2lean", "check", str(wasm), "--expect-input-sha256", DIGEST,
               "--keep-custom", "-n", "Coreutils", "--no-callees", "--ready-schedule",
               "-j", str(args.j), "-d", str(out), "--timeout", "2400", "--report", str(out / "lift.json")]
    for f in SCOPE:
        command.extend(["--func", str(f)])
    subprocess.run(command, cwd=ROOT, check=True, env=dict(os.environ, WASM2LEAN_LEAN_DIR=str(ROOT / "lean")))
    lift = json.loads((out / "lift.json").read_text())
    verify_lift(lift)
    receipt = dict(revision=revision, raw_sha256=DIGEST, scope=SCOPE, equations=lift["equations"],
                   lift_audit=lift["check"]["audit"], claim_sha256=lift["claim_sha256"],
                   **compile_sections(out))
    finish_replay(out, receipt, args.independent)
    print(f"Audited {len(receipt['namespaces'])} namespaces. Whole guest correctness remains open.")


if __name__ == "__main__":
    main()
