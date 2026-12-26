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
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT))
from wasm2lean.check import AUDIT_RE, STD_AXIOMS  # noqa: E402
from wasm2lean.lift import ModuleLifter  # noqa: E402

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
    "CatUtilityName.utility",
    "CatLookup.lookup",
    "CatAppletName.component",
    "CatAppletName.validate",
    "CatAppletName.allocate",
    "CatAppletFree.callReleased",
    "CatAppletFree.callReleasedName",
    "CatAppletFree.callReleasedArgs",
    "CatAppletCompare.same",
    "CatAppletFlags.show_all",
    "CatAppletFlags.show_nonprinting",
    "CatAppletPrefix.status",
    "CatAppletPrefix.ready",
    "CatAppletPrefix.to_preheader",
    "CatHeapTrace.Trace.sound",
    "CatHeapData.verified",
    "CatHeapFree.freeName",
    "CatHeapFree.freeWriter",
    "CatHeapDrop.drop",
    "CatHeap.copy",
    "CatCommand.conditional_command",
    "CatCommand.conditional_io",
    "CatBudget.conditional_io",
    "CatStartupHost.transfer",
    "CatByteTrace.Path.sound",
    "CatByteTrace.Path.preserve",
    "CatFormatCopy.copy",
    "CatFormatData.verified",
    "CatFormatSeed.models",
    "CatFormat.run0",
    "CatFormat.run_model",
    "CatFormat.run_stable",
    "CatFormatTimeline.lookup",
    "CatFormatTimeline.allocation11",
    "CatFormatTimeline.enUS11",
    "CatFormatTimeline.args11",
    "CatFormatTimeline.layout10",
    "CatLocaleEarly.formatCall",
    "CatLocaleEarly.lookupCall",
    "CatLocaleEarly.locale",
    "CatParseActual.firstCall",
    "CatParseActual.secondCall",
    "CatParseActual.freeSecond",
    "CatParseActual.staticSource",
    "CatParseActual.savedArgs",
    "CatLocaleMid.before660",
    "CatLocaleMid.locale",
    "CatLocaleTailMemory.verified",
    "CatLocaleTailMemory.readback",
    "CatLocaleTailCompose.derive",
    "CatCampaign5.conditional_io",
    "CatCampaign5.conditional_io_model",
    "CatCampaign5.conditional_io_reduced",
    "CatCampaign5Entry.conditional_io",
    "CatLocaleTailSeed.assemble",
    "CatLocaleTailSeed.project",
    "CatLocaleTailSeed.preserve",
    "CatCommandSeedParts.assemble",
    "CatCommandEntryStatic.staticModel",
    "CatCommandEntryStatic.lowModel",
    "CatCommandEntryStatic.residualModel",
    "CatCommandEntryStatic.parserColdFlag",
    "CatCommandEntryStatic.parserBin",
    "CatCommandParserSeed.setupFrame",
    "CatCommandParserSeed.parserModel",
    "CatCommandParserEntry.staticModel",
    "CatCommandParserEntry.freshZero",
    "CatCommandParserEntry.parser",
    "CatCommandParserEntry.coldReadbacks",
    "CatCommandParserEntry.nameHeader",
    "CatCommandParserEntry.exitStatus",
    "CatCommandParserEntry.writerFlag",
    "CatCommandEntryStatic.nameHeader",
    "CatCommandEntryStatic.exitStatus",
    "CatCommandEntryStatic.writerFlag",
    "CatCommandEntryStatic.tidPreserved",
    "CatCommandTid.writerTid",
    "CatCommandWriterEntry.tidEntry",
    "CatCommandWriterEntry.writer",
    "CatCommandModeledTransfer.dispatchModel",
    "CatAppletCommandFacts.facts",
    "CatCommandModeledTransfer.transfer",
    "CatCommandEntryProof.entrySize",
    "CatCommandEntryProof.seed",
    "CatCommandEntryProof.execute",
    "CatCommandEntryFrame.atEntry",
    "CatCommandEntryFrame.frameOfCheck",
    "CatSnapshotFilter.get",
    "CatSnapshotFilter.project",
    "CatSnapshotTreeFilter.get",
    "CatSnapshotTreeFilter.project",
    "CatCommandEntryFrame.tailFrame",
    "CatCommandEntryFrame.dispatchFrame",
    "CatCommandResidualFound.foundByte",
    "CatCommandResidualFound.fieldByte",
    "CatCommandResidualFound.argumentByte",
    "CatLocale660Seed.modelsStatic",
    "CatLocale660Seed.models",
    "CatLocaleInputProof.size",
    "CatLocaleInputProof.maximum",
    "CatLocaleInputProof.entry",
    "CatLocaleOutputProof.known",
    "CatLocaleOutputProof.residual",
    "CatLocaleExecutionBridge.derived",
    "CatCampaign5FinalGlue.io",
    "CatCommandStaticSeed.models",
    "CatCommandParserStatic.models",
    "CatCommandFdstat.stdout",
    "CatCommandFdstat.call",
    "CatCommandProbe.call",
    "CatCopyChunks.readJoinTo",
    "CatCopyChunks.applyCopy",
    "CatCommandConstructionPaths.preserves_size",
    "CatCommandConstructionData.verified",
    "CatCommandExecution.run0",
    "CatCommandExecution.run_model",
    "CatCommandExecution.run_stable",
    "CatCommandExecutionSupport.slot_7",
    "CatCommandExecutionSupport.slot_99",
    "CatCommandExecutionSupport.slot_269",
    "CatCommandExecutionSupport.slot_270",
    "CatCommandConstructionReadback.byteModel",
    "CatCommandConstructionReadback.metadata",
    "CatCommandConstructionReadback.callerFrame",
    "CatCommandConstructionReadback.nameFrame",
    "CatCommandConstructionReadback.oldVectorFrame",
    "CatCommandConstructionReadback.staticFrame",
    "CatCommandConstructionReadback.statusFrame",
    "CatCommandConstructionReadback.stdinFlagFrame",
    "CatCommandConstructionReadback.binFrame",
    "CatCommandConstructionReadback.freshHeapFrame",
    "CatCommandConstructionReadback.writer",
    "CatStartupCopy.copy_matches",
    "CatStartupCopy.Snapshot.sound",
    "CatGrowingTrace.Snapshot.sound",
    "CatGrowingTrace.Path.preserve",
    "CatSnapshotCompact.compact_get",
    "CatSnapshotCompactSplit.split_checked",
    "CatSnapshotCompactSplit.filter_append_checked",
    "CatGrowingCheckpoint.sound",
    "CatZeroFrame.copied",
    "CatZeroFound.zero",
    "CatAppletObservation.extOutput",
    "CatAppletPostMatches.layout",
    "CatFoundName.nameBytes",
    "CatAppletWriterFrame.preserved",
    "CatParse.callHeap",
    "CatParse.callStatic",
    "CatParse.post",
    "CatParse.frame",
    "CatStartupTrace.Path.sound",
    "CatStartupTrace.Snapshot.applyPath_sound",
    "CatDropMatchesData.verified",
    "CatDropMatches.run0",
    "CatDropMatches.run_model",
    "CatDropMatches.run_stable",
    "CatParseMatchesPaths.preserves_size",
    "CatParseMatchesData.verified",
    "CatParseMatches.run0",
    "CatParseMatches.run_model",
    "CatParseMatches.run_stable",
    "CatAppletParseWords.readback",
    "CatAppletParseWords.parsedLayout",
    "CatAppletParseFrame.writerFrame",
    "CatAppletParseFrame.staticFrame",
    "CatAppletParseReadback.seed",
    "CatAppletParseReadback.extra",
    "CatAppletParseReadback.layout",
    "CatAppletReadbackWriter.writer",
    "CatAppletReadbackWriter.exitStatus",
    "CatAppletParseSetup.resultDescriptor",
    "CatAppletParseSetup.nameMetadata",
    "CatAppletParseSetup.parsedLayout",
    "CatAppletParserBridge.callParser",
    "CatAppletParserBridge.callCleanup",
    "CatAppletParserBridge.to_preheader",
    "CatAppletResidualFrame.residualOfCommand",
    "CatAppletResidualStartup.staticBefore",
    "CatAppletResidualStartup.parserResidual",
    "CatAppletHeapLayout.layout",
    "CatHeapStaticWords.staticBefore",
    "CatHeapStaticWords.releasedStatic",
    "CatHeapStaticWords.staticOfByteFrame",
    "CatHeapEntryHeader.header",
    "CatHeapEntryHeader.headerOfByteFrame",
    "CatHeapEntryHeader.commandHeader",
    "CatAppletDownstream.entryStatic",
    "CatAppletDownstream.ready",
    "CatAppletEntryFacts.residualReads",
    "CatAppletEntryFacts.ready",
    "CatByteTraceUnmodeled.soundOverlay",
    "CatParserResidualCore.residualByteModel",
    "CatParserResidualSeed.residual",
    "CatParserResidualSeed.seed",
    "CatAppletEntrySeed.seed",
    "CatHeapResidualStatic.commandLayout",
    "CatEnvironmentHost.initializeOnce",
    "CatEnvironment.emptyEnvironment",
    "CatEnvironmentMemory.source",
    "CatEnvironmentMemory.beforeFormatting",
    "CatEnvironmentMemory.beforeLookup",
    "CatEnvironmentMemory.canonicalTrace",
    "CatEnvironmentResult.frame",
    "CatPathLift.same_body",
    "CatLanguageLift.same_body",
    "CatSearchLift.same_body",
    "CatErrorLift.same_body",
    "CatLocaleDrop.drop",
    "CatLocaleAlloc.alloc13",
    "CatLocaleAlloc.alloc26",
    "CatLocaleAlloc.alloc49",
    "CatLocaleFree.callFirst",
    "CatLocaleFree.callSecond",
    "CatLocaleFree.parsedLanguage",
    "CatLocaleSearch.search_eq",
    "CatLocaleSearch.prepared_layout",
    "CatLocaleSearch.post",
    "CatLocale.sentinel",
    "CatLocale.dispatchLayout",
    "CatAppletAlloc.vector",
    "CatAppletAlloc.name",
    "CatAppletAlloc.buffer",
    "CatLocale.language_equal",
    "CatLocale.savedReads",
    "CatLocale.temporaryReads",
    "CatPathComponent.component",
    "CatReadOnly.copied",
    "CatFound.select",
    "CatLocale.initial",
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
    if len(rows) != len(namespaces) or len(set(namespaces)) != len(namespaces):
        raise ValueError("missing or duplicate namespace audit")
    result = {}
    for name, (count, axioms, decode) in zip(namespaces, rows):
        used = {x.strip() for group in (axioms, decode) for x in group.split(",") if x.strip()}
        if int(count) < 1 or not used <= STD_AXIOMS:
            raise ValueError(f"empty or nonstandard proof namespace {name}: {used}")
        result[name] = dict(theorems=int(count), axioms=sorted(used))
    return result


# Keep the statement checked independently of the generated proof template.
# The theorem alias is replayed transitively by Nanoda together with the proof.
FINAL_CONTRACT = """
open Lean Wasm2Lean Wasi
namespace CatCanonicalCat
run_cmd do
  let some (.thmInfo _) := (← getEnv).checked.get.find? `CatCanonicalCat.io
    | throwError "missing final theorem CatCanonicalCat.io"
  pure ()

theorem io_contract : ∀ (strict : Bool) (nan : NanChoice) (stdin : List UInt8)
    (budget : Nat) (enough : max 97 ((stdin.length + 65535) / 65536 + 6) ≤ budget),
    ∃ finalMem events, CatExport.command Coreutils.bytes strict nan budget stdin =
      some (.ok [] ⟨finalMem, [.i32 1048576#32, .i32 0#32],
        ⟨{catInitial stdin with stdin := [], stdout := stdin}, events⟩⟩) :=
  @CatCanonicalCat.io
#print axioms io_contract
end CatCanonicalCat
#w2l_audit CatCanonicalCat
"""


def final_source(template):
    """Add an independent exact-type assertion before auditing the namespace."""
    marker = b"#w2l_audit CatCanonicalCat\n"
    if not template.endswith(marker) or template.count(marker) != 1:
        raise ValueError("missing or duplicate final template audit")
    return template[:-len(marker)] + FINAL_CONTRACT.encode()


def final_audit(log):
    """Require the final theorem and its independent exact-type assertion."""
    result = audit(log, ["CatCanonicalCat"])["CatCanonicalCat"]
    if result["theorems"] < 2:
        raise ValueError("missing final contract theorem")
    for theorem in ("io", "io_contract"):
        matches = re.findall(r"^'CatCanonicalCat\." + theorem + r"' depends on axioms: \[([^\]]*)\]$", log, re.M)
        if len(matches) != 1 or not {x.strip() for x in matches[0].split(",") if x.strip()} <= STD_AXIOMS:
            raise ValueError("missing final theorem or nonstandard axiom: " + theorem)
    return result


def final_independent(rows, count):
    """Reject missing, partial or mismatched independent replay verdicts.

    The replay is done in shards. bench/nanoda_shards.py builds this row only after
    every declaration of the export was checked in some accepted shard.
    """
    def sha(value):
        return isinstance(value, str) and re.fullmatch(r"[0-9a-f]{64}", value)

    def natural(value):
        return type(value) is int and value >= 0

    row = rows[0] if isinstance(rows, list) and len(rows) == 1 and isinstance(rows[0], dict) else {}
    pieces, records = row.get("shards"), row.get("records")
    if not (type(count) is int and count >= 2
            and row.get("module") == "CatCanonicalCat"
            and row.get("ok") is True
            and type(row.get("rc")) is int and row["rc"] == 0
            and row.get("namespace_theorems") == {"CatCanonicalCat": count}
            and row.get("sharded") is True and sha(row.get("export_sha256"))
            and isinstance(records, dict) and all(map(natural, records.values()))
            and records.get("thm", 0) >= count
            and natural(row.get("declarations")) and row["declarations"] >= sum(records.values())
            and isinstance(pieces, list) and pieces
            and all(isinstance(p, dict) and p.get("ok") is True and type(p.get("rc")) is int and p["rc"] == 0
                    and sha(p.get("shard_sha256")) and natural(p.get("declarations"))
                    and natural(p.get("stubs")) and p["declarations"] > p["stubs"] for p in pieces)
            and sum(p["declarations"] - p["stubs"] for p in pieces) >= row["declarations"]):
        raise ValueError("missing or failed independent final theorem replay")
    return rows


# The inventory without a binary is only for source discovery. Compilation
# always checks the actual generated imports, bytes and namespace declarations.
HEAP_MODULES = {
    "CatHeapData": ("CatHeapTrace",),
    "CatHeapFree": ("CatHeapData",),
    "CatHeapDrop": ("CatHeapFree", "CatEntry"),
    "CatDropMatchesData": ("CatStartupTrace",),
    "CatDropMatches": ("CatDropMatchesData",),
    "CatFormatData": ("CatByteTrace",),
    "CatFormat": ("CatFormatData", "CatFormatCopy", *[f"CatFormatLift{n}" for n in (43, 65, 81, 118, 128, 129, 137, 819)]),
}


# The argument-parser proof is emitted in bounded source chunks. Exact
# module inventory prevents missing parts or stale artifacts from passing.
PARSE_MATCHES_LIFTS = (62, 156, 157, 166, 173, 174, 175, 181, 203, 226, 227, 228,
                      247, 248, 256, 303, 306, 320, 323, 324, 332, 334, 338, 339,
                      342, 344, 350, 353, 360, 556, 801, 819)
PARSE_MATCHES_SPLIT = (14, 16)
COMMAND_EXECUTION_LIFTS = (18, 22, 43, 46, 74, 76, 81, 82, 83, 86, 105, 118, 128, 129,
                           131, 132, 137, 147, 156, 157, 194, 203, 635, 636, 638, 655,
                           656, 657, 664, 665, 666, 669, 670, 673, 784, 795, 797, 801,
                           802, 819)
REQUIRED.extend(f"CatCommandExecutionLift{n}.same_body" for n in COMMAND_EXECUTION_LIFTS)
HEAP_MODULES.update({
    "CatParseMatchesPaths": ("CatStartupCopy",),
    **{f"CatParseMatchesLift{n}": () for n in PARSE_MATCHES_LIFTS},
    "CatParseMatchesSupport": ("CatParseMatchesPaths", *[f"CatParseMatchesLift{n}" for n in PARSE_MATCHES_LIFTS]),
    **{f"CatParseMatchesDataPart{i}": ("CatParseMatchesPaths" if i == 0 else f"CatParseMatchesDataPart{i-1}",)
       for i in range(32)},
    "CatParseMatchesData": ("CatParseMatchesDataPart31",),
    **{f"CatParseMatchesProofPart{i}": (
        tuple(f"CatParseMatchesProofPart{i}Chunk{j}" for j in range(8))
        if i in PARSE_MATCHES_SPLIT
        else ("CatParseMatchesSupport" if i == 0 else f"CatParseMatchesProofPart{i-1}",))
       for i in range(18)},
    **{f"CatParseMatchesProofPart{i}Chunk{j}": (f"CatParseMatchesProofPart{i-1}",)
       for i in PARSE_MATCHES_SPLIT for j in range(8) if (i, j) != (14, 0)},
    "CatParseMatchesProofPart14Chunk0": tuple(f"CatParseMatchesProofPart14Chunk0Piece{k}" for k in range(4)),
    **{f"CatParseMatchesProofPart14Chunk0Piece{k}": ("CatParseMatchesProofPart13",)
       for k in range(4)},
    "CatParseMatches": ("CatParseMatchesProofPart17", "CatParseMatchesData"),
    # Checked finite memory validity/effects only; no f18 execution claim.
    "CatCommandConstructionPaths": ("CatStartupCopy",),
    **{f"CatCommandConstructionDataPart{i}":
       ("CatCommandConstructionPaths" if i == 0 else f"CatCommandConstructionDataPart{i-1}",)
       + (("CatCopyChunks",) if i == 7 else ())
       for i in range(12)},
    "CatCommandConstructionData": ("CatCommandConstructionDataPart11",),
    **{f"CatCommandExecutionLift{n}": () for n in COMMAND_EXECUTION_LIFTS},
    "CatCommandExecutionSupport": ("CatCommandConstructionPaths", "CatCommandProbe",
                                   *[f"CatCommandExecutionLift{n}" for n in COMMAND_EXECUTION_LIFTS]),
    **{f"CatCommandExecutionProofPart{i}": (
        tuple(f"CatCommandExecutionProofPart19Chunk{j}" for j in range(4))
        if i == 19 else ("CatCommandExecutionSupport" if i == 0 else f"CatCommandExecutionProofPart{i-1}",))
       for i in range(20)},
    **{f"CatCommandExecutionProofPart19Chunk{j}": ("CatCommandExecutionProofPart18",)
       for j in range(4)},
    "CatCommandExecution": ("CatCommandExecutionProofPart19", "CatCommandConstructionData"),
})


def generated_paths(directory):
    expected = {name + ".lean" for name in HEAP_MODULES}
    if directory.is_symlink() or not directory.is_dir() or {p.name for p in directory.iterdir()} != expected:
        raise ValueError("missing or unexpected heap generator output")
    paths = [directory / name for name in sorted(expected)]
    if any(p.is_symlink() or not p.is_file() or p.stat().st_nlink != 1 for p in paths):
        raise ValueError("expected distinct regular heap sources")
    return paths


def generate_heap(wasm, directory):
    """Never adopt output from a previous generator invocation."""
    if directory.exists() or directory.is_symlink():
        raise ValueError("heap generator requires a fresh directory")
    if sha256(wasm.read_bytes()).hexdigest() != DIGEST:
        raise ValueError("wrong canonical heap input")
    for script in ("generate-heap.py", "guest_trace_lean.py", "guest_format_lean.py", "guest_parse_matches_lean.py", "guest_command_data_lean.py", "guest_command_execution_lean.py"):
        subprocess.run([sys.executable, str(HERE / script), str(wasm.resolve()),
                        str(directory.resolve())], check=True, cwd=ROOT)
    return {p.name: sha256(p.read_bytes()).hexdigest() for p in generated_paths(directory)}


SUPPLEMENTAL = {
    **{f"CatFormatLift{n}": (n, f"format{n}") for n in (43, 65, 81, 118, 128, 129, 137, 819)},
    "CatParse455Lift": (455, "parse455"),
    "CatParse468Lift": (468, "parse468"),
    **{f"CatEnvironmentLift{n}": (n, f"env{n}") for n in (147, 772, 795, 796, 797, 802)},
    "CatPathLift": (597, "path"),
    "CatLanguageLift": (661, "language"),
    "CatSearchLift": (86, "search"),
    "CatErrorLift": (637, "dropError"),
}


def path_lift(wasm, namespace="CatPathLift"):
    """Supplement the scoped lift with byte-bound helper equations.

    Only local code fragments and continuations are renamed. The entry
    theorem applies invoke_succ_at to the original module. The body is
    independently compared with the corresponding decoded guest function.
    """
    index, prefix = SUPPLEMENTAL[namespace]
    data = wasm.read_bytes()
    if sha256(data).hexdigest() != DIGEST:
        raise ValueError("wrong canonical path input")
    ml = ModuleLifter(data, "Coreutils", strip_custom=False)
    ml.build({index})
    parts = [*ml.lifters[index].code_defs(), *ml.parts["fn"][index]]
    renamed = [re.sub(rf"\bf{index}\.", f"{prefix}.", line) for line in parts]
    return "\n".join([
        "import Coreutils", "open Coreutils", *ml.OPTIONS, "set_option Elab.async false",
        f"namespace {namespace}", ml.NONCOMP, *renamed,
        f"theorem same_body : {prefix}.c0 = Coreutils.f{index}.c0 := by kernel_rfl",
        "end", f"end {namespace}", "",
    ]).encode()


def sources(generated_dir=None):
    graph, namespaces = dict.fromkeys(SUPPLEMENTAL, ()), list(SUPPLEMENTAL)
    paths = sorted(HERE.glob("Cat*.lean"))
    if any(p.stem in HEAP_MODULES for p in paths):
        raise ValueError("generated heap source collides with a checked-in section")
    if generated_dir is None:
        graph.update(HEAP_MODULES)
        namespaces.extend(HEAP_MODULES)
    else:
        paths.extend(generated_paths(generated_dir))
    for path in paths:
        if (path.is_symlink() or not path.is_file() or path.stem == "CatReplay"
                or path.stem in graph or not re.fullmatch(r"Cat\w+", path.stem)):
            raise ValueError(f"invalid or duplicate section {path}")
        src = path.read_text()
        graph[path.stem] = re.findall(r"^import (Cat\w+)[ \t]*$", src, re.M)
        if not set(HEAP_MODULES.get(path.stem, ())) <= set(graph[path.stem]):
            raise ValueError(f"missing generated dependency for {path.name}")
        declared = re.findall(r"^namespace (Cat\w+)[ \t]*$", src, re.M)
        if path.stem not in declared:
            raise ValueError(f"missing namespace for {path.name}")
        namespaces.extend(declared)
    missing = {dep for deps in graph.values() for dep in deps} - graph.keys()
    if missing:
        raise ValueError(f"missing section dependencies: {sorted(missing)}")
    if len(namespaces) != len(set(namespaces)):
        raise ValueError("duplicate audited namespace")
    return list(TopologicalSorter(graph).static_order()), namespaces


def bundle_source(modules, namespaces):
    return ("".join(f"import {m}\n" for m in modules)
            + "open Lean\n"
            + "".join(f"run_cmd do\n  let some (.thmInfo _) := (← getEnv).checked.get.find? `{fact} "
                      f'| throwError "missing theorem {fact}"\n  pure ()\n' for fact in REQUIRED)
            + "".join(f"#w2l_audit {ns}\n" for ns in namespaces))


def prepare_sections(out, wasm):
    if any(out.glob("Cat*")):
        raise ValueError("stale canonical section output")
    with TemporaryDirectory(dir=out) as tmp:
        directory = Path(tmp) / "heap"
        generated = generate_heap(wasm, directory)
        modules, namespaces = sources(directory)
        # Audit Coreutils in the same assembled environment Nanoda will
        # export. Downstream sections can materialize additional equations
        # for imported Coreutils definitions.
        namespaces = ["Coreutils", *namespaces]
        hashes = {}
        for name in modules + ["CatReplay"]:
            path = out / (name + ".lean")
            if name in SUPPLEMENTAL:
                data = path_lift(wasm, name)
            elif name == "CatReplay":
                data = bundle_source(modules, namespaces).encode()
            else:
                base = directory if name in HEAP_MODULES else HERE
                data = (base / path.name).read_bytes()
            hashes[path.name] = sha256(data).hexdigest()
            if name in HEAP_MODULES and generated[path.name] != hashes[path.name]:
                raise ValueError(f"changed generated source {path.name}")
            with path.open("xb") as stream:
                stream.write(data)
    return modules, namespaces, hashes


def compile_sections(out, wasm):
    modules, namespaces, hashes = prepare_sections(out, wasm)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(out), str(ROOT / "lean/.lake/build/lib/lean")]),
               ELAN_TOOLCHAIN=(ROOT / "lean/lean-toolchain").read_text().strip())
    for name in modules + ["CatReplay"]:
        path = out / (name + ".lean")
        print("Checking", name, flush=True)
        p = subprocess.run(["lean", "-j", "1", "-o", name + ".olean", path.name], cwd=out,
                           env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        (out / (name + ".log")).write_text(p.stdout)
        if p.returncode:
            print(p.stdout, file=sys.stderr)
            p.check_returncode()
    for filename, digest in hashes.items():
        if sha256((out / filename).read_bytes()).hexdigest() != digest:
            raise ValueError(f"section changed during replay: {filename}")
    return dict(source_sha256=hashes, namespaces=audit(p.stdout, namespaces),
                checked_names=REQUIRED, whole_guest_proved=False)


def finish_replay(out, receipt, independent):
    """Keep the completed Lean audit even when the separate checker is interrupted."""
    counts = {ns: row["theorems"] for ns, row in receipt["namespaces"].items()}
    if counts.get("Coreutils", 0) < receipt["lift_audit"]["theorems"]:
        raise ValueError("Coreutils bundle audit is missing part of the original lift")
    (out / "lean-sections.json").write_text(json.dumps(receipt, indent=2) + "\n")
    if independent:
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
                   **compile_sections(out, wasm))
    finish_replay(out, receipt, args.independent)
    print(f"Audited {len(receipt['namespaces'])} namespaces. Whole guest correctness remains open.")


if __name__ == "__main__":
    main()
