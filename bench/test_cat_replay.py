"""The canonical guest controls must fail closed before publishing evidence."""
from hashlib import sha256
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
import json
import os
import re
import subprocess
import sys
from tempfile import TemporaryDirectory
from unittest.mock import patch
import unittest

from bench import proof_inputs, test_nanoda_shards as small

HERE = Path(__file__).resolve().parent / "adopt-cat"
spec = spec_from_file_location("canonical_replay", HERE / "replay.py")
replay = module_from_spec(spec)
spec.loader.exec_module(replay)
handoff_spec = spec_from_file_location("canonical_handoff", HERE / "final_handoff.py")
handoff = module_from_spec(handoff_spec)
with patch.dict(sys.modules, {"replay": replay}):
    handoff_spec.loader.exec_module(handoff)
data_spec = spec_from_file_location("locale_data_order", HERE / "guest_locale660_data_order.py")
locale_data_order = module_from_spec(data_spec)
data_spec.loader.exec_module(locale_data_order)


class Replay(unittest.TestCase):
    def test_scripts_pin_one_normalized_guest(self):
        for script in HERE.glob("*.sh"):
            for digest in re.findall(r"(?:digest|expected)=([0-9a-f]+)", script.read_text()):
                if digest.startswith("31619"):
                    self.assertEqual(digest, replay.DIGEST, script.name)
        modules, namespaces = replay.sources()
        self.assertTrue(set(modules) <= set(namespaces))
        for name in replay.REQUIRED:
            self.assertIn(name.split(".")[0], namespaces)

    def verdict(self):
        piece = dict(ok=True, rc=0, shard_sha256="d" * 64, declarations=60, stubs=10)
        return dict(module="CatCanonicalCat", ok=True, rc=0, sharded=True, export_sha256="e" * 64,
                    namespace_theorems={"CatCanonicalCat": 2}, declarations=100,
                    records={"def": 5, "inductive": 1, "thm": 90}, shards=[piece, piece])

    def test_final_verdict_requires_kernel_theorem_and_independent_replay(self):
        audit = "w2l_audit theorems=2 axioms=[propext, Classical.choice, Quot.sound] decode_axioms=[]\n"
        line = "'CatCanonicalCat.io' depends on axioms: [propext, Classical.choice, Quot.sound]\n"
        contract = line.replace("CatCanonicalCat.io", "CatCanonicalCat.io_contract")
        log = line + contract + audit
        self.assertEqual(replay.final_audit(log)["theorems"], 2)
        for bad in (audit, line + audit, contract + audit, log + line,
                    log.replace("CatCanonicalCat.io", "CatCanonicalCat.localeResult"),
                    log.replace("Quot.sound", "sorryAx"), log + audit,
                    log.replace("theorems=2", "theorems=0"), log.replace("theorems=2", "theorems=1")):
            with self.assertRaises(ValueError):
                replay.final_audit(bad)
        good = self.verdict()
        self.assertEqual(replay.final_independent([good], 2), [good])
        for invalid_count in (0, 1, True, "2"):
            with self.assertRaises(ValueError):
                replay.final_independent([dict(good, namespace_theorems={"CatCanonicalCat": invalid_count})], invalid_count)
        for bad in ([], [{}], [good, good], [None],
                    [dict(good, ok=False)], [dict(good, rc=True)],
                    [dict(good, module="CatReplay")],
                    [dict(good, namespace_theorems={"CatCanonicalCat": 1})],
                    [dict(good, declarations=1)],
                    # A whole-export row from the old checker does not count as shards.
                    [{k: good[k] for k in ("module", "ok", "rc", "namespace_theorems", "declarations")}],
                    [dict(good, sharded=False)], [dict(good, export_sha256="1")],
                    [dict(good, records={"thm": 1})], [dict(good, records={"thm": 101})],
                    [dict(good, records=None)], [dict(good, records={"thm": True})],
                    [dict(good, shards=[])], [dict(good, shards=good["shards"][:1])],
                    [dict(good, shards=[*good["shards"], None])],
                    *([dict(good, shards=[good["shards"][0], {**good["shards"][1], **change}])] for change in (
                        dict(ok=False), dict(rc=1), dict(rc=False), dict(shard_sha256=None), dict(stubs=60),
                        dict(stubs=-1), dict(declarations=None)))):
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                replay.final_independent(bad, 2)

    def kernel_job(self, work, count, exported):
        """What the kernel job leaves behind, for a small export. Returns its exporter too."""
        candidate = work / "candidate"
        candidate.mkdir()
        (work / "lift").mkdir()
        wasm = work / "canonical.wasm"
        wasm.write_bytes(b"fixture")
        raw = sha256(b"fixture").hexdigest()
        source = replay.final_source((HERE / "final-cat.lean.in").read_bytes())
        (candidate / "CatCanonicalCat.lean").write_bytes(source)
        line = "'CatCanonicalCat.io' depends on axioms: [propext, Classical.choice, Quot.sound]\n"
        log = line + line.replace(".io'", ".io_contract'") + (
            f"w2l_audit theorems={count} axioms=[propext, Classical.choice, Quot.sound] decode_axioms=[]\n")
        (candidate / "CatCanonicalCat.log").write_text(log)
        lift = dict(input_identity=dict(raw_sha256=raw, certified_bytes_sha256=raw),
                    check=dict(certified=True, scope=replay.SCOPE), claim_sha256="a" * 64)
        (work / "lift/lift.json").write_text(json.dumps(lift))
        prefix = work / "lift/prefix.json"
        prefix.write_text("{}")
        source_hash = sha256(source).hexdigest()
        kernel = dict(revision="b" * 40, raw_sha256=raw, theorem="CatCanonicalCat.io",
                      source_sha256=source_hash, kernel=replay.final_audit(log),
                      kernel_whole_guest_proved=True, whole_guest_proved=False,
                      lift_claim_sha256=lift["claim_sha256"],
                      prefix_receipt_sha256=handoff.digest(prefix),
                      candidate_sources={"CatCanonicalCat.lean": source_hash})
        (candidate / "final-kernel.json").write_text(json.dumps(kernel))
        row = dict(module="CatCanonicalCat", namespace_theorems={"CatCanonicalCat": count},
                   export_bytes=len(exported), t_export=1.0)

        def export(ns, output, counts, *, build_dir):
            self.assertEqual((ns, counts, build_dir),
                             ("CatCanonicalCat", {"CatCanonicalCat": count}, work / "lift"))
            output.write_bytes(exported)
            return row
        # Revisions b and c have the same proof inputs, d does not.
        inputs = {"b" * 40: "1" * 64, "c" * 40: "1" * 64, "d" * 40: "2" * 64}
        for target, name, new in (
                (replay, "DIGEST", raw), (handoff, "revision", lambda: "b" * 40),
                (handoff.nanoda, "export_module", export), (handoff.proof_inputs, "require_clean", lambda: None),
                (handoff.proof_inputs, "digest", inputs.__getitem__)):
            patcher = patch.object(target, name, new)
            patcher.start()
            self.addCleanup(patcher.stop)
        return wasm, row

    def test_handoff_runs_the_real_shard_checker(self):
        """All steps as the workflow calls them, on a small export. Without the pinned Nanoda
        only its verdict is replaced."""
        def stand_in(path, row, *_, **opts):
            kinds = [next(iter(json.loads(t))) for t in path.read_text().splitlines()]
            count = sum(kind in ("def", "thm", "axiom") for kind in kinds)
            return dict(row, ok=True, rc=0, declarations=count, t_check=0.0, output="")

        lines = small.example("CatCanonicalCat")
        with TemporaryDirectory() as tmp:
            work = Path(tmp)
            wasm, _ = self.kernel_job(work, 4, ("\n".join(lines) + "\n").encode())
            real = patch.dict(os.environ) if os.environ.get("LEAN_BIN") else \
                patch.object(handoff.nanoda, "check_export", stand_in)
            with real:
                manifest = handoff.prepare(work, wasm)
                with patch.object(handoff, "revision", return_value="c" * 40):
                    for part in (1, 2):
                        handoff.shards(work, wasm, manifest, (part, 2))
                    handoff.finish(work, wasm, manifest)
            final = json.loads((work / "candidate/final-receipt.json").read_text())
            self.assertIs(final["whole_guest_proved"], True)
            self.assertEqual(final["nanoda"][0]["records"], {"def": 1, "thm": 4})
            self.assertGreater(len(final["nanoda"][0]["shards"]), 1)
            self.assertEqual([final[k] for k in ("revision", "checker_revision", "proof_inputs_sha256")],
                             ["b" * 40, "c" * 40, "1" * 64])

    def test_proof_inputs_name_the_proof(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)

            def git(*args):
                return subprocess.run(["git", "-c", "user.name=t", "-c", "user.email=t@example.com", *args],
                                      cwd=root, check=True, stdout=subprocess.PIPE, text=True).stdout.strip()

            def commit(**files):
                for name, text in files.items():
                    path = root / name.replace("__", "/").replace("_dot_", ".")
                    path.parent.mkdir(parents=True, exist_ok=True)
                    path.write_text(text)
                git("add", "-A")
                git("commit", "-q", "--allow-empty", "-m", "x")
                return git("rev-parse", "HEAD")

            def digest(revision):
                return proof_inputs.digest(revision, root)
            git("init", "-q")
            with self.assertRaisesRegex(ValueError, "lacks proof inputs"):
                digest(commit(lean__A_dot_lean="1", wasm2lean__lift_dot_py="1", bench__nanoda_dot_py="1"))
            (root / "bench/adopt-cat").mkdir()
            (root / "bench/adopt-cat/generate-heap.py").write_text("1")
            (root / "bench/adopt-cat/final_handoff.py").write_text("1")
            first = commit(bench__ExportNamespaces_dot_lean="1")
            good = digest(first)
            # Documentation and the checking scripts are not part of the proof.
            (root / "bench/adopt-cat/final_handoff.py").write_text("2")
            last = commit(docs__A_dot_md="2", bench__nanoda_shards_dot_py="2")
            self.assertEqual(digest(last), good)
            proof_inputs.require_clean(root)
            seen = {good}
            for change in (dict(lean__A_dot_lean="2"), dict(lean__New_dot_lean="1"), dict(wasm2lean__lift_dot_py="2"),
                           dict(bench__nanoda_dot_py="2"), dict(bench__ExportNamespaces_dot_lean="2")):
                seen.add(digest(commit(**change)))
            (root / "bench/adopt-cat/generate-heap.py").write_text("2")
            with self.assertRaisesRegex(ValueError, "differ from the checked-out commit"):
                proof_inputs.require_clean(root)
            seen.add(digest(commit()))
            (root / "bench/adopt-cat/generate-heap.py").chmod(0o755)
            seen.add(digest(commit()))
            git("mv", "lean/New.lean", "lean/Other.lean")
            seen.add(digest(commit()))
            self.assertEqual(len(seen), 9)
            for unknown in ("0" * 40, first[:12], "HEAD", None):
                with self.subTest(revision=unknown), self.assertRaises((ValueError, subprocess.CalledProcessError)):
                    digest(unknown)

    def test_handoff_across_runners_rejects_changed_inputs_and_partial_verdicts(self):
        with TemporaryDirectory() as tmp:
            work = Path(tmp)
            candidate = work / "candidate"
            wasm, row = self.kernel_job(work, 2, b"proof")
            exp = candidate / "CatCanonicalCat.export"
            result = candidate / "final-receipt.json"
            with patch.object(handoff.nanoda_shards, "check", autospec=True) as checker, \
                    patch.object(handoff.verify_shards, "Index") as index, \
                    patch.object(handoff.nanoda_shards, "finish", autospec=True) as combine:
                with patch.object(handoff.nanoda, "export_module",
                                  return_value=dict(row, error="export failed", ok=False)):
                    with self.assertRaisesRegex(ValueError, "export failed"):
                        handoff.prepare(work, wasm)
                self.assertFalse((candidate / "final-export.json").exists())
                with patch.object(handoff, "revision", return_value="c" * 40), \
                        self.assertRaisesRegex(ValueError, "another revision"):
                    handoff.prepare(work, wasm)
                manifest = handoff.prepare(work, wasm)
                self.assertFalse(result.exists())
                with self.assertRaisesRegex(ValueError, "stale"):
                    handoff.prepare(work, wasm)
                consumers = (lambda m: handoff.finish(work, wasm, m),
                             lambda m: handoff.shards(work, wasm, m, (1, 2)))

                def both_refuse(reason, digest):
                    for consume in consumers:
                        with self.assertRaisesRegex(ValueError, reason):
                            consume(digest)

                both_refuse("manifest digest", "0" * 64)
                # Each file in the handoff is independently hash-bound.
                for name in handoff.FILES:
                    path = work / name
                    original = path.read_bytes()
                    path.write_bytes(original + b"x")
                    both_refuse("file digest", manifest)
                    path.write_bytes(original)
                with patch.object(handoff, "revision", return_value="d" * 40):
                    both_refuse("inputs changed since", manifest)
                for name, error in (("digest", subprocess.CalledProcessError(128, "git")),
                                    ("require_clean", ValueError("proof inputs differ"))):
                    with patch.object(handoff.proof_inputs, name, side_effect=error):
                        both_refuse("proof inputs", manifest)
                wasm.write_bytes(b"wrong")
                both_refuse("exact input", manifest)
                wasm.write_bytes(b"fixture")
                # Even a newly hashed manifest cannot change the checked theorem count.
                manifest_path = candidate / "final-export.json"
                original = manifest_path.read_bytes()
                for change in (dict(export=dict(row, namespace_theorems={"CatCanonicalCat": 1})),
                               dict(revision="c" * 40), dict(proof_inputs_sha256="2" * 64)):
                    manifest_path.write_text(json.dumps({**json.loads(original), **change}))
                    both_refuse("metadata", handoff.digest(manifest_path))
                manifest_path.write_bytes(original)
                checker.assert_not_called()
                self.assertFalse(result.exists())
                # Without results from every part there is no receipt.
                refused = lambda reason: self.assertRaisesRegex(ValueError, reason)
                with refused("missing or duplicate parts"):
                    handoff.finish(work, wasm, manifest)
                checker.return_value = ([{"row": 1}], [])
                handoff.shards(work, wasm, manifest, (1, 2))
                self.assertEqual(checker.call_args.args, (exp, candidate / "shards", (1, 2)))
                with refused("stale"):
                    handoff.shards(work, wasm, manifest, (1, 2))
                with refused("missing or duplicate parts"):
                    handoff.finish(work, wasm, manifest)
                # A failed part leaves diagnostics, never a positive receipt.
                second = candidate / "shards/part-2-of-2.json"
                checker.return_value = ([], ["Some.theorem"])
                with refused("failed for 1 declarations"):
                    handoff.shards(work, wasm, manifest, (2, 2))
                with refused("a part of the independent replay failed"):
                    handoff.finish(work, wasm, manifest)
                second.unlink()
                checker.return_value = ([{"row": 2}], [])
                handoff.shards(work, wasm, manifest, (2, 2))
                original = second.read_text()
                for change in (dict(export_manifest_sha256="0" * 64), dict(export_sha256="0" * 64),
                               dict(unchecked=["x"]), dict(checker_revision="c" * 40)):
                    second.write_text(json.dumps({**json.loads(original), **change}))
                    with refused("a part of the independent replay failed or used a different export"):
                        handoff.finish(work, wasm, manifest)
                second.write_text(json.dumps({**json.loads(original), "part": [1, 2]}))
                with refused("missing or duplicate parts"):
                    handoff.finish(work, wasm, manifest)
                second.write_text(original)
                index.return_value.sha256 = "0" * 64
                with refused("the export changed"):
                    handoff.finish(work, wasm, manifest)
                index.return_value.sha256 = handoff.digest(exp)
                combine.side_effect = ValueError("3 declarations were never checked")
                with refused("never checked"):
                    handoff.finish(work, wasm, manifest)
                combine.side_effect = None
                combine.return_value = dict(self.verdict(), ok=False)
                with refused("independent"):
                    handoff.finish(work, wasm, manifest)
                self.assertFalse(result.exists())
                combine.return_value = self.verdict()
                handoff.finish(work, wasm, manifest)
                self.assertEqual(combine.call_args.args,
                                 (index.return_value, [{"row": 1}, {"row": 2}], "CatCanonicalCat"))
                with refused("stale"):
                    handoff.finish(work, wasm, manifest)
                final = json.loads(result.read_text())
                self.assertIs(final["whole_guest_proved"], True)
                self.assertEqual(final["export_sha256"], handoff.digest(exp))
                self.assertEqual(final["export_manifest_sha256"], manifest)
                self.assertEqual(final["nanoda"], [self.verdict()])
                self.assertIs(json.loads((candidate / "final-kernel.json").read_text())["whole_guest_proved"], False)

    def test_final_source_checks_exact_contract_before_audit(self):
        template = (HERE / "final-cat.lean.in").read_bytes()
        rendered = replay.final_source(template).decode()
        self.assertEqual(rendered.count("#w2l_audit CatCanonicalCat"), 1)
        self.assertIn("let some (.thmInfo _) := (← getEnv).checked.get.find? `CatCanonicalCat.io", rendered)
        self.assertIn("theorem io_contract : ∀ (strict : Bool) (nan : NanChoice) (stdin : List UInt8)", rendered)
        self.assertIn("⟨{catInitial stdin with stdin := [], stdout := stdin}, events⟩", rendered)
        self.assertIn("@CatCanonicalCat.io", rendered)
        self.assertLess(rendered.index("theorem io_contract"), rendered.index("#w2l_audit CatCanonicalCat"))
        for bad in (b"", template + b"\n", template + b"#w2l_audit CatCanonicalCat\n"):
            with self.assertRaises(ValueError):
                replay.final_source(bad)

    def test_final_replay_consumes_actual_data_without_redundant_wrappers(self):
        template = (HERE / "final-cat.lean.in").read_bytes()
        rendered = replay.final_source(template).decode()
        imports = set(re.findall(r"^import (\w+)$", rendered, re.M))
        self.assertEqual(imports, {"CatLocale660Data", "CatLocale660DataBridge"})
        self.assertIn("have data : CatGrowingCheckpoint.Checked 65536 CatLocale660Paths.t0", rendered)
        self.assertIn("CatLocale660Paths.state0 (1703936, CatLocale660SparseParts.source) :=", rendered)
        self.assertIn("CatLocale660Data.verified", rendered)
        self.assertIn("CatLocale660DataBridge.withData strict nan stdin data budget enough", rendered)
        hosted = (HERE / "check-locale660-hosted.sh").read_text()
        self.assertNotIn("CatLocale660FinalProjection", hosted)
        self.assertIn("lean -j 1 -o CatCanonicalCat.olean CatCanonicalCat.lean", hosted)
        candidate = (HERE / "check-locale660-candidate.sh").read_text()
        self.assertIn("check CatLocale660Data\n  check CatLocale660", candidate)
        self.assertIn("('run0','run_model','run_stable')", candidate)
        self.assertLess(candidate.index("locale660-projection-modules.txt"),
                        candidate.index("check CatLocale660Data\n"))

    def test_sparse_projection_manifest_precedes_actual_data(self):
        with TemporaryDirectory() as tmp:
            out = Path(tmp)
            data = out / "CatLocale660DataPart0.lean"
            data.write_text("def state42 : Snapshot.State := (1703936,[(1047928,9,0xff0000000000006e65)])\n"
                            "theorem original_validation : True := trivial\n")
            (out / "CatLocale660Data.lean").write_text("def finalState : Snapshot.State := state42\n")
            subprocess.run([sys.executable, str(HERE / "guest_locale660_projection.py"), str(out)],
                           check=True, capture_output=True)
            self.assertTrue(data.read_text().startswith("import CatLocale660SparseParts\n"))
            self.assertIn("def state42 : Snapshot.State := (1703936,CatLocale660SparseParts.source)",
                          data.read_text())
            self.assertIn("theorem original_validation : True := trivial", data.read_text())
            modules = (out / "locale660-projection-modules.txt").read_text().splitlines()
            self.assertEqual(len(modules), len(set(modules)))
            self.assertEqual(set(modules), {p.stem for p in out.glob("CatLocale660Sparse*.lean")})
            self.assertEqual(modules[-1], "CatLocale660SparseProjection")
            for i, mod in enumerate(modules):
                source = (out / (mod + ".lean")).read_text()
                for dep in re.findall(r"^import (CatLocale660Sparse\w+)$", source, re.M):
                    self.assertIn(dep, modules[:i])
            self.assertFalse((out / "CatLocale660FinalProjection.lean").exists())
            self.assertIn("theorem project (m : Mem) (h : Models m source.get) : Models m target.get",
                          (out / "CatLocale660SparseProjection.lean").read_text())

    def test_locale_data_manifest_checks_every_physical_predecessor(self):
        with TemporaryDirectory() as tmp:
            out = Path(tmp)
            names = ["CatLocale660DataPart0", "CatLocale660DataPart1Sub0",
                     "CatLocale660DataPart1Sub1", "CatLocale660DataPart1",
                     "CatLocale660DataPart2"]
            previous = "CatLocale660Paths"
            for name in names:
                (out / (name + ".lean")).write_text(f"import {previous}\n")
                previous = name
            (out / "CatLocale660Data.lean").write_text(f"import {names[-1]}\n")
            manifest = out / "CatLocale660DataOrder.txt"
            with self.assertRaisesRegex(ValueError, "require Data order manifest"):
                locale_data_order.data_order(out)
            manifest.write_text("\n".join(names) + "\n")
            self.assertEqual(locale_data_order.data_order(out), names)
            for invalid in (names[:-1], names + [names[0]], [names[0], names[2], names[1], *names[3:]],
                            names + ["CatLocale660DataPart02"], names + ["../CatLocale660DataPart3"]):
                manifest.write_text("\n".join(invalid) + "\n")
                with self.assertRaisesRegex(ValueError, "manifest"):
                    locale_data_order.data_order(out)
            manifest.write_text("\n".join(names) + "\n")
            part = out / (names[2] + ".lean")
            original = part.read_text()
            part.write_text(f"import {names[0]}\n")
            with self.assertRaisesRegex(ValueError, "predecessor"):
                locale_data_order.data_order(out)
            part.unlink()
            with self.assertRaises(ValueError):
                locale_data_order.data_order(out)
            part.symlink_to(out / (names[1] + ".lean"))
            with self.assertRaisesRegex(ValueError, "unexpected Data module"):
                locale_data_order.data_order(out)
            part.unlink()
            part.write_text(original)
            extra = out / "CatLocale660DataPart1Sub2.lean"
            extra.write_text(f"import {names[2]}\n")
            with self.assertRaisesRegex(ValueError, "manifest"):
                locale_data_order.data_order(out)
            extra.unlink()
            bogus = out / "CatLocale660DataPartX.lean"
            bogus.write_text("")
            with self.assertRaisesRegex(ValueError, "unexpected Data module"):
                locale_data_order.data_order(out)

    def test_locale_legacy_unsplit_inventory_and_projection_submodule(self):
        with TemporaryDirectory() as tmp:
            out = Path(tmp)
            a,b = "CatLocale660DataPart0", "CatLocale660DataPart1"
            (out / (a+".lean")).write_text("import CatLocale660Paths\n")
            (out / (b+".lean")).write_text(f"import {a}\n")
            (out / "CatLocale660Data.lean").write_text(f"import {b}\ndef finalState : Snapshot.State := state42\n")
            self.assertEqual(locale_data_order.data_order(out), [a,b])
            sub = b+"Sub0"
            physical = out / (sub+".lean")
            physical.write_text(f"import {a}\ndef state42 : Snapshot.State := "
                                "(1703936,[(1047928,9,0xff0000000000006e65)])\n"
                                "theorem original_validation : True := trivial\n")
            (out / (b+".lean")).write_text(f"import {sub}\n")
            (out / "CatLocale660DataOrder.txt").write_text(f"{a}\n{sub}\n{b}\n")
            self.assertEqual(locale_data_order.data_order(out), [a,sub,b])
            subprocess.run([sys.executable, str(HERE / "guest_locale660_projection.py"), str(out)],
                           check=True, capture_output=True)
            actual = physical.read_text()
            self.assertIn("def state42 : Snapshot.State := (1703936,CatLocale660SparseParts.source)", actual)
            self.assertIn("theorem original_validation : True := trivial", actual)
            self.assertEqual(locale_data_order.data_order(out), [a,sub,b])

    @staticmethod
    def heap_fixture(directory):
        directory.mkdir()
        for module, deps in replay.HEAP_MODULES.items():
            imports = "".join(f"import {dep}\n" for dep in deps)
            (directory / f"{module}.lean").write_text(f"{imports}namespace {module}\nend {module}\n")

    def test_generated_sources_staged_hashed_and_audited(self):
        with TemporaryDirectory() as tmp:
            out = Path(tmp)
            wasm = out / "canonical.wasm"
            wasm.write_bytes(b"fixture")

            def run(command, **opts):
                if command[0] == replay.sys.executable:
                    self.assertIn(Path(command[1]), [HERE / name for name in ("generate-heap.py", "guest_trace_lean.py", "guest_format_lean.py", "guest_parse_matches_lean.py", "guest_command_data_lean.py", "guest_command_execution_lean.py")])
                    self.assertEqual(Path(command[2]), wasm)
                    self.assertTrue(opts["check"])
                    if not Path(command[3]).exists():
                        self.heap_fixture(Path(command[3]))
                    return
                source = (out / command[-1]).read_text()
                log = "w2l_audit theorems=1 axioms=[] decode_axioms=[]\n" * source.count("#w2l_audit ")
                return subprocess.CompletedProcess(command, 0, stdout=log)

            supplemental = b"import Coreutils\nnamespace CatPathLift\nend CatPathLift\n"
            with patch.object(replay, "path_lift", return_value=supplemental), \
                    patch.object(replay, "DIGEST", sha256(b"fixture").hexdigest()), \
                    patch.object(replay.subprocess, "run", side_effect=run), patch("builtins.print"):
                receipt = replay.compile_sections(out, wasm)
                with self.assertRaisesRegex(ValueError, "stale"):
                    replay.compile_sections(out, wasm)
            bundle = (out / "CatReplay.lean").read_text()
            self.assertEqual(bundle.count("#w2l_audit Coreutils\n"), 1)
            self.assertEqual(receipt["namespaces"]["Coreutils"]["theorems"], 1)
            self.assertEqual((out / "CatPathLift.lean").read_bytes(), supplemental)
            for name, deps in {**replay.HEAP_MODULES, **dict.fromkeys(replay.SUPPLEMENTAL, ())}.items():
                filename = name + ".lean"
                digest = sha256((out / filename).read_bytes()).hexdigest()
                self.assertEqual(receipt["source_sha256"][filename], digest)
                self.assertEqual(receipt["namespaces"][name]["theorems"], 1)
                self.assertEqual(bundle.count(f"#w2l_audit {name}\n"), 1)
                for dep in deps:
                    self.assertLess(bundle.index(f"import {dep}\n"), bundle.index(f"import {name}\n"))
            self.assertFalse(receipt["whole_guest_proved"])

    def test_reject_partial_duplicate_and_stale_heap_sources(self):
        with TemporaryDirectory() as tmp:
            base = Path(tmp)
            directory = base / "generated"
            self.heap_fixture(directory)
            (base / "CatHeapData.olean").touch()
            with self.assertRaisesRegex(ValueError, "stale"):
                replay.prepare_sections(base, base / "absent.wasm")
            with self.assertRaisesRegex(ValueError, "fresh directory"):
                replay.generate_heap(base / "absent.wasm", directory)
            data = directory / "CatHeapData.lean"
            original = data.read_bytes()
            data.unlink()
            with self.assertRaises(ValueError):
                replay.sources(directory)
            data.symlink_to(directory / "CatHeapFree.lean")
            with self.assertRaises(ValueError):
                replay.sources(directory)
            data.unlink()
            data.write_bytes(original)
            extra = directory / "stray.lean"
            extra.write_text("namespace CatStray\n")
            with self.assertRaises(ValueError):
                replay.sources(directory)
            extra.unlink()
            (base / data.name).write_bytes(original)
            with patch.object(replay, "HERE", base), self.assertRaisesRegex(ValueError, "collides"):
                replay.sources(directory)
            for bad in (b"namespace CatHeapTrace\n", b"import CatAbsent\n", b"namespace CatHeapData\n"):
                data.write_bytes(original + bad)
                with self.assertRaises(ValueError):
                    replay.sources(directory)
            data.write_bytes(b"namespace CatHeapData\nend CatHeapData\n")
            with self.assertRaisesRegex(ValueError, "missing generated dependency"):
                replay.sources(directory)

    def test_oversize_parser_calls_require_all_subtrees(self):
        with TemporaryDirectory() as tmp:
            directory = Path(tmp) / "generated"
            self.heap_fixture(directory)
            for i in (14, 16):
                parent = f"CatParseMatchesProofPart{i}"
                preceding = f"CatParseMatchesProofPart{i-1}"
                chunks = tuple(f"{parent}Chunk{j}" for j in range(8))
                self.assertEqual(replay.HEAP_MODULES[parent], chunks)
                for chunk in chunks:
                    if chunk == "CatParseMatchesProofPart14Chunk0":
                        pieces = tuple(f"{chunk}Piece{k}" for k in range(4))
                        self.assertEqual(replay.HEAP_MODULES[chunk], pieces)
                        for piece in pieces:
                            self.assertEqual(replay.HEAP_MODULES[piece], (preceding,))
                    else:
                        self.assertEqual(replay.HEAP_MODULES[chunk], (preceding,))
                file = directory / f"{parent}.lean"
                original = file.read_text()
                file.write_text(original.replace(f"import {chunks[-1]}\n", ""))
                with self.assertRaisesRegex(ValueError, "missing generated dependency"):
                    replay.sources(directory)
                file.write_text(original)
                missing = directory / f"{chunks[-1]}.lean"
                original = missing.read_text()
                missing.unlink()
                with self.assertRaisesRegex(ValueError, "missing or unexpected heap generator output"):
                    replay.sources(directory)
                missing.write_text(original)

    def test_command_memory_generation_requires_all_parts_and_copy_proof(self):
        with TemporaryDirectory() as tmp:
            directory = Path(tmp) / "generated"
            self.heap_fixture(directory)
            for i in range(12):
                part = f"CatCommandConstructionDataPart{i}"
                deps = replay.HEAP_MODULES[part]
                previous = "CatCommandConstructionPaths" if i == 0 else f"CatCommandConstructionDataPart{i-1}"
                self.assertEqual(deps, (previous,) + (("CatCopyChunks",) if i == 7 else ()))
            copy = directory / "CatCommandConstructionDataPart7.lean"
            text = copy.read_text()
            copy.write_text(text.replace("import CatCopyChunks\n", ""))
            with self.assertRaisesRegex(ValueError, "missing generated dependency"):
                replay.sources(directory)
            copy.write_text(text)
            final = directory / "CatCommandConstructionDataPart11.lean"
            final.unlink()
            with self.assertRaisesRegex(ValueError, "missing or unexpected heap generator output"):
                replay.sources(directory)

    def test_command_execution_requires_all_four_root_subtrees(self):
        with TemporaryDirectory() as tmp:
            directory = Path(tmp) / "generated"
            self.heap_fixture(directory)
            parent = "CatCommandExecutionProofPart19"
            chunks = tuple(f"{parent}Chunk{j}" for j in range(4))
            self.assertEqual(replay.HEAP_MODULES[parent], chunks)
            file = directory / f"{parent}.lean"
            original = file.read_text()
            file.write_text(original.replace(f"import {chunks[-1]}\n", ""))
            with self.assertRaisesRegex(ValueError, "missing generated dependency"):
                replay.sources(directory)
            file.write_text(original)
            (directory / f"{chunks[-1]}.lean").unlink()
            with self.assertRaisesRegex(ValueError, "missing or unexpected heap generator output"):
                replay.sources(directory)

    def test_changed_generated_digest_rejected_before_lean(self):
        def changed(wasm, directory):
            self.heap_fixture(directory)
            return {name + ".lean": "0" * 64 for name in replay.HEAP_MODULES}

        with TemporaryDirectory() as tmp, patch.object(replay, "path_lift", return_value=b""), \
                patch.object(replay, "generate_heap", side_effect=changed), \
                patch.object(replay.subprocess, "run") as run:
            with self.assertRaisesRegex(ValueError, "changed generated source"):
                replay.compile_sections(Path(tmp), Path("unused"))
            run.assert_not_called()

    def test_path_lift_preserves_original_entry(self):
        # Cover the largest registered helper without relying on the real
        # adoption binary. Each void function contains one nop.
        def leb(n):
            out = bytearray()
            while n >= 128:
                out.append((n & 127) | 128)
                n >>= 7
            out.append(n)
            return bytes(out)
        def section(tag, payload):
            return bytes([tag]) + leb(len(payload)) + payload
        count = 823
        raw = (bytes.fromhex("0061736d01000000 010401600000")
               + section(3, leb(count) + bytes(count))
               + section(10, leb(count) + count * bytes.fromhex("0300010b")))
        self.assertEqual(replay.SUPPLEMENTAL, {
            **{f"CatFormatLift{n}": (n, f"format{n}") for n in (43, 65, 81, 118, 128, 129, 137, 819)},
            "CatPathLift": (597, "path"), "CatLanguageLift": (661, "language"),
            "CatSearchLift": (86, "search"), "CatErrorLift": (637, "dropError"),
            "CatParse455Lift": (455, "parse455"), "CatParse468Lift": (468, "parse468"),
            **{f"CatEnvironmentLift{n}": (n, f"env{n}") for n in (147, 772, 795, 796, 797, 802)},
        })
        with TemporaryDirectory() as tmp, patch.object(replay, "DIGEST", sha256(raw).hexdigest()):
            wasm = Path(tmp) / "guest.wasm"
            wasm.write_bytes(raw)
            for ns, (index, prefix) in replay.SUPPLEMENTAL.items():
                with self.subTest(namespace=ns):
                    source = replay.path_lift(wasm, ns).decode()
                    self.assertEqual(re.findall(r"^namespace (\w+)", source, re.M), [ns])
                    self.assertIn(f"theorem same_body : {prefix}.c0 = Coreutils.f{index}.c0 := by kernel_rfl", source)
                    self.assertIn(f"theorem {prefix}.eq_succ ", source)
                    self.assertIn(f"f{index} host (fuel + 1) mem w =", source)
                    self.assertIn(f"invoke_succ_at host fuel module {index} ", source)
                    self.assertNotIn(f"def f{index} ", source)

    def test_path_lift_rejects_other_guests_and_checked_in_override(self):
        with TemporaryDirectory() as tmp:
            base = Path(tmp)
            stale = base / "CatPathLift.lean"
            stale.write_text("namespace CatPathLift\nend CatPathLift\n")
            with self.assertRaisesRegex(ValueError, "wrong canonical path input"):
                replay.path_lift(stale)
            with patch.object(replay, "HERE", base), self.assertRaisesRegex(ValueError, "duplicate section"):
                replay.sources()

    def test_missing_or_unsafe_namespace(self):
        ok = "w2l_audit theorems=7 axioms=[Classical.choice, propext] decode_axioms=[]"
        self.assertEqual(replay.audit(ok, ["N"])["N"]["theorems"], 7)
        for bad in ("", ok + "\n" + ok, ok.replace("=7", "=0"),
                    ok.replace("propext", "sorryAx"), ok.replace("[]", "[extra]")):
            with self.assertRaises(ValueError):
                replay.audit(bad, ["N"])

    def test_independent_failure_keeps_only_the_lean_receipt(self):
        receipt = dict(whole_guest_proved=False, lift_audit={"theorems": 11},
                       namespaces={"Coreutils": {"theorems": 15}, "Guest": {"theorems": 7}})
        with TemporaryDirectory() as tmp, patch.object(replay.subprocess, "run") as run:
            out = Path(tmp)
            run.side_effect = subprocess.CalledProcessError(-9, ["nanoda_bin"])
            with self.assertRaises(subprocess.CalledProcessError):
                replay.finish_replay(out, receipt, True)
            self.assertEqual(json.loads((out / "lean-sections.json").read_text()), receipt)
            self.assertFalse((out / "sections.json").exists())
            run.side_effect = None
            ok = dict(module="CatReplay", ok=True, rc=0, declarations=100,
                      namespace_theorems={"Coreutils": 15, "Guest": 7})
            for rows in ([], [ok, ok], [dict(ok, module="Other")], [dict(ok, rc=-9)],
                         [dict(ok, declarations=21)], [dict(ok, ok=False)],
                         [dict(ok, namespace_theorems={"Guest": 7})],
                         [dict(ok, namespace_theorems={"Coreutils": 11, "Guest": 7})]):
                (out / "nanoda.json").write_text(json.dumps(rows))
                with self.assertRaises(ValueError):
                    replay.finish_replay(out, receipt, True)
                self.assertFalse((out / "sections.json").exists())
            (out / "nanoda.json").write_text(json.dumps([ok]))
            replay.finish_replay(out, receipt, True)
            self.assertEqual(run.call_args.args[0][-4:],
                             ["--namespace-count", "Coreutils=15", "--namespace-count", "Guest=7"])
            self.assertEqual(json.loads((out / "sections.json").read_text()),
                             dict(receipt, nanoda=[ok]))
            self.assertNotIn("nanoda", json.loads((out / "lean-sections.json").read_text()))

    def test_bundle_must_include_original_lift(self):
        receipt = dict(lift_audit={"theorems": 11}, whole_guest_proved=False)
        with TemporaryDirectory() as tmp, patch.object(replay.subprocess, "run") as run:
            out = Path(tmp)
            for namespaces in ({}, {"Coreutils": {"theorems": 10}}):
                with self.assertRaisesRegex(ValueError, "original lift"):
                    replay.finish_replay(out, dict(receipt, namespaces=namespaces), True)
            run.assert_not_called()
            self.assertFalse((out / "lean-sections.json").exists())

    def test_explicit_conditionals_change_only_two_lemmas(self):
        """The Nanoda-friendly tactic must stay the original tactic, spelled out."""
        with patch.object(sys, "path", [str(HERE), *sys.path]):
            generator_spec = spec_from_file_location("locale_generator", HERE / "guest_locale660_lean.py")
            generator = module_from_spec(generator_spec)
            generator_spec.loader.exec_module(generator)
        source = (HERE / "guest_locale660_lean.py").read_text()
        header = source[source.index('local macro "step_simp "'):source.index("/-! `Bool.cond_true` holds")]
        explicit = generator.explicit_step_simp(header)
        self.assertEqual(explicit.replace("step_simp_explicit", "step_simp").replace(
            "condTrue, condFalse", "Bool.cond_true, Bool.cond_false").strip(), header.strip())
        self.assertIn("condTrue, condFalse", explicit)

    def test_incomplete_lift(self):
        identity = dict(raw_sha256=replay.DIGEST, certified_bytes_sha256=replay.DIGEST)
        check = dict(certified=True, scope=replay.SCOPE)
        replay.verify_lift(dict(input_identity=identity, check=check))
        for bad in (dict(check, certified=False), dict(check, scope=replay.SCOPE[:-1])):
            with self.assertRaises(ValueError):
                replay.verify_lift(dict(input_identity=identity, check=bad))
        for key in identity:
            with self.assertRaises(ValueError):
                replay.verify_lift(dict(input_identity={**identity, key: "0" * 64}, check=check))


if __name__ == "__main__":
    unittest.main()
