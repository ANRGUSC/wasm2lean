"""The canonical guest controls must fail closed before publishing evidence."""
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
import json
import re
import subprocess
from tempfile import TemporaryDirectory
from unittest.mock import patch
import unittest

HERE = Path(__file__).resolve().parent / "adopt-cat"
spec = spec_from_file_location("canonical_replay", HERE / "replay.py")
replay = module_from_spec(spec)
spec.loader.exec_module(replay)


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

    def test_missing_or_unsafe_namespace(self):
        ok = "w2l_audit theorems=7 axioms=[Classical.choice, propext] decode_axioms=[]"
        self.assertEqual(replay.audit(ok, ["N"])["N"]["theorems"], 7)
        for bad in ("", ok + "\n" + ok, ok.replace("=7", "=0"),
                    ok.replace("propext", "sorryAx"), ok.replace("[]", "[extra]")):
            with self.assertRaises(ValueError):
                replay.audit(bad, ["N"])

    def test_independent_failure_keeps_only_the_lean_receipt(self):
        receipt = dict(whole_guest_proved=False, lift_audit={"theorems": 11}, namespaces={"Guest": {"theorems": 7}})
        with TemporaryDirectory() as tmp, patch.object(replay.subprocess, "run") as run:
            out = Path(tmp)
            run.side_effect = subprocess.CalledProcessError(-9, ["nanoda_bin"])
            with self.assertRaises(subprocess.CalledProcessError):
                replay.finish_replay(out, receipt, True)
            self.assertEqual(json.loads((out / "lean-sections.json").read_text()), receipt)
            self.assertFalse((out / "sections.json").exists())
            run.side_effect = None
            ok = dict(module="CatReplay", ok=True, rc=0, declarations=100,
                      namespace_theorems={"Coreutils": 11, "Guest": 7})
            for rows in ([], [ok, ok], [dict(ok, module="Other")], [dict(ok, rc=-9)],
                         [dict(ok, declarations=17)], [dict(ok, ok=False)],
                         [dict(ok, namespace_theorems={"Guest": 7})],
                         [dict(ok, namespace_theorems={"Coreutils": 11, "Guest": 6})]):
                (out / "nanoda.json").write_text(json.dumps(rows))
                with self.assertRaises(ValueError):
                    replay.finish_replay(out, receipt, True)
                self.assertFalse((out / "sections.json").exists())
            (out / "nanoda.json").write_text(json.dumps([ok]))
            replay.finish_replay(out, receipt, True)
            self.assertEqual(run.call_args.args[0][-4:],
                             ["--namespace-count", "Coreutils=11", "--namespace-count", "Guest=7"])
            self.assertEqual(json.loads((out / "sections.json").read_text()),
                             dict(receipt, nanoda=[ok]))
            self.assertNotIn("nanoda", json.loads((out / "lean-sections.json").read_text()))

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
