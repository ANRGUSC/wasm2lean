"""Negative controls for the source proof replay harness."""
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

import replay


class AuditTests(unittest.TestCase):
    def test_axiom_reports(self):
        reports = [
            f"'Wasm2Lean.VesperSource.{name}' depends on axioms: "
            "[propext, Classical.choice, Quot.sound]\n"
            for name in replay.ROOTS
        ]
        valid = "".join(reports)
        replay.audit(valid)
        for mutation in [
            valid.replace("propext", "sorryAx", 1),
            valid.replace("Quot.sound", "Lean.trustCompiler", 1),
            valid.replace("Classical.choice", "Classical.choice, unsupported", 1),
            valid + reports[0],
            "".join(reports[1:]),
            "",
        ]:
            with self.subTest(mutation=mutation), self.assertRaises(RuntimeError):
                replay.audit(mutation)

    def test_changed_source(self):
        first = (replay.HERE / "sources.sha256").read_text().splitlines()[0].split()[1]
        with TemporaryDirectory() as temp:
            src = Path(temp) / first
            src.parent.mkdir(parents=True, exist_ok=True)
            src.write_bytes(b"-- substituted source")
            with self.assertRaisesRegex(ValueError, "Unexpected source digest"):
                replay.prepare(Path(temp) / "build", Path(temp), replay.VERSION)


if __name__ == "__main__":
    unittest.main()
