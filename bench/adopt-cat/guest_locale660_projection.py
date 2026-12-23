#!/usr/bin/env python3
"""Emit a bounded, independently checked projection from the locale final state.

This is a candidate bridge, not a proof until the generated Lean file checks.
Compile only after CatLocale660Data and the canonical transfer core are checked.
"""
import ast
from pathlib import Path
import sys

if len(sys.argv) != 2:
    raise SystemExit("usage: guest_locale660_projection.py GENERATED_DIRECTORY")
out = Path(sys.argv[1])
source = Path(__file__).with_name("CatCommandModeledTransferCore.lean")
line = next(l for l in source.read_text().splitlines() if l.startswith("def known :"))
ranges = ast.literal_eval(line.split(" := ", 1)[1])
lines = ["""import CatLocale660Data
import CatCommandModeledTransferCore
import CatLocaleTailSeed
open Wasm2Lean CatByteTrace
namespace CatLocale660FinalProjection
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
noncomputable section

def model : Model := CatLocale660Data.finalState.2.get
"""]
for i, (a, n, v) in enumerate(ranges):
    lines.append(f"""theorem range{i} :
    (List.range {n}).all (fun i => model ({a}+i) == some ({hex(v)} / 256^i % 256)) = true := by
  kernel_rfl""")
lines.append("""theorem project (m : Mem) (h : Models m model) :
    Models m CatCommandModeledTransferCore.known.get := by
  unfold CatCommandModeledTransferCore.known""")
for i, (a, n, v) in enumerate(ranges):
    lines.append(f"""  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h {a} {n} {hex(v)} range{i}""")
lines.append("""  intro a v impossible; contradiction
#print axioms project
end
end CatLocale660FinalProjection
""")
(out / "CatLocale660FinalProjection.lean").write_text("\n".join(lines))
print(f"generated {len(ranges)} range checks, {sum(n for _, n, _ in ranges)} bytes")
