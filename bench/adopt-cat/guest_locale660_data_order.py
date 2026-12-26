#!/usr/bin/env python3
"""Validate the exact ordered physical Data certificate module inventory.

The current generator emits CatLocale660DataOrder.txt. Older candidates may
omit it only when they contain unsplit logical parts. A missing, additional,
duplicate, malformed, or out-of-order physical module is an error.
"""
from pathlib import Path
import re
import sys

PREFIX = "CatLocale660DataPart"
PART = re.compile(r"CatLocale660DataPart(0|[1-9][0-9]*)(?:Sub(0|[1-9][0-9]*))?")


def imports(path):
    if path.is_symlink() or not path.is_file():
        raise ValueError(f"missing or nonregular Data source: {path.name}")
    return [name for line in path.read_text().splitlines()
            if line.startswith("import ")
            for name in line.split()[1:] if name.startswith(PREFIX)]


def data_order(out):
    out = Path(out)
    physical = {}
    for path in out.glob(PREFIX + "*.lean"):
        match = PART.fullmatch(path.stem)
        if not match or path.is_symlink() or not path.is_file():
            raise ValueError(f"unexpected Data module: {path.name}")
        group, sub = match.groups()
        physical[int(group), int(sub) if sub is not None else None] = path.stem
    final_imports = imports(out / "CatLocale660Data.lean")
    if len(final_imports) != 1:
        raise ValueError("expected one final logical Data import")
    final = PART.fullmatch(final_imports[0])
    if not final or final[2] is not None:
        raise ValueError("expected final logical Data part")
    n = int(final[1])
    groups = sorted({i for i, _ in physical})
    if not groups or groups[-1] != n or groups != list(range(len(groups))):
        raise ValueError("missing or unexpected logical Data part")
    expected = []
    for i in groups:
        subs = sorted(j for k,j in physical if k == i and j is not None)
        if subs != list(range(len(subs))) or (i,None) not in physical:
            raise ValueError(f"missing or unexpected Data subpart in logical part {i}")
        expected.extend(physical[i,j] for j in subs)
        expected.append(physical[i,None])
    manifest = out / "CatLocale660DataOrder.txt"
    if manifest.exists() or manifest.is_symlink():
        if manifest.is_symlink() or not manifest.is_file():
            raise ValueError("nonregular Data order manifest")
        order = manifest.read_text().splitlines()
        if (any(not PART.fullmatch(m) for m in order)
                or len(order) != len(set(order)) or order != expected):
            raise ValueError("Data order manifest has missing, duplicate, unexpected, or reordered modules")
    else:
        if any(j is not None for _,j in physical):
            raise ValueError("split Data modules require Data order manifest")
        order = expected
    # The emitted modules form a single import chain. Every physical
    # module must precede the next one and be reachable from the final
    # logical Data import; checking mere filename ordering isn't enough.
    previous = []
    for mod in order:
        if imports(out / (mod + ".lean")) != previous:
            raise ValueError(f"missing or unexpected Data predecessor: {mod}")
        previous = [mod]
    return order


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("usage: guest_locale660_data_order.py GENERATED_DIRECTORY")
    try:
        print("\n".join(data_order(sys.argv[1])))
    except (OSError, ValueError) as exc:
        raise SystemExit(f"invalid locale Data order: {exc}") from exc
