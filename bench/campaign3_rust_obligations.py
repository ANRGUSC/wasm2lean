#!/usr/bin/env python3
"""Partition the frozen Rust property cohort without conflating claim strengths."""
from collections import Counter
import json

if __package__:
    from .campaign3_frozen import COUNTS, INPUTS, ROOT
else:
    from campaign3_frozen import COUNTS, INPUTS, ROOT

KERNEL = {"Classical.choice", "Quot.sound", "propext"}


def classify(row):
    status = row.get("status", "unattempted")
    if status not in ("proved", "residual", "conditional"):
        return status
    axioms = row.get("axioms")
    if axioms is None or row.get("kernel_only") != (set(axioms) <= KERNEL):
        raise ValueError("inconsistent axiom classification")
    evidence = "kernel" if row["kernel_only"] else "native-or-other"
    premises = bool(row.get("hyps") or row.get("named") or row.get("data"))
    if status == "residual":
        # This may be the checked formula for when traps occur. It does not prove
        # no-trap, nor a counterexample without an input witnessing the formula.
        return "residual-formula:" + ("conditional:" if premises else "") + evidence
    if status == "conditional" or premises:
        return "proved-under-premises:" + evidence
    return "proved:" + evidence


def split(key):
    historical = json.loads((ROOT / INPUTS[key] / "results.json").read_bytes())
    counts = {k: Counter() for k in ("no_trap", "terminates")}
    blockers = Counter()
    seen = set()
    for module in historical["modules"]:
        for idx, f in module["functions"].items():
            if f["kind"] != "loop-free":
                continue
            ident = module["id"], idx
            if ident in seen:
                raise ValueError(f"duplicate function {ident}")
            seen.add(ident)
            for prop, c in counts.items():
                c["uncertified-module" if not module["certified"]
                  else classify(f.get(prop, {}))] += 1
            if not f["attempted"]:
                blockers[f.get("why") or "not reported"] += 1
    if len(seen) != COUNTS[key][2] or any(sum(c.values()) != len(seen) for c in counts.values()):
        raise ValueError(f"wrong denominator for {key}")
    return {"functions": len(seen), "claims": counts, "unattempted_reasons": blockers}


if __name__ == "__main__":
    print(json.dumps({k: split(k) for k in ("rust-dev", "rust-heldout")},
                     indent=2, sort_keys=True))
