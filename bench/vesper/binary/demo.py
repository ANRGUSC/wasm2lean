"""Compile the guard and link it to the pinned Vesper core or a control."""
import argparse
import hashlib
import json
from pathlib import Path

import wasmtime as wt

ENTRY = "vesper:certificate/kernel@0.1.0#check"
CORE = "a6adb6b4ddf7f43681bf8744cdf7a23171dae0a12f7667cbf5e83da5f5217034"
KEY = bytes(range(32))


def encode(upper, lower, weights=(1, 1)):
    """Canonical one-column integer query paired with a tag-4 receipt."""
    if not (0 < upper and 0 < lower and len(str(upper)) == len(str(lower))):
        raise ValueError("expected positive bounds of equal decimal width")
    rows = [dict(coefficients=[1], bound=upper), dict(coefficients=[-1], bound=-lower)]
    claim = dict(key=KEY.hex(), kind="integer", columns=1, rows=rows)
    manifest = json.dumps(dict(schema="vesper-kernel-obligations/1",
                               obligations=[claim], sourceAxioms=[])).encode()

    def word(n):
        return n.to_bytes(8, "little")
    payload = word(len(weights))
    for w in weights:
        digits = str(w).encode()
        payload += word(len(digits)) + digits
    return manifest, KEY + bytes([4]) + word(len(payload)) + payload, b""


def bind(core, guard):
    engine = wt.Engine()
    store = wt.Store(engine)
    store.set_wasi(wt.WasiConfig())
    linker = wt.Linker(engine)
    linker.define_wasi()
    inst = linker.instantiate(store, wt.Module(engine, core))
    memory = inst.exports(store)["memory"]
    allocate = inst.exports(store)["cabi_realloc"]
    bare = inst.exports(store)[ENTRY]
    linker.define_instance(store, "vesper", inst)
    wrapper = wt.Module(engine, guard)
    guarded = linker.instantiate(store, wrapper).exports(store)["guard"]
    # Force the import to lie. The guard must still reject a satisfiable query.
    liar = wt.Func(store, bare.type(store), lambda *args: 1)
    control = wt.Instance(store, wrapper, [memory, liar]).exports(store)["guard"]

    def invoke(func, chunks):
        args = []
        for data in chunks:
            ptr = allocate(store, 0, 0, 1, len(data))
            if data:
                memory.write(store, data, ptr)
            args.extend([ptr, len(data)])
        return func(store, *args)
    return lambda chunks: tuple(invoke(f, chunks) for f in (bare, guarded, control))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("core", type=Path)
    args = parser.parse_args()
    guard = wt.wat2wasm(Path(__file__).with_name("guard.wat").read_text())
    Path("Guard.wasm").write_bytes(guard)
    print("Guard.wasm", hashlib.sha256(guard).hexdigest())
    core = args.core.read_bytes()
    if hashlib.sha256(core).hexdigest() != CORE:
        raise ValueError("unexpected Vesper core")
    run = bind(core, guard)
    print("upper lower weights | bare guarded always-true-import-with-guard")
    for hi, lo, weights, expected in [
            (1, 2, (1, 1), (1, 1, 1)),
            (2, 1, (1, 1), (0, 0, 0)),
            (9, 9, (1, 1), (0, 0, 0)),
            (100, 101, (1, 1), (1, 0, 0)),
            (999, 998, (1, 1), (0, 0, 0)),
            (19, 20, (1, 0), (0, 0, 1)),
            (2**100, 2**101, (1, 1), (1, 1, 1)),
            (2**101, 2**100, (1, 1), (0, 0, 0))]:
        verdicts = run(encode(hi, lo, weights))
        print(hi, lo, weights, "|", *verdicts)
        if verdicts != expected:
            raise AssertionError((verdicts, expected))


if __name__ == "__main__":
    main()
