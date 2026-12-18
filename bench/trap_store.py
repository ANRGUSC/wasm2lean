"""Run after npm ci in tools and lake build w2lspec in lean."""
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
WAT = """(module
  (memory 1)
  (global $g (mut i32) (i32.const 0))
  (func $inner
    (i32.store (i32.const 0) (i32.const 7))
    (global.set $g (i32.const 9))
    unreachable)
  (func (export "fail") (call $inner) (global.set $g (i32.const 42)))
  (func (export "read") (result i32 i32)
    (i32.load (i32.const 0)) (global.get $g)))"""


def main():
    with tempfile.TemporaryDirectory() as tmp:
        wat = Path(tmp) / "trap.wat"
        wasm = wat.with_suffix(".wasm")
        wat.write_text(WAT)
        subprocess.run(["node", ROOT / "bench/wat2wasm.js", ROOT / "tools/node_modules/wabt",
                        wat, wasm], check=True)
        script = f"module 0 {wasm}\ninvoke 0 72656164\ninvoke 0 6661696c\ninvoke 0 72656164\n"
        path = Path(tmp) / "script.txt"
        path.write_text(script)
        for flags in ([], ["--cps"]):
            result = subprocess.run([ROOT / "lean/.lake/build/bin/w2lspec", *flags, path],
                                    text=True, capture_output=True, check=True)
            expected = ["instantiated", "ok i32:0 i32:0", "trap", "ok i32:7 i32:9"]
            if result.stdout.splitlines() != expected:
                raise RuntimeError((flags, result.stdout, result.stderr))
            print(flags or ["direct"], "preserved trapped callee writes")


if __name__ == "__main__":
    main()
