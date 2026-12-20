"""WASI stat regression through the documented command, on both interpreters."""
from pathlib import Path
import struct
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
WAT = r'''
(module
  (import "wasi_snapshot_preview1" "path_filestat_get"
    (func $path (param i32 i32 i32 i32 i32) (result i32)))
  (import "wasi_snapshot_preview1" "fd_filestat_get"
    (func $fd (param i32 i32) (result i32)))
  (import "wasi_snapshot_preview1" "path_create_directory"
    (func $mkdir (param i32 i32 i32) (result i32)))
  (import "wasi_snapshot_preview1" "fd_write"
    (func $write (param i32 i32 i32 i32) (result i32)))
  (memory (export "memory") 1)
  (data (i32.const 64) ".nestdatafresh")
  (func $ok (param i32)
    local.get 0 if unreachable end)
  (func $path_size (param i32 i32 i32)
    i32.const 3 i32.const 0 local.get 0 local.get 1 i32.const 128
    call $path call $ok
    local.get 2 i32.const 128 i64.load offset=32 i64.store)
  (func (export "_start")
    i32.const 64 i32.const 1 i32.const 256 call $path_size
    i32.const 3 i32.const 128 call $fd call $ok
    i32.const 264 i32.const 128 i64.load offset=32 i64.store
    i32.const 65 i32.const 4 i32.const 272 call $path_size
    i32.const 69 i32.const 4 i32.const 280 call $path_size
    i32.const 3 i32.const 73 i32.const 5 call $mkdir call $ok
    i32.const 64 i32.const 1 i32.const 288 call $path_size
    i32.const 0 i32.const 256 i32.store
    i32.const 4 i32.const 40 i32.store
    i32.const 1 i32.const 0 i32.const 1 i32.const 8 call $write call $ok))
'''


class WasiMetadata(unittest.TestCase):
    def test_snapshot_sizes_and_mutation_boundary(self):
        with tempfile.TemporaryDirectory() as tmp:
            p = Path(tmp)
            guest = p / 'preopen'
            guest.mkdir()
            (guest / 'nest').mkdir()
            (guest / 'data').write_bytes(b'nonempty-file')
            source, module = p / 'stat.wat', p / 'stat.wasm'
            source.write_text(WAT)
            subprocess.run(['node', ROOT / 'bench/wat2wasm.js', ROOT / 'tools/node_modules/wabt',
                            source, module], check=True)
            size = guest.stat().st_size
            if size == 0:
                self.skipTest('host returns zero for directory size; no negative control')
            args = [sys.executable, '-m', 'wasm2lean', 'wasi-run', module, '--dir', guest]
            for mode in ([], ['--cps'], ['--indexed']):
                with self.subTest(mode=mode or 'direct'):
                    run = subprocess.run(args + mode, cwd=ROOT, capture_output=True, timeout=60)
                    self.assertEqual(run.returncode, 0, run.stderr.decode())
                    self.assertEqual(struct.unpack('<5Q', run.stdout),
                                     (size, size, (guest / 'nest').stat().st_size,
                                      (guest / 'data').stat().st_size, 0))
            self.assertFalse((guest / 'fresh').exists(), 'the model mutated the host snapshot')


if __name__ == '__main__':
    unittest.main()
