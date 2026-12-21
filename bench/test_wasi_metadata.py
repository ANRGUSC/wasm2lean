"""WASI stat regression through the documented command, on all three interpreters."""
import json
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



FILES = r'''
(module
  (import "wasi_snapshot_preview1" "path_open"
    (func $open (param i32 i32 i32 i32 i32 i64 i64 i32 i32) (result i32)))
  (import "wasi_snapshot_preview1" "fd_filestat_get"
    (func $stat (param i32 i32) (result i32)))
  (import "wasi_snapshot_preview1" "fd_renumber"
    (func $move (param i32 i32) (result i32)))
  (import "wasi_snapshot_preview1" "fd_pwrite"
    (func $pwrite (param i32 i32 i32 i64 i32) (result i32)))
  (import "wasi_snapshot_preview1" "fd_tell"
    (func $tell (param i32 i32) (result i32)))
  (import "wasi_snapshot_preview1" "path_unlink_file"
    (func $unlink (param i32 i32 i32) (result i32)))
  (import "wasi_snapshot_preview1" "fd_filestat_set_size"
    (func $resize (param i32 i64) (result i32)))
  (memory (export "memory") 1)
  (data (i32.const 64) "a/bX")
  (func $ok (param i32) local.get 0 if unreachable end)
  (func $file (param i32 i32) (result i32)
    i32.const 3 i32.const 0 local.get 0 i32.const 1 i32.const 0
    i64.const 0x200066 i64.const 0 local.get 1 i32.const 32 call $open call $ok
    i32.const 32 i32.load)
  (func $ino (param i32) (result i64)
    local.get 0 i32.const 128 call $stat call $ok
    i32.const 136 i64.load)
  (func (export "_start") (local $a i32) (local $b i32) (local $id i64)
    i32.const 64 i32.const 1 call $file local.set $a
    i32.const 66 i32.const 0 call $file local.set $b
    local.get $a call $ino local.set $id
    local.get $b call $ino local.get $id i64.eq call $ok
    i32.const 3 i32.const 64 i32.const 2 call $unlink i32.const 54 i32.ne call $ok
    local.get $a local.get $b call $move call $ok
    local.get $b call $ino local.get $id i64.ne call $ok
    local.get $b local.get $a call $move i32.const 8 i32.ne call $ok
    local.get $b i64.const 16777217 call $resize i32.const 22 i32.ne call $ok
    i32.const 0 i32.const 67 i32.store
    i32.const 4 i32.const 1 i32.store
    local.get $b i32.const 0 i32.const 1 i64.const 0 i32.const 8 call $pwrite call $ok
    local.get $b i32.const 16 call $tell call $ok
    i32.const 16 i64.load i64.const 0 i64.ne call $ok))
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

    def test_regular_files_and_renumber(self):
        with tempfile.TemporaryDirectory() as tmp:
            p = Path(tmp)
            guest = p / 'preopen'
            guest.mkdir()
            (guest / 'a').write_bytes(b'first')
            (guest / 'b').write_bytes(b'second')
            source, module = p / 'files.wat', p / 'files.wasm'
            source.write_text(FILES)
            subprocess.run(['node', ROOT / 'bench/wat2wasm.js', ROOT / 'tools/node_modules/wabt',
                            source, module], check=True)
            for runner in ('direct', 'indexed', 'cps'):
                with self.subTest(runner=runner):
                    out = p / runner
                    args = [sys.executable, '-m', 'wasm2lean', 'wasi-run', module,
                            '--dir', guest, '--out-dir', out, '--report', p / 'report.json']
                    if runner != 'direct':
                        args.append('--' + runner)
                    run = subprocess.run(args, cwd=ROOT, capture_output=True, timeout=60)
                    self.assertEqual(run.returncode, 0, run.stderr.decode())
                    report = json.loads((p / 'report.json').read_text())
                    self.assertEqual(report['calls']['wasi_snapshot_preview1.fd_renumber'], 2)
                    self.assertEqual(report['faults'], 0)
                    self.assertEqual((out / 'a').read_bytes(), b'firstX')
                    self.assertEqual((out / 'b').read_bytes(), b'second')
            self.assertEqual((guest / 'a').read_bytes(), b'first')


if __name__ == '__main__':
    unittest.main()
