(module
  ;; a library that performs the host calls itself, on the memory it owns
  (import "wasi_snapshot_preview1" "fd_write" (func $fd_write (param i32 i32 i32 i32) (result i32)))
  (memory (export "memory") 1)
  (global $written (mut i32) (i32.const 0))
  (func (export "say") (param $fd i32) (param $p i32) (param $n i32) (result i32) (local $e i32)
    (i32.store (i32.const 0) (local.get $p))
    (i32.store (i32.const 4) (local.get $n))
    (local.set $e (call $fd_write (local.get $fd) (i32.const 0) (i32.const 1) (i32.const 8)))
    (global.set $written (i32.add (global.get $written) (i32.load (i32.const 8))))
    (local.get $e))
  (func (export "written") (result i32) (global.get $written)))
