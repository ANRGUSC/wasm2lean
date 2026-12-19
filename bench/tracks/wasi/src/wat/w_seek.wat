;; open data.bin, seek to its end: the exit code is its size; 120 when it cannot be opened
(module
  (import "wasi_snapshot_preview1" "path_open"
    (func $path_open (param i32 i32 i32 i32 i32 i64 i64 i32 i32) (result i32)))
  (import "wasi_snapshot_preview1" "fd_seek" (func $fd_seek (param i32 i64 i32 i32) (result i32)))
  (import "wasi_snapshot_preview1" "fd_read" (func $fd_read (param i32 i32 i32 i32) (result i32)))
  (import "wasi_snapshot_preview1" "fd_write" (func $fd_write (param i32 i32 i32 i32) (result i32)))
  (import "wasi_snapshot_preview1" "proc_exit" (func $proc_exit (param i32)))
  (memory (export "memory") 1)
  (data (i32.const 100) "data.bin")
  (func (export "_start") (local $fd i32) (local $size i32)
    (if (call $path_open (i32.const 3) (i32.const 0) (i32.const 100) (i32.const 8) (i32.const 0)
          (i64.const 38) (i64.const 0) (i32.const 0) (i32.const 0))
      (then (call $proc_exit (i32.const 120))))
    (local.set $fd (i32.load (i32.const 0)))
    (if (call $fd_seek (local.get $fd) (i64.const 0) (i32.const 2) (i32.const 8)) (then (call $proc_exit (i32.const 121))))
    (local.set $size (i32.load (i32.const 8)))
    ;; back to three bytes before the end; print them
    (if (i32.ge_u (local.get $size) (i32.const 3))
      (then
        (drop (call $fd_seek (local.get $fd) (i64.const -3) (i32.const 1) (i32.const 8)))
        (i32.store (i32.const 16) (i32.const 300))
        (i32.store (i32.const 20) (i32.const 3))
        (drop (call $fd_read (local.get $fd) (i32.const 16) (i32.const 1) (i32.const 24)))
        (i32.store (i32.const 20) (i32.load (i32.const 24)))
        (drop (call $fd_write (i32.const 1) (i32.const 16) (i32.const 1) (i32.const 24)))))
    (call $proc_exit (local.get $size))))
