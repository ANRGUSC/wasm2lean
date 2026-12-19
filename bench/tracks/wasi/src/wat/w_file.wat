;; create a file in the preopened directory, write to it, close it
(module
  (import "wasi_snapshot_preview1" "path_open"
    (func $path_open (param i32 i32 i32 i32 i32 i64 i64 i32 i32) (result i32)))
  (import "wasi_snapshot_preview1" "fd_write" (func $fd_write (param i32 i32 i32 i32) (result i32)))
  (import "wasi_snapshot_preview1" "fd_close" (func $fd_close (param i32) (result i32)))
  (import "wasi_snapshot_preview1" "proc_exit" (func $proc_exit (param i32)))
  (memory (export "memory") 1)
  (data (i32.const 100) "made.txt")
  (data (i32.const 200) "made by wasm\n")
  (func (export "_start") (local $e i32) (local $fd i32)
    ;; oflags: create (1) and truncate (8); rights: read, seek, tell, write
    (local.set $e (call $path_open (i32.const 3) (i32.const 0) (i32.const 100) (i32.const 8) (i32.const 9)
                    (i64.const 102) (i64.const 0) (i32.const 0) (i32.const 0)))
    (if (local.get $e) (then (call $proc_exit (local.get $e))))
    (local.set $fd (i32.load (i32.const 0)))
    (i32.store (i32.const 8) (i32.const 200))
    (i32.store (i32.const 12) (i32.const 13))
    (local.set $e (call $fd_write (local.get $fd) (i32.const 8) (i32.const 1) (i32.const 16)))
    (if (local.get $e) (then (call $proc_exit (i32.add (i32.const 100) (local.get $e)))))
    (if (i32.ne (i32.load (i32.const 16)) (i32.const 13)) (then (call $proc_exit (i32.const 99))))
    (drop (call $fd_close (local.get $fd)))
    ;; a closed descriptor is refused: the exit code is 0 only then
    (call $proc_exit (i32.eqz (call $fd_close (local.get $fd))))))
