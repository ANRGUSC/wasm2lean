;; a pointer out of bounds: the host has to refuse the call with an error, not trap and not write
(module
  (import "wasi_snapshot_preview1" "fd_write" (func $fd_write (param i32 i32 i32 i32) (result i32)))
  (import "wasi_snapshot_preview1" "proc_exit" (func $proc_exit (param i32)))
  (memory (export "memory") 1)
  (data (i32.const 64) "refused\n")
  (func (export "_start") (local $e1 i32) (local $e2 i32)
    ;; the vector of buffers itself is outside the memory
    (local.set $e1 (call $fd_write (i32.const 1) (i32.const 0xfffffff0) (i32.const 1) (i32.const 8)))
    ;; the vector is fine, the buffer it names is not
    (i32.store (i32.const 0) (i32.const 65530))
    (i32.store (i32.const 4) (i32.const 100))
    (local.set $e2 (call $fd_write (i32.const 1) (i32.const 0) (i32.const 1) (i32.const 8)))
    (if (i32.and (i32.ne (local.get $e1) (i32.const 0)) (i32.ne (local.get $e2) (i32.const 0)))
      (then
        (i32.store (i32.const 0) (i32.const 64))
        (i32.store (i32.const 4) (i32.const 8))
        (drop (call $fd_write (i32.const 1) (i32.const 0) (i32.const 1) (i32.const 8)))
        (call $proc_exit (i32.const 0))))
    (call $proc_exit (i32.const 1))))
